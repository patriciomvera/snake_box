import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2609681 : Store4 := (node (node (node (node (node (lf 155653) (lf 11745419407) (lf 139103322218653) (lf 3539325)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 16980517101) (lf 16107044899)) (node (lf 32437673631771) (lf 869299194305052832) (lf 17114783975) (lf 16912449622)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 3490073) (lf 99517413531813))) (node (node (lf 13221568645) (lf 132503030833321) (lf 140202833862815) (lf 92369177608216)) (node (lf 46732801155093) (lf 106115557073053) (lf 132507192058031) (lf 138549740404776)) (node (lf 121508719763613) (lf 14295867589) (lf 1711436586065690684) (lf 121508719763613)) (node (lf 127005338443943) (lf 14698569875) (lf 3506485) (lf 127005338443943))) (node (node (lf 1122313) (lf 1482805) (lf 15906414757) (lf 10469531676)) (node (lf 117110136283269) (lf 69823216705591) (lf 132507057660081) (lf 12885450816)) (node (lf 35736342749201) (lf 13289160840) (lf 1720444884831944766) (lf 35736342749201)) (node (lf 96768366002340) (lf 794711) (lf 3342667) (lf 96768366002340))) (node (node (lf 24740957921293) (lf 1396146124410372118) (lf 7584145449) (lf 12080021539)) (node (lf 87421443301511) (lf 140200551833775) (lf 2023651) (lf 16913031292)) (node (lf 123708011454617) (lf 15906513101) (lf 141304224686273) (lf 123708011454617)) (node (lf 15906250925) (lf 68725718605853) (lf 3260777) (lf 15906250925)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 139103053652125) (lf 3441023)) (node (lf 10134659219) (lf 68723839311917) (lf 132507057627309) (lf 17046683683)) (node (lf 120407060603027) (lf 1153027620231053472) (lf 8523849851) (lf 131956428636256)) (node (lf 11342749829) (lf 14027448465) (lf 3309861) (lf 11342749829))) (node (node (lf 13221798021) (lf 1466419) (lf 53332690051105) (lf 10201096216)) (node (lf 99516071190675) (lf 139100905971885) (lf 140203773452495) (lf 116560312827956)) (node (lf 8117414157133615890572) (lf 14295801989) (lf 141304224653501) (lf 8117414157133615890572)) (node (lf 100617059360903) (lf 6241820693) (lf 3424567) (lf 100617059360903))) (node (node (lf 10268778631) (lf 1387141674136010772) (lf 134155586797732) (lf 10603487262)) (node (lf 1237015) (lf 106115691405495) (lf 1153054011731607728) (lf 131954281152576)) (node (lf 88521357631641) (lf 1695949) (lf 9445881521099734106302) (lf 88521357631641)) (node (lf 385069) (lf 794649) (lf 3424599) (lf 385069))) (node (node (lf 112711552966797) (lf 1107989974220161174) (lf 893035) (lf 1597475)) (node (lf 711652314142883974) (lf 1581121) (lf 2056403) (lf 123159530176596)) (node (lf 8265006124671624773776) (lf 15906480269) (lf 3227907) (lf 8265006124671624773776)) (node (lf 12684992653) (lf 105180088500219139439820828) (lf 3359091) (lf 12684992653)))) (node (node (node (lf 1335431) (lf 62126769446959) (lf 69825498701855) (lf 9663963152)) (node (lf 14161207443) (lf 106115557187765) (lf 9298240007368015970476) (lf 105564391079976)) (node (lf 981886983952629915) (lf 581699) (lf 17114833147) (lf 138553901154406)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 3424553) (lf 6641602578041397330052))) (node (node (lf 11208302727) (lf 3959873587) (lf 1153045214564942032) (lf 123155503644696)) (node (lf 86321931657349) (lf 1564735) (lf 9372022478413690945710) (lf 131953475846196)) (node (lf 8191075032088930599054) (lf 15503843527) (lf 9445872513900345131196) (lf 8191075032088930599054)) (node (lf 8486285992611741450374) (lf 990909030104334484) (lf 3408193) (lf 8486285992611741450374))) (node (node (lf 10268778629) (lf 1098981675319574676) (lf 6913024039) (lf 10603749406)) (node (lf 30238650343447) (lf 106115691372703) (lf 679987) (lf 1597526)) (node (lf 123705863954585) (lf 1695939) (lf 9408965512754617893054) (lf 123705863954585)) (node (lf 1925293) (lf 14832853147) (lf 3178845) (lf 1925293))) (node (node (lf 113810124955783) (lf 12819341499) (lf 1941739) (lf 14228414548)) (node (lf 88520954929301) (lf 11806208975238779502624) (lf 1728691) (lf 131955623329876)) (node (lf 417827) (lf 14027448519) (lf 3326211) (lf 417827)) (node (lf 7449485359) (lf 139103053766869) (lf 3449251) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 140202833862875) (lf 85772107743256)) (node (lf 1220629) (lf 139100906021045) (lf 69826438291535) (lf 11274993704)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 17114816699) (lf 138554572243056)) (node (lf 56628540137479) (lf 8855446076609906966672) (lf 3326251) (lf 56628540137479))) (node (node (lf 11208417415) (lf 12550856883) (lf 1153045214430625952) (lf 131951596797976)) (node (lf 117108257235077) (lf 35738356211743) (lf 7584210993) (lf 12214517814)) (node (lf 1318945) (lf 14027382981) (lf 9445872510601273245884) (lf 1318945)) (node (lf 3288670247) (lf 1098999269653250196) (lf 3547567) (lf 3288670247))) (node (node (lf 11342585993) (lf 1499191) (lf 1071983720075411622) (lf 123155906297886)) (node (lf 47832446984199) (lf 140200686117023) (lf 2007267) (lf 1925187)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 141304358904033) (lf 123705863938201)) (node (lf 7315267629) (lf 16846119067) (lf 3195235) (lf 7315267629))) (node (node (lf 114910844690577) (lf 16845889723) (lf 1941613) (lf 15033720928)) (node (lf 87971199107220) (lf 106115691421857) (lf 16980549813) (lf 15435874390)) (node (lf 1466531) (lf 16040714439) (lf 3514795) (lf 1466531)) (node (lf 12819243183) (lf 139103322218709) (lf 3391869) (lf 12819243183))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 139103053717709) (lf 3359103)) (node (lf 7674638256168252833928) (lf 35738221977645) (lf 16175177933) (lf 16107462768)) (node (lf 50029859676187) (lf 1153027620231151792) (lf 17114783927) (lf 17046683734)) (node (lf 11611218085) (lf 1712209) (lf 3490077) (lf 11611218085))) (node (node (lf 10000375941) (lf 132504104607917) (lf 140202699612319) (lf 98966247473176)) (node (lf 46732801187861) (lf 139101174472877) (lf 140203907735759) (lf 139649252048936)) (node (lf 8117288054694580748428) (lf 1679557) (lf 1711436586065559612) (lf 8117288054694580748428)) (node (lf 100616656707719) (lf 981901281160872082) (lf 3522869) (lf 100616656707719))) (node (node (lf 22541666230281) (lf 1387141674136125476) (lf 134156258132164) (lf 116558702215196)) (node (lf 6641530511650192507012) (lf 69823216672815) (lf 1153054011731837136) (lf 116561118134336)) (node (lf 53330676293663) (lf 13960265864) (lf 1720444884026638398) (lf 53330676293663)) (node (lf 92919873962120) (lf 712729) (lf 3227987) (lf 92919873962120))) (node (node (lf 42333143965709) (lf 1396149973036613654) (lf 843817) (lf 12080930868)) (node (lf 100615985504407) (lf 140200551768223) (lf 2023635) (lf 17046683715)) (node (lf 123708011454609) (lf 14832738501) (lf 141304224555201) (lf 123708011454609)) (node (lf 12684992677) (lf 68725987057749) (lf 3309933) (lf 12684992677)))) (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 9298167940976811278492) (lf 3506559)) (node (lf 10403094675) (lf 68723839311901) (lf 16980484301) (lf 17046986878)) (node (lf 120407194820755) (lf 1153027620096835744) (lf 8389615707) (lf 138553498501216)) (node (lf 12148121765) (lf 132506252353743) (lf 3162407) (lf 12148121765))) (node (node (lf 7231862348606289805445) (lf 3691421747) (lf 12986944728738600452128) (lf 13087473688)) (node (lf 117108257235091) (lf 7084401006900703232156) (lf 140203773452463) (lf 12080300084)) (node (lf 1302559) (lf 1613957) (lf 141304224522429) (lf 1302559)) (node (lf 127005875364007) (lf 12544200348022960848916) (lf 3506487) (lf 127005875364007))) (node (node (lf 11342520455) (lf 103915996881045) (lf 1099008066618687652) (lf 10940039198)) (node (lf 17044108140563) (lf 106115691405471) (lf 1153054011597390000) (lf 14227767363)) (node (lf 123705863954589) (lf 1679555) (lf 9445881521099733975230) (lf 123705863954589)) (node (lf 10994736881380318609442) (lf 1549291054145634328) (lf 3490135) (lf 10994736881380318609442))) (node (node (lf 918828891648401540) (lf 1107986125593821334) (lf 909419) (lf 1335363)) (node (lf 819742003734659206) (lf 11806208975238779502624) (lf 2056371) (lf 126458065109076)) (node (lf 1335331) (lf 8707854109071898083468) (lf 3252619) (lf 1335331)) (node (lf 15906349229) (lf 123709890978005) (lf 3391859) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 62126769446957) (lf 69825364451359) (lf 9664225296)) (node (lf 12013756563) (lf 106115557187741) (lf 1957999) (lf 11274838056)) (node (lf 981886983818403986) (lf 680003) (lf 16980599003) (lf 139653412798566)) (node (lf 1368103) (lf 16175079633) (lf 3195179) (lf 1368103))) (node (node (lf 13355786375) (lf 12282405043) (lf 1013431976714698912) (lf 126454038577176)) (node (lf 99516339658901) (lf 35738356244535) (lf 1974385) (lf 138550545711156)) (node (lf 8191210140627843104918) (lf 13893165191) (lf 9445872513900345000124) (lf 8191210140627843104918)) (node (lf 8486322024707295297670) (lf 1098999269653364884) (lf 3440961) (lf 8486322024707295297670))) (node (node (lf 11342520453) (lf 1098977826827436180) (lf 7449927719) (lf 13087522846)) (node (lf 30238247673863) (lf 140200686117047) (lf 1666398938913718322) (lf 15033172035)) (node (lf 123708011454623) (lf 1794255) (lf 141304359002353) (lf 123708011454623)) (node (lf 1532079) (lf 16846151899) (lf 3318163) (lf 1532079))) (node (node (lf 927828394321764486) (lf 12685107355) (lf 1958123) (lf 704547)) (node (lf 84122774184073) (lf 1441187619047604256) (lf 9224480056518695862450) (lf 138552693194836)) (node (lf 811043) (lf 14966989007) (lf 3350935) (lf 811043)) (node (lf 4228243495) (lf 121510733455517) (lf 3187075) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 132503030849705) (lf 123710025195679) (lf 86871619387416)) (node (lf 29138736029715) (lf 106115557138605) (lf 110620845065368920025317422) (lf 123156577386536)) (node (lf 88521223397525) (lf 1728707) (lf 16846119099) (lf 139654083887216)) (node (lf 88859811084653856798556166) (lf 102157552558725185994768402) (lf 3375413) (lf 88859811084653856798556166))) (node (node (lf 13355901063) (lf 12282388627) (lf 13060772241828601151522) (lf 138548666662936)) (node (lf 117110136316053) (lf 69823350956087) (lf 7584194609) (lf 123157516910646)) (node (lf 18144022470673) (lf 13960265924) (lf 2089087) (lf 18144022470673)) (node (lf 10920688686960707141640) (lf 6376054807) (lf 3162443) (lf 10920688686960707141640))) (node (node (lf 11342651529) (lf 11437260579116744491030) (lf 1108012517094375590) (lf 131951999451166)) (node (lf 84023517438318590189256710) (lf 105015911309471) (lf 2007251) (lf 16107044931)) (node (lf 123705863938193) (lf 7315628109) (lf 141304358904001) (lf 123705863938193)) (node (lf 7315234853) (lf 9224371956933029675162) (lf 3342691) (lf 7315234853))) (node (node (lf 7674566190327676371080) (lf 12550824091) (lf 68727060930637) (lf 15435874339)) (node (lf 84122707067016) (lf 106115691323553) (lf 2007253) (lf 876630)) (node (lf 1859747) (lf 13893165199) (lf 3547567) (lf 1859747)) (node (lf 11879702671) (lf 123709890928797) (lf 3416479) (lf 11879702671))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226767) (lf 121510330736797) (lf 3383707)) (node (lf 1204243) (lf 35738221977629) (lf 16175177901) (lf 16912449571)) (node (lf 87421711769747) (lf 1153027620231151776) (lf 16577781943) (lf 126458870415456)) (node (lf 99517145063557) (lf 15101206735) (lf 3522845) (lf 99517145063557))) (node (node (lf 11074183301) (lf 132504104607913) (lf 1144036915530023070) (lf 100065759117336)) (node (lf 46732801122309) (lf 139101174472861) (lf 140203907735727) (lf 12080144436)) (node (lf 8117414157133615939732) (lf 13758931077) (lf 1711436585126035516) (lf 8117414157133615939732)) (node (lf 127005875314855) (lf 1744981) (lf 3359031) (lf 127005875314855))) (node (node (lf 9731907719) (lf 1387141674136125460) (lf 134156258132132) (lf 10469687324)) (node (lf 7822122132367603810436) (lf 69823216672799) (lf 1153054011731837104) (lf 12885606464)) (node (lf 18143888220177) (lf 13960249480) (lf 140204578824383) (lf 18143888220177)) (node (lf 96768366002312) (lf 794709) (lf 3277139) (lf 96768366002312))) (node (node (lf 112710479126669) (lf 855784546461073558) (lf 925737) (lf 12214255651)) (node (lf 100615582834823) (lf 9371810785588751548590) (lf 2023603) (lf 17047249022)) (node (lf 7084274890716363292816) (lf 15906480325) (lf 141303419248833) (lf 7084274890716363292816)) (node (lf 11611185293) (lf 68725718556701) (lf 3211631) (lf 11611185293)))) (node (node (node (lf 1597573) (lf 1450033) (lf 9298154428528259072156) (lf 3539327)) (node (lf 14161191059) (lf 68723570810925) (lf 16980484269) (lf 98967321215016)) (node (lf 837756402579759250) (lf 1597507) (lf 8389615675) (lf 139653010145376)) (node (lf 11611185285) (lf 15101206733) (lf 3211559) (lf 11611185285))) (node (node (lf 2617434119) (lf 3959857203) (lf 141302345490653) (lf 116558433779736)) (node (lf 117108525670547) (lf 9298023808194401697964) (lf 9372026984762366017742) (lf 123157382692916)) (node (lf 88521357615255) (lf 14295867589) (lf 139104127525053) (lf 88521357615255)) (node (lf 127005875298439) (lf 117112149942421) (lf 3522871) (lf 127005875298439))) (node (node (lf 84122371432581) (lf 846776247694688404) (lf 134156257886372) (lf 92369580261406)) (node (lf 30238247673875) (lf 140200686117051) (lf 1007699) (lf 14228676692)) (node (lf 88521357598865) (lf 1794253) (lf 9445881521099197104318) (lf 88521357598865)) (node (lf 1433773) (lf 6376104027) (lf 3539287) (lf 1433773))) (node (node (lf 918828892453707908) (lf 1107989974220062870) (lf 876643) (lf 1597603)) (node (lf 1253401) (lf 1441187619047702576) (lf 1859795) (lf 14227955796)) (node (lf 303139) (lf 1695823) (lf 3260675) (lf 303139)) (node (lf 15906218125) (lf 139103322218715) (lf 3539315) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 35737416572945) (lf 69825364418591) (lf 116557896908816)) (node (lf 14161240211) (lf 139101174472891) (lf 69826572574823) (lf 13087604776)) (node (lf 1286173) (lf 811075) (lf 16980598971) (lf 16108052592)) (node (lf 30239724216359) (lf 15101206673) (lf 3244331) (lf 30239724216359))) (node (node (lf 11208351879) (lf 12550840499) (lf 1153045214564941984) (lf 10201423896)) (node (lf 117108525703317) (lf 35738356244511) (lf 7584211053) (lf 12214362166)) (node (lf 8191210140627843072142) (lf 15503777927) (lf 9445872513899808129212) (lf 8191210140627843072142)) (node (lf 1384489) (lf 1098995421161226388) (lf 3506497) (lf 1384489))) (node (node (lf 92919001391241) (lf 9002857884217955877012) (lf 1108016365720846534) (lf 116558836432926)) (node (lf 30238650327047) (lf 106115691307167) (lf 2023669) (lf 15033983072)) (node (lf 88521223381137) (lf 1794243) (lf 141304359002337) (lf 88521223381137)) (node (lf 1053944579064430754) (lf 14967070875) (lf 3490145) (lf 1053944579064430754))) (node (node (lf 927837190414786694) (lf 16845873339) (lf 1925347) (lf 1335382)) (node (lf 88520954912905) (lf 1441187618913386528) (lf 2072821) (lf 139652204838996)) (node (lf 1351843) (lf 16040730831) (lf 3416479) (lf 1351843)) (node (lf 7449468967) (lf 139103053766813) (lf 3219847) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 132504104607919) (lf 140202833862863) (lf 10200834072)) (node (lf 46732801122323) (lf 106115557138589) (lf 140203907735783) (lf 126455112319016)) (node (lf 103914654638235) (lf 1859779) (lf 2072701) (lf 103914654638235)) (node (lf 100617059377319) (lf 14698586323) (lf 3391797) (lf 100617059377319))) (node (node (lf 13356032135) (lf 12550824083) (lf 1892579) (lf 139648178307096)) (node (lf 117108525670533) (lf 35738356146207) (lf 132507192107217) (lf 131953610063926)) (node (lf 35736342749213) (lf 114362498449544) (lf 1720444884832075870) (lf 35736342749213)) (node (lf 97318121824421) (lf 12617996332616565440534) (lf 3195211) (lf 97318121824421))) (node (node (lf 6198790635083801870468) (lf 1396149973036711974) (lf 1108016365720617126) (lf 11274616867)) (node (lf 87421443301523) (lf 140200551866551) (lf 2007219) (lf 16107724912)) (node (lf 123708011454621) (lf 14027432133) (lf 141304358772929) (lf 123708011454621)) (node (lf 11879686309) (lf 1810525) (lf 3178857) (lf 11879686309))) (node (node (lf 7674638247921714299016) (lf 1548349) (lf 68727060930605) (lf 1925155)) (node (lf 87971199107208) (lf 106115557105825) (lf 2007221) (lf 1925206)) (node (lf 1351717) (lf 16040845519) (lf 3383707) (lf 1351717)) (node (lf 16040468655) (lf 139103322218701) (lf 3441021) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 139103053717661) (lf 3408255)) (node (lf 1543675923) (lf 68723839311925) (lf 139104396091597) (lf 16912769148)) (node (lf 120407194837147) (lf 9445602264933595480224) (lf 2056315) (lf 15772418144)) (node (lf 12148088997) (lf 16174948559) (lf 3227941) (lf 12148088997))) (node (node (lf 13221666949) (lf 132503030800529) (lf 1843297) (lf 105563317338136)) (node (lf 86321931657363) (lf 103915996946589) (lf 132507191861423) (lf 13087703092)) (node (lf 8117414157133615939724) (lf 1745093) (lf 141304224653533) (lf 8117414157133615939724)) (node (lf 127004935774343) (lf 6241820755) (lf 3408183) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 1387137825643986964) (lf 129757540286628) (lf 123155772080156)) (node (lf 7822230220957683957892) (lf 69823216607263) (lf 9445818464107209818288) (lf 123158187999296)) (node (lf 35736342732817) (lf 12175328519692063703106) (lf 9445881521099734106334) (lf 35736342732817)) (node (lf 96768365985928) (lf 696345) (lf 3490133) (lf 96768365985928))) (node (node (lf 112710479093893) (lf 1107989974220161190) (lf 197919610028072) (lf 12885426211)) (node (lf 100615985488019) (lf 9371810785588751483038) (lf 2056419) (lf 14227783764)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 1157564759124345024) (lf 8264866511433774596240)) (node (lf 15906218149) (lf 68725718491165) (lf 3285391) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 35737416622097) (lf 1826911) (lf 83572547584016)) (node (lf 10403111059) (lf 68723570810909) (lf 15906480301) (lf 100066832859176)) (node (lf 981871590655615122) (lf 565315) (lf 8523833403) (lf 131956831289446)) (node (lf 12148056197) (lf 16174948557) (lf 3309863) (lf 12148056197))) (node (node (lf 10134560903) (lf 3557187603) (lf 123709890896033) (lf 10201251864)) (node (lf 117110136283283) (lf 9298023808194401632412) (lf 9372026984762365821102) (lf 126455917625396)) (node (lf 122606352326807) (lf 14295801989) (lf 9445872513900345131228) (lf 122606352326807)) (node (lf 6715398561535624495238) (lf 1098999269653364932) (lf 3375425) (lf 6715398561535624495238))) (node (node (lf 92919001325701) (lf 1098981675319574692) (lf 1892455) (lf 105563719991326)) (node (lf 17044108140551) (lf 106115691372719) (lf 1007667) (lf 704579)) (node (lf 106113677910169) (lf 1925325) (lf 9445881518900173848766) (lf 106113677910169)) (node (lf 1532077) (lf 14967087323) (lf 3211609) (lf 1532077))) (node (node (lf 113810124972175) (lf 9076653868811560468630) (lf 1007723) (lf 14227767331)) (node (lf 10330320810210796666888) (lf 1441187619047702560) (lf 1859763) (lf 15772319828)) (node (lf 319523) (lf 7449862223) (lf 3293443) (lf 319523)) (node (lf 1433647) (lf 123709890977949) (lf 3252619) (lf 1433647)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 69825364353055) (lf 9664380944)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 69826572574767) (lf 116559507521576)) (node (lf 85837127663781805736280084) (lf 1614019) (lf 17114816731) (lf 16912449643)) (node (lf 56628540153895) (lf 16174948497) (lf 3309867) (lf 56628540153895))) (node (node (lf 13355835527) (lf 12148170899) (lf 1153045214564843680) (lf 15771828248)) (node (lf 99516071190661) (lf 69823350956091) (lf 62129856946225) (lf 116560447045686)) (node (lf 8191210140077751713934) (lf 1035941177349128326) (lf 9335178535360133824700) (lf 8191210140077751713934)) (node (lf 26940786663461) (lf 9003002017000365523092) (lf 3522881) (lf 26940786663461))) (node (node (lf 10268844169) (lf 1098981675319459988) (lf 1108016365720846502) (lf 10603905054)) (node (lf 47832447049751) (lf 140200686117039) (lf 2056437) (lf 15435874371)) (node (lf 106113677893785) (lf 1925339) (lf 141304359002305) (lf 106113677893785)) (node (lf 3288703013) (lf 14698569883) (lf 3514795) (lf 3288703013))) (node (node (lf 927837191354310790) (lf 12819325083) (lf 2056427) (lf 15033172003)) (node (lf 720660063086346376) (lf 106115691421873) (lf 16980549845) (lf 15033172054)) (node (lf 1368227) (lf 14966972615) (lf 3449251) (lf 1368227)) (node (lf 11879702695) (lf 123709890928845) (lf 3375485) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 106114751766697) (lf 123710025097375) (lf 10939990040)) (node (lf 29139004497941) (lf 139101174472885) (lf 132507192058063) (lf 131952670539816)) (node (lf 121506572230805) (lf 1613893) (lf 1711436586065690716) (lf 121506572230805)) (node (lf 96218610196615) (lf 14295916691) (lf 3424565) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 6863008549520194945170) (lf 15906660517) (lf 10469269532)) (node (lf 117110136348821) (lf 69823350956063) (lf 141303419347121) (lf 138550679928886)) (node (lf 35736342749209) (lf 114362498449544) (lf 1720444884832075838) (lf 35736342749209)) (node (lf 792726454291169416) (lf 712789) (lf 3293515) (lf 792726454291169416))) (node (node (lf 15944059559941) (lf 1396149973036711958) (lf 925799) (lf 11275624488)) (node (lf 100615582834835) (lf 140200551866527) (lf 2056439) (lf 16912449603)) (node (lf 123705863905425) (lf 14832771277) (lf 141304224686305) (lf 123705863905425)) (node (lf 12685025453) (lf 68725718605909) (lf 3211625) (lf 12685025453))) (node (node (lf 7674638256168252850316) (lf 68723839311931) (lf 13429734148749316948012) (lf 1925283)) (node (lf 87971199090824) (lf 141300197728433) (lf 16443416757) (lf 16107044950)) (node (lf 10773096719422698307588) (lf 16040714383) (lf 3277079) (lf 10773096719422698307588)) (node (lf 12819226791) (lf 123709890863261) (lf 3506557) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7609e82b905dd 0x1c7e35c83c10d75 0x1c8637383c10dd1 0x1c8e1e283bf0ded) (w 0x139413647258e42 0x137412b426584ca 0x8cc134424d849a 0x9b6284854084af)) (q (w 0xb5c0ea4727858a 0x135c29a42cd859a 0xa7412845358a72 0x169630285a48a73) (w 0x1132394c5fb0bf1 0x115a223c44709b2 0x14fa226c4e509de 0x22c086472b892a))) (q (q (w 0x133c12f411b8236 0x15e430485ab0a82 0x15de2e485cb0aee 0xec61dc84db0761) (w 0x97a1dcc4e90765 0x172606b85ab8456 0x1cb627b85110a5d 0x62397c6050c05)) (q (w 0xed2398c0dd01c2 0x1cd606087338652 0x75239bc15101f9 0x70a165c2cb05aa) (w 0x155c2994739830e 0x2ec1d9473b8a22 0x1cfe2fd85b08e7b 0x19623a0c5f50b79)))) (q (q (q (w 0x3f43a1c161029e 0x1d1e28885328e8b 0x15f62be85e909a5 0x7522f4c55d0869) (w 0x17c42cf474985c6 0x1b1e3a286c68b3f 0x1b1c0b081510c9d 0x16942cd464f81fa)) (q (w 0x17562eb85d48d8f 0xbac3a2c73f0b39 0x1d36284853c8e97 0x14fa3a7c321075d) (w 0x13fc39e47518a12 0x1d4e15d85408e7b 0x1d1a302c6050b5d 0xe4c1a147478aaa))) (q (q (w 0x1d5e2d285ae8eab 0xbac2d9859f0491 0x139627282508eb3 0xec23adc21f03a9) (w 0x894185475d8642 0x1d860a481308ebf 0x91a3b1c3930871 0x120429a47658456)) (q (w 0x15e62bc85828ecf 0x160e35880bb0de1 0xd1c2cb85d30b7d 0x89418145978396) (w 0x13e414f85328ed3 0x53c16c83088ed7 0x72c2b985988edb 0x1dbe28182688b33))))) (q (q (q (q (w 0x7523b8c03d0385 0x13dc1d947738a2a 0xd741a14775880e 0x7740ea47778682) (w 0x1dee2fd859c8ef3 0x171c3bec5d70b41 0x1e0611d80188eff 0x7523c1c19d04c9)) (q (w 0x181430142dd85ba 0x18163a282f48c07 0x1b0a2e3c5d70b8d 0x1b123c2c6e902c2) (w 0x1e2637b878782c2 0x1e2e0ba81770385 0x1e360a883f90869 0xe4c3c7c4810985))) (q (q (w 0x13c413547918abe 0x144c1ed479389c6 0x1d6614287588f2b 0x10da3cbc50304d5) (w 0x13223ccc1510842 0x1e04135479b8aca 0x1e060d28505066a 0xddc1e7836306b1)) (q (w 0xc223cec4370872 0x15d42d3479f844a 0x1d94115859d04be 0x192c32980188f43) (w 0x1b4439886568c97 0x1cc432a46538cea 0x712398c6cd0ce2 0x1d5c17747a3844a)))) (q (q (q (w 0x17f62cf85fc8f4b 0x1ea612487a78a46 0x3da3d5c4050eb9 0x1d5c12d47ad80ae) (w 0x17da12dc2b90e3a 0xaec291825d0b4a 0xaec12e47af8a12 0xaec3d2825c8f63)) (q (w 0x1cfe39f85f88f4b 0x2c407f47b385de 0xef42bd85cc8f6b 0xc9c22445cd8b5a) (w 0x146e28d84f28f6f 0x186a3dcc7a70485 0x1d042f247bb826e 0x151a3a0c49b068e))) (q (q (w 0x17c42d447bd8a22 0x150412e85a98c12 0x11240f384908c13 0x79c0e347bf8886) (w 0x7523e0c49103c2 0x17c42c842a98552 0xaa614c82a88b23 0x14822f8c22b0485)) (q (w 0x122c22147c38bf2 0x1f1e115825c8f8b 0x4d4098827705c9 0x15c62b9857085cb) (w 0x7522b9c237012d 0x94c12882db03c6 0x172a16dc23304ae 0x8e40ea45cb8bae)))))) (q (q (q (q (q (w 0x1f2e15d87c68f93 0xc123e6c5090a45 0x17dc29147cf8592 0x9143a282ee8fa3) (w 0xdc424483588fa7 0x1f5618c84c9098a 0x1f5e26481e10985 0x14823ecc51903a9)) (q (w 0x11f429047db8e7e 0x1f0e2ba87c28fbb 0x123efc4b70a41 0xc0a2b4c56b0ad2) (w 0x9a22b5c1ff03ee 0x1f860bb81ab0f92 0x16b23f1c233049d 0x6840ea45ad8af6))) (q (q (w 0x15ee2bd85a28fcb 0x72a28fc4790a3d 0xa440ea45958b2a 0xa9c14b81d48b47) (w 0x108c08383da854f 0x78c12847e78a2e 0x8fe049823e8fd3 0x15023f5c48d0889)) (q (w 0xb4c2a447ed899e 0x11de23b87d88fdf 0x15223ecc2b904c5 0xcbc22447f18a22) (w 0x91426785228fe7 0x15d42ce85f90feb 0x16043be82448aeb 0x17e619783b08b3b)))) (q (q (q (w 0x15423bec105012d 0x16843fa455185be 0xae43e345ff8bfe 0x11f414685208fef) (w 0xab613982ac8ff3 0x1d22a8c5190aa1 0x16c07f47fb8402 0x168e14d85a28ffb)) (q (w 0x98a3ffc6c70489 0x1112400c2f30eae 0x1502401c44906ca 0x1312402c415057e) (w 0x1da403c4c906c2 0x125429e48098402 0x40408185968a7b 0x2400380e88203))) (q (q (w 0x202e25581d48207 0x203618581dd0499 0xa4e14982a103a9 0x12ba150c4210a95) (w 0x10f422b480f86f2 0x204e01880fc9023 0x2dc07f801f04a5 0x205e20a8726902b)) (q (w 0xa4a40cc21d0611 0x206e184830b059e 0x8740ea82930f9d 0x10e23e7c81b0446) (w 0x20761fe881b871a 0xc1418582230595 0x20861ff8438903f 0x5dc0fb80e50361))))) (q (q (q (q (w 0x1ed2411c26704d2 0x7407c47b580a2 0x88c0ea482581fa 0xc1418582c9059e) (w 0x20a60d58266904f 0x99a415c4630c65 0x95a416c50305a6 0x14c2417c5050112)) (q (w 0x117c38848318902 0x7e43bc48338e32 0x20d6019845a8ef3 0x112241bc0bb0769) (w 0x13bc12748398042 0x140422d483b89b2 0x13642778252907b 0x21060fe8548907f))) (q (q (w 0x12421c3930991 0x18408045718ae2 0x40609d81170232 0x8741848207098d) (w 0x211610e85a2822f 0x1fbe26b84d50fdd 0xc2c18482cf0b45 0xb9e13882e6908f)) (q (w 0x99c252849d0361 0xb72424c5030a92 0xf9429142dd85c2 0x13f40c782529097) (w 0x213e1018266909b 0x8cc12b81ff04d5 0x137c28a81d510a3 0x20a6282882890a7)))) (q (q (q (w 0xb9a42ac50504ad 0xd0a173c25710a2 0x94a42bc393066a 0x1c07547e98fd2) (w 0x172c1de48598012 0x16e42db45cb8c16 0xbc615f82f08b6f 0xb9a305c1f704c9)) (q (w 0x8cc128885105b6 0xb4c281825685b7 0xb9e23b854884af 0xc22428c3270769) (w 0xeca42dc1530596 0xc8c221485d87f2 0x7f423b485f8906 0xa8c14a81d490c3))) (q (q (w 0x218c0fe87f090c7 0x219e275854890cb 0xc22434c43d08a9 0x2012305c2cf0c16) (w 0x129423b486b8a12 0x1efa436c54f0a96 0xc9c21e83b107ee 0x21be23284630e1e)) (q (w 0x12742a8874910d9 0x211441347498a02 0x88c1854845908e 0x139c22548478536) (w 0x137c2a748718a5e 0x8dc075454d8a9a 0xd4404454f8466 0xd601a87fa9013))))))) (q (q (q (q (q (q (w 0x12b2258c4730961 0xc6419b44ad88e6 0xe8e18d83a2866f 0x6ca0d7c177035d) (w 0x5dc0d841b382ee 0x12be23984ae8363 0x642248c4710921 0x9ec11f419182ea)) (q (w 0x1de60ba8778847f 0x14e23fdc473101d 0x11a423f45398166 0x66e0b7819a88ff) (w 0x126a1cdc3130735 0x11b421d446b88d6 0x5fe0b6817e8877 0x1faa236c4fb0f6d))) (q (q (w 0x13ec3f9449b89ea 0x1fae27f88368f6f 0x21c23ecc0d70fb1 0xc5c3ce47f389ea) (w 0x1f8628287e08f3b 0x1f020e8c1d10fa9 0xc643c047c188e2 0xbfe17f88648f03)) (q (w 0x122b7c56f0009 0x164c0e540058ada 0x15b62dd83468397 0xd1a2c9c5bd068d) (w 0x17041a345bb8b7e 0x16f62e1839a868f 0x10ea1cdc5c50735 0x176421d45bf8bb6)))) (q (q (q (w 0x17062f584d28877 0x1702269c5ed09a5 0x175c2c045c18bf6 0x16162dc85848b03) (w 0x15b22c5c5f30b15 0x17d40e5456d8be6 0x164e2fa85928397 0x161a21dc5f50875)) (q (w 0x17bc2de45878bde 0x16f62f385e08b73 0x15ba002c5e70009 0x174c2dd456f8ba6) (w 0xd461a880188b77 0x6218dc31b0031 0x19a400c4317862e 0xc3618680188b87))) (q (q (w 0x6218cc3190031 0xd2c00c431d863a 0xd561aa80188697 0x622e2c6950031) (w 0x1b8400c45d38d9a 0x176637280188baf 0x622edc6dd0031 0x18ac00c45e18da2)) (q (w 0x17ae36a80188bcf 0xd6200cc6a70031 0x19b41ac4017802e 0x3600683588bdb) (w 0x17b2009c01306b1 0x5e411f43598cfe 0x170e0b585c2847f 0xc72186c66b0619))))) (q (q (q (q (w 0x5cc2df431d82f6 0x5ce0b9843a8b7f 0x174a21dc65f0b89 0x1a1c2eb45c58ce2) (w 0x175e34585d88ba7 0x17822ecc6830bb5 0x187c2f345db8cea 0x179e33c85ea8bc3)) (q (w 0x99200cc6630031 0xbdc17f45eb8fc2 0x17243ab82ea85ef 0x12442b42eb8572) (w 0x17b6193834485ff 0xcac1a245ef8726 0x37c18b45f38726 0x35c12f45f581ca))) (q (q (w 0x16c2f745fb8572 0x19a6282845a8c57 0x16b412f466d834a 0xb1440b860d0cff) (w 0xaba343c0d70456 0x94c2228235090a 0x61c27e883f049a 0x120c1c884c2855f)) (q (w 0x106420e80128d2b 0x1b3616285c88d4f 0x1b460c3823704a5 0x131236ac2dd0edd) (w 0xc641a046dd893a 0x17d606f80e50bea 0x1b863c981a30635 0x1722175c28505d5)))) (q (q (q (w 0xae4372c22b0ffe 0x12140d084768edf 0x127436e854908ae 0x115a3c9c43d0a02) (w 0x77c43047d5834a 0xb5c18447e18a9a 0xbde43182f70fff 0xc22302c6050485)) (q (w 0xbdc182480f859e 0x14cc0f0877285ef 0x14442a547738a6a 0x215e0668568906f) (w 0xc32430c5070a65 0xcf2432c0af0182 0x100c3a748718666 0x34e069885690e7))) (q (q (w 0x11a423785210e2d 0x1c5e286852288df 0x94239ac4ff0e69 0xa6c43648578466) (w 0x21d62ad82d30606 0x21de27c829f10ad 0x1f8a43cc49d0991 0x150243dc4f9053e)) (q (w 0xc5a15bc2b70a1e 0x14fa43ec1750052 0xd8c205450f8a1e 0x178c23f487f876a) (w 0x127422b48818b76 0x12840d584569107 0x21d4111886c910b 0x21d62ad850305a6)))))) (q (q (q (q (q (w 0x5c00680130bb5 0x2bc42848878dfa 0x133c3a9488989fe 0x222e2d2872f04be) (w 0x88c10e82cd05cd 0x1cbc2a042e78ab6 0xb9c24e8806911b 0x1f32447c55b093a)) (q (w 0x145429847b38f66 0x224e009887c9123 0x22562a384e708a9 0x7523edc7db05dd) (w 0x93a44bc223043a 0x176244cc17902ea 0x226e38a80170026 0x22762d785a504bd))) (q (q (w 0xd0a44fc0af0631 0xaec4454045808a 0xd0c010833a9117 0x228605783b48043) (w 0x99a451c375095d 0xa1c29048a5833a 0x22a61c28436914f 0x81403a48ab883e)) (q (w 0xd4c20d81330262 0x22b62e0860680eb 0x3fa457c377066d 0x2032458c051016e) (w 0x20362ae82cd0536 0xd12459c5030fe1 0x157c29748b58726 0x22e61fc83b0916f)))) (q (q (q (w 0xc1245dc4810a5d 0x38c168860b10c6 0xb4c28182f685a3 0x218c44b880e85ef) (w 0xb9a305c827052a 0x44a413c501093a 0xc441a48bd84e6 0x22fe24184ca906b)) (q (w 0x3f2460c01f0f6d 0xc407d48c38092 0x155c3f848c584d6 0x182e2b0860a8fe3) (w 0xc6a026c04d01fd 0x38407e48c78092 0x125624a85429193 0x232e42382cd0609))) (q (q (w 0x233607c802f01fd 0x942467c18f0499 0x62c22248d189fe 0x10f422248d3890a) (w 0x213e103884e91ab 0x20b246bc3270761 0x219e0d584ab10ce 0xeba46cc0390361)) (q (w 0x7dc0d848db864e 0x14d246fc26511bb 0xe4c21b453587f2 0x238e19483ae91c3) (w 0x934128823710f9 0x1904083865090fb 0x10542bb83bc91cb 0x15de045830c877b))))) (q (q (q (q (w 0x17dc17687df0a7d 0x17042be85b10c0e 0xc54189822b050e 0x172a3efc2bb0a12) (w 0xc4406b886b082a 0x2e42bb45cb8626 0x239e1e086ce8aef 0xeca474c3bf0d9d)) (q (w 0x1b2c2bb88eb89f6 0x23b61e883d711d2 0x1b2c43284ff0765 0x23be1e883d7078e) (w 0x30a478c4f50a65 0xecc1d7808b004e 0x1b2c27d83d107ae 0x17e2479c629078e))) (q (q (w 0x42418680bd817a 0x23bc1e386cb11e6 0x23b6476862907a2 0x1b2a477c4650d25) (w 0x51c47248f391d2 0x13ec47948f58282 0x23e61e186ce91ef 0xefc36548fb8c52)) (q (w 0x10cc1c9856691fb 0x63c12a48ff886a 0x240e19884549203 0x2402482c5010952) (w 0x9ee186811304f6 0x151a480c1870499 0x1f42483c501093a 0xc4c11582870afa)))) (q (q (q (w 0x239c36947d1862a 0x5640a8810e9213 0xc4c18883bc9217 0x1d7436543bd81ae) (w 0x23dc1d9475d877e 0x22c04a83bf0d96 0x3e247bc6cf1216 0xec4194830d011e)) (q (w 0x23b448488f70aee 0x153247bc6cf11fa 0x9dc486c4a3083a 0x243e0878111002e) (w 0x244600b800d0619 0x244e36c835f0716 0x1b2c1fb83fb121d 0x1b642ac879911d2))) (q (q (w 0x1fc0e6806c921f 0x23c00b806f05ca 0x22f413d40098012 0x9b4106840f0012) (w 0x13fc2db872f05da 0x18042fb86510c26 0x4e409e81470d4a 0xa2c3d987d10a46)) (q (w 0xfec36f86410a12 0xf7436c83f907ee 0x244c48786e30576 0x1b04476890911ee) (w 0x1dfc1d540098d6a 0x28c142806f848a 0x1fe18783130456 0x3fa004c00911e5)))))))) (q (q (q (q (q (q (q (w 0x1244276844b003e 0x44c19781cf076a 0x13ec476830d1216 0x73c04a8850839f) (w 0xfe41fb83fb09f6 0x242447b88e90d96 0x1fc35240098012 0xc3432086cb016e)) (q (w 0x24045811f0aee 0x1ad436088f707ba 0x1fe05182448013 0x233c139829d0225) (w 0x3e208fc577061a 0x14e41398111029e 0x47c047809304a2 0x43a049c57709fe))) (q (q (w 0x642088c157029e 0x110c028811f83ce 0x13ec19385ef08da 0x118c36d86d7087a) (w 0x4420e7c69308ca 0x44607d80ff011e 0x442136c05b01f5 0xa94299411180b6)) (q (w 0x1b4c08881ce84f7 0x23f42bb80930782 0x23ec00488ed0d9e 0x144415185308013) (w 0x11b2049c48d09ea 0x5343d64111887a 0x15f42cd8244839f 0x8ac068825e85cb)))) (q (q (q (w 0xc4c051806e81a3 0x21fc1d9406f861e 0x112e44e82ee861f 0x1722298c5090ea5) (w 0x1b3c15c80d70b9a 0xc4c18884210ca2 0x22b42984539881e 0x103c29c86e30a12)) (q (w 0x15de11583150626 0xec22e4c2c501a1 0xdcc009477f87ee 0x21fe24084448fa3) (w 0x4d244ec14b0869 0x22b6007890b01c2 0x91245ec3270885 0xa1412248cf8456))) (q (q (w 0x214627d885091db 0xf6628a83d90225 0xd12180c2cb0601 0xf441d948f7870e) (w 0xf0c314490f87ae 0xaac1eb873d1227 0x14bc13981eb0226 0x13dc1fc83d90a66)) (q (w 0xcd41a0491585d2 0x117c36b8327122f 0x1b6c1e186290092 0x2400789150abe) (w 0x10d248ac8e70da6 0x44c08683d502a6 0x1b042b1853304e6 0x1b4c1fc84f7122a))))) (q (q (q (q (w 0x2400783d911ce 0x22ee27a88ba87b3 0x20f21ecc3d911f9 0x20f619a843d034e) (w 0x10e421a83650fa1 0x12407b47d18a5e 0xef4328891581c2 0x155436086e30576)) (q (w 0x22e427487d10ac6 0x13dc05a890f0766 0x1b640ac83bf0d96 0xf6420086b50012) (w 0x14ca1dec8e70da6 0xef448943d989d2 0x158c0b08434877b 0xef61de86ce8fa3))) (q (q (w 0x172c328815111fd 0xf5436f82e90a76 0xa2c47248ff87a2 0x85c17982f50572) (w 0xe5436d861311ea 0xf5421a84330ab2 0x1d5c2fd42f387a2 0x56432886410e3a)) (q (w 0x264428461382a2 0xbcc2d8877b048a 0x1a9411582870c26 0x1b8c1df86cb0e7a) (w 0xf441eb86df11fe 0x1a9a179c8fb0d9e 0x19442e586e30eee 0x12436c803b01c2)))) (q (q (q (w 0x3dc05d88fc8b97 0x1242bb86a50b96 0x1c43bb80128aef 0x44c13b88ad006e) (w 0xefc36580b5021e 0x1b3c2bb80490db2 0x23e4314800f1216 0x18a4485804901fe)) (q (w 0xbcc00786df11f2 0x2447386d3077a 0x9cc182410f8d6a 0x38412f810d0562) (w 0x157400780fd0192 0x16942be85090dc6 0x8ac14782450b36 0x2ec05a86a50c82))) (q (q (w 0x58418a83130132 0x1240b080ff0092 0x43c36088fb11e6 0xef436f88e70da6) (w 0x10ca004c6b50012 0x4fc177410f871a 0xef605d88d685e7 0x24422bbc39f0765)) (q (w 0x120444845cb8026 0x172e36c85ca8e7b 0x18a41cf80510635 0xcc43288f910a2) (w 0x19ac2f783270676 0x1442f946d98726 0x1b6636c88f28be7 0x21c23abc0390385)))))) (q (q (q (q (q (w 0xfdc19385cb070a 0x23a436583bd07d6 0x7b424847778092 0x22461c2834490cb) (w 0x1124456c18711dd 0x13f41a08337087a 0x1b6436d87771122 0x239e1c6834491cb)) (q (w 0x2a411b88ad04a5 0x13f4472832b061a 0x1dde36c86db0eee 0x23ba456c39f10a1) (w 0x1b6436d877700b6 0x1dde21e84488db3 0x10ca36cc6d911f5 0x13d441848e5883e))) (q (q (w 0x23a615d82ec9063 0x23be20c851707b5 0x23d61b983750a99 0x1b5c19383310675) (w 0xfdc1f585cb08be 0x18a4315869291fb 0x1b3c36b83c308c6 0xc9c19d46938662)) (q (w 0xfac2e586930daf 0x1a4e47e86db07ee 0x23ca037c28f00dd 0xe142e546938d26) (w 0x23f61af83ed0db7 0x19041c283ef0b95 0x1b7c1af83dd00de 0xfac36d406f91fa)))) (q (q (q (w 0x1a4c1af806f0d96 0x184c367406f8456 0x58432086c1050a 0x23ec352822b02b2) (w 0x1a9403783850866 0x35c2e686cc8d27 0x194437186cf0b9b 0x1a4c207841f083a)) (q (w 0x1a4e35283130622 0xc4618983110b99 0xc342e6c0490689 0xe3419080b90156) (w 0x1bc20d85cb0eba 0x1ad436c86930d4a 0x206a36dc3c30c52 0x1b042e5855d02c2))) (q (q (w 0xc4437185390832 0xf0c31486db0ca2 0x1b6434986a500de 0xc46367840f0d6a) (w 0xebc29cc4e90a5d 0x194627b835d06c2 0x1b6e2e5839d0f29 0xa3c32080b511f5)) (q (w 0x15f404c859b048a 0xf6c26b85070766 0x1b8e18a8313073a 0x2e418d838d0b99) (w 0x23e41d8839f0c52 0x172c27d832d0e9e 0x1a4c188866b0dc6 0x1b64352822b00de))))) (q (q (q (q (w 0x110a371c0090d6a 0xa14309479589da 0x1f4421986410d82 0x1d74314838d016a) (w 0x1b3c037822b0786 0xc4437186df0db6 0x1a9403780090d26 0x2647986b50db2)) (q (w 0x97a037c2890fb9 0x2ac18642898576 0xfac1ce88e30766 0x132c1ba84c48623) (w 0x184e21e844286eb 0xd0a262c4a70989 0x2448446418662 0x1a4e05c87328013))) (q (q (w 0x110a352c1a70385 0x136c2768449023e 0xf0444886d2823f 0xc3427688c08d6b) (w 0x3cc01780df076a 0x47a360c4fb0012 0xe7c07880b90dc2 0x19ac46d83b1077a)) (q (w 0xd42369c4fb0012 0x14407a8049115a 0xfac1fb83450b96 0x3d633586d3085e) (w 0x12407c80ab06a1 0x19ac35a86c100a2 0x1b3c1df86cb01ea 0x2ac456466b9212)))) (q (q (q (w 0x1b0607288c28d6b 0x172c05c83f70eb9 0x1ad43608311061a 0x1b2c27d80f50cd6) (w 0x1b3c0048909077e 0xc3607288c481eb 0x14ba188c55f0ecd 0x13d428884810aa6)) (q (w 0x172e02d83448aa7 0x13dc1d7466b8726 0x155439646d387f2 0x69413546d987f2) (w 0x2ec27f82528db7 0x1b2c19380f48dbf 0x94a07ac6cf077e 0x94a365c23309fa))) (q (q (w 0x1b8627e81870152 0x25a371c05b01f9 0x1b2a04bc3a10212 0x5c2e24733830e) (w 0x1d763778013001a 0x1f7605480b70b89 0x224605380b10b89 0x1e943d784290c11)) (q (w 0x12ba214c2bb0a12 0x8d412741fd83fa 0x8643ad47a5830e 0x230e28282668eb7) (w 0xd141bc8033066d 0x140422a48c58676 0xd6c1e6834691e7 0x23e60148190868f))))))) (q (q (q (q (q (q (w 0x92c0e381f70385 0x10f433648fb8552 0x274052857091fb 0x4c00b85e08ae3) (w 0x44a31bc637001a 0xe34009411384ee 0xb744594277870a 0x23fe13881d49167)) (q (w 0x2426299852f03d6 0x1c5638a800d1135 0x1d3a089c1130261 0x1b442e1474f87ee) (w 0x197244dc047009e 0x2132485c4630e66 0x37c2e1884d816e 0x2292487c23301ca))) (q (q (w 0x68c2e14911859e 0x1ccc370826b016e 0x1ce2487c233121e 0x2dc2e181a3008e) (w 0x141433d890b0152 0x2dc2e14739921e 0xf1c337490b8152 0xf0c339490f815e)) (q (w 0x1ce639c89138c3a 0x204248cc2cf0f05 0x118c32e48118356 0x147e1ee851e9237) (w 0xc3448ec6b50b85 0x187433780bb0be6 0x1a0411983c3077e 0x118c33d850508ca)))) (q (q (q (w 0xc3633987390cba 0x1ce633b83c10ce5 0x342e1430d861a 0x94a353c6a7002e) (w 0x1cdc324491f89e2 0x3e2490c0c901ae 0x192402381511216 0x199406480d71242)) (q (w 0x242c43e4921861a 0x16c47d49238552 0x1204222883f1076 0x61c27c867d02d6) (w 0x6840d3892291f7 0x16c21e81c30892 0x23ec340845f0cf6 0x13e433e816b030e))) (q (q (w 0x1284154887c91f7 0x1204261890b0886 0x1a041c9843d05fe 0x197423184650cf6) (w 0x13e433e816b11f6 0x75429487a490fb 0x70c24d84450342 0x19ec02d843d030e)) (q (w 0x13e433e816b08be 0x157c34084650cba 0x10843c6487d90fa 0x4c00b85c28f1b) (w 0x21f448948fb801a 0x244e0a7830490fb 0x19ba39cc87d0e71 0x248e05d887d877e))))) (q (q (q (q (w 0x192431f828b04b5 0x24843fe815102b2 0x1ce4342817102de 0x19dc491830d0cca) (w 0x17cc48e425b8782 0x118c437867b05fe 0x13fc49187390cfa 0xf0433b83bf0cde)) (q (w 0x187212dc25b0cba 0x19cc12d830d8786 0x1ce6485889a84b7 0x170c437c39f1111) (w 0x187417f81611162 0xefc1e186770cde 0x19cc12d86670782 0x61c232865c9113))) (q (q (w 0x19cc43e868108da 0xc0243ec889087a 0xa443d24301829e 0x11c39c488989fa) (w 0x20e42e1473989fa 0xc427e86d1107e 0x22243ad81c1038e 0x96c333867d02d6)) (q (w 0x243c2e146d1830e 0x1ce430e86d1003a 0x1d6c0e381c10062 0x19f40b581871112) (w 0x19ec48d825b0cce 0xb3440c425b90fa 0x1b4646588470b46 0x19da39cc2d30f3d)))) (q (q (q (w 0x6442f9879f8782 0xc9c2368443090a 0x118c33d843d09f6 0xc34315825b0cba) (w 0xc361e086770cde 0x1efc22183610689 0x13ec193843d00b6 0x19741e1867b0c3a)) (q (w 0x147433e846508be 0xc3618686810cde 0x99a315c3610885 0xefc186467b8472) (w 0xf043c68676861b 0xc3434287cb0d12 0x96c33083bf0cde 0x5bc13080d70c92))) (q (q (w 0x106c47d478d82e2 0x10e421a8651083e 0x1e7c328c67d07f2 0x19243c68667029e) (w 0x5c40b7826101ae 0xc3434283bf0cde 0x1a142b1879e8f1b 0x15543cf4819861a)) (q (w 0x206433387cb0d12 0xc34342816f0f1a 0x5be30e825b0cc2 0x19dc3c6c3271171) (w 0x19bc18686850782 0xf6442e4819877e 0x20621ecc4f707f2 0x169c3bd87650132)))))) (q (q (q (q (q (w 0x96c330816d02de 0x20661b9843882df 0x199c00981610fa2 0x18fc369828506ca) (w 0x2ac27485130b86 0x14d429980b9016a 0x198433e827d07b2 0xd961fc84f704b6)) (q (w 0xdcc212839d11b5 0x1f44168843905ee 0x13dc33e816b02c2 0xafc17742d187f2) (w 0x106433e86a685ef 0x22cc41b837d0916 0x1d1c39681eb05ba 0x13dc33e816b0a06))) (q (q (w 0x544328416b87f2 0x10e41ca861086e7 0x192417b81390282 0x199c0b5868906e6) (w 0x90c3bd85b105a2 0xf0433b83f906ca 0xc34342816d02e2 0x96c33083bf0cde)) (q (w 0x5ae0b786650c3a 0x1b0405c80ab0b85 0xb461df866f0ffa 0x184414282170c09) (w 0x4e40ac815f0c7e 0x1a04232865d05a2 0x5c42b1855f0cce 0x1984186868502da)))) (q (q (q (w 0x5bc332861d04b6 0x5ae1e1879f02d6 0x21ca0b6c5051021 0x5be196848b0f2a) (w 0x1d8a0b5c16b0ce5 0xe44265417182b2 0x3d4314425b890e 0xb4618a85be81eb)) (q (w 0x21920b9c31502e5 0x155c049430d86d2 0xd9605d87dc8127 0x1cf21b4c4fb11b5) (w 0x11a41a3437389ea 0xf6627e87a4868f 0x223a175c13d05d5 0x156c36844878a02))) (q (q (w 0x16fe28288668aaf 0x116622c84e108b9 0x121a22ec2370dc1 0xb842df434f869e) (w 0x121e0c0887a85c3 0x1ef2270c0171125 0xe5421c45bf8aaa 0xfec0ae84388b87)) (q (w 0x31a302c5650726 0x227a308c00f000e 0x2dc02640c18182 0x18760b080fe809b) (w 0x2ec0c2883f0f6d 0xc5c20583b6830b 0x6fa314c34b06aa 0x11c3ad81d5033e))))) (q (q (q (q (w 0x8dc187862906ae 0xa4414e817909e2 0x934129829b053e 0x61c0c280bb09fe) (w 0xd5e239880a830b 0x10a611582870851 0xa82239c8190869 0x7a447f42a185b2)) (q (w 0x1d840918125040a 0xb406d41e98266 0x14ba06dc25f04ba 0x5ac0804205891a) (w 0x160b580048203 0x15ba12ec16b0ad1 0x5ac2cc456982d6 0x16560b585948adf))) (q (q (w 0x165a0e5c16b0395 0x5ac069459782d6 0x5ae0b5857081a7 0x1f4a179c2bf05e5) (w 0xafc20887ed0286 0x15a42c7819a8ae3 0x21c06a81f508a6 0x1694208888b0f96)) (q (w 0x17d419487248b1f 0x16c07d878b068a 0x109c1c1871f084e 0x17d42fc87248707) (w 0x1c7c02d80fb0f16 0x18bc1c1842b07ba 0x3d41e0858f084e 0x6d404c84110a86)))) (q (q (q (w 0x16d42ea85af0036 0x50c15f857105de 0x167c12143838792 0xafc20887ed0706) (w 0xe0c2d982ee8707 0x1a621c1c2bf0286 0x44437c442b8782 0x163e21387248ae3)) (q (w 0x5f41e084630ae2 0x16c43bd82430856 0x1fb40a1838305de 0x1f521c1c2bf0822) (w 0x16dc1774411887a 0xafc1c185998c1a 0x15a42c441438286 0x4c2f3438382fe))) (q (q (w 0x15a63838017001a 0x16261c984810995 0x7b60f681eb0251 0xfa22cfc1770fc9) (w 0xe0a1f4c56d0ba2 0x6e12182450036 0xaaa0c6c18d088d 0x1f220e6c1cd03a6)) (q (w 0xe0e13286d5033a 0x1dec1f280a30fe9 0xa1403f456d8e52 0x16d628286da80ff) (w 0x174619480b90761 0xca41d8801d0679 0x17d628284108bab 0x11d423884fb1179))))))))) (q (q (q (q (q (q (q (q (w 0x3f404480fe88e3 0x17e60cb87c688eb 0x1bba314c5090e55 0x11f42cb463f877e) (w 0x99c46c82688b2f 0x14405c861c8c93 0x194628085488c3b 0x110a238c4710c7d)) (q (w 0x1fc231fc44511f2 0x11c437e465d8a02 0x198601c881288e3 0x3dc05880a70631) (w 0x38c39b466582aa 0x492333c05b01c7 0xbb2011c1270046 0x5ac1a341278e8a))) (q (q (w 0x14843e681990932 0x1f1c29f8753048a 0x1694397877b0e52 0x8ac17685af0b62) (w 0x5ae14385090576 0x6a1a3c5090a41 0x17e4122825f010e 0x1f2c03781990456)) (q (w 0x15ec2d68509050e 0x18a430387290c1a 0xe54219406f8576 0x14341408520810f) (w 0x143610982ec8333 0x16360cd81cb0b19 0x90a2fcc543092e 0x15ec17687c7036e)))) (q (q (q (w 0x15fa0dbc5b70b5a 0x1df2002c0db000a 0xdc09840db8476 0x21ec01280c48263) (w 0xe4c19d40c590ee 0x19be02485d28aff 0x19ce14f85630615 0x116a33bc47110a5)) (q (w 0x5dc0ea467d835a 0x9a413582c9059e 0x8cc3cb468188e2 0x1a260b086728d0b) (w 0x1a9e24e843d11e5 0x1652368c50304dd 0x99a15ac2b5057a 0x15f215ec17902ee))) (q (q (w 0x1274328422d845a 0x140421e88828afb 0x1b8627384428db7 0x1bbe28084ab0b7d) (w 0x11c40b0880d0609 0x1c1e24681908dfb 0xb3238fc1930db5 0x11c40ea42cd88e2)) (q (w 0x1cae238879c83ab 0x17aa165c4710595 0x11c415345eb88e2 0x1cb623887be854f) (w 0xa4a2d1c4710b45 0x11c440f429388e2 0x1d1623887488e7b 0x1de23a4c4711089))))) (q (q (q (q (w 0x11c416e476188e2 0x1de6238885a85bb 0xaa23bec47110c5 0x11c416d42a988e2) (w 0x1b5623886d485b7 0x1dca006c4710019 0x11c4009477388e2 0x5e23880168027)) (q (w 0x225a173c47105cd 0x11c42ab479788e2 0x1e7623888268aaf 0x1f3a305c4710c15) (w 0x11c4484479f88e2 0x1d6e238875a8f4b 0x7a213bc47104ed 0x11c418041e988e2))) (q (q (w 0x138623884e08603 0xe0a2cfc4710b3d 0x54c30d438388e2 0x1d22238c7430c62) (w 0x3400c47438aca 0x1efe02b87368f7b 0xcf23e4c0170ba5 0x156c38447cf80b2)) (q (w 0xa6c16647d58aba 0xc123eec3090616 0x86410f85a3059a 0x6742d147dd8fba) (w 0x5c00987bc8fcb 0x60c24284448f7b 0x3400b843a8fe3 0x19cc444875a8feb)))) (q (q (q (w 0xc14164875a8ce7 0x1d6c407480b8616 0x202e40582950efa 0x4d2171c2e303a9) (w 0x1c607080710226 0x1492070c4d509c9 0x4c3e44113850e 0x75c17644e5801a)) (q (w 0x1d5200dc2430036 0x5d412941d780b6 0x23c092452582f2 0x86c11081d48f93) (w 0x13f40c387e2901b 0xe0e16e83828fc7 0x1fd2082c10503d1 0xb240ea41e98026))) (q (q (w 0x16d4277866c8feb 0x66e0f9819a8b6b 0x7ce11288c51085 0x61c444875b038d) (w 0x41606e81048cdb 0x244c185821f0595 0xa543ad8778901f 0xa562b1880f0546)) (q (w 0x19ca3fac2cf0fe9 0x14fa339c4f91132 0x540824497892e 0x23f43fd8410820b) (w 0x54414a44118a0a 0x1e7e2b2879e852b 0x22ec24084f50dc1 0x16d63c085b4901f)))))) (q (q (q (q (q (w 0x115a3c0c41b0c6d 0xc3401548118ff6 0x1a0416d402b888e 0x168a340c2330fd2) (w 0x126a409c2331222 0x128422b48198306 0x1d60858074903f 0x752413c55f1175)) (q (w 0x1dc40eb449b8936 0x20ec24d477180b6 0x71c0fb82a907b2 0x61c02d83d98386) (w 0x2cc153824c8937 0x20e618f8344854f 0xf660c3878b07b1 0x1a92422c4cf0a7d))) (q (q (w 0x11ec2cb46a58096 0xfbc1ff801688f7 0x4c601d81308b2f 0x22720fac1f50a7d) (w 0x14042df48538802 0xc8c22344a98952 0xdc419b45bf8906 0x111a42dc341068a)) (q (w 0x6a42ec1890656 0x6ca00dc5b70af6 0x1cac33541b383ee 0xad20ebc39303ae) (w 0xe4421c425d84ba 0x19ae1c784ca856b 0x218e0ab82930615 0x230c11c83570899)))) (q (q (q (w 0xa26115828886af 0x122c19186e10a5d 0x9f43b7444d89ea 0x7e43b946e18c36) (w 0x24e04982cc8edf 0x15ae133856b0c91 0x1932324c49f08b1 0x127c264477382a6)) (q (w 0x110c383844890cb 0x63c224470789ea 0xdd427048678656 0x110c28987970646) (w 0x13d443f4375888a 0x21ce0ba817b09c3 0x71243ec2391185 0xdd243fc78b0eb6))) (q (q (w 0x13d4418837309ce 0x12ac32e43758902 0x1e2a049c0930efa 0x119431c465d80b6) (w 0x1ac4232868c8f17 0x1d6c2cf81c08d1b 0x10f444481871032 0x197632e861e8b3f)) (q (w 0x1a7634e84650e1d 0x220e19581890eed 0x402447c31911f9 0x116a031c11900c6) (w 0x1fd446141019022 0x121e11981a5090e 0x1e5a341c8730d05 0xcc4324481186e6))))) (q (q (q (q (w 0x1f1619187c48c93 0x130a432c38710c9 0x127c4814873870e 0x225e25384c29127) (w 0x14da3f6c6030fd9 0xb8a1fac51307ea 0x102429742df85be 0x9c415542e38916)) (q (w 0x14de115807e8813 0xe8a3f6c7ed0fa5 0x91204ac09507ae 0x49e11582bb024e) (w 0x21321d1c0b51121 0x1574150484d8466 0x96e2af825a8543 0x219a043c15f010d))) (q (q (w 0x157c2c4486789fa 0x221628288848b13 0x1e7a171c4f505c5 0x156c39c479f82ba) (w 0x1d600780748e73 0x1c237ec55d0df9 0x11a423d4071801e 0xb6e29282da88f7)) (q (w 0x15b2339c29f0ce5 0xd4c038456d851e 0x416053810480e3 0x1bbe41b86ef0f49) (w 0x1e023d2c1511155 0x52c4298473103a 0x62c33b47818802 0x8cc27c8831049e)))) (q (q (q (w 0x214e08381328cef 0x192443281f7035d 0x226e20e88a89123 0x1c123f6c7ed05dd) (w 0x1882382c69b08c6 0x118c34f482b9056 0x1194384489d88be 0x118c389489f8d36)) (q (w 0x106c21a47138d46 0xe1447248b387da 0x23540f1863e917b 0xcd418c41e3887a) (w 0x1ac422f86ae9187 0x1ac620c87148d5f 0x11b438380251171 0x1dd245cc43d064e))) (q (q (w 0x1cea3bac0ad073e 0x941d840938126 0x1d7239dc32f0f6e 0xc2a465c3ed07fa) (w 0x18b23b7c3050ede 0x18c446cc3bf1172 0x75246dc3c10786 0x6243db41f983f2)) (q (w 0x100432148e5887a 0x108437748f387f2 0x1bbe28885010aaa 0x23941b4839f111d) (w 0x189430f88fd066a 0xf0c1df862d07f2 0xafc3f6462591b6 0x236e1e08630911f))))))) (q (q (q (q (q (q (w 0x1502312c3c30c4a 0x1b94306827d10c2 0x170c30746e58b5a 0xa143f68139028e) (w 0x186c1dd87810c32 0xfe411585fb0512 0xefc31683c10c62 0x201432545c38576)) (q (w 0x141c3ba878111c6 0x14cc30c86a509d2 0x1d9413e828502fa 0x16b43bd860d119e) (w 0xfe427b85c30b4e 0xefc31683c10c62 0x1bbc37087468b87 0x18b41fc84f70c3e))) (q (q (w 0x84c09345fb877e 0xadc2fc42138506 0x1d940be8110856f 0x192e306857b0bf3) (w 0x1f2c06c83bb056d 0x17e206cc2bb0512 0x192c06c85a70ef6 0x170c2af86390426)) (q (w 0x18b431a844f036a 0x18c42fd863d077e 0xf0431888d90782 0xf0c31186250c4e) (w 0x22cc40e8636856f 0x109c30d84711156 0xb1437244718ac6 0x18f423886cd082a)))) (q (q (q (w 0x187c2b183f90126 0x18941df862d09ee 0x236c15b83c30c46 0x13a41b442b78786) (w 0x4c00b831688e3 0xcbe197832d06b2 0xa942b1815d0edd 0xf043c686308b87)) (q (w 0xefc31682b70132 0xdfc01f42b78786 0x17ae3fa85ea86ff 0x190a2fcc4f511a9) (w 0x1e5442845fb82b2 0x186e27b8481064e 0x13dc1f8839d075d 0x18de05585d88c4b))) (q (q (w 0x1e8a325c65d0cbd 0x12040f1465d80b6 0xc6c06183b683c7 0xd6400b800d0026) (w 0x197e27b848b065e 0x9ee27b840704f5 0x22ec4078513065d 0x1b3627483ae880f)) (q (w 0x241a0f1c1e30e09 0x100c2b446e18832 0x13140ea43f187e2 0x139c28a8819101a) (w 0x27c46744038902 0x101e2018406898b 0x30a2b4c3850861 0xe3421846e58112))))) (q (q (q (q (w 0x197c29c86d28ddf 0x14e61fc84f7065e 0x4c32fc3590635 0x1dd405e84e905c6) (w 0xfe419785390da6 0xe2c20f843685c7 0x182e0b0860a8a73 0x22da254c41d0951)) (q (w 0xe2c465875d0a26 0x1204112825b0996 0x1f5c16e425b89ea 0x75e0b081d68e8f) (w 0x139c151829f0c7d 0x18fe24088bb0ece 0x13dc3f9824b076d 0xc74221424b864e))) (q (q (w 0xcbc009800d002e 0x78a1dbc48109ee 0x1dbe1e084f70482 0x13a43b7824b0d59) (w 0x92e1e084811176 0x78c15484a710e5 0x120427b824b07e2 0x21ca0f1c3c10cf2)) (q (w 0x1d9c1f88705093e 0x78e24083c103c6 0x92e27b86cd0a65 0x227a1f8c8990cc5) (w 0x78e0f184a78782 0xc9c1de85d10e0d 0x18de05c86368ba3 0x19022e5c3270b95)))) (q (q (q (w 0xc9c19f43898712 0xc9c46183408c83 0x1b36472805b0d6a 0xd761b0835d0885) (w 0x1b3608881750d99 0x18ce319845f0c71 0xdc419b816f0025 0x16c2e586250682)) (q (w 0x18cc0b7c32709ee 0x1dbe006831a8ecf 0xb2643f82c910f9 0x4443668187056d) (w 0x1e061e087048eeb 0x1e041fc8471116d 0x1a42238c4f70902 0xe743f346918ee6))) (q (q (w 0xd14019833a8ee7 0x1a74238889c8f03 0xbe4452447188e2 0x13c627884e30efa) (w 0x1e361c3838f0019 0x1a0c1fc8407104d 0x18c2203c55f0966 0xf043b3840702de)) (q (w 0x1074358440788e2 0x101e1e1840688e3 0x22e42e8852703c5 0x13dc1938443056e) (w 0x78e2038775087a 0x110c2408775094d 0x101c21e84f7064e 0x9dc19a833a8a4f)))))) (q (q (q (q (q (w 0xda431280af0636 0x63c29383f911ae 0x444193817503c6 0x7440ea41e3880e) (w 0x145c28c888508aa 0x12743ce865109ce 0x1f6a203c2d30ab6 0x127c4344527850e)) (q (w 0x4fc15f85268ba3 0x14fc25b88a68a4f 0x166c2bd872f0c02 0x14241158245024e) (w 0x106c1f58432896f 0x115401e81ae8c4b 0xa443cb468388ae 0x1ac6423873d0ef2))) (q (q (w 0x23c139811d0219 0xfb41b4412d825a 0xf0c316473d873a 0x1dd61df81e30ecf) (w 0x1b9a3bcc45f0dd5 0xfb421a81510eea 0x1e8e1e3862e8f2b 0x1cf43ca81510eea)) (q (w 0x1e8a3bac3ed086a 0x119434c4795877e 0x434155845d0fcf 0x1354299820504e6) (w 0x20fa3f9c6ff05d2 0x81427982ab087e 0x8dc28985330a5e 0x9cc155811b021a)))) (q (q (q (w 0xf5c2898533040a 0xfb428987f309ea 0xe4c1df815905d2 0x1be42088698821b) (w 0x49c35c845f08ca 0x20dc35587030146 0x1bfc0e982710532 0x1f9a0e9c27d077e)) (q (w 0x8140e982ab0936 0xf6c27184db0a66 0x191437f8217021a 0xba43ca81590cea) (w 0xefc3ba84350a26 0x4361f684310726 0x1e541f687870869 0xe5430b83bf021a))) (q (q (w 0x4361df83ed0862 0x1a5a08dc2730235 0x9ce24d81d388ca 0x5960b2826d03a5) (w 0x9b631683c30dcd 0x47408d81650fa2 0x1dd421a83db025a 0x4341ca873d0de2)) (q (w 0xfb429984310726 0x17d4375411b8a26 0x117c35b88a30d2e 0x1024175883708ca) (w 0x190c37886a9039a 0x5643c2821704e6 0x138c37387670fa2 0x144c29982050236))))) (q (q (q (q (w 0x195430a8435084e 0x1cf437886710eea 0xfb42188393072a 0x1bfa086c4f5021a) (w 0x119437f411b904e 0x4b61df86aa823b 0x209c25641658d52 0x71402580730416)) (q (w 0xbe417e877d033a 0x135428185050a66 0x158c28983ed06a6 0x3a2039c16302a6) (w 0x99c11d81c50096 0xbf43be819d0f06 0x16720e6c53305f2 0x32413380ef0452))) (q (q (w 0x1be2102c5eb0356 0x10c102820b88c6 0x185c3178699013e 0x4e43b586ab0c8a) (w 0x54c0b081cd02c6 0x1df417c82a304fa 0xfb42b184f50a66 0x118c34b40438a26)) (q (w 0xefc0f186eb040b 0x7340218267856e 0x144c1f6876b09ea 0x10e0b081530ac6) (w 0x5842b1876b04cd 0x9ce1058698839b 0x10c2828073039a 0x1712021c51307da)))) (q (q (q (w 0x4433a81e3077e 0x10c039c0150016 0xfb4232811a8087 0x158c40586990a26) (w 0x1bc208dc0430cea 0x1a5c30581cd88ca 0x19c440582670547 0x10c08d83bf03c6)) (q (w 0x158c28983ed0ed6 0x10c15288f08087 0x10e2b1851307da 0x1bac2b1880b0409) (w 0x1fd4182411b856e 0x81643d829f0316 0x158c10281e30235 0x8160f186708237))) (q (q (w 0xc0a152c3770ba9 0x121c15b42ab8eb6 0x158c12d86f10ef2 0x99c12dc20503c6) (w 0x1bc423086ea84cf 0x2240c586770bd6 0x21dc062887b053e 0x78c12d869704ce)) (q (w 0x158c102811b02ba 0x1bfa08dc6e7018b 0x1a6427a84650c7e 0x31408d856307f2) (w 0x202c27883688237 0xaaa102c56307f2 0x14cc24685150fea 0x158c33a82050a6a)))))))) (q (q (q (q (q (q (q (w 0x13dc1fc811b018a 0x3163ca80c50dce 0xa8a08dc2c7092d 0x1bfa102c0c50ce2) (w 0x1a6433a84650c16 0xfe410283bf018a 0x11d400580c6840b 0x16c3fe880b0ce6)) (q (w 0x158c1fc8401040a 0x221a102c0c502c2 0x1b4c12dc75d077e 0x5c00683170636) (w 0x2074102847306b2 0x58402185630d82 0xfcc3b94043818a 0x81614784c4818b))) (q (q (w 0x1b6a133c2bb0f65 0x1742151c6a7007a 0xfdc1d742ab8662 0xefc35b42eb865e) (w 0x22342d742f98d72 0xf5e11c8796865f 0x5760ae82930609 0xa4e1df81e30dd1)) (q (w 0x102635581e302c9 0x17e2208c28705d9 0xd6c1f4443f8902 0x5ec0ba846c87d3) (w 0x11841df867088c3 0x43e1ff810e890f 0x8ac04e80a50009 0x5424385da800b)))) (q (q (q (w 0x192a008c0110016 0xfdc40d40a588c6 0xa7c27c83f0890f 0x5d440143f18cc6) (w 0xb04287417b82f6 0x125e1fd83b08583 0x1b7a24dc3eb0869 0x112a0bcc17502f2)) (q (w 0x1f3a256c22b050e 0x80c25744c5872a 0xc2a26ac45b08aa 0xeba185c3050ec2) (w 0xf0c2f044f189fe 0xc6418b834100b6 0xd2c1a88355110e 0x13e6232843b0022))) (q (q (w 0x143e20f815100e1 0x43228ac1610bd1 0x18ac396452f8aaa 0x64400f833e8a67) (w 0x1cb422181e706c2 0x95c01c882c83cf 0x2dc2ed40398466 0x117c37c433f8152)) (q (w 0x37c07285da8a6b 0x174605d88d08b3b 0x17a6023804f0bb5 0x17ae4288327023d) (w 0x12ba305c3f70e59 0x13fc45042098412 0xad61fb82b4895f 0x12ba315c43d0cd1))))) (q (q (q (q (w 0xfec46b44af873e 0x4160a481048c7f 0x4a609182ad0251 0x1c0a156c1610ff9) (w 0x51c17a464b8782 0xfcc1d946638516 0x125e05a84968ce7 0x1f0233bc3fb0865)) (q (w 0xcac42e8345071a 0xe7c05783b28da7 0x1441a240af89fe 0x1b7e02b88b48767) (w 0x19aa39ec55910f1 0xd4c205466b8912 0xcb43bf475d8692 0x1dae05880f68ecf))) (q (q (w 0x1eca3a9c6030ea5 0x1c0614773857e 0x56e0ad84388eeb 0x218a3bfc3d70605) (w 0x22fa0abc1570ffe 0x1df44084783871e 0xbac3de477d843a 0x120c30942eb89f6)) (q (w 0x1e1e1e086aa8c27 0xc9c27d843d0e59 0x1ece01e83408f2b 0x1df23dec2bb0a7d) (w 0x144463477d8ac2 0xc94033836a8f83 0xe7c05688ea80cf 0x12c19986408f9f)))) (q (q (q (w 0x1f462b282b48c83 0x1b2007c00f0ee9 0x1b603e808102aa 0x1f607280df0b89) (w 0x20613881df03f1 0x556317809f0c89 0x32e06580cf04b9 0x33e28283350cf9)) (q (w 0x77e38c84650d41 0x9ba0fcc3a10a35 0x14140d5816d040e 0x81e138885682db) (w 0x234103809110a9 0x20bc42b408d89fa 0x234279827504f2 0x13f4119843d0a0a))) (q (q (w 0x1b0c1458642811b 0x11140f5824e840f 0x10f40d581d50316 0x23400a84fd0466) (w 0x8cc044826a8357 0x952127c5050356 0x13f40c5844503d6 0x7ac42781d483d7)) (q (w 0x2340d58457049e 0x8cc21e8505002a 0x6ae21e80ce811b 0x93e2e283bf0bb5) (w 0x5dc0d688670631 0x10f4282845708aa 0x6ac127425d811a 0x6ae21e8867011a)))))) (q (q (q (q (q (w 0xc5a127c4fd11a5 0x1762138c4490f6e 0x9c40c7827589f2 0xeb4224427189fa) (w 0xb74279818b03d6 0x5b413787fb0a8a 0x9c40d686690076 0x23427e8233087a)) (q (w 0x97428281ab08c2 0x110c25e833a82db 0x33c43383270632 0x6ac230825d02da) (w 0x23604684fd087a 0x8cc3f486d505b5 0x18b41df862e82db 0xebc1f9800e8357))) (q (q (w 0x8b20d6c39d076a 0x164c0e58313062a 0xd6c0ec846b0bca 0xdbc1e681f10972) (w 0xbb43e688a708de 0x16c430085410a7e 0x166c3bd857b0e5e 0x72e14385090a3a)) (q (w 0x2ae05580b906a1 0x2e61f583f703d1 0x1d820ecc3c10d35 0x85433141eb8472) (w 0xc6418b834083e3 0x9761c78344845b 0x44166426f8642 0x97c0cd826084f3)))) (q (q (q (w 0xbb439f87cc8337 0x1a7216dc2bb0516 0xfe44654313913a 0xeb620c852e862b) (w 0x1f121dac0110b3d 0xfdc377446b89ea 0x75e2b281d689f3 0xdd2037c7df00dd)) (q (w 0x1cc20143758ac2 0x100e20085c280e7 0x1a02203c503080d 0x1b340b7451b8a4a) (w 0x14be2b286b082df 0x1b4a0b6c52502d9 0x4ec031452580a6 0x1607a800480c7))) (q (q (w 0x20c03d81fb00ed 0x1ae447486c480ef 0x220c116407b8e06 0x4ee1c9873c8107) (w 0x4a2041c6a50105 0x172094c30d03da 0x58447041ed803e 0xc8c30941fb8aca)) (q (w 0x156428b86e0861b 0x25e11d80968a8b 0x5840fd83cf0ec5 0x21b22e1c5650b3f) (w 0xb7433d45c585ba 0x17961a4840c8bb3 0xb722e2c5030b89 0x7dc22b46138022))))) (q (q (q (q (w 0x11de28084e708ee 0x9d21c0c38b0701 0x15643cc4669801a 0x142c1e685228cf7) (w 0x1a4244836a8a17 0x1b0c1df86c480d3 0x1a062b2875e8cfb 0x932224c32b0891)) (q (w 0x2b42bb469d816e 0xefc0f186ea8aef 0x1fc40ea46a58df2 0x1a5a11cc4ef0472) (w 0x214a358c6a103c6 0x126a0a4c4230292 0x8ac3e944238836 0x17962f284248937))) (q (q (w 0x492369c0510ed5 0x1cac45a46d5814e 0x41c1f783da8dc3 0xe741f58368820f) (w 0x22243ad81c087b7 0x6240e346ef830e 0x1e4c24282788e7f 0x1b76112855b0dba)) (q (w 0xdaa337c0510cdd 0x1b34419436b87ba 0xabe15783bf0de6 0x1bcc15782ad0309) (w 0x156c43c42ad877e 0x1bcc1df8700855f 0xe7401288508d9b 0xe1c19a84e50ba6)))) (q (q (q (w 0x1ad433783450682 0x13ec18683270222 0x941e1863a804b 0x118c38883bf0de6) (w 0x9638081df0d42 0x10f4088832703cd 0xab438041df89f6 0x1c2c1de83fb004a)) (q (w 0xf0438040258176 0x247a012c6cd004a 0x23437c41e789b6 0xb22156c4630d56) (w 0xe4c33d42c9834a 0x12435a8018877b 0x1aa42f786a900a2 0x85c331412d825a))) (q (q (w 0x11619a804489cb 0x8c613f82310895 0xb6a13fc14b1041 0x14c1a245d387ca) (w 0x13b4460811e8cdf 0x25411f84f28cf7 0x15940a98762812b 0x13ce1e186aa847f)) (q (w 0x1aca11cc4dd0471 0x1e1c35644098812 0x246411c826889bb 0x9a6029873e8473) (w 0x188a096c12d09b9 0x19da096c12d09e6 0xcea279c4210296 0x1e5426e838d0642))))))) (q (q (q (q (q (q (w 0x59409684090a3a 0x620b2c12d0d5e 0x23941ed82eb073e 0xcd435583bf0d52) (w 0x4b426e868d0662 0x6609686af02ca 0x1ae4393840f03f5 0x19d429787430cae)) (q (w 0x69c377412d82c2 0x119422f86990df2 0x2a405b85db0cea 0xbae3be868882cb) (w 0x1a6423182ff0df1 0x1ca4291827d0d02 0xf94284812d0c0e 0x59437f82eb004a))) (q (q (w 0x176c05986450cea 0x2ec37380a9016e 0xf1437b412d82c2 0x214439241658dce) (w 0x59627181650176 0xb9a204c55f0f1d 0xb4c2818309118a 0x13763be858885cf)) (q (w 0x20741d6889b04b5 0xd841d688868c47 0xfe436c843908e6 0x153404084c68cef) (w 0x221c20e84a30716 0x120441883ed07fa 0x12062888675104e 0x233a288c5570031)))) (q (q (q (w 0x1a0a340c0a3051e 0x1a0e280849d087a 0xc2618483d71045 0x7ca1ebc67509b9) (w 0x1d2c12241f38726 0x1a26051822b050a 0x1a361f683fd110d 0x221a350c29f0031)) (q (w 0x130a354c419083a 0xe2c239837d0a3e 0x168c0c5824c8a3f 0x93a165c2d50596) (w 0x23400c424f887a 0x1aae02488c885ab 0x37635580dd04e9 0x1aae23888a90e29))) (q (q (w 0x41a356c3c30dfd 0xefc37841078836 0x1c9a359c1e30d5f 0x1bfa2d4c5c90b52) (w 0xf0437f46af8d5e 0xa3c1f287a68db3 0x1c52393c6810e17 0x1eac45e83390c4a)) (q (w 0x125e05a83fb092e 0x2ac38787fd1139 0x125c008850f0662 0x173431b40ab82c2) (w 0xe341fb83210762 0x196c1ed80ab0e2a 0xefc378871b0d0e 0x1452055c6b30e32))))) (q (q (q (q (w 0x121c23886ab07d6 0xefc37880ab0faa 0x2ae38481610dfe 0x1bfa238c6870e31) (w 0xf6c3574497877e 0x1f5424386aa8a1f 0xfe423845cd8e12 0x1e9423986ff0cb6)) (q (w 0x1ff40ef831288e3 0x107c1fd80710c6e 0x1c60b08241117a 0x1c432d86870dfd) (w 0x58423885630e32 0xec4024863680e3 0xe341fb8321067a 0x173438d80710e2a))) (q (q (w 0x2ac28784970de2 0x18e436c870902c2 0x233413a40718d5a 0xefc378858310de) (w 0x640b088b10dfe 0x77e35686388157 0xcea038c0710156 0xf0438440ab8666)) (q (w 0x1c637f80710643 0x1bba199c05b0cd9 0x1c22238c7e30fca 0x8ec13a450f8db2) (w 0x1b0431b80f88b9b 0x187406f82748c6f 0x1bfc1df86f10c6e 0x143c0ef81610d82)))) (q (q (q (w 0x9a2038c0710d7a 0x1dfc2b541df844a 0x18f41e386f48ad7 0x88e111866a8c3b) (w 0x14619280511169 0xf0c192c3c70dcd 0x14431cc1ab0c6f 0x10941a7833680a3)) (q (w 0x13e41fb823f0baa 0x15941a4834d00a2 0x2e003800b0726 0xfac1d8801d1169) (w 0x15fa028c329001a 0xbec46f457f8662 0x10dc0a981030992 0x1594457837903f6))) (q (q (w 0x15fc0ef80070726 0xe4c010832900a2 0x15942cf863880a3 0x77e0b086388207) (w 0x77c21b83770041 0xe4c2b28103001a 0x40e1df86f48043 0x14401041df8e06)) (q (w 0x19d2005c0710016 0x1d8a010c671077e 0x5843cf859f081a 0x190a028c5650086) (w 0x18e217dc645077e 0xcea028c02100a2 0x4c00b83170632 0x9921acc39306b2)))))) (q (q (q (q (q (w 0x23122eac031005e 0x8944218865064e 0x19ae1c985650cb7 0x58441585050555) (w 0x10dc1bb86d68557 0x196c1c985650556 0xe4c2b283590786 0xaae02883db00a2)) (q (w 0x1b5c23183310df1 0x221c1c9866b0d32 0x1c402882ab07b6 0x6442df40518016) (w 0x1baa155c5650446 0x196e37c8359877e 0x1b94212803901d1 0x1d9c11f81610112))) (q (q (w 0x181427c83f7090e 0x3a61a683490aca 0x18e2335c0e50c71 0x3a4335834b01be) (w 0x12c2074c0e90042 0x246442182230706 0xd242b282250b6a 0xd8c1a782e68447)) (q (w 0x5840fd8763084a 0xe4c2b286370356 0xb9e010834d0692 0xb9c0a987490555) (w 0x3a42b280210446 0x6c410187ee8557 0x88c1a786d10e9e 0x3c00a823b073e)))) (q (q (q (w 0x109416982570186 0x121c3b3823f02c2 0xaac30284f907ee 0x1441a4834d01d2) (w 0x2e03885650016 0xa341a381db0491 0x3a6012863a80a3 0x187c04684711055)) (q (w 0x59428d41b18032 0xf0439284ff0176 0x2c00c81b10a76 0xf0442685da82cb) (w 0x6c40b280df01ca 0x1c120b2c0190792 0x6c633c8333011a 0x76e37b83c30c61))) (q (q (w 0x6400581650362 0x1da43ce88dc82cb 0xb8438241b18606 0x20b40d885a31026) (w 0x140c16987d50072 0x88e11986790e1a 0x8fe078830f0e49 0x8fc0b383970991)) (q (w 0x1fbc09784e907a6 0x155c43a82571092 0x1fd414e82330ab6 0x67414887970536) (w 0x5dc2d182030352 0x1fd4414819d0e26 0xa6c11981770b46 0x4bc416864a825f))))) (q (q (q (q (w 0x1c4a097c2230466 0x236046868b08e2 0xe441682bd0361 0x23428182d30ab6) (w 0x2c0388165025e 0xdd201cc0190466 0x6401c83f1053e 0xa4c37b403980e2)) (q (w 0x4be31b862e811b 0x1f320b2c1f9002d 0xe4c37041678bfa 0x67609f888e82ef) (w 0x8c20adc40102b5 0xaec25b41a98566 0xa2401680048363 0x50c3e686010b5a))) (q (q (w 0x1614382bb0852 0x11fa0a1c22b036d 0x16ec3a085e30392 0x14fc1e6835b06de) (w 0xfe412d41b78a62 0x6dc45341c987fa 0x180430687cd08de 0x96400485090286)) (q (w 0xe743394143850e 0x50e15d8142836f 0x50a0fcc32b0765 0xc422c41438a3a) (w 0xe1413b876e8407 0x20d41a04223871a 0x3432f4231866a 0xd6c23d8740847f)))) (q (q (q (w 0x11bc3ed850b0f7a 0x16c4397888b0e52 0xbbc13381a90b5e 0xaec28482590012) (w 0x1b1414586448353 0x95e00986688493 0x99e1ff859707de 0x8fa12bc01704ad)) (q (w 0x7bc080423f8026 0x7be22781930b1a 0x95a0b2c23d02c9 0xa1c0d8423d871a) (w 0xa2e15c84ac8363 0xa3c29085fd119d 0x85c178428d813e 0xa4e1fd85768523))) (q (q (w 0xda41a2839f0445 0x63214dc32707b6 0xa7400c418d83c2 0x1f4429c81e883c3) (w 0xba432686910846 0x4c60988336853b 0x1a6214fc5ad0b55 0x107405c42ab8786)) (q (w 0x1a5c159c4370872 0x1a6c2ae8699077e 0x1a6215ec6a30856 0xf6c0f442e1877e) (w 0x1a5c173c38d070a 0x1a6c15e82f185c2 0xb8434b42bd8856 0x10ac178869a861f)))))))))) (q (q (q (q (q (w 0xd1411881ec85e3 0xc9c0888501087a 0x5840b184b30626 0xbc4215869b057a) (w 0x7b635182e10d2e 0x2e40f484190869 0xc3c15a82b30716 0x1a7c351855d02c2)) (q (w 0x2e6215869b03da 0x2e605c82ab0c41 0x7ec2cf851f0849 0x181c310872902c2) (w 0xa7409588170786 0xefc35886970a12 0x159405c853b0d32 0x2e6259800b0d1e))) (q (q (w 0x34606886c70409 0xfdc21d80af0321 0x110c396801f091e 0xc9c088843d068a) (w 0x7e18982e709f6 0x62057c0bf0031 0x8dc00c40b38166 0x19c426e8724817f)) (q (w 0x60400c4111877e 0x7a612980188303 0x620f6c2510031 0x95400c40bb8176) (w 0x8de12680188463 0x31a061c2410185 0x2a400c40c78482 0x2de05b80188153)))) (q (q (q (w 0x62126c4fd0031 0x8d400c42338466 0x94614b8018846b 0x62129c2990031) (w 0x62c00c4187830e 0x63e0c780188317 0x620c8c2410321 0xaa400c42558fd6)) (q (w 0xa6640a8018852f 0x6214ec83b0031 0x153c00c42a9907e 0xace43780188557) (w 0x6215ac7350031 0x240400c42bd9162 0xbc61b2801885c3 0x47a1a3c5730031))) (q (q (w 0x1ccc00c411f8482 0xd3e3658018869b 0x621b2c45d0031 0x13400c4185830a) (w 0x3060608018809b 0x621b7c2410c21 0x1bf400c4375909a 0xece34280188707)) (q (w 0x621e6c7e30031 0x38400c43d38fba 0xa9e153801881c3 0x621ecc3d90031) (w 0x90438343b5876a 0xff6433801887e3 0xb8a214c5d10031 0x14bc00c42e38482))))) (q (q (q (q (w 0x5e60bc80188857 0x6215bc241056d 0x12bc00c443b89e2 0x5b60b6801888bb) (w 0x6b2138c2710031 0x90400741ad8482 0x4a61208128801f 0x19ea012c0250031)) (q (w 0x79c00c446f8482 0x11c634e801883cf 0x6204ac2410129 0x3a400c412d825a) (w 0xbae175801881d3 0x6219fc33f0031 0x9042f542cb8596 0xcce19980188483))) (q (q (w 0xa2a00cc24f0031 0x12419f424f81ae 0x1f9a145c0f901fa 0x584096847b8ffa) (w 0x4b637383c70c5e 0x77c2ae83d30fcd 0x58437f8675025a 0x4b637383c70c5e)) (q (w 0x11941a2805b0d31 0x1aa41c6843906c6 0xf1c31781610dfe 0x8b21b1c55d0dce) (w 0x16c41e852508ea 0x117c23286f90d32 0x145421b83850d1a 0x1bfc33a855d06c6)))) (q (q (w 0x1b9c1e3862f02c2 0xb1c0318616845b 0x14f431484c5082e 0x195c37c8337004e) (w 0x1b8c33382c90b3a 0x1cbc3f3805b0ffa 0x18042fb86c10b0a 0x28c39385230d72)) (w 0x1b3c37d83e5051e 0x163c50902c2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,172884213550892417266390324625393731174421),(4,1491011),(5,123708011634800),(6,119860593524869),(7,702645114753835061),(8,163),(9,119860593524871),(11,119860593524883),(12,132506654711860),(13,71945804071843358302318007261224648710),(15,76171182086304044013371432),(16,1736867),(17,8117414157133615939717),(18,138548733771828),(21,76171181955672715442585733),(26,113260906021007),(28,106115153920052),(33,139103321989303),(34,127007552839815),(38,720660062750679092),(40,114859316629765052390809620),(49,386578382959305066761281567924922548912145),(51,8707854109071897763973),(52,72845898136035275568423069),(54,4219246330294658315468693994274948),(55,38388006967746290789048373),(56,16107708528),(57,9445872514449899380905),(58,68010157747890537482051728),(59,515045321926098099812703469702),(61,96723437379950968213831728),(62,7822243730107432730708),(63,11363577191111095369757),(64,105016045478050),(65,73752998153452941321846920),(67,1013431976714248337),(70,16980377696),(73,77078356151939224357576866),(74,619044377583625475190301089845),(75,8080498149338322731155),(82,10939588632),(84,84122639949876),(85,114363102429319),(87,117108525670452),(89,86321931657268),(91,84122639835188),(92,1085491218207801384),(93,117108257234996),(94,120960574529669),(95,12013690932),(96,7859209280796557885492),(97,5756068780064155664437),(98,1148538315798208669),(99,7822122130718134927413),(101,2150098845719631791801134525636612),(103,127008761110663),(104,37781219506949420338094105),(105,14647012062339038109700),(108,4259864304158117591572888042621919925507555368),(109,63475357754257671850197139),(110,8855157818742407356548),(112,135802303709236),(113,1013410532143865992),(116,138546787024920),(122,548888),(128,76775866424604137023193254),(129,139652204838999),(130,8191345248066774179987),(131,9224385467181551575197),(134,1153060607929073883),(135,1013431975707672733),(136,1139543211104542807),(137,14020088505352482988085),(139,77380144848943669407244448),(141,14093884496544566468639),(142,16106831913),(143,950367284790067253),(147,38385793119740276307787796),(148,5111761502976050173704969630416949),(150,8855450581857928396852),(151,14228324438),(152,69521425910060839970529434),(157,1148550411634614448),(161,314474553042879622396837797929),(164,77077101530108245583274134),(170,702645110525304853),(171,77380661164105355031191705),(173,9445872500154033217681),(174,77379554359468629844836509),(178,74357940935334443680751763),(179,1391682112235208764),(181,2576175535806559587752570792615984),(182,74357940782199408342237236),(183,139102516486297),(184,9445818456959310078105),(185,26374619235),(187,9445818456957900816520),(188,117108928356404),(189,16376242339),(191,1315075283132653572),(192,95119098552372),(194,8265100717856723771444),(195,11342749748),(197,11611185204),(198,107764019208325),(199,11074052148),(200,774711505958502453),(204,1711436585125765173),(205,767611684168060962188527058950),(206,314465182133594508309005803540),(212,343025729886292820511488802258858587455510),(213,14228324376),(214,73752555629771147411775541),(215,819750800968704134),(216,38388006967725399397015572),(217,1035927981732978822),(219,1098998719897116820),(228,1139534415615705294),(229,93394205601230858849075253),(230,131955623100457),(231,716156463458975889),(232,77380144857956366622785709),(233,116559507759188),(234,102266259734690),(235,1085491218207809689),(236,123156577312808),(237,15033630816),(239,17047388286),(240,106115556941876),(241,16980287575),(243,116009483796532),(244,1098976176620339252),(245,860288146155643045),(246,1098981675118002228),(247,345767763420894166524650919855268951285766),(248,11806479192864413949969),(249,77380144821931417693331625),(250,14093884496541143916583),(252,13959897221),(253,1085491220154163353),(254,1144046262788145329),(257,1071983718195863687),(258,11363757329598631878681),(259,7822284264151601283133),(260,1144046262788145295),(261,15435743273),(265,38387564029689350561570836),(273,8302016733900568805522),(278,9408920465211727028310),(280,9002857882567748780084),(281,12282388532),(282,12550823988),(283,103365100077108),(284,609139344230337873655889150102),(286,1080987620258488526),(287,981900731069595794),(288,959359089539842101),(292,864776898751414333),(293,9445872497405590012092),(294,2007092),(295,37782141889190203077427231),(296,103916399468596),(297,139100906020916),(298,959382182505422900),(299,131956026753228),(301,119860996194508),(302,132504910069896),(306,104465886920854),(307,1080987620459790493),(308,11812544645),(310,14228324436),(311,132505447014536),(312,72543888064554858070458420),(313,15436415062),(314,131951194325124),(315,123709689569415),(316,140200686117036),(317,9445872513898264404125),(319,9445746390018416697501),(324,11437553318590417379350),(325,720660063085838388),(326,37783433354930146722947097),(328,792320012706673068033370742801),(329,1099002018432000147),(330,76472859994746112286384281),(331,1139514621251829812),(332,9002812836675132104756),(333,1013430876732932232),(334,124807187562548),(335,1950092727203307542),(336,9408965512753745240223),(337,140203907670151),(338,8228238765904430227589),(339,6420205617060791918644),(340,124805576818740),(341,806231204852449332),(342,100611085729833),(343,9408924972109620846768),(345,14295392308),(346,117112082309172),(347,1139537709519003701),(350,87971198967860),(352,1720444884026351671),(355,306288361764619980245565105643278521770013),(357,7121303489051828060212),(358,1148524020670759074),(360,27381252195),(362,15503646772),(365,38388006873149807222194205),(366,1148522920622260386),(367,1148522919883980959),(368,103365435621428),(369,633901772974222061043530793013),(370,36875853429412795251048468),(371,1013427028173848616),(373,76473450434684853207375924),(376,689132665597231156),(377,11806488200064943775769),(379,11806488200064943783967),(380,14228570166),(381,14228357148),(383,1085494518890045575),(384,58337607564905675761115289),(388,348490022376541597985392620579944393867417),(389,9445602263833949544608),(390,134156593717453),(391,14228455464),(392,1139543211977179324),(393,16108011688),(394,1139534415615606868),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(400,131956428636247),(402,14227783705),(407,1445725307562344510),(409,869287647687942196),(415,689132665597247540),(419,7748326147773932134452),(421,923326993851793540),(422,100616656551988),(423,100616321007668),(424,932334193106534532),(426,986377388634980484),(427,77077544251979209758785698),(428,126458065109079),(430,134155586904269),(434,92919001407540),(436,14765695186),(437,8707800064226497757277),(439,954848892909838389),(441,1153060609002537147),(442,100615582687284),(447,72240955565824604694970503),(448,72846562295392469364818062),(449,631417429234187241342173872180),(452,127007485730952),(461,14757800630218742456338),(465,707149264137011284),(470,140204712927451),(472,120960574849172),(473,1148518521434718260),(474,1139537712271138868),(475,9335137988668292710604),(476,1130537661654278292),(478,1148550411231420569),(486,103366375317556),(491,1139543211976958038),(492,139099563425844),(493,15101288661),(500,2211045119104011747347490360803356),(504,9335070422576233742389),(506,9335151509363181977757),(510,15167692852),(513,9335151503314122981533),(515,9408924972108614131874),(516,1139543212849635536),(520,11806479192865823432752),(529,9445746396066267529375),(532,959370086669557812),(533,72846082535898376337350708),(541,990909030104334388),(543,139104396042404),(547,15839297700),(548,134155586535557),(549,19647332235249081641074710),(550,140754468700365),(556,130857387475110),(558,117111142899764),(560,1745059),(565,16980394189),(566,15168348324),(567,7859263342685059096629),(568,846766900167876660),(569,1153045214430617760),(570,87971199082632),(571,77078282337941328869294242),(573,720660062951841878),(576,9445881522748665897046),(579,1153045213960839328),(584,1135039063399170220),(586,14093884491596093440062),(587,16107044949),(589,19647332235249081842401300),(595,131956429094999),(596,1148557008704381135),(617,1945622115810689074),(618,76775866424604137023455430),(624,139104396001444),(626,11806479219254303629329),(633,9408852904619977990301),(646,11806425149670295044141),(647,16107962480),(648,9408924951215812640820),(658,1135039062593577093),(659,314474553411841525468658655257),(665,9298258023415256064196),(666,15435964502),(667,11363577191111229612061),(674,1148550411634614491),(678,1153061708313116862),(680,9408947493956987871391),(681,140204713058524),(692,1153045214564942031),(693,42540285934636425535326250379173494946),(694,1878069769794920477),(695,1842030525603495980),(696,117108995047510),(698,15385147558008749203476),(699,1098999269652930707),(700,3514653),(701,3547445),(702,9445881521099398504638),(703,1085494518890488004),(704,3514649),(705,8855126288044705611828),(707,3252517),(708,139104395993264),(709,3186983),(710,262474118076930293647676858374),(711,1736801),(712,3449129),(713,14499618272979467206722),(714,1783483730447679532),(715,1013431426018943123),(716,1724914395572043808),(718,824242854582845526),(719,9445818456959243264153),(722,3383607),(724,38388006882151508784439321),(725,1396149973036736534),(726,3547447),(731,3547457),(732,14647120165776485146642),(734,3285353),(735,16174915748),(736,1878068121400131634),(737,1085491219952836761),(738,77380661380303427321823394),(739,3514709),(740,11437553313092724842521),(741,117111948386457),(742,1080964527896445060),(745,38388006841624609830600733),(746,104465886683271),(747,1143994578694602878),(748,77078097640790622163222690),(749,80273342496854),(752,684627416702812184),(754,628949710511852173539866296476),(755,1008886589873487968),(756,761192459464155222),(758,14295892104),(759,132506252386440),(760,1387141674270367780),(761,132506251894917),(762,130857387352233),(764,139104060498084),(765,8301989684811255152668),(766,3121461),(767,15790975927630359339028),(769,3137857),(770,1085491219550183581),(772,38387896201690914952200230),(773,623995533130283243535077122244),(777,140200551833772),(781,139104395894932),(782,139652205052030),(785,9445881522747592048800),(786,8302021238599640678559),(789,127006882062502),(793,131956831617048),(795,1736729),(799,123709353599124),(800,959381083732123783),(804,132506654990502),(807,5645379301272462032926),(808,9445881521099197178046),(809,689133764974657566),(813,15436775526),(814,1085473624411127961),(816,91819959591047),(817,11806479192864883712017),(818,492749102924242514252317917318),(823,114362364010629),(827,77380661434348274130878550),(830,14228652096),(831,1950092727203282966),(832,11363757346091440709661),(833,9408924972107875860648),(835,4686035992508094652447),(836,210469454010727376716709494813),(838,1139534415615606870),(841,1098995421160874117),(842,1153054011731747021),(848,139101174472756),(850,16980426854),(851,140203907670214),(852,1148541615004549206),(857,139104327958615),(858,14295441555),(864,100616052613255),(870,16913170556),(873,720662262310944901),(874,66497856775238581778325651),(877,140203907670182),(878,9408924972108614017186),(879,1085491218409005201),(881,92919471218838),(898,126458870956128),(901,11400650854581838192669),(907,1711436584052031547),(910,11806208974138932191261),(911,140203907670055),(912,15034122324),(913,1835093),(914,1835220),(915,4612235504314862706717),(916,3416445),(917,9445746390018014355616),(918,9298258023415256023236),(919,3383679),(920,7822108621017824526366),(923,1013397337601654920),(924,9408924951217222000800),(925,124259579633797),(926,9408924972110761820336),(930,633902378027486230457500319903),(931,633902378027517747959585759394),(934,1720444885033402462),(936,1720444885033402430),(937,11843381719550726250551),(938,132506252263560),(939,761198507113644167),(940,160950945412874526877777371156),(942,1135030266232430748),(945,1153054010859290784),(946,1387138925356941332),(947,123709353992340),(948,9445818439365111021737),(950,9445881489758954447001),(952,8892344046363901894791),(953,38388006873149807557607455),(955,134155922342052),(956,126458065199188),(957,3416373),(960,13960249479),(961,140753663271088),(962,7822144650911939199040),(964,725163659089330240),(965,131951596216344),(966,132505782591621),(968,139104396099809),(970,1135039062996590796),(973,8892402623948336406704),(974,9408924972108614082722),(976,2287643992258964013076),(977,10201251925),(978,1153045213557809305),(979,1391681012522254396),(980,37783433282875301464145940),(981,117111746961556),(982,720660063086346385),(983,314474552304843223513463930918),(984,11437553318590417354790),(985,107763347816583),(986,87971467567237),(987,124259109470341),(988,37783433282875301464260644),(989,549702807101422341259813699608),(990,14093884496544365289527),(991,1013397337601654929),(992,950348592085876873),(993,1878069772278399036),(995,1396149973036736550),(996,66497856775238581576958099),(997,11437553318590417379366),(998,1711437685778513980),(999,120960574529683),(1001,19647332235247982129446932),(1003,1153054011731607725),(1004,11437373174605322436639),(1005,37783433354935644885319712),(1008,633902378396380561943999946914),(1011,11275214934),(1014,314465182133603519358027694100),(1019,11437274089915827929119),(1020,14020088513050473570349),(1022,92919471218836),(1024,19647332212727234408218646),(1027,1153054011731583152),(1028,113260906135695),(1039,9076883578784056729766),(1042,87971199107205),(1044,1040435979809603759),(1045,126455112728600),(1048,1153060609606951100),(1052,13959757893),(1056,77380661420849018577494191),(1057,1153054011731746992),(1058,1720444884026376243),(1061,14020088513048594579485),(1064,14295908500),(1068,100066162565253),(1069,126456991645830),(1071,134156593676493),(1077,14093884498192089227295),(1080,936862535100989575),(1088,277331515939624790701357154348),(1089,134155922120837),(1091,119860593524822),(1096,77380144826425120776323206),(1097,1108018014988288207),(1098,77380661402830224773333190),(1099,9445818463005819134127),(1109,1153045213557817503),(1110,14295400595),(1111,126458804101254),(1114,132506252247176),(1117,1153060609606951132),(1118,1013430876330262687),(1126,87971199090823),(1127,1387141674270367764),(1131,14765695124),(1139,123708817047688),(1140,11806488200064943972400),(1142,11363487112521276694548),(1143,9408852908469007302810),(1145,1139534415614607388),(1146,1153061706366836926),(1147,132505044287624),(1154,140203236540623),(1158,9445881516150522241214),(1162,720663361822556295),(1163,127006747459719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609681,get4 s2609681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16742ed80a701f1 0xb260b087b50d82 0x3f405380490bb5 0x1a6219bc7b501f2) (w 0x22441054363823a 0xd8c2b287630b2e 0x176c05387fd0d32 0x18bc0b087b50592)) (q (w 0x70a105c6e7078e 0x77c16287a102fa 0x2cc3aa822d06c6 0x1984017803b0132) (w 0x324329820b119a 0x1ed416486b9066e 0x1b9c1e3862f02c2 0x82e1b788cc805f))) (q (q (w 0x119434c82950a49 0x1bfc33a825910b2 0x10cc19888ae852b 0xd4c1c2840d067a) (w 0x10c36682c70692 0x176c01382950d72 0x82c17d80f30112 0x8b40ef847b005e)) (q (w 0x18bc0b086ff025a 0x1f9a013c6e7078e 0x58437f80270dc6 0x9e37383c70c5e) (w 0x77c079c6830df1 0xd9c284811708c6 0xf5c366840d0e4e 0x1d8c1c9802f05f6)))) (q (q (q (w 0x2e42b2859f02c2 0x1ae41e3862f03ae 0x1b9c01384b30016 0x10ac17585e48173) (w 0x1d8c2cf80b90a22 0xbc01381fb0aca 0xf1c31781610cea 0x10f422440278dce)) (q (w 0xfcc2028256805f 0x45e04c82448173 0x12cc22f87950df1 0x19541df8656825b) (w 0x82e1c2823c83af 0x8b611a82510461 0x30413884ed10a1 0x117419d83450066))) (q (q (w 0x3c00e83188183 0x235c1cf82230676 0xf6c1b483270536 0x8f6194866e8463) (w 0x31a128c0710d91 0x16c3fe840308ea 0x220c1da82b70f0a 0x1bc423284f50d2e)) (q (w 0x1bac21386710222 0x1112138c6e705d2 0x1d4c4744295849a 0x19c4199826c858f) (w 0x9820e9c6f103a6 0x117c37842c98456 0x336066819a85d7 0x11ca0cdc28f1095))))) (q (q (q (q (w 0xca61a48353081a 0x112a19bc0270e49 0x111a19ec22b050a 0x1e341a24349830e) (w 0x140b3824486a7 0x161f1822b050e 0x16720b3c8591049 0x65c130436386ea)) (q (w 0x1a6411482330d72 0x118c07986fe86df 0x874079c69908ca 0x2ec0f38850843b) (w 0x3ec01d834083cf 0xdd40c785da86eb 0xc9c35a88510f82 0x79e05d867503ce))) (q (q (w 0x176c1bac0bf03d9 0x1be42f982ff067e 0x1c9423284630dfe 0x3fa1dac1e7049a) (w 0x191402b83d38166 0x4e40a0813d0c2e 0xed613e83b480af 0xf6405982490e01)) (q (w 0x9f417083650bd2 0x9241da86988493 0x1cdc392424985d2 0x79c05b8653076b) (w 0xf5e09583650bd2 0x194a026c14d0099 0xf5c154812b07fa 0x17a40f383b5030e)))) (q (q (q (w 0x1dc437f42a986ca 0x3ec37c833f08be 0x93433a87250106 0xd942f4818703ce) (w 0xcfc1a780ea8107 0x17a415480830eae 0x1c92041c18706ca 0x1bfc37c82a985fe)) (q (w 0x185a1b2c46508c6 0x20c34c8215009a 0x98438f86f8809b 0xaf2130c22906de) (w 0xdbe2d782f50272 0xaec38182610239 0xdbc2d2825f0d32 0x3242ed80eb009a))) (q (q (w 0xd9419f81e90452 0x92404186990d72 0x7a405f824d03ce 0x79c1268365067e) (w 0xbba026c0830d32 0x194c15c826180ae 0x1ae4124804d031e 0x6a4380436586c6)) (q (w 0x1ef420b84930812 0x1b6c1c98703058e 0x6e437f80570e4a 0xd942d7872f08ca) (w 0x64c0ca81970df2 0x79c12f8263099e 0x32404186990492 0x1340c786530572)))))) (q (q (q (q (q (w 0x98202bc3630d72 0xae402b85a50b5e 0x1ae4026818f0ca6 0xa2a026c24906c6) (w 0xae430b8657029a 0x92417a82ef042a 0x15e02680830d32 0x13402b81390515)) (q (w 0xf542af810c80af 0xe842e983470e02 0x192436d88870e06 0x7a40be81bb0326) (w 0x3ec05f82150082 0xcfc2ed86170c8a 0x17cc0af8159061a 0xa2c37f86f905fe))) (q (q (w 0x164423284630e4a 0x1b9c12680570b66 0x134041869903ce 0x13415686b8809b) (w 0x1b12026c0830d32 0x79c0268057866e 0x20e33a8406809b 0x1672086c7690ad5)) (q (w 0x118c34c823904d2 0x20c08686f905fa 0x1bfc2ad82d30a06 0xc22086c6750d8a) (w 0x140c041810d0e72 0x1b142ad867505a6 0x23d444340838dfe 0x194428b82af100e)))) (q (q (q (w 0x118c37c879d093a 0x43634c855b0cea 0x1b1408682d701e5 0x53633a86dc821b) (w 0x197402d87b310b5 0x4340a68337064e 0x20e37f86c50106 0xf2419381f30ded)) (q (w 0x156c24e862f0c6e 0x43637f86c50106 0x18bc1e488430ded 0x1b142ad8225021a) (w 0x1322086c0830dfe 0xe4c37b414d8ab6 0x3ca0afc62f0792 0x57c0a640f3894a))) (q (q (w 0x1b1408680f3043a 0x1bda079c0830dfe 0x1b14079800b0792 0x10aa041c0830c5e) (w 0x2d442840f382a6 0x11843e085ec816b 0xdc411f410d8d6a 0x13ec221834106c2)) (q (w 0x1f041ce84ed064e 0x43608686b508c2 0xfdc13b887104ad 0x1241b4832707b6) (w 0x43434986b504ea 0x1e40e2414d89f6 0xec01e839901fa 0x172c1a0875d06be))))) (q (q (q (q (w 0x12448b831302de 0x1a4c35a8275029a 0x43405a836909f6 0x12418c4079864e) (w 0x1b120b7c3450676 0x193a0cac6450eb2 0x6541e086470eb2 0x7140e1820d02fa)) (q (w 0x4dc09882b10272 0x3f2098c0990256 0x95432e813102d2 0xe5c1c98851016a) (w 0xd7c00983d1079e 0x13ec349816f070e 0x4341b484610d6a 0xd0401b803d0076))) (q (q (w 0xc9c024891700f2 0x1c141e08272806f 0xe4c0248917006e 0x1ad427d869302de) (w 0xc9c086807908c2 0x102c02d83f0806f 0xc641aa831d0682 0x5bc1af8393006e)) (q (w 0x2d41b4869300f2 0x118435a810d04aa 0x102a01bc32709f6 0xf24317403b876e) (w 0xdc0ed80498782 0xc9c19d839300f3 0x12601b8048816b 0x195a086c3f90119)))) (q (q (q (w 0xbbc15880cb026e 0x7ca065c6cf0df6 0x32c36281318aca 0x3bc08c806100be) (w 0x22b40458089028a 0x8f402c83190c2e 0x15e42d884630d32 0x17fc2ba86f90b02)) (q (w 0xa3c2bf837706f6 0x5543228701110e 0xe4c01b832708c2 0x1062f7804107b6) (w 0x58c428801d00b9 0x22bc098843708de 0x17bc1c98037064e 0xf0c020405d8aca))) (q (q (w 0xfdc024810d07ba 0x2142020c0b500f2 0xc9c029801d08de 0x18c15887ba803b) (w 0x198c0a3820f05de 0x16c441580590c1e 0x189c2ff85750af2 0xddc1bd828f00ba)) (q (w 0x186404c836d0afe 0x5c07a863b0c6a 0x104456808b0112 0xf6c1fb801d0632) (w 0x118408680790bde 0x2d41ee8037064e 0x17bc20540418092 0x904276804b10be))))))) (q (q (q (q (q (q (w 0x3c0d688510c36 0xc9c27d8041000e 0x1cec0614007806e 0xebc1d884ed073e) (w 0xdc19384fb000e 0x12c47b8012800f 0xe7408f831b10be 0xebc05e857709da)) (q (w 0x1c19384fb08c2 0xc6c1c38640801f 0x11841cf823f023e 0xe1c0554041864e) (w 0xf242f340498026 0x10442880ad0bc2 0xfcc02483fb006e 0xc9c003800f080a))) (q (q (w 0x10400e83528083 0xc9c003800f07e6 0x1241fe8350800f 0x21440db84ed047e) (w 0x13ec23080af0f56 0x3e193800708ba 0xcec21d83930075 0xc641a583510636)) (q (w 0xc9c003845d08c2 0xe3c3c0400f801e 0x13b415a401d8092 0x74007403b87fa) (w 0x3e003803b064e 0x7641583c302bd 0x10621e8781006e 0x1174230803b06aa)))) (q (q (q (w 0x1260078327000e 0x1241a484c10389 0xd543c08033007a 0x3c22e84610076) (w 0x102019c327000e 0xd5401983410096 0x1174230803b001e 0x245a019c327000e)) (q (w 0x12f400e83350406 0xcc2368443030e 0xec00783550f02 0x13ec230800708ba) (w 0x8fa003c037064e 0x1522007c39f073a 0x225c14b401d85ba 0x156448640338a56))) (q (q (w 0xb9c19387808077 0x1c34c81e3003e 0xcf200fc69903b2 0x1662020c2b901ae) (w 0xc3a024c86b057e 0xb42d5401f803e 0x1c2c03f402d8f8e 0x171c1d584d1099a)) (q (w 0xfb40e440598bfe 0xefc0f186f480bb 0xefc013405f8e06 0x1a92031c3a500c3) (w 0xfe427b809308be 0xba433a8083004e 0x188a02fc05f0786 0x2262b1862d02c2))))) (q (q (q (q (w 0x78c31787890ced 0xba421380630112 0xdc37a40898ac6 0x22431e8703077e) (w 0x117c138405f80be 0x158c174876304a2 0x22601b806302c2 0x74c24a829f0c19)) (q (w 0xb1406b811104a2 0x1e9421b81d7081e 0x9c40448315070a 0x158c17480370dce) (w 0x17e031816100be 0x17c31781e30355 0x18e232801e80bf 0x22602f83c3004d))) (q (q (w 0x158c35083270495 0xb8a045c08907f2 0xa94061409387b6 0xe7c111856904f6) (w 0xf6c46b809309d2 0xfe4045846106d2 0x158c02f80ed0112 0x10609e804080bf)) (q (w 0x169439781f50f8d 0x17d400f40898586 0x24e003862c8117 0x24a055c3cd003d) (w 0xa3c2914093877e 0x18541df8616815f 0x14b4019868c816b 0x10c35c40338cea)))) (q (q (q (w 0x28c02c40bd80be 0x30e44986a480b3 0x157c204837d086d 0x11ca065c68d0716) (w 0x217c44340ef8abe 0x22ec273851301de 0x32e2af84f50196 0x3be37381510f45)) (q (w 0x21143e9411187f2 0xcc39784930146 0xafc17b85af0812 0x191437381110cae) (w 0x1b1409083f9085e 0x157c2408703017a 0xce065813904fa 0x1cbc29f84930f21))) (q (q (w 0x4e413e82f70b5e 0x2f436282bf0196 0xcc45d85070e06 0x195a019c55f0902) (w 0x32c003803301de 0x7c23180c28067 0x1a3426f84e700e6 0x157c01983111062)) (q (w 0x1ce0e3801e8067 0x7b205ec24d03d9 0x7a061c4d909de 0x2fc0f440cb830e) (w 0x63c23840bf8152 0x446008833281df 0x1f0a08cc0a906e9 0xbbc22585b1099e)))))) (q (q (q (q (q (w 0xc1425f8442823f 0xb2c13a83170602 0x53c48a824d0316 0x30e11b81750186) (w 0x3bc061824d0231 0x135c27581ec8187 0x754420830281df 0x8d42ad818b059a)) (q (w 0x5d405e80e101de 0xb8403140e1846e 0x5d41c183210233 0x386070804d046e) (w 0x2f208cc1190a1d 0x58446680f90556 0x13208cc0c30232 0x8a433f41218782))) (q (q (w 0x1c942a084290c1a 0x142420a82c501ae 0x48438686590d76 0x30c02684b30072) (w 0x20c2061c0e10232 0x3bc06180250ac2 0x8d405e40258232 0x940b085650616)) (q (w 0x1092012c2370232 0x5415985110652 0x5840f086a101d6 0x562b2859f03f6) (w 0x5407981790041 0xba40318250802b 0x233401280f9002a 0x18a00ac1610ffa)))) (q (q (q (w 0x1c39240258222 0x6142534063802a 0x13400a80630e4a 0x18e1df804c802b) (w 0x5205ec2bd01b9 0x119401c40c3869a 0x5600a80c3003e 0x2941998463003d)) (q (w 0x11c00f403981da 0x941548582808f 0x2ec03182f10dd6 0x66a00ac039002a) (w 0x70c00f40258a12 0x18e01b87248073 0x2961e78367110d 0xbe205dc4630cb5))) (q (q (w 0x82a061c6b903c6 0x39c06d40e18726 0x39e2aa848081b7 0x1dda00ec5030039) (w 0x11a444040eb89ea 0x3ce230829a81df 0x149a088c1410521 0xa3c02c41198a12)) (q (w 0x48610f801e80b3 0x7a098c221003d 0x86400f41378302 0x53e112801e828b) (w 0x7a0afc227003d 0x86c00f4163837a 0x15602a801e82d3 0x7a02dc05b003d))))) (q (q (q (q (w 0x12c00f404f809e 0x5be0cf801e8097 0x7a0bac1a1003d 0x69400f4179834e) (w 0x60e0c1801e8303 0x7a0c2c189003d 0x68c00f405380a6 0x6260e0801e830f)) (q (w 0x7a0c5c1bf003d 0x6d40d7401f838a 0x6460da8190831f 0x9d20cac0370d85) (w 0x7fc0c74197800e 0xd2c0cb825a8337 0x65e008835106aa 0x1274008831908a9))) (q (q (w 0x14042eb831d04ea 0xf0c380419f8bae 0x68e02d801e8343 0x4ca0d2c05b0071) (w 0x65a085c10b0836 0x5a40ea4133830e 0xa1c46741a78262 0x614195802a8353)) (q (w 0x6b602d83428057 0x1cec1ae87810635 0xcb41d784ed073e 0x5ee1fb84fb02f6) (w 0x11d407e80e5032d 0x394023819681cb 0x6be141850c81fb 0x26e04d822f048d)))) (q (q (q (w 0x11620dac2b90935 0x1eda0dbc33502f2 0x76a0ddc43d030a 0x16c327406380c6) (w 0x6fe191825c837b 0x7060c9817d0315 0x6ce03981b30071 0x99413581eb003d)) (q (w 0x716065834e8387 0x17620e3c1850071 0x60431541c98a06 0x70e0e1803883a7) (w 0x1ca0ecc49d036d 0x5bc01881d5026e 0x4de0ba881e8063 0x1b0c02f80430d6d))) (q (q (w 0x121409884ca8087 0x1cf43eb847680bf 0x7520bac49d02df 0xc1c28c84ab0242) (w 0x6220edc54b0a9a 0x340cb40318062 0xe2c006c0170026 0x15140a782af100e)) (q (w 0x12242634013893a 0x107c00640178722 0xfac07041e18846 0x11120f3c437086a) (w 0x60e27a848d0306 0x11c0f4c04f032d 0x2a40b641eb8476 0xa6407e40a981be)))))))) (q (q (q (q (q (q (q (w 0x2dc09940df8466 0x140c054816d0766 0x57c02a8072816f 0x2a407880de80ab) (w 0x140c12681c5016e 0xc40f480728153 0x2cc153822d02d2 0xc6065824d017e)) (q (w 0x4840a2827902b9 0x1baa059c55d02ae 0x56417d40b785d6 0x16c3da80e481bf) (w 0xf7402c40e582b2 0x1aa40ac843105f6 0x22d40df8177063e 0x15641c9805b035a))) (q (q (w 0x1e8c1df80e70d9a 0x196c1df845f0dfe 0xc52073c67d0e4a 0x3c62a984090946) (w 0x16fc0d381630391 0xec20c825b0f06 0x156402f86130b8a 0x4e4127403b8726)) (q (w 0xef40d6865502ee 0x1adc31b81ab00b6 0x156407886f30076 0x117c37887250726) (w 0x39c36186eb0dce 0x5641e9403b8022 0x39e22f86fe80bf 0x1ca078c3bf0d4a)))) (q (q (q (w 0xf1c0d540fd82d2 0x48601d83bf009a 0x16c02f40b7816e 0x54405e873680bf) (w 0x4ce0908720817b 0x32c01c803d0365 0x2dc0998393035a 0xec054803b00b6)) (q (w 0x1c8a01dc12104da 0x18601d803d80c2 0x1c601d80710ef2 0x16c0b081770ea9) (w 0x156c392826d0153 0xee030803b00e2 0xd5a030c185005d 0x69400f81dd0c26))) (q (q (w 0x96a038c18100b6 0x96a05bc3ad08d6 0x244047832311de 0x4a407b819f088e) (w 0x5f413381590056 0x6a412182fb0132 0x8ac02d853b00fe 0x1b34143807105f2)) (q (w 0x1c8c21e8905016e 0x2d203fc0210076 0x6d417d81410cca 0x67a047c0210e3a) (w 0x54413381050da6 0xeac1ca88388123 0x1c9c1f280b5099a 0x1084048864509ca))))) (q (q (q (q (w 0x1bfc29d808f0cae 0x1c417c805b077e 0x241405b86cd050e 0xec19a8021087a) (w 0x28c06f80f6811f 0x23e02d808f0132 0x16ac15c81c70ca5 0x171c2d8808f0192)) (q (w 0x166c2d0877b0b4a 0x140422d833500fe 0x1c417c805b077e 0xec3918021087a) (w 0x4d41ca80348123 0x23c21081510686 0x1fdc06482b10cae 0x171c2d882c90f8e))) (q (q (w 0x166c2d0877b0b4a 0x2440c9817900fe 0x16c1df843d120a 0xec391807105f2) (w 0x19f41df87a30042 0x1aa40988016806b 0x115c2738547003a 0x156424e85010302)) (q (w 0xbec0b8812e802f 0x195c0a08689014a 0xb7c30b82b1083a 0x8340af85490a8e) (w 0x4ec0ba87d70986 0x156424e85010726 0x1c8c1df80170d72 0x19f4010803b006a)))) (q (q (q (w 0x140444a4017807a 0x7540b2819e803b 0xc340178137120a 0x10f400c80cb049a) (w 0xd60ec85010a76 0xefc00b804d0f45 0x1db43f081da802f 0x140421082d90542)) (q (w 0x1c4316403d8aba 0x5c01d80210c6e 0xeb4226800c80e3 0x1c942aa84a900ba) (w 0x106412d405d8076 0x1dc13380650866 0x18541ca8389008a 0x1040a081390c86))) (q (q (w 0x1c435b812b049e 0x16c01d86e70e4a 0x17437986370c5a 0xac3984065802e) (w 0x16c0d4809901ee 0x1cc40a440778de6 0x14cc208832b0562 0x41c30a84db042e)) (q (w 0x96c21980870a2e 0x1bcc378810f04ce 0x1fe32a81510842 0x12ec08582b10821) (w 0x44c0cf873104b6 0xd141ee81f90646 0x18541ca8087008a 0x241403f82fb09ca)))))) (q (q (q (q (q (w 0x15ec2d88601087a 0x10840a880770ef6 0x1bc429d80650caa 0xec39280710d6e) (w 0x1bcc31b862d00b6 0x31a022c01700ba 0xf423a80ff02ce 0x11436187850166)) (q (w 0x1c431b862d00b6 0x109c00b803b0042 0x69c0e8403d8e4a 0x10842a88745003a) (w 0x15642a2849d0a02 0x6b42fd8176803b 0x18b41c9805b0082 0x195403886370d6e))) (q (q (w 0x4c37386c3003a 0x84392803d0ab2 0xa52009c0170076 0x47c23c843d0196) (w 0xae402e86f3040e 0xbec32a813d01ae 0x18b402d805f017a 0xec17486e70c6e)) (q (w 0x1c435b87250026 0x54136401d802e 0x4c00b801d0d86 0x8401d8013006a) (w 0x11aa00bc4650027 0x5c24b401d887a 0x64200bc013039a 0x5bc2be403583ba)))) (q (q (q (w 0x196c1c98559093a 0x5c009802108c6 0x1b6c151819a807b 0x17605d8012808b) (w 0x151402280e10e8d 0x4c010805d093a 0x1c8c01e80170ab2 0xf614087168043)) (q (w 0x32022c2870f71 0x12742ac85450d2a 0x1bac35383310e4a 0x8400b801308c6) (w 0x5e03381908027 0x86029818500e5 0x26a02ec0d30591 0x1a400b406582fe))) (q (q (w 0xbba00bc3230b7e 0x1e9c4674067865e 0x111c0c6849080d3 0x14c01540718042) (w 0x1fe00881d48057 0x202043c011052d 0x4411840818022 0x24600880c0811f)) (q (w 0x97a008c0110061 0x18042d6801b01aa 0xa1c15c822b0f9a 0x942fe86808037) (w 0x20a401085cc804b 0x33c08082cf028a 0x862828181087a 0x13ca018c4d70771))))) (q (q (q (q (w 0xfa4290409b81c2 0x1aa052c5090f9a 0x70a035c48b091a 0x14140c0826b03d6) (w 0xae058802a8167 0x1c202cc3e500b1 0x1c6195818511ce 0x122054c5650151)) (q (w 0x180c3a84049827a 0x12c0cb40b185da 0x1894006404b80a6 0x16542c6805c80a7) (w 0x163202ec2590012 0x1a9438840b7805a 0x30602186f28177 0xf2041c0830e05))) (q (q (w 0x1afa01ec19907d2 0x124c34a40c38186 0x30606086e8818f 0x2de15d80b70f95) (w 0x34e0dd87cf032d 0x34a06ac1d30d6d 0x3ca06fc43d019e 0x100427b82930096)) (q (w 0x1bdc31b810d011e 0x2e2079c7010792 0x1c21e80df120a 0x26e062809a8173) (w 0x1bfa062c3c301e5 0x18c23280df8066 0x2ec15b80c50792 0xf0c06f40c58342)))) (q (q (q (w 0x3141e4845f011a 0x79c24381e0818b 0x31606281a081bf 0x37a079c0130de9) (w 0x1bdc381855d02a6 0x4c38140ff81e6 0x195c07f83a50203 0x181436240ff8d8a)) (q (w 0x4001805c820b 0x165416884d30b72 0x1cbc04482c10ade 0x11f425a83e10b4a) (w 0xa34034859b0af6 0x8ac284828f040a 0x34c1c6878080bb 0x19141fd812d064e))) (q (q (w 0x1be4062851d0c6e 0x174044c3c900c6 0x1ae202ec3c7018a 0x8637c86c50042) (w 0x3fc29d84b300ba 0xc066405d8792 0x5cc2c584d30736 0x119c2ef85dd0b7a)) (q (w 0x166c2bd83e10b4a 0x1424147820500d2 0x41432240038456 0x1a61e480630c6e) (w 0x336362800b0d71 0x17412880690006 0x3fc06283c700c6 0x41c00640038792))))))) (q (q (q (q (q (q (w 0x1d9c45e8031001e 0x224128400f87f6 0xe001809f00d2 0x9441e380070dcd) (w 0xe1e1800308be 0xe00183c30df5 0x17042dc800100c9 0x15bc2ca82d10b0e)) (q (w 0x1fe41e3811b007a 0x105c3bd87290c1a 0x3442d385ad0826 0x8ac16285c90b52) (w 0x14ec01040018a12 0xf2406280010966 0x1e6a000c6cf0006 0x124c1c986c5029e))) (q (q (w 0x16b4306875100c6 0x1bda010c2c50b92 0x861288021019a 0xc1e480c50002) (w 0x422f80208003 0x600183c9018a 0x1474079817b0259 0xf2406283c70dee)) (q (w 0xf0c37d80010106 0xe0a5800e8003 0x1ca420984170149 0xafc2d8846900ce) (w 0xa1c09f82f30232 0x3e284809f0142 0x2640aa80030cad 0x284367800f0dce)))) (q (q (q (w 0x3141e480010786 0x191431f80f2801f 0x28404c83c3001e 0xf0c1e486f7013e) (w 0x1ca436780a4801f 0x11a42098417078e 0xbcc08c819d0b62 0x9bc0294021850e)) (q (w 0x22f402585670726 0xc0a580ad01be 0x1b9c322865707f6 0x8429d82e90a3a) (w 0xf743d44003878e 0xa1c2b8817d011e 0x3c1e180c50002 0xf2400181150a12))) (q (q (w 0x314000800f0786 0xc00380e68007 0xf0c1e386e70786 0x182a001c3c900c6) (w 0x10f4047832709f6 0xf2437b80c50a3a 0x1c37f85350786 0x1872010c1150786)) (q (w 0x8600180210026 0x4fc0da80b90d71 0x1c0c143809b0cae 0x40400386ff0a6a) (w 0xc37b80210c8a 0xf2400083c3001e 0x1c08e4001818a 0x9c36240018002))))) (q (q (q (q (w 0xf0c00083248007 0x1ca402880ee8003 0xf7c1d484170ef6 0x1dcc03385b106b6) (w 0xafc28482f70fb6 0x86000862e801f 0x23a018c0010126 0x3841fb878101a6)) (q (w 0xc9c1ed84fb0e5a 0x840d581e3087a 0x18c431980310002 0x841e080010062) (w 0x4018878a8043 0xa445a40018042 0x70c03186ff0b3a 0x14140c0805b034a))) (q (q (w 0x7a010c6f90002 0x53402d801303fa 0x22c0e9837900c6 0x12cc37c80010302) (w 0xcc380401f8042 0x6c329402180c6 0x5641d4801b81ee 0x72c3228245022e)) (q (w 0x65c15d8727010a 0xc1158509050e 0x8438182ff0be6 0x1b9c03186ff0d72) (w 0x3d401b805b0026 0xb02014c00101da 0x64c0f784570926 0x1be400f80288063)))) (q (q (q (w 0x564015801a8053 0x191404c83a9013a 0x3d428e80250362 0x1b9c02d84b301da) (w 0xdc00981df0006 0xb0405b401b8002 0x169439782110972 0xa142cd8213024e)) (q (w 0xc2012c5370146 0x16c43e5802d035e 0x166c3bd85a50e5e 0x1b52015c2bb0966) (w 0xcd42898197012a 0x4c00084d5001a 0xcc41c28342805b 0xce4294815a8063))) (q (q (w 0x3ac2fc802f00d6 0x45c0be81250246 0x56427a822b0be2 0xb201ec4010002) (w 0x25401e827d0046 0x10f4259802b09aa 0x77c00186b90df6 0x56427a80370026)) (q (w 0x3428984010002 0x82401f4023803a 0x29c0cb8335036e 0x64c06486d301f2) (w 0x402d87cb0512 0xe54404806c8057 0x83405a802f0316 0x17c403d811102fa)))))) (q (q (q (q (q (w 0xc013805b0d72 0x7427a801303be 0xdc0eb843d0306 0x42409240278002) (w 0x11040c5402d814e 0x5e40db891703fa 0xbc0308196805f 0x9c13e83f5005a)) (q (w 0x169c2d2877b0b5e 0x8c27181070056 0x1004018800d0a26 0x74012864502b2) (w 0x77c00d870109ea 0x16c00986e70006 0x1bec03186b9006e 0xa400084b3003e))) (q (q (w 0x3740de401b8df2 0x7e01b8000803b 0x405985f300f9 0x8c0fe81a28047) (w 0x3540c0808b06f2 0x8e009800105f2 0x54417d80410ca9 0x961df800102b2)) (q (w 0x1cc40d4809901f1 0x157c36686870396 0x16c2f9875502ee 0x9400986f50576) (w 0x18c00f83bf0046 0x1da013c01b0002 0xaec36686870396 0x8c01280130dea)))) (q (q (q (w 0x18c013801f077e 0x362014c0010036 0xba015c5a50e5e 0x5e40db833506fe) (w 0xbec0be83a30bf2 0xac2cd88ed0eca 0x1bd407c80990426 0x8c012822b0dda)) (q (w 0x16c1df80270de2 0x4c014800100c6 0xe8a015c01b003e 0x5f417d803902f2) (w 0x404c87a111da 0x169c3bd82bb0456 0x4c37a80c90512 0x65c13e87c8805f))) (q (q (w 0x124c25c81b711d2 0x1042a182fb11e6 0xbc0308731082a 0x16942d685af0c1a) (w 0x13d401580c90512 0x1bd415d805b0052 0x1bc401180250026 0x18c1df801f004e)) (q (w 0x72013c01b0002 0x195402d80a900e2 0x1e1433e801d8d0e 0x8c01380430182) (w 0xefc00f80130dea 0x6e00d800100c6 0x400d80370cb5 0x7c227858f0037))))) (q (q (q (q (w 0x7c01d81028047 0x114c3de40278046 0x166c2d2872f0f62 0x1cc407c80990352) (w 0x1bc37888b50656 0x19f41158687004a 0x6c03182f9077e 0x16c00f85090782)) (q (w 0x6b200dc0270002 0x157c1c988b50e56 0x234012845f0de2 0xefc061867d0782) (w 0x8c00d86cd0176 0x6e000805b003e 0xbe40b083bf0039 0x428e83c100c6))) (q (q (w 0x6c1748027003e 0xefc1e080c0803b 0x7c00d82e9003a 0xbec02486548037) (w 0xa1c02d80e501c6 0xf0403183bf0cfa 0x9c000801b003e 0x17cc03e80fa803b)) (q (w 0x117c3f686b30132 0xa1415f813d082a 0x39407182fb03ae 0x19f41e0808d00b6) (w 0x7436680bb077e 0x400d801f0046 0x8c1ac401d804e 0x117c0054025803e)))) (q (q (q (w 0x18c012801d0036 0x7043d7401b8782 0xa1c1158509008a 0x103c2288608803b) (w 0xea41d3843305ca 0x16c1c9801d07ba 0x1bdc37f820d02b2 0xa1c15d806f02d6)) (q (w 0x407680f5000a 0x1c9c322822b0df2 0x8c01d87030a12 0x1600d801f0dce) (w 0x1b9c00280030e45 0x1dca002c01f0036 0xbec32b83e5027a 0x1bdc02d80e501c6))) (q (q (w 0x1c0c3738287078a 0x1ae4011801f0076 0x15c000801b000a 0x3c2002c01b003e) (w 0x1b9c01187250066 0x7c00286cd0036 0x6e01086fe800b 0x103c12d80c70e99)) (q (w 0x42e181fb1156 0x762b2801303be 0xe4c455827f04b5 0x862b280010b86) (w 0x163a011c41b04b5 0xd42c44025803e 0x6c35985f3087e 0x1b3405d802500c6))))))))) (q (q (q (q (q (q (w 0x1423184650002 0xe3c00b401b803e 0x1ca405740178906 0x1d8c30382fb07ba) (w 0x159432a801d0042 0x19f41df868702c2 0x14240a1800304a2 0x9403182f903be)) (q (w 0x118c23280010036 0xe00f8013000a 0x191405a80a70f59 0x3c09c813d0282) (w 0x4c0ef80ed01ea 0x6c005867d050e 0x17cc0cb859d0dce 0x10f406784650dfe))) (q (q (w 0x94031865b0006 0x14231801f0002 0x136c1868886801f 0x224c05380db012e) (w 0x17cc0cb859d0a0a 0x10f406784650dfe 0x94031865b0006 0x14231801f0002)) (q (w 0x2d2007c00f0cae 0x16c418f81f10dbe 0x3c17d856d00b2 0x19f400d86ff0dce) (w 0x401280630016 0x7c00284650006 0x25c00b825a801f 0x141444983a30b2e)))) (q (q (q (w 0x1bc42f9819700fa 0x33c232800f077e 0x18c32d8003087a 0x118c00f8001004a) (w 0x7941b54017800a 0x16fc39481910a46 0x96c2d884830646 0x142405a807503e2)) (q (w 0x1f428288930726 0x33c37885f3032e 0x544231865b087a 0x5c17d80490caa) (w 0x19f4143801303be 0x1423280030016 0x7c00783bf0036 0x1efc000802500c6))) (q (q (w 0x5c17d80490caa 0xefc37885f300fa 0x2c33e8287001e 0x6c012806303be) (w 0x4c00284650002 0xdca000c003003e 0x18ba001c00104a6 0x242002c001009a)) (q (w 0x419383db01c2 0x1752003c079000e 0x61c0c480390102 0x65c02781b28017) (w 0x11c07e8086801f 0x10fc270800f053a 0x4065824d017e 0xf241e080048027))))) (q (q (q (q (w 0x18b42318010802f 0xf2a00dc001000e 0x200403385cf0776 0xf841f381470b26) (w 0x2c416d86150932 0xe4106815f0326 0x11c284820700e6 0x4c05f800f01d2)) (q (w 0x1bb4004824d0196 0x1b0c07982bb089e 0x6c321862d002a 0x118c0008007002e) (w 0x51c02a86148013 0x81c23c85090fb6 0x4422280e90c86 0x1b0c12680cb0026))) (q (q (w 0x1c079862d002a 0x12843c8400f8002 0x3a42af800300fe 0xb2001c0010032) (w 0x1924474825b04fa 0x460ac81930372 0x1f6432a88bd0045 0x18342db85ad0022)) (q (w 0x10cc0cb840f0a82 0xe4c17f830d0dce 0x1b0c15d824d0be6 0x5640798509002a) (w 0x1bac00080070dd2 0x4600380170de2 0x7dc1c0842d0991 0xcc4324818f0402)))) (q (q (q (w 0x3424f838b05fe 0x1ba400883ff07de 0x1c37886eb002e 0x3420688bc8023) (w 0x1cc40a881cf00ea 0xbc40cb80490caa 0x17cc17f830d0dce 0x14740088643040e)) (q (w 0x1bac21e800f0006 0x1b0c07980090576 0x18b437886e9002a 0x400b8007049a) (w 0x2600082d48007 0x32a006c00105e1 0x400a400f8002 0x4e00080aa8023))) (q (q (w 0x17a00ac0010389 0x405e40198002 0x6e1df80048003 0x1c31b40038006) (w 0xbe2001c003003b 0x18a001c003000e 0x11940014017802e 0x18b40088194803f)) (q (w 0x4f44004011800e 0x1954106819301ae 0xbec00080730072 0x4400c805b0576) (w 0x1c373800f0356 0x12000c0070c6e 0x12cc00083bf078e 0x600f80170006)))))) (q (q (w 0x1400383c701e5 0x407983bf0002 0x600382f9000e 0x1c316800b0019) (w 0x400a8013001e 0x1bac231801d0036 0x600380010012 0xe00280070649)) (w 0x183bf0001 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h44 h52 h60 h64 h92 h100 h107 h114 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u44 Z3060 44) 52) 60)
  have u58 := (R u60 (R u52 (R u44 Z3066 44) 52) 60)
  have u28 := (R u60 (R u52 (R u44 Z3072 44) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2609681 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1167 85),Z2371,Z3879⟩,⟨Z404,Z1507,(R u114 Z2790 114),Z4009⟩,⟨Z621,(R Z1653 u92 92),(R u121 Z3036 121),(R Z4131 u107 107)⟩,⟨Z920,Z2009,Z3437,Z920⟩⟩,⟨⟨(R u65 Z65 65),Z1221,Z2418,Z3922⟩,⟨Z475,Z1540,Z2839,Z4032⟩,⟨Z713,(R u100 Z1749 100),(R (R Z3180 u58 58) u64 64),Z713⟩,⟨Z969,(R u121 Z2109 121),Z3569,Z969⟩⟩,⟨⟨Z141,Z1288,(R u114 Z2586 114),Z3947⟩,⟨Z505,Z1566,Z2901,Z4065⟩,⟨Z785,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z3234 u59 59) u64 64),Z785⟩,⟨(R (R Z1037 u92 92) u116 116),(R u60 (R u44 Z2229 44) 60),Z3670,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z261,(R (R Z1365 u28 28) u59 59),(R u52 Z2654 52),Z3983⟩,⟨Z543,Z1597,(R u121 Z2936 121),Z4100⟩,⟨Z822,(R u101 Z1934 101),Z3305,Z822⟩,⟨(R u85 Z1106 85),Z2339,Z3797,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2375,Z3883⟩,⟨(R u65 Z434 65),Z1515,Z2795,Z4015⟩,⟨Z651,(R Z1657 u92 92),(R u57 Z3106 57),Z4137⟩,⟨(R u114 Z925 114),(R u100 Z2044 100),Z3495,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,Z2439,Z3926⟩,⟨Z488,Z1544,Z2849,Z4039⟩,⟨Z723,(R u100 Z1753 100),Z3199,Z723⟩,⟨Z979,(R u44 Z2130 44),Z3575,Z979⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1314 u28 28) u58 58),(R (R u114 Z2591 114) u116 116),Z3961⟩,⟨Z512,Z1580,(R Z2910 u116 116),Z4075⟩,⟨Z804,(R u101 Z1889 101),Z3259,Z804⟩,⟨(R u21 Z1044 21),(R u60 (R u44 Z2242 44) 60),Z3719,(R u21 Z1044 21)⟩⟩,⟨⟨Z293,(R Z1390 u92 92),(R u37 (R u21 Z2710 21) 37),Z3990⟩,⟨(R Z560 u107 107),Z1606,(R u121 Z2940 121),Z4115⟩,⟨Z827,(R u101 Z1941 101),Z3321,Z827⟩,⟨(R u85 Z1110 85),Z2351,Z3833,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1191,Z2392,Z3898⟩,⟨(R u65 Z447 65),Z1527,Z2803,Z4019⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),Z4152⟩,⟨Z930,Z2051,Z3510,Z930⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),(R Z2482 u108 108),Z3931⟩,⟨Z496,Z1553,Z2858,Z4046⟩,⟨Z772,(R u100 Z1797 100),Z3206,Z772⟩,⟨Z985,(R Z2165 u108 108),Z3615,Z985⟩⟩,⟨⟨(R u100 Z182 100),(R Z1337 u92 92),(R u52 Z2598 52),Z3967⟩,⟨Z518,Z1585,(R u57 Z2928 57),(R Z4084 u107 107)⟩,⟨Z810,(R u101 Z1894 101),Z3263,Z810⟩,⟨(R u85 Z1064 85),(R u101 Z2311 101),Z3742,(R u85 Z1064 85)⟩⟩,⟨⟨Z344,(R u85 Z1475 85),(R u101 (R u85 Z2736 85) 101),Z3996⟩,⟨Z592,(R Z1630 u64 64),(R u121 Z2944 121),Z4120⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),Z3327,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1133 21),Z2361,Z3861,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1213,Z2411,Z3918⟩,⟨Z459,Z1533,Z2823,(R Z4024 u107 107)⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),(R u121 Z3144 121),Z4163⟩,⟨Z956,Z2061,Z3525,Z956⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),(R Z2487 u108 108),Z3936⟩,⟨Z500,Z1559,(R u52 Z2866 52),(R Z4055 u107 107)⟩,⟨Z777,(R u100 Z1845 100),Z3210,Z777⟩,⟨(R u52 Z996 52),(R Z2169 u108 108),Z3620,(R u52 Z996 52)⟩⟩,⟨⟨(R u100 Z186 100),Z1341,(R Z2643 u116 116),Z3972⟩,⟨Z532,Z1589,(R u121 Z2932 121),Z4092⟩,⟨Z816,(R u101 (R Z1904 u69 69) 101),Z3298,Z816⟩,⟨(R u21 Z1080 21),(R u101 Z2322 101),Z3767,(R u21 Z1080 21)⟩⟩,⟨⟨Z399,(R u85 Z1488 85),Z2753,Z4000⟩,⟨(R (R Z614 u92 92) u108 108),Z1635,(R u121 Z2979 121),(R Z4126 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),Z3337,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1157 85),Z2367,Z3874,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),Z2372,Z3880⟩,⟨Z405,Z1511,(R u114 Z2791 114),Z4010⟩,⟨Z622,(R Z1654 u92 92),(R u121 Z3038 121),(R Z4132 u107 107)⟩,⟨(R u114 Z922 114),Z2011,Z3456,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z66 65),Z1223,Z2424,Z3923⟩,⟨Z478,Z1541,Z2840,Z4033⟩,⟨Z719,(R u114 (R u100 Z1750 100) 114),(R (R Z3181 u58 58) u64 64),Z719⟩,⟨Z970,(R Z2112 u107 107),Z3570,Z970⟩⟩,⟨⟨Z158,(R (R Z1310 u28 28) u58 58),(R (R u114 Z2588 114) u116 116),Z3950⟩,⟨Z506,Z1571,(R Z2906 u116 116),Z4068⟩,⟨Z787,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z3236 u59 59) u64 64),Z787⟩,⟨(R (R Z1039 u92 92) u116 116),(R u60 (R u44 Z2233 44) 60),Z3701,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z262,(R (R Z1366 u28 28) u59 59),(R u60 (R u52 Z2656 52) 60),Z3984⟩,⟨Z544,Z1599,(R u121 Z2937 121),Z4101⟩,⟨Z823,(R u101 Z1936 101),Z3306,Z823⟩,⟨(R u85 Z1107 85),Z2341,Z3816,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1180,Z2379,Z3885⟩,⟨(R u65 Z437 65),Z1516,(R u114 Z2796 114),Z4016⟩,⟨Z657,(R Z1658 u92 92),(R u57 Z3111 57),Z4139⟩,⟨(R u114 Z927 114),Z2045,Z3498,(R u114 Z927 114)⟩⟩,⟨⟨Z87,(R u57 Z1239 57),(R Z2459 u64 64),Z3927⟩,⟨Z489,Z1547,Z2850,(R Z4040 u107 107)⟩,⟨Z724,(R u114 (R u100 Z1754 100) 114),Z3200,Z724⟩,⟨Z980,(R Z2142 u58 58),Z3578,Z980⟩⟩,⟨⟨(R u100 Z177 100),Z1331,(R u114 Z2592 114),Z3962⟩,⟨Z513,Z1582,(R Z2911 u116 116),Z4081⟩,⟨Z807,(R u101 Z1890 101),Z3260,Z807⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 (R Z2245 u36 36) 44),Z3722,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1391 u92 92),(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨(R Z564 u107 107),(R Z1627 u28 28),(R u121 Z2941 121),Z4117⟩,⟨Z830,Z1957,Z3322,Z830⟩,⟨(R u85 Z1111 85),Z2356,Z3835,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1197,Z2398,Z3904⟩,⟨(R u65 Z449 65),Z1529,Z2806,Z4020⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1677 1) 37),(R u121 Z3137 121),Z4153⟩,⟨Z936,(R u100 Z2054 100),Z3519,Z936⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1265 121),(R Z2483 u108 108),Z3933⟩,⟨Z497,Z1554,Z2859,Z4048⟩,⟨Z773,(R u100 Z1798 100),Z3207,Z773⟩,⟨Z988,(R Z2166 u108 108),Z3616,Z988⟩⟩,⟨⟨(R u100 Z183 100),(R Z1338 u92 92),(R u52 Z2601 52),Z3968⟩,⟨Z520,Z1586,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4085⟩,⟨Z813,(R u101 Z1895 101),Z3292,Z813⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3756,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z348 u69 69),(R u85 Z1481 85),(R u101 (R u85 Z2742 85) 101),(R Z3997 u107 107)⟩,⟨Z593,(R (R Z1631 u28 28) u64 64),(R u121 Z2945 121),Z4122⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),Z3328,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1140 21),Z2362,Z3866,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1215,Z2412,Z3919⟩,⟨Z462,Z1537,Z2829,Z4025⟩,⟨Z698,(R u101 (R u65 Z1703 65) 101),(R u121 Z3150 121),Z4164⟩,⟨Z959,Z2086,Z3563,Z959⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),(R Z2511 u50 50),Z3938⟩,⟨Z501,Z1560,(R u52 Z2872 52),Z4056⟩,⟨Z779,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3211,Z779⟩,⟨(R Z1010 u28 28),(R u44 Z2177 44),Z3661,(R Z1010 u28 28)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1362 u28 28),(R Z2644 u116 116),Z3977⟩,⟨Z534,Z1591,(R u121 Z2933 121),Z4095⟩,⟨Z818,(R u37 Z1913 37),Z3299,Z818⟩,⟨(R u21 Z1083 21),Z2325,Z3774,(R u21 Z1083 21)⟩⟩,⟨⟨Z401,(R u85 Z1490 85),Z2767,Z4003⟩,⟨(R (R Z615 u92 92) u108 108),Z1640,(R u121 (R u114 Z2980 114) 121),(R Z4127 u107 107)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),Z3339,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1158 85),Z2368,Z3875,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1169 85),Z2373,Z3881⟩,⟨Z406,Z1512,(R u114 Z2792 114),Z4013⟩,⟨Z645,(R Z1655 u92 92),(R u121 Z3040 121),Z4134⟩,⟨Z923,(R u100 Z2042 100),Z3458,Z923⟩⟩,⟨⟨(R u65 Z69 65),Z1226,(R Z2434 u107 107),Z3924⟩,⟨Z479,Z1542,Z2841,Z4036⟩,⟨Z720,(R u100 Z1751 100),(R (R Z3184 u58 58) u64 64),Z720⟩,⟨Z971,Z2117,Z3572,Z971⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1311 u28 28) u58 58),(R (R u114 Z2589 114) u116 116),(R Z3951 u107 107)⟩,⟨Z507,Z1572,(R Z2907 u116 116),(R Z4069 u107 107)⟩,⟨Z788,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3252,Z788⟩,⟨(R (R Z1040 u92 92) u116 116),(R u60 (R u44 Z2235 44) 60),Z3703,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z288,(R Z1388 u92 92),(R u60 (R u52 Z2665 52) 60),Z3985⟩,⟨Z546,Z1601,(R u121 Z2938 121),Z4102⟩,⟨Z824,(R u101 Z1937 101),Z3310,Z824⟩,⟨(R u85 Z1108 85),Z2348,Z3820,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,Z2380,Z3886⟩,⟨(R u65 Z441 65),Z1518,(R u114 Z2797 114),Z4017⟩,⟨(R Z665 u69 69),Z1659,(R u57 Z3112 57),Z4140⟩,⟨(R u114 Z928 114),(R u100 Z2048 100),Z3500,(R u114 Z928 114)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),Z2464,Z3929⟩,⟨Z492,Z1548,Z2853,Z4041⟩,⟨Z751,(R u114 Z1755 114),Z3204,Z751⟩,⟨Z982,Z2152,Z3579,Z982⟩⟩,⟨⟨Z178,(R Z1335 u92 92),(R (R u114 Z2593 114) u116 116),Z3963⟩,⟨Z515,Z1583,(R u57 Z2924 57),Z4082⟩,⟨Z808,(R u101 Z1891 101),Z3261,Z808⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3724,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1392 u92 92),(R u37 (R u21 Z2719 21) 37),Z3992⟩,⟨Z565,(R (R Z1628 u28 28) u64 64),(R u121 Z2942 121),Z4118⟩,⟨(R u21 (R u1 Z836 1) 21),Z1958,Z3323,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),Z2358,Z3841,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1199,Z2401,Z3907⟩,⟨(R u65 Z450 65),Z1530,Z2811,Z4021⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R u121 Z3138 121),Z4155⟩,⟨Z941,(R u100 Z2055 100),Z3521,Z941⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),(R Z2484 u108 108),Z3934⟩,⟨Z498,Z1556,(R u52 Z2860 52),Z4051⟩,⟨Z775,(R u100 Z1801 100),Z3208,Z775⟩,⟨Z989,(R Z2167 u108 108),Z3618,Z989⟩⟩,⟨⟨Z184,Z1339,(R Z2641 u116 116),Z3970⟩,⟨Z529,Z1587,(R u121 Z2930 121),Z4086⟩,⟨Z814,(R u101 Z1898 101),Z3293,Z814⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2317 101),Z3762,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1482 85),(R u101 (R u85 Z2745 85) 101),(R Z3998 u107 107)⟩,⟨Z602,(R (R Z1632 u28 28) u64 64),(R u121 (R u114 Z2977 114) 121),Z4123⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3331,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1142 21),Z2365,Z3868,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1217,Z2416,Z3920⟩,⟨Z469,Z1538,Z2837,Z4027⟩,⟨Z700,(R u101 (R u65 Z1704 65) 101),Z3158,Z700⟩,⟨Z967,(R u121 Z2096 121),Z3564,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),(R u121 (R u114 Z2516 114) 121),Z3939⟩,⟨Z503,Z1561,Z2888,Z4061⟩,⟨Z780,(R (R u100 Z1866 100) u108 108),(R (R Z3232 u59 59) u64 64),Z780⟩,⟨Z1016,(R Z2196 u59 59),Z3663,Z1016⟩⟩,⟨⟨Z188,(R (R Z1363 u28 28) u59 59),(R Z2645 u116 116),Z3981⟩,⟨Z539,Z1592,(R u121 Z2934 121),Z4096⟩,⟨Z819,(R u101 Z1932 101),Z3300,Z819⟩,⟨(R u85 Z1103 85),Z2329,Z3793,(R u85 Z1103 85)⟩⟩,⟨⟨Z402,Z1500,Z2768,Z4006⟩,⟨(R (R Z616 u92 92) u108 108),Z1646,(R u121 (R u114 Z2981 114) 121),(R Z4128 u107 107)⟩,⟨Z883,(R u101 Z1998 101),Z3341,Z883⟩,⟨(R u85 Z1159 85),Z2369,Z3876,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2374,Z3882⟩,⟨(R u1 Z408 1),Z1513,Z2793,Z4014⟩,⟨Z648,Z1656,Z3105,Z4136⟩,⟨(R u114 Z924 114),(R u100 Z2043 100),Z3491,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1227,Z2435,Z3925⟩,⟨Z486,Z1543,Z2842,Z4037⟩,⟨Z721,(R u114 (R u100 Z1752 100) 114),Z3198,Z721⟩,⟨Z972,(R u44 Z2118 44),Z3574,Z972⟩⟩,⟨⟨Z175,(R (R Z1312 u28 28) u58 58),(R (R u114 Z2590 114) u116 116),Z3952⟩,⟨Z510,Z1573,Z2909,Z4070⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),Z3258,Z791⟩,⟨(R (R Z1041 u92 92) u116 116),(R u60 (R u44 Z2239 44) 60),Z3713,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z291,(R Z1389 u92 92),(R u52 (R (R Z2670 u36 36) u50 50) 52),Z3987⟩,⟨Z550,Z1603,(R u121 Z2939 121),(R Z4114 u107 107)⟩,⟨Z825,(R u101 Z1939 101),(R Z3312 u124 124),Z825⟩,⟨(R u85 Z1109 85),Z2349,Z3823,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1190,Z2382,Z3895⟩,⟨(R u65 Z443 65),Z1519,(R u114 Z2798 114),Z4018⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z4150⟩,⟨(R u114 Z929 114),(R u100 Z2049 100),Z3505,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),Z2476,(R Z3930 u107 107)⟩,⟨Z495,Z1550,Z2856,Z4043⟩,⟨Z757,(R u114 Z1758 114),Z3205,Z757⟩,⟨Z983,(R Z2164 u108 108),Z3614,Z983⟩⟩,⟨⟨Z181,(R Z1336 u92 92),Z2594,Z3966⟩,⟨Z517,Z1584,(R u57 Z2925 57),(R Z4083 u107 107)⟩,⟨Z809,(R u101 Z1892 101),Z3262,Z809⟩,⟨(R u85 Z1062 85),(R u101 Z2304 101),Z3726,(R u85 Z1062 85)⟩⟩,⟨⟨Z335,Z1393,(R u37 (R u21 Z2720 21) 37),Z3995⟩,⟨(R Z586 u28 28),(R (R Z1629 u28 28) u64 64),(R u121 Z2943 121),Z4119⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),Z3325,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1129,Z2359,Z3854,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,Z2402,(R Z3908 u107 107)⟩,⟨Z455,Z1532,Z2815,Z4023⟩,⟨Z694,(R u101 (R u65 Z1692 65) 101),(R u121 Z3143 121),Z4158⟩,⟨Z945,(R u100 Z2056 100),Z3524,Z945⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R Z2486 u108 108),Z3935⟩,⟨Z499,Z1557,Z2863,Z4054⟩,⟨Z776,(R Z1817 u107 107),Z3209,Z776⟩,⟨Z990,Z2168,Z3619,Z990⟩⟩,⟨⟨(R u100 Z185 100),(R Z1340 u92 92),(R Z2642 u116 116),(R Z3971 u107 107)⟩,⟨Z531,Z1588,(R u121 Z2931 121),Z4089⟩,⟨Z815,(R u101 Z1901 101),Z3294,Z815⟩,⟨(R u21 Z1077 21),(R u101 Z2320 101),Z3763,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1487 85),(R u101 (R u85 Z2746 85) 101),Z3999⟩,⟨(R Z613 u108 108),Z1634,(R u121 Z2978 121),(R Z4124 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),Z3333,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1156 85),Z2366,Z3873,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1219,Z2417,Z3921⟩,⟨Z471,Z1539,Z2838,Z4030⟩,⟨Z704,Z1712,(R (R Z3179 u58 58) u64 64),Z704⟩,⟨Z968,(R u121 Z2100 121),Z3566,Z968⟩⟩,⟨⟨Z139,Z1282,(R u114 Z2574 114),Z3941⟩,⟨Z504,Z1563,Z2900,Z4063⟩,⟨Z783,(R (R u100 Z1867 100) u116 116),(R (R Z3233 u59 59) u64 64),Z783⟩,⟨(R Z1036 u92 92),(R u60 (R u44 Z2226 44) 60),Z3668,(R Z1036 u92 92)⟩⟩,⟨⟨Z258,(R (R Z1364 u28 28) u59 59),(R u60 (R u52 Z2652 52) 60),Z3982⟩,⟨Z541,Z1595,(R u121 Z2935 121),Z4099⟩,⟨Z821,(R u101 Z1933 101),Z3304,Z821⟩,⟨(R u85 Z1104 85),Z2335,Z3794,(R u85 Z1104 85)⟩⟩,⟨⟨Z403,Z1504,(R Z2776 u50 50),Z4008⟩,⟨(R (R Z617 u92 92) u108 108),Z1647,(R u121 Z2982 121),(R Z4129 u107 107)⟩,⟨(R Z906 u50 50),(R u101 Z2000 101),Z3427,(R Z906 u50 50)⟩,⟨(R u85 Z1166 85),Z2370,Z3878,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
