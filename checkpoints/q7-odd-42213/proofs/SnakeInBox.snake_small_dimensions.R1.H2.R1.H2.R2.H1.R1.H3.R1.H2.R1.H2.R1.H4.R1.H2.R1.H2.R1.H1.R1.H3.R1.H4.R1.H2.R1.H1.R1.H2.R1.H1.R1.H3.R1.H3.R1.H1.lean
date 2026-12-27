import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2677564 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 55531042054213) (lf 12986944728738332016672)) (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121808009) (lf 1679555) (lf 16712016101)) (node (node (lf 86321931657363) (lf 98966515908636) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 51133398294557) (lf 141304224555201))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 811043) (lf 138553766936676) (lf 811043) (lf 811043)) (lf 8412670170696942895236) (lf 15504023779)) (node (node (lf 17043571204103) (lf 3416479) (lf 17043571204103) (lf 17043571204103)) (lf 1532079) (lf 14027432133) (lf 1958123)) (node (node (lf 6641530511650192507012) (lf 105563719991326) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 102762974708232082422267924) (lf 8389566549)) (node (node (lf 88521223397525) (lf 16644472884) (lf 88521223397525) (lf 88521223397525)) (lf 103915996946589) (lf 121510733455517) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3424599) (lf 4764917767) (lf 4764917767)) (lf 125905424130181) (lf 118210990497927) (lf 1062975421309026468)) (node (node (lf 82209907429036952849072136) (lf 98965710602256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11611185293) (lf 7449731143) (lf 1957999)) (node (node (lf 87421443301523) (lf 12886237248) (lf 87421443301523) (lf 87421443301523)) (lf 417831) (lf 135804653068487) (lf 8389615707)) (node (node (lf 105014032031895) (lf 14227767363) (lf 105014032031895) (lf 105014032031895)) (lf 106115691307167) (lf 9298154428528259072156) (lf 3326235))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774343) (lf 99135754527527676485877768) (lf 1908841)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (lf 11879702671) (lf 53331750363153) (lf 17248886993)) (node (node (lf 88520954912905) (lf 1925155) (lf 88520954912905) (lf 88520954912905)) (lf 4362412057) (lf 53332287332377) (lf 139104127525053)) (node (node (lf 53328528777233) (lf 117661166649416) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231151792) (lf 123710025195735) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 15772336214) (lf 123708011454621) (lf 123708011454621)) (lf 55531042021381) (lf 123709890896033)) (node (node (lf 15944059559941) (lf 3342703) (lf 15944059559941) (lf 15944059559941)) (lf 1044931881915957412) (lf 1794255) (lf 136904835899561)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (lf 12953460909) (lf 5704933395) (lf 2056439)) (node (node (lf 120409073901723) (lf 138549740404776) (lf 120409073901723) (lf 120409073901723)) (lf 95507501207548606221221916) (lf 53332555767837) (lf 17248821441))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (node (lf 1859747) (lf 2031723) (lf 1859747) (lf 1859747)) (lf 56630151028807) (lf 59930430971973)) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (lf 1053944579064430754) (lf 14832738501) (lf 68726792429645)) (node (node (lf 1677910035) (lf 117658348077086) (lf 1677910035) (lf 1677910035)) (lf 29140480991253) (lf 120960574963908) (lf 7852433461)) (node (node (lf 121508719730829) (lf 109964048269376) (lf 121508719730829) (lf 121508719730829)) (lf 9298010295745849426076) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (lf 6641602578041397330052) (lf 127008023044231) (lf 61029942616103)) (node (node (lf 6493974569610265067656) (lf 116557896908816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 16040730831) (lf 16040911055)) (node (node (lf 118207768879239) (lf 13422362659) (lf 118207768879239) (lf 118207768879239)) (lf 4228276263) (lf 999917328870719638) (lf 16980599003)) (node (node (lf 8191210140627843072142) (lf 15033172035) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1581121) (lf 6510338139) (lf 3522845))) (node (node (node (lf 92919001325703) (lf 3424613) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 114912455614601) (lf 57731139051561)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 12819226767) (lf 114912858284177) (lf 1153052362330144976)) (node (node (lf 84122707067016) (lf 2031779) (lf 84122707067016) (lf 84122707067016)) (lf 94905178124558541550665754) (lf 8255135771) (lf 1139548160517701820)) (node (node (lf 53330676293657) (lf 13422649416) (lf 53330676293657) (lf 53330676293657)) (lf 1597507) (lf 123710025097375) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 125908377215173) (lf 1013431976714698912)) (node (node (lf 9887797121270329483268) (lf 3473779) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 15638012073)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 11879653521) (lf 14698586323) (lf 2056419)) (node (node (lf 981886983952621714) (lf 109963242962996) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399665309) (lf 68725718556749) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 16913465468) (lf 29140078338053) (lf 29140078338053)) (lf 56630687948871) (lf 107598678076773038304034852)) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (lf 4094009381) (lf 14832738445) (lf 16980484325)) (node (node (lf 1677910023) (lf 15771877406) (lf 1677910023) (lf 1677910023)) (lf 103915996995733) (lf 120960574849172) (lf 141303956300009)) (node (node (lf 8117414157133615939724) (lf 125357211287616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 532543) (lf 139103053717709) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (lf 2751782919) (lf 1646665) (lf 13208337187768711561254)) (node (node (lf 7674638256168252833928) (lf 16644177936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 16040845519) (lf 17248936113)) (node (node (lf 963857191810515078) (lf 14362001443) (lf 963857191810515078) (lf 963857191810515078)) (lf 434217) (lf 9076798001593970114710) (lf 68727732019293)) (node (node (lf 18144022470673) (lf 15436636262) (lf 18144022470673) (lf 18144022470673)) (lf 106115691323553) (lf 6510338127) (lf 3522847))) (node (node (node (lf 92918464454789) (lf 3408231) (lf 92918464454789) (lf 92918464454789)) (lf 2751782921) (lf 936859236700815496) (lf 128108608659657)) (node (node (lf 46731190542357) (lf 126454038577176) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 123709085556937) (lf 1153052362061512880)) (node (node (lf 17044376608787) (lf 105564391079976) (lf 17044376608787) (lf 17044376608787)) (lf 16845889723) (lf 14967070931) (lf 210014908956734)) (node (node (lf 88521357631633) (lf 117661971955796) (lf 88521357631633) (lf 88521357631633)) (lf 811075) (lf 1008928926708908190) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 125907840311429) (lf 1153045214430625952)) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (lf 1417379) (lf 7315529805) (lf 909419)) (node (node (lf 99516339626117) (lf 10603487262) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 1744981) (lf 1859763)) (node (node (lf 33537319477269) (lf 125356405981236) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472885) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 927837191354310790) (lf 85771570872336) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 6376005711) (lf 16980484269)) (node (node (lf 5838659603) (lf 11275624488) (lf 5838659603) (lf 5838659603)) (lf 99517749035156) (lf 12617996333166656897046) (lf 16712122600)) (node (node (lf 86441664369572614550798358) (lf 16644571200) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341791) (lf 9298167940976811344076) (lf 3490073))) (node (node (node (lf 40133315338247) (lf 3473761) (lf 40133315338247) (lf 40133315338247)) (lf 6912532487) (lf 99135754527527676485877828) (lf 8781695141208057757862)) (node (node (lf 1812127763) (lf 10200834072) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 53331750412361) (lf 15906709681)) (node (node (lf 84628054144109948558278664) (lf 15301640227) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 335897) (lf 53332287348809) (lf 114852565098911132447113276)) (node (node (lf 53328528793617) (lf 2031811) (lf 53328528793617) (lf 53328528793617)) (lf 141300197728433) (lf 6376087583) (lf 3309861))) (node (node (node (lf 92919001391241) (lf 3539303) (lf 92919001391241) (lf 92919001391241)) (lf 89464347790445215167578120) (lf 1044949476249731208) (lf 15638257833)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 14027432081) (lf 958547)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 53332555817045) (lf 141304224751841)) (node (node (lf 106113677910169) (lf 14227955796) (lf 106113677910169) (lf 106113677910169)) (lf 1859779) (lf 12986944728738600517712) (lf 3408183))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 106113677893785) (lf 125358687682646) (lf 106113677893785) (lf 106113677893785)) (lf 46734143692805) (lf 12986944727638820388896)) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447385737) (lf 1794253) (lf 15638241481)) (node (node (lf 99516071190675) (lf 105563585773596) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 1728595) (lf 811059)) (node (node (lf 120407194837147) (lf 11275165736) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 68725718605853) (lf 17249018081))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 15772467302) (lf 1351843) (lf 1351843)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (lf 1925295) (lf 14832771277) (lf 1925347)) (node (node (lf 7822122132367603810436) (lf 13087522846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824083) (lf 102762974726246480931749908) (lf 8389566517)) (node (node (lf 103914654638235) (lf 138550545711156) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971885) (lf 139103053766813) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (lf 99517413499013) (lf 127007083520135) (lf 1062977070777794724)) (node (node (lf 82209907429036952849055752) (lf 105562780467216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218149) (lf 7449731087) (lf 7449927759)) (node (node (lf 118207768879251) (lf 1597475) (lf 118207768879251) (lf 118207768879251)) (lf 417815) (lf 122609976533143) (lf 8389615675)) (node (node (lf 7010483411371519295630) (lf 14228676692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105565935583390) (lf 9298167940976408625308) (lf 3375389))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (lf 783718705347707014) (lf 99135754527527676485861384) (lf 57731273498697)) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 12396576851988690042896) (lf 17248886961)) (node (node (lf 720660063086346376) (lf 1335403) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 48933972287513) (lf 1153060609606910172)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620231151776) (lf 123710025195679) (lf 3522857)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 16644751446) (lf 106113677861009) (lf 106113677861009)) (lf 97926681115943859833552900) (lf 141302345474209)) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 1925327) (lf 128108474212521)) (node (node (lf 117110136283283) (lf 117658213859356) (lf 117110136283283) (lf 117110136283283)) (lf 11879686289) (lf 6107619411) (lf 2023651)) (node (node (lf 837756402579759250) (lf 105565196386356) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 68725987057741) (lf 1157563659344150720))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 2031851) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 107598678076773038304280644)) (node (node (lf 113809185431687) (lf 3383707) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 15906480325) (lf 68726792429613)) (node (node (lf 47830433718291) (lf 123155906297886) (lf 47830433718291) (lf 47830433718291)) (lf 4094074917) (lf 120960574963860) (lf 16712130791)) (node (node (lf 6936696433977169445004) (lf 116561118134336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564735) (lf 139103322218701) (lf 3440913))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488437388) (lf 14027448463) (lf 16040911023)) (node (node (lf 118208171532435) (lf 13423108168) (lf 118208171532435) (lf 118208171532435)) (lf 4228276247) (lf 1108007568553951382) (lf 16980598971)) (node (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356260897) (lf 53332690001999) (lf 3359007))) (node (node (node (lf 110511187370119) (lf 3457381) (lf 110511187370119) (lf 110511187370119)) (lf 2751782949) (lf 128106595147913) (lf 1621353597059530792)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 15101206735) (lf 1153052362330144944)) (node (node (lf 87971199107208) (lf 16912449571) (lf 87971199107208) (lf 87971199107208)) (lf 12819341499) (lf 104576584825608357357961242) (lf 1153060608667254972)) (node (node (lf 53330676293649) (lf 15772221512) (lf 53330676293649) (lf 53330676293649)) (lf 565315) (lf 122610245099679) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 7084274890716363292816) (lf 15772418144) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111478853765) (lf 1153045214564941984)) (node (node (lf 86321394720901) (lf 3506547) (lf 86321394720901) (lf 86321394720901)) (lf 483375) (lf 1679437) (lf 136904835670185)) (node (node (lf 99516071190661) (lf 15771861020) (lf 99516071190661) (lf 99516071190661)) (lf 12953460881) (lf 14295916691) (lf 2056403)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 51132995575837) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 56630687883271) (lf 130307766132933)) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (lf 3020201997) (lf 15906480269) (lf 15906676941)) (node (node (lf 47830433718279) (lf 16644292638) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 1761367) (lf 140754200477928)) (node (node (lf 8117414157133615890572) (lf 126456722931776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362592303) (lf 121510330736797) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6912548903) (lf 44535120453701) (lf 128108608413863)) (node (node (lf 1204243) (lf 138548129792016) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 14966972559) (lf 16040730801)) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (lf 434201) (lf 53332287348821) (lf 14020088513050675347548)) (node (node (lf 35736342749213) (lf 1597547) (lf 35736342749213) (lf 35736342749213)) (lf 141300197744817) (lf 6510338079) (lf 3326241))) (node (node (node (lf 92919001325701) (lf 3424615) (lf 92919001325701) (lf 92919001325701)) (lf 3288670245) (lf 8560226109437932765320) (lf 128108608659625)) (node (node (lf 46730922074117) (lf 10201423896) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 14027432137) (lf 1153051262549885104)) (node (node (lf 32437673631771) (lf 11274838056) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 14967070875) (lf 210014103650366)) (node (node (lf 106113677910173) (lf 123159530176596) (lf 106113677910173) (lf 106113677910173)) (lf 1614019) (lf 1004422578034032798) (lf 3506485)))) (node (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 15301697636) (lf 303139) (lf 303139)) (lf 125908377182341) (lf 1859683)) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532077) (lf 5167947789) (lf 876643)) (node (node (lf 117108525670533) (lf 10940039198) (lf 117108525670533) (lf 117108525670533)) (lf 483379) (lf 102762974726248130400632900) (lf 1728691)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557073053) (lf 139103322218715) (lf 3391749))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 127007486189767) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 86871082516496) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 7449747535) (lf 139104127590605)) (node (node (lf 2080563207) (lf 12080021539) (lf 2080563207) (lf 2080563207)) (lf 846776247694688404) (lf 12617969311018801217558) (lf 17181909224)) (node (node (lf 86441664369572614550765582) (lf 138551351017536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 516143) (lf 8265136760400524181660) (lf 3522841))) (node (node (node (lf 40134925950983) (lf 3490145) (lf 40134925950983) (lf 40134925950983)) (lf 88859811084653856798556166) (lf 99135164195684672269221896) (lf 9076843046387410583718)) (node (node (lf 10134659219) (lf 10939990040) (lf 10134659219) (lf 10134659219)) (lf 7449468943) (lf 53331750412305) (lf 17248919761)) (node (node (lf 88520954929301) (lf 15302156388) (lf 88520954929301) (lf 88520954929301)) (lf 4362510377) (lf 53332287348761) (lf 14020088509751603462204)) (node (node (lf 53330676293663) (lf 16912449603) (lf 53330676293663) (lf 53330676293663)) (lf 141300197728417) (lf 6376054863) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 3228009) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824421) (lf 647245) (lf 136904835915977)) (node (node (lf 46732801122309) (lf 86871887822876) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 15101206729) (lf 1007715)) (node (node (lf 10404369013426366930962) (lf 117659019165736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860061) (lf 68725987057755) (lf 141304224751809)) (node (node (lf 123705863954585) (lf 15772319828) (lf 123705863954585) (lf 123705863954585)) (lf 1613893) (lf 106389051217826615441096736) (lf 3473719))))) (node (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 126458199326806) (lf 123705863938201) (lf 123705863938201)) (lf 55530236715013) (lf 123710025212065)) (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289417) (lf 1925325) (lf 15638241449)) (node (node (lf 117108257235091) (lf 13087506460) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 5839167571) (lf 679987)) (node (node (lf 102815008776339) (lf 15771959336) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810909) (lf 53332555767885) (lf 17249018049))) (node (node (node (lf 78582687194285503361908741) (lf 3244363) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1368227) (lf 16644882534) (lf 1368227) (lf 1368227)) (lf 1630279) (lf 59930162520133)) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (lf 1532067) (lf 15906513101) (lf 2056427)) (node (node (lf 7822230220957683957892) (lf 109961766567966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1482805) (lf 102762974726248130400518164) (lf 7852564565)) (node (node (lf 121506840682651) (lf 12885450816) (lf 121506840682651) (lf 121506840682651)) (lf 139100905971869) (lf 123709890928845) (lf 3383707))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (lf 125906229502117) (lf 127008023109831) (lf 1892455)) (node (node (lf 114908697059465) (lf 13087408144) (lf 114908697059465) (lf 114908697059465)) (lf 12684992653) (lf 14027448519) (lf 7449927727)) (node (node (lf 87421443301511) (lf 1335363) (lf 87421443301511) (lf 87421443301511)) (lf 516119) (lf 135804653068439) (lf 1007707)) (node (node (lf 8191075032088930599054) (lf 14362001475) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105565935485086) (lf 1826911) (lf 3440925))) (node (node (node (lf 92918464454791) (lf 3375461) (lf 92918464454791) (lf 92918464454791)) (lf 1035923583082487970) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (lf 11745419407) (lf 123709085573321) (lf 15638077617)) (node (node (lf 720660063086346376) (lf 1925283) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228358203) (lf 53332287234073) (lf 1153060609606910140)) (node (node (lf 35736342700049) (lf 125357748158536) (lf 35736342700049) (lf 35736342700049)) (lf 1153027620231053472) (lf 123710025162959) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 123705863905425) (lf 138552827412566) (lf 123705863905425) (lf 123705863905425)) (lf 117111747322053) (lf 141302345375905)) (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 1044928033423917192) (lf 1794243) (lf 16712016073)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 5839151123) (lf 2023635)) (node (node (lf 981886983952629915) (lf 12080144436) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187741) (lf 53332555702301) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 16912449643) (lf 55528357437477) (lf 55528357437477)) (lf 47833655336967) (lf 107598678076773038304280612)) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 13758931085) (lf 13429720636300764741676)) (node (node (lf 2080579607) (lf 125354929586206) (lf 2080579607) (lf 2080579607)) (lf 4094074901) (lf 117112082825364) (lf 16712130775)) (node (node (lf 8117288054694580748428) (lf 117660629778496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592315) (lf 123709890863261) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3440987) (lf 11208417415) (lf 11208417415)) (lf 8412526040113556504708) (lf 8486430125394151096454) (lf 13208364209916567371846)) (node (node (lf 7674638256168252850316) (lf 123154966773776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 14966972615) (lf 16040714415)) (node (node (lf 118208171532423) (lf 14227767331) (lf 118208171532423) (lf 118208171532423)) (lf 1396149972701069334) (lf 1108003719927611542) (lf 16846119099)) (node (node (lf 1318945) (lf 15302418532) (lf 1318945) (lf 1318945)) (lf 4362575905) (lf 6510338135) (lf 3440927))) (node (node (node (lf 110512261111943) (lf 3506533) (lf 110512261111943) (lf 110512261111943)) (lf 22542605918217) (lf 128106595131529) (lf 15638257893)) (node (node (lf 46732801122323) (lf 123155503644696) (lf 46732801122323) (lf 46732801122323)) (lf 16040452239) (lf 123709085573265) (lf 1071986469257216176)) (node (node (lf 87971199090824) (lf 16912769148) (lf 87971199090824) (lf 87971199090824)) (lf 12685107355) (lf 14967087323) (lf 210014909087838)) (node (node (lf 87045020344130017658339344) (lf 16644636744) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 581699) (lf 122609976598687) (lf 3326251)))) (node (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8264866511433774596240) (lf 16644833376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125907571875973) (lf 9445746397716005126304)) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318609442) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 117108257235077) (lf 16644276252) (lf 117108257235077) (lf 117108257235077)) (lf 1466419) (lf 14698602707) (lf 2056371)) (node (node (lf 33537051025429) (lf 117659824472116) (lf 33537051025429) (lf 33537051025429)) (lf 106115557138605) (lf 68725718556701) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 98531217785703672605851654) (lf 130307766132901)) (node (node (lf 927837190414786694) (lf 3539327) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234853) (lf 1695823) (lf 15906676909)) (node (node (lf 5838675991) (lf 138549069316126) (lf 5838675991) (lf 5838675991)) (lf 103366241173668) (lf 52232641372183) (lf 140754200477928)) (node (node (lf 1302559) (lf 12885778496) (lf 1302559) (lf 1302559)) (lf 4362592287) (lf 139103053717661) (lf 3375385))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (lf 3154436103) (lf 48933166964805) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 16040714383) (lf 17248919785)) (node (node (lf 18143619768341) (lf 15033172003) (lf 18143619768341) (lf 18143619768341)) (lf 532521) (lf 48934106603593) (lf 14020088513050675347516)) (node (node (lf 53328528793629) (lf 1925315) (lf 53328528793629) (lf 53328528793629)) (lf 141300197744801) (lf 6376087639) (lf 3195173))) (node (node (node (lf 110511187370117) (lf 3457383) (lf 110511187370117) (lf 110511187370117)) (lf 3288670217) (lf 1044945627757707400) (lf 16712016103)) (node (node (lf 46732801155093) (lf 15771828248) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605713) (lf 15101206733) (lf 1007733)) (node (node (lf 50029859676187) (lf 13087604776) (lf 50029859676187) (lf 50029859676187)) (lf 1548349) (lf 9224371956933029675162) (lf 1720442135247568958)) (node (node (lf 123705863954589) (lf 125358553464916) (lf 123705863954589) (lf 123705863954589)) (lf 1630403) (lf 1843297) (lf 3522869)))) (node (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 15772450916) (lf 319523) (lf 319523)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (lf 1925293) (lf 7315628109) (lf 1007723)) (node (node (lf 117110136348821) (lf 92369580261406) (lf 117110136348821) (lf 117110136348821)) (lf 417811) (lf 102762089264516544363790356) (lf 1126035161941164210)) (node (node (lf 85837127663780156267462668) (lf 12080472116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139101174472877) (lf 123709890977949) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 113812943986823) (lf 1062977070778040484)) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (lf 15906250925) (lf 5436465167) (lf 139104127590573)) (node (node (lf 5838725143) (lf 12080930868) (lf 5838725143) (lf 5838725143)) (lf 103366241058964) (lf 12617996333166656798742) (lf 2056315)) (node (node (lf 88521357615255) (lf 13422362691) (lf 88521357615255) (lf 88521357615255)) (lf 516127) (lf 9298167940976811344028) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 40133852209157) (lf 40133852209157)) (lf 96218610196615) (lf 99135754491495030974873608) (lf 9076870068535266164902)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 53331750395977) (lf 17248919729)) (node (node (lf 84122774184073) (lf 15435874339) (lf 84122774184073) (lf 84122774184073)) (lf 4362510361) (lf 48934106505241) (lf 141304224653533)) (node (node (lf 18143888220177) (lf 16913031292) (lf 18143888220177) (lf 18143888220177)) (lf 141300197630113) (lf 6376054815) (lf 3326247))) (node (node (node (lf 110512261177481) (lf 3178861) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 12175328519692063703106) (lf 136904835915945)) (node (node (lf 83417800140907063963435012) (lf 10940022812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460911) (lf 14027399313) (lf 1007699)) (node (node (lf 10404369013426501148690) (lf 123156577386536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311925) (lf 53332555816989) (lf 17249050849)) (node (node (lf 106113677910161) (lf 16644735060) (lf 106113677910161) (lf 106113677910161)) (lf 46734412161093) (lf 12986944728738600517664) (lf 3506487))))) (node (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 14362173526) (lf 106113677893777) (lf 106113677893777)) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (lf 792726454291169416) (lf 1695939) (lf 136904835899593)) (node (node (lf 99516339626131) (lf 109961632350236) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 6107603027) (lf 13651140117477859147826)) (node (node (lf 120407194820755) (lf 16644374568) (lf 120407194820755) (lf 120407194820755)) (lf 68723570745373) (lf 68725987057749) (lf 141303956119745))) (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925307) (lf 14027432077) (lf 1941613)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 121510330671253) (lf 7852564533)) (node (node (lf 121508719763613) (lf 13087801408) (lf 121508719763613) (lf 121508719763613)) (lf 9298023808194401632412) (lf 139103322218709) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (lf 125906229436549) (lf 118211393151111) (lf 61029942616163)) (node (node (lf 114909770817673) (lf 109960827043856) (lf 114909770817673) (lf 114909770817673)) (lf 15906349229) (lf 14966989007) (lf 13503516619794991923246)) (node (node (lf 118208171548823) (lf 1597603) (lf 118208171548823) (lf 118208171548823)) (lf 319511) (lf 1108007568553951430) (lf 1007675)) (node (node (lf 8191210140627843104918) (lf 14362894422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015844126878) (lf 53332690034775) (lf 3490077))) (node (node (node (lf 110510650499207) (lf 3391845) (lf 110510650499207) (lf 110510650499207)) (lf 1035923583015338118) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 15944596496403) (lf 109961363914776) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 14027448521) (lf 17248690353)) (node (node (lf 87971199107220) (lf 2031651) (lf 87971199107220) (lf 87971199107220)) (lf 8254873627) (lf 1794139) (lf 1153060609606779068)) (node (node (lf 53328528744465) (lf 126457259802696) (lf 53328528744465) (lf 53328528744465)) (lf 1153027620096835744) (lf 123710025162911) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 125359358771296) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 1153045214564942032)) (node (node (lf 24740957888517) (lf 3391859) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881915957384) (lf 1925339) (lf 16712016041)) (node (node (lf 99516339658901) (lf 125354795368476) (lf 99516339658901) (lf 99516339658901)) (lf 12953460905) (lf 14430150867) (lf 2023603)) (node (node (lf 981886983818403986) (lf 13087703092) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 68725987057693) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969221) (lf 16913358972) (lf 55528088969221) (lf 55528088969221)) (lf 56629748359175) (lf 107598678058756990325784612)) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 15906611405) (lf 13429788191944845393964)) (node (node (lf 47830836387863) (lf 126454441230366) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025196665124454420) (lf 990909030104334484) (lf 16577781975)) (node (node (lf 8117414157133615939732) (lf 123158187999296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592287) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 13355901063) (lf 3490139) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 8486466157489704943750) (lf 13208364209916567371814)) (node (node (lf 7674638256168252850312) (lf 125353990062096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 16040714439) (lf 1076488969238724782)) (node (node (lf 711652314142883974) (lf 14228414548) (lf 711652314142883974) (lf 711652314142883974)) (lf 532533) (lf 1108007568553853078) (lf 2072701)) (node (node (lf 18144022470681) (lf 15435874371) (lf 18144022470681) (lf 18144022470681)) (lf 11806208975238779502624) (lf 53332690001951) (lf 3490079))) (node (node (node (lf 84122371432581) (lf 3359079) (lf 84122371432581) (lf 84122371432581)) (lf 3288670247) (lf 1044949476249747652) (lf 136904835916005)) (node (node (lf 15944596496389) (lf 125354526933016) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 14027448465) (lf 1153052362329948336)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 12819325083) (lf 14832853147) (lf 210014909087806)) (node (node (lf 88521357631641) (lf 138551887888456) (lf 88521357631641) (lf 88521357631641)) (lf 680003) (lf 1008928926708973774) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 138553498501216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125908377247941) (lf 1153045214564843680)) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 6241787981) (lf 893035)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (lf 434227) (lf 14430134419) (lf 1859795)) (node (node (lf 51129237069845) (lf 123157382692916) (lf 51129237069845) (lf 51129237069845)) (lf 106115557138589) (lf 68725718491165) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 927837191354318991) (lf 83572547584016) (lf 927837191354318991) (lf 927837191354318991)) (lf 7315365933) (lf 5436465223) (lf 16980484301)) (node (node (lf 2080563219) (lf 11274616867) (lf 2080563219) (lf 2080563219)) (lf 103366241173652) (lf 12617996333166656897094) (lf 17181909238)) (node (node (lf 34636696870935) (lf 15772155968) (lf 34636696870935) (lf 34636696870935)) (lf 516155) (lf 139103053652125) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (lf 6912598055) (lf 57729796874309) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 86871619387416) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 1712209) (lf 15906709713)) (node (node (lf 2214797333) (lf 15033720928) (lf 2214797333) (lf 2214797333)) (lf 532505) (lf 48934106603545) (lf 14020088513050675216444)) (node (node (lf 53328528793625) (lf 2031683) (lf 53328528793625) (lf 53328528793625)) (lf 106115557105825) (lf 52232909938719) (lf 3227941))) (node (node (node (lf 110512261111941) (lf 3506535) (lf 110512261111941) (lf 110512261111941)) (lf 7046832169) (lf 1044949476249747592) (lf 15638257865)) (node (node (lf 46731190509573) (lf 16644243480) (lf 46731190509573) (lf 46731190509573)) (lf 106114751783081) (lf 123709085556881) (lf 958563)) (node (node (lf 10404224882845128286226) (lf 109962437656616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311931) (lf 1810525) (lf 17249050873)) (node (node (lf 88521357598865) (lf 126458065109076) (lf 88521357598865) (lf 88521357598865)) (lf 1728707) (lf 53332555800609) (lf 3359031)))) (node (node (node (node (lf 4630618117) (lf 3490121) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 16644866148) (lf 417827) (lf 417827)) (lf 8412634141899923931268) (lf 106993846205060452603936802)) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433763) (lf 7315496973) (lf 1941739)) (node (node (lf 117110136283269) (lf 98966650126366) (lf 117110136283269) (lf 117110136283269)) (lf 12550840499) (lf 102762974726248130400632852) (lf 8389566565)) (node (node (lf 85837127663781805736230924) (lf 15772057652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472861) (lf 139103053766869) (lf 3449251))) (node (node (node (lf 2617434119) (lf 3408215) (lf 2617434119) (lf 2617434119)) (lf 125906229469349) (lf 127008023060679) (lf 1044961022799544484)) (node (node (lf 82209907429036952849072140) (lf 92368640737296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992677) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 5838659591) (lf 12885426211) (lf 5838659591) (lf 5838659591)) (lf 516147) (lf 12617996332616565440534) (lf 1024123)) (node (node (lf 105014166282391) (lf 13423370312) (lf 105014166282391) (lf 105014166282391)) (lf 106115691405471) (lf 9298167940976811278492) (lf 3293467))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 99135754527523827993837576) (lf 9076870067985174806694)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 53331750395921) (lf 15906513073)) (node (node (lf 88520954929289) (lf 15436374118) (lf 88520954929289) (lf 88520954929289)) (lf 3557105689) (lf 53332287332425) (lf 141304224522429)) (node (node (lf 53328528777241) (lf 116561655005256) (lf 53328528777241) (lf 53328528777241)) (lf 869299194305052832) (lf 6375989279) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 1695949) (lf 128108608430249)) (node (node (lf 83418980732527781374738436) (lf 92369446043676) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702673) (lf 15101206673) (lf 1007667)) (node (node (lf 87421711769747) (lf 125355600674856) (lf 87421711769747) (lf 87421711769747)) (lf 68723839311917) (lf 68725718605909) (lf 17249050817)) (node (node (lf 123708011454623) (lf 138552693194836) (lf 123708011454623) (lf 123708011454623)) (lf 55530505183301) (lf 12986944728738600452128) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ce21585590a6d 0x28d6031806f0029 0x46412183a10679 0x46411e833c946f) (w 0x28ee39f87709473 0x141429c4a3d877a 0x1d4c37e851a947f 0x290e37e87709483)) (q (w 0x291603580750029 0x26a523c8a110cd 0xe5c19b4a49895a 0x2936455883c9497) (w 0x117c29e8a4f902e 0x28f2528c42b0cce 0x228444f4a538ba6 0x1d4c52bc85514ab))) (q (q (w 0x162c52dc5fd14b3 0x2ac0654a5d8d52 0x107a055c491013e 0x14ac3588a5f806a) (w 0x14443a487630a52 0x68406e818a94c3 0x17a42f184908343 0x2996382853894c7)) (q (w 0x299e3b187130a55 0x29a628285550a3d 0x29ae08181130029 0x2274536c8ab1151) (w 0x17743ab877114df 0x51400a4a718e7e 0x4f429d4a738282 0x153a53ac5050aaa)))) (q (q (q (w 0x10e42a4c5490e1a 0x104c296454f8bca 0x1c4c53cc11f14ef 0x29f637d877494f7) (w 0x29fe3d288a90ee5 0x2a064d186b11331 0x2a0e3bd8779135d 0x2a0c50b87871375)) (q (w 0x2a1e3848762950b 0x5aa544ca830e6e 0xf041544a8b83f6 0x7e40b54a8d877e) (w 0x2a4630e864c951f 0x1cea549c1170a55 0x2a5e3bc8a958d26 0x20f454cc8ab1061))) (q (q (w 0x2a7629b851d1537 0x285449981ff1371 0x29f653e864c953f 0x1f1254ec5051539) (w 0x208a550c7f1112e 0x7e44954aa39136 0x2a9e0b58aa5841e 0x22a4554c8ab10a5)) (q (w 0x1482556c6011557 0x2ac629b8aaf9536 0x2ace3d2888d0e0d 0x1fc255ac72b0e71) (w 0x2a9c4d74ab7912e 0x83c0fd8920954f 0x14a553c16b154e 0x222c4214ab98882))))) (q (q (q (q (w 0x22144134abb90ea 0x18ba3dec47d0f7a 0x228441948278e02 0x18ea55ec855110b) (w 0x2aa441e4abf8d16 0xcba560c5fb1553 0x14da550c19f1542 0x10fc32d4ac39552)) (q (w 0x216e42e885a958b 0x202e1e786011016 0x5f62b4836702f9 0x1db21b3c43f0a99) (w 0x22943ab45698e7e 0x2b2644b8834958f 0x180a565c6fd0ed9 0x20cc3ce8acd90aa))) (q (q (w 0x2b4655e85fa959f 0x1dc2569c40d0a51 0x1cfc3b74ad5868a 0x8fc50e82a895af) (w 0x152256cc2230472 0xec43b84adb8882 0x2b7e346873a95bb 0x2b8648081171211)) (q (w 0x2b8e0f7810f123d 0xaa2572c5cd0bfd 0x10342984ae78602 0x2bae18783e695d3) (w 0x1862576c1ef0389 0x45c4b74aef89f6 0x45c4c84af192f2 0x45c4fe4af393be)))) (q (q (q (w 0x1ac43b54af59342 0x2be638a876495ef 0x1f1a57dc11702d1 0x214441447c78f42) (w 0x2bf614a847d0fd6 0x278457fc72d0e6d 0xc8419b4b0193da 0x1ce2582c10b1607)) (q (w 0xc3c1f04b078d26 0x2c2e22080149613 0x1d9a586c2390679 0x1be42924b0f8732) (w 0x1e643f6451d8a3a 0x143c29547ed852a 0x2c4e028828c9623 0xaa258ac3a50ecd))) (q (q (w 0x2aac51e4b178e96 0x4444c94b198bfe 0x11da570cae1021e 0xaa258dc4750942) (w 0x276400a4b1d8572 0x1adc3b54b1f92d2 0x20da2dbc5b71643 0x1484591c86b1116)) (q (w 0x2b3c2924b258c5e 0x2b3e42e88388a4b 0x262a593c58711f1 0x2c2a594c997041e) (w 0xc3c1484b0b87ea 0x8140f7892a9657 0x88c112828c965b 0x2cc62f08ada965f)))))) (q (q (q (q (q (w 0xf041df82bd0551 0x2cce2f38548877f 0x1dc259ac8ab10dd 0x1d242ba4b378e8a) (w 0x2cee2d5860e9673 0xa5259ec6b10dd5 0x15dc30c4b3f8fd6 0x2d0e2d78b149683)) (q (w 0x1bc25a2c4cf0d9d 0x12a42484b478f12 0x185c30c84cd0ada 0xc0411c82909693) (w 0x1ae418286f29697 0x2d3e5218538969b 0x2d463d2883d1152 0x2d4e0a481430029))) (q (q (w 0xaa402682f7051d 0x2cbc070831f02a2 0x43c0b64b559696 0x248c00a4b578406) (w 0x51c0a481431236 0x271c53989289237 0x67a491c91b12a6 0x29cc4934b598b1e)) (q (w 0xa3a5adc9c3129e 0xf9a5aec691061e 0x228a5afc203073e 0x163c3ab4b61912e) (w 0x2ba62d98ae896c7 0x1d5a329c6531569 0x2ad63cf873f1146 0x5b25b2c73f0ead)))) (q (q (q (w 0x25ea5b3c1cd00aa 0x15dc3ab4b6986a2 0x1e944548a5296d7 0x239c2af88e896db) (w 0x25dc2af897896df 0x2dce086816c96e3 0x1c725bac4110c7d 0x1e8c453471d8e9a)) (q (w 0x173429b4b778eae 0x11f4551888096f3 0x225c4204aa38d8e 0x206a5bec8af16f7) (w 0x2e0642b8b7f912e 0x1fa45c1c8950f21 0xb0c1484b858002 0x2e261d182a8970f))) (q (q (w 0x2e223f0c8970fc1 0x2e0c4124b898726 0x1d525c1c47d0002 0x227c3ab4b8b8d4e) (w 0x295c3ab4b8d8f3a 0x2de25c8c603171f 0x2e4e41887a5107a 0x2e5641988a11031)) (q (w 0xcda35dc6bb0c75 0x2aac3b84b9786ea 0xed42e986011733 0x1e5e3cc87969737) (w 0xa423ccc32101c5 0x2e7611f863d0dba 0x14925cfc34f11c1 0x1c043154ba183d6))))) (q (q (q (q (w 0x1e7441988670a36 0x14411282629747 0x2e9e1aa88e0974b 0x22cc5d4c85b0bf1) (w 0x21125d5ca530ba6 0x2ebe3fe8bad90ba 0x1dc25d8c1071605 0xf2c51d4bb38e7a)) (q (w 0x227445785fd0eae 0x21043d2879f10a6 0x1cfc2828537107a 0x5da1e5c5870e42) (w 0x171456e417781ae 0x162407c851e8f4b 0x1cac39a4bb58e52 0x2b0e56185fc976f))) (q (q (w 0x2ee64d884011351 0x14da5ddcabd0bf9 0x2e3c2fe4bbd8a0a 0x1bc415e86e8977f) (w 0x2f0e55485fc9783 0x2f063748bc10d7d 0x1eea5e2c85d103d 0xe6c54647bb8f46)) (q (w 0x2f1e0f983e707ca 0x180a5e4c4010a35 0x2b244514bcb89ae 0xfec3a9851d179b) (w 0x1c8431e863f0d4e 0x1d5c37e851e979f 0x1e84451883917a3 0x1e7e3f887f30f3e)))) (q (q (q (w 0x1e4c3d0c7910001 0x1e7e390879e8f27 0x1fc628e8b9508b5 0x20e62828b930a3d) (w 0x2e4e17182dd07c1 0x1afa5e9c4d70dd1 0x2f5637586f1094a 0x24a23f8c4d70fe1)) (q (w 0x1c725ebc5cd0ba6 0x10044cc471d8a2a 0x1a9c3764bd99322 0x1f8e3d187e297b7) (w 0x523ffc7a30ffd 0x97c1544bdd8642 0x2f863c2897097bf 0x1fd20d8c1810361))) (q (q (w 0x2e1414a47a38f46 0x2e165c086028feb 0x147a5f1c7e90529 0x18aa5f2c753179a) (w 0x209423e4be78df6 0x2fae1c582a897d3 0xcf25f6c35912ed 0xaa25f7c62f0456)) (q (w 0x1d5a1d0c3a10722 0x227c28d8bf18dfa 0x14925f9c79d1066 0x291c40c4bf58b12) (w 0x1f7e52387de97ef 0x25c25fcc2bf066d 0x262a5fdc35906ae 0x20725fec35706a6))))))) (q (q (q (q (q (q (w 0x1af431e481d9116 0x7a40ef890297ff 0x300e44287b69803 0x1e363c7878d0001) (w 0x147a3c7c7850e69 0x2de2602c9170b12 0x77c2fe4c078a0a 0x302e1ac89889813)) (q (w 0x147a1e5c5cd0795 0x227c5b24c0d9806 0x25ea3cec8090f3a 0x1734561480986b2) (w 0x303e1ab89aa913f 0x52608c357136d 0x106c31f4c13805a 0x305e1de8a70982b))) (q (q (w 0x203260cc5cd0bf9 0x5fc0d74b7796ee 0x14f455486009837 0x307e20d8530983b) (w 0x26b2610c5cd12f5 0x30964bd8c2386aa 0x309e39485891071 0x309a614c589122d)) (q (w 0x16d42954c2781f2 0x60e0c181ae9857 0x30b63c2834f1375 0x5aa617c7851375) (w 0x2c8c28f4c3183ee 0x7545df4c338c5a 0x26aa61ac723070a 0x143c2a54c37869e)))) (q (q (q (w 0x30ee26e85f89873 0x240a61ec07f02d9 0x2ebc29d4c3f870a 0xe545f54baf869a) (w 0x31061aa897a97d7 0x14b2621c1e1177d 0x22ac4324c458a1e 0x31260f78c3c988f)) (q (w 0x312e2ee83b50ee1 0x29a4626cbcd0ead 0x1c8c1c280f90b2a 0xef409e8bae989f) (w 0x314e15c824a98a3 0xcdc19a83e70232 0xf1a62ac209072e 0xa6c1f383e103fe))) (q (q (w 0xcc12582b9052e 0x9ac3284c57866e 0x217443688770c5e 0x117c30e8725103e) (w 0x26443338bd91332 0x10ac2ee853c84d7 0xbec5f5481f8aba 0x29a262cc3e507c6)) (q (w 0x31760788c5b8b2a 0x1c3c3b286350669 0x18d639d87370e12 0x1d9438a82b90669) (w 0x9145464c5f857a 0x318619a83e318ae 0x1654626cc4d0a3d 0x1c84632c73f18c7))))) (q (q (q (q (w 0x31a605680ce98cf 0x2bf2635c5950a3d 0x11c2636c17302ea 0x300c0ac4c6f89f6) (w 0x31c644b88ae9807 0x19d4639c7830e69 0x2e542314c758e56 0x3c46018520972b)) (q (w 0x1e1c57f4c77839e 0x2d865b0886898f3 0x265263dc5e50a8d 0x9e263ec98b18f2) (w 0x17842a347e38fc6 0x49c0ac4c7f8a2a 0x225c4578a3a9903 0x2a6c28f4c839082))) (q (q (w 0x1c8462e4c85947e 0xe645178bea98bb 0xe341cd82a8990f 0x303660681589913) (w 0x2ee4645c7250a41 0x92c19a4c8d9362 0xf9a647c29b063e 0x315c19a4c918412)) (q (w 0x324e450887098af 0x2bf264acbf708bd 0x2d9264bc6c30d8a 0x1c043284c998b2a) (w 0x327601b824a9937 0x1ce2527ca4f08bd 0x15bc0c74c9f8cf6 0x328e023816a9943)))) (q (q (q (w 0x15545348a9b0a75 0x1cda652c5050856 0x1a041254ca78f06 0xce419b802b057e) (w 0x9a4102810f02da 0xac19c4ca99282 0x28f2655c11302da 0x32ac5394a3d8bba)) (q (w 0x1c1429f4cad83f6 0x32be3fd8843069a 0x187432888751116 0x1a044d489b10856) (w 0xd32658c6610d1a 0x22bc3fd87750dfe 0x21cc43a88971116 0x32c62ee8cb09967))) (q (q (w 0x49c6568921077a 0x32c265ac941134e 0x3232658c3bd027a 0x3282646c8310d02) (w 0x184c0e481c506de 0x22ac41e85370b8a 0x14142aa842b191a 0x1ac02189ab1352)) (q (w 0x3945358103022e 0x24840fd8a8b02ce 0x262c6548cb51962 0x1cc44d6825306a2) (w 0x269c653870f0e5a 0xd6447089b31282 0x32863c1873a8e63 0xbf41f247318e62)))))) (q (q (q (q (q (w 0x2fac65bca8d1953 0x32e60ff8c61072a 0x1c0c42e88770ca1 0x1e1c39d4845908a) (w 0x187434088ee9977 0x21145d74cbd8ca2 0x1e1c39b48458a76 0x2a341ca8c60975f)) (q (w 0x198465e4cbf83fe 0x4f42ee8cae997b 0x32e446b4caf877a 0x32f443a888b195e) (w 0x23d446d878704d2 0x1a344734cbd84a6 0xd4446f8cbd0856 0x2ebc387872d11d6))) (q (q (w 0x178c0c74cbd9976 0x40c17081c90386 0x13c430c42e187ca 0x32cc3274cc18b56) (w 0x66c0b98c969967 0x231c24881d10ace 0x1bbc27f84eb09ea 0x1d6435386a90d56)) (q (w 0x25244df889d0f86 0x330e38f873f13d2 0x1d62662c1750ad5 0x33262918cc7979a) (w 0x332e38f84070d52 0x18b2434c89710d1 0x1aac116875916c2 0x33146658c97045b)))) (q (q (q (w 0x1fdc424834d0636 0x16546598cc31156 0x39457982eb0a0a 0x92c17e833907ca) (w 0x2fac1de813d0bba 0x1c7c4838375072a 0x315462b89250c3a 0x1a0465c873f13ca)) (q (w 0x252c4a489e913de 0x94c330878704d2 0x32ce387820f1956 0x242116c71f0459) (w 0x66c291801f03a2 0x1e9c3e18831033a 0x1f9442488991156 0x325c14a8175198a))) (q (q (w 0x2463468cb2803f 0x315a0cec68d13d5 0xe6431a83350446 0x1e1c13480910f4f) (w 0x2642048c19d0e1e 0x10ac048c0910d1a 0x13fc4654cb387da 0x66c35381d10dde)) (q (w 0x22ac44e87c30eb2 0xc6c0b983691002 0x1aa42838c969003 0x227441887590a46) (w 0x9e2661c71f0e7e 0x8bc354862d0fbe 0x5ac0008c9700aa 0x1c1c09381370a0e))))) (q (q (q (q (w 0xef430e8253069a 0x7a3efc71f0e7e 0x1c146658c970bb2 0x22ac3fb888d0fbe) (w 0x22543c8871f1986 0x165411682950fd2 0x11f200fc61d0e7e 0x1d6429186a90a0e)) (q (w 0x21bc455889d1062 0x2144414801f0c9e 0x8b440082950fd6 0xbac4f885950802) (w 0xce41f280e5022e 0xb3417e873f0e3e 0x18741de8a0d0496 0xe641ca8beb1216))) (q (q (w 0x24a4214842f06ea 0x2c0462b8c551406 0x9a434686811972 0x94c1f686610f0e) (w 0x281c4a88a0912a6 0x1c3c1078cab0e5a 0x1f7e31b83388f23 0x1cb465987911329)) (q (w 0x1fa642e886c8f23 0x1e42446cb230c55 0xd6465e8cbb06a2 0x32ce35387648f23) (w 0x66c42488ab0f85 0x21262858175198a 0x14a429584f514bd 0x21ca52fc70d0c32)))) (q (q (q (w 0x2a644544c7198e2 0x330e657891e9533 0x1e9e38787870f4d 0xf8c1f383091519) (w 0x2a3465482a89997 0x247c665839d071e 0x194443a888b195e 0x31f434089990c3a)) (q (w 0x1e1c3d3893d133e 0x222c43a4ca98cc2 0x18746578651199b 0x1a0465c8a21126a) (w 0x28344d1896d145e 0x83c33087871952 0x27d2654c72d0e1e 0x187462880910aaa))) (q (q (w 0x1944381870107e2 0x1984657888b10ea 0x177c23e4ccf84a6 0x148c3ba86a90a0e) (w 0x20c445788290eb2 0x22ac44b8851113a 0x7c43788730fd6 0x20041168651052a)) (q (w 0x1654200861d0076 0x2c045018a6b0e42 0x281c4e389f11216 0x1cfc6678951138a) (w 0x1a34129872d0cc2 0x45c072837518aa 0x315c1ca824b0672 0x1c3c655868104d2)))))))) (q (q (q (q (q (q (q (w 0xf9417583ab059a 0x7e107878705fa 0x2faa3f5c5951949 0x45c667801f1412) (w 0x315c1ca824b0672 0x1cb43c382690d02 0x7e387820f1956 0xe5c1c582e117d5)) (q (w 0x32b46308cbf02ce 0x20ce649883285c3 0x1874534886f8ca2 0x249c49687210b2a) (w 0x3186494892511f6 0x100430985c51539 0x28742e085950aaa 0x28244f589fb1226))) (q (q (w 0x318465c8485091e 0x92c19c80e5022e 0x1a0462b8c55072a 0x1e1c134801f0d1a) (w 0x1d3c129872d0cc2 0x7e387820f1956 0x21ba170c20f05c1 0x16544ad851f0c3a)) (q (w 0x1a042aa85050e42 0x45c04888fd129e 0x254c19c80e5021e 0x198400f8223128a) (w 0x7e129872d0e1e 0x14145ec85550a41 0x13ac30b486f88a2 0x16942cc849114c6)))) (q (q (q (w 0xd0c29d4a5f94be 0x264c28285550e0e 0x2244657891f14be 0x194443a888b1086) (w 0x1a044cc861d0e3e 0x31f439f809108a2 0x7c4c7899f131a 0x1e4412983511952)) (q (w 0x32ec330878704d2 0x1cc41ac8cbd041e 0xd0e2f38616803f 0x8b23c8c2530ca1) (w 0x179430b422d870e 0x1674309489189d6 0x7c39b4a638bc2 0x277a00fc7310f0e))) (q (q (w 0xd444cc4a9d8d1a 0x324e0518c6c98af 0x5c405080a30fe9 0x7440dc81bb02e6) (w 0x18dc236841e9953 0x5b419c852d0b4a 0x266c65581171526 0x1cdc386870f06a2)) (q (w 0x266a65cc73b13a2 0x2a6c28d4cbd86a2 0x177409e8595147e 0xb8462a892f1222) (w 0x14142aa83511336 0x2ebc387872d140a 0x1a044f38a190802 0x288c4af82690d1a))))) (q (q (q (q (w 0x27dc390873b13a2 0xb863c3820f1972 0x289c39b87a71979 0x1e1c00f88f105c2) (w 0x7e1ac82690e62 0x1d62398c6750e75 0x21aa3d3c63116c2 0xa40b3486b9116)) (q (w 0x19bc39c4c5582d6 0x43c19e4cb98e56 0x59c0818a34997b 0x7a106c20d02d6) (w 0xb741f2401f98ea 0xe545f58a8d146b 0xf9c1838a8c99a3 0x2b41774cd387c6))) (q (q (w 0x2fac6688a8d05f6 0xcda177ccd3072a 0x3943b38cd18e2a 0x335628d85210aee) (w 0x8ac38a8cb30c61 0x48a659c33d066e 0x1e043b385a70b5e 0x28fa66bc0030016)) (q (w 0xac19e4cd996fa 0xd6447b4cdb8052 0x147a66fc01f19bb 0x16542828a3d1532) (w 0x245450589330e42 0x2a660728a3115ea 0x14b2651c04d1945 0x304e38d83211826)))) (q (q (q (w 0x98e171804d04c5 0x20f2670c6b10ec9 0x100429d862f188e 0x2c72623c61d0856) (w 0x336451e4b1d85be 0x2452671c13d0bba 0x1c84072810f18d6 0xf9c15c833c99cb)) (q (w 0xc7c58e4ce7872a 0x33a61f38337067a 0x323a675c1170a59 0x317c154837119c2) (w 0x33a41f3811305be 0x9a4518839907c6 0xf2400f8a2b041e 0x33b43c08a3099db))) (q (q (w 0x2a62676c3c9003e 0x2a6657a8a0b0aaa 0x20c429183fb18dd 0x28f44f688a91156) (w 0x24cc5058a990a0a 0x29cc5a987210b2a 0x3940898af502ba 0x24544ec874f064a)) (q (w 0xcdc66d8bdc9153 0x43c5ab804514e7 0x2f343a94a99872e 0x31be54d8a3e97bb) (w 0x22a2677c7190669 0x5ac535804f16ae 0x22a6107816d13b2 0x22a2629cc530679)))))) (q (q (q (q (q (w 0x1e82454c3c9003e 0x20940cd889501d6 0x294050847d18da 0x1d6406086ab0d52) (w 0x225c45187ab0f8a 0x170422e85671036 0x185c30984d709ea 0x1c7c3a784250a86)) (q (w 0x10042ca851903a2 0x30638c83388143 0x1a54050872f0cbd 0x98c1758bd50e7e) (w 0x28a43a782fd07ca 0x245450f896713ae 0x33aa050c9ed059a 0x2844fe47a18a1e))) (q (q (w 0x83c0a389330f42 0xe541cb837500aa 0x32dc0a840a197d6 0x27b433480c10142) (w 0x1bc016807511a2 0x9a400280170056 0x287c022815d041e 0x1afa050cbeb072a)) (q (w 0x1eae3778619095e 0x1eac27f84fb0109 0x206e17e83e505d6 0x9a41ca8beb0142) (w 0x286022874f041e 0x2841f38cdb18a5 0x2860ae820f04d2 0x185c30c856d0b81)))) (q (q (q (w 0x1862412c6b30dae 0x304c4124c53894a 0x32ac06086410c7e 0x1bc2412c02b005a) (w 0x27a609c68309f6 0x3343778cb78966 0xbac609808509fe 0x304e17e83e505d2)) (q (w 0x31b23cbc7970001 0x7440cd819f0116 0x33ce2aa8ce299e3 0x339c5f588251825) (w 0x1140508a9914e6 0x28ac107826902ba 0x7c4ec87890e9e 0x1522050c8a90792))) (q (q (w 0x15545ca4a738bc2 0x12445398a0b14d2 0x276426b84eb09ea 0xf9417586ee9533) (w 0x323c1544ce785fa 0x339c5f583e70612 0x18642b685c1095e 0x287c2008a990c2e)) (q (w 0x9a450f86691533 0x24542ca87210e9e 0x1acc6734cf593da 0x17942484ce789ea) (w 0x31ba67bc54914e6 0x29a42aa85dd027a 0x339c67b8c6f9416 0xbf41f28a8d1266))))) (q (q (q (q (w 0x339e4ec839517d6 0x28c636838719e1 0x1f340dd81b9014a 0x196a051c1d10f8a) (w 0x33e6310866d0e5e 0xe1c64b85071989 0x1dd436186c519e2 0x16543e2884d115e)) (q (w 0x1f8413c47c58e7e 0x289412987c50cce 0x33dc2e2849319f2 0x275c4ec8a290a92) (w 0xcd41158c6f12ce 0x24cc1548363063e 0x332c1d582df0612 0x1c8467383e307ce))) (q (q (w 0x1244f68cf50b2a 0x234448a8a45008e 0x40c08b8af514d6 0x315410680e5021e) (w 0x83c19280a102ce 0x7c4ec87891456 0x28645480550792 0x33b2106c06108c5)) (q (w 0x205c22e40a18142 0x197c3fb84251156 0x135c4fe8401069a 0x1c3c18a8a1f0d2a) (w 0x1eac06087a113da 0x1d4655882517aa 0x2764175802b005a 0x2bfc1e38b1f1456)))) (q (q (q (w 0x49c1d581470286 0x98e0b6804504c6 0x5440028c131035 0xe5c1cc8beb151a) (w 0x32b213cc045072a 0x28ac1e387370e1e 0x98c13c82a313aa 0xe2c1cb839907ca)) (q (w 0x83c0b683e7072a 0x9e6215884484c7 0x9a4131445d8aaa 0xbc4137827704ea) (w 0x29c450542638142 0x2d4c2ca87211266 0x276448a89fd151a 0x193a32fc3ab1456))) (q (q (w 0x219c64b88a110e2 0x20043d3862f0d52 0x1654200861d05e6 0x281c4f08a031196) (w 0x24a44858951138a 0xbce390873f05e2 0x11743e2c9bd0121 0xf9c1ba82f30a0a)) (q (w 0xbc410783e50756 0x333a22ec6810d1a 0x2d6c54e87e18856 0x159c22e47f793e2) (w 0x13d427584ff0922 0xbac0a887ab001e 0xf941928beb151a 0xf9c1ca83970732))))))) (q (q (q (q (q (q (w 0x1a0409382f1041e 0x32b41e348018e76 0x1fda412c2a313aa 0x1cec19286811002) (w 0x1cdc412872b05c2 0x45c198865f15fe 0x98c07281130206 0xdd4137827704e6)) (q (w 0xf9c1ca838b072e 0x284178820f07ca 0x27b46738a9884c7 0x29142ca87210092) (w 0x276448a89fd163e 0x5ac1cb83991456 0x45c08180e518aa 0x3182198c20f02ce))) (q (q (w 0xbcc3e2813d0856 0xeac1f3837508ba 0x1a34178820f07ca 0x1f8449342f38d02) (w 0x1a0417989f1153a 0x13d427584910ace 0x206c3d5800f00c6 0x9a45f58a8d05d6)) (q (w 0xe5c1cc83e5064a 0x2bfc08b80e5072a 0xf9c39b873b0d02 0x1fc2179c2f1041e) (w 0x16542aa842b0802 0x27ec0ce8a1d0dde 0x1a8434f89131412 0x31d434082e105e6)))) (q (q (q (w 0x9a4198873b15fe 0x9bc13b827304ea 0x39462a816b072e 0xf9c1318167022e) (w 0x98e05082f1041e 0x10ac19c8117199d 0x1a3434087c50496 0x289c387832504d2)) (q (w 0x1c3c39589351956 0x2bfc39b8a8d141a 0x98c5188a2f0e76 0xf9c1f28399072a) (w 0x28605082f1041e 0x282131ccf31265 0x2a406740a18f12 0xbce1da8a7084e7))) (q (q (w 0xce2198c2a1074d 0x65c0dc445d848e 0x20c43e685210a36 0x20f442088ab112e) (w 0x14142aa84010a72 0xd544dc41978e4a 0x193a32fc0a10acf 0x2fe419c47ab8c3a)) (q (w 0x26cc1378cb48f8b 0x5423f0c01f135a 0x1f823f8c0050006 0x2bfc39d80a106aa) (w 0x197c39b872b0e1e 0x194459a8c8c8fc3 0x187421585550a0a 0x3944d889a91356))))) (q (q (q (q (w 0x59c340868d14be 0x9bc658892103f6 0x26dc00f89ad1366 0x198457f80a1134e) (w 0x197c39b872b0e76 0xbca32fc3550fc2 0x1f861c085950e42 0x197c05087830acd)) (q (w 0x16541c082f28143 0x1fde5bb83ce8cbf 0x2032400c60b02d9 0x22d41e7880d901e) (w 0x20962aa8c669037 0x194241ec02f0365 0x2ad2420c42b0c3a 0x245441a83810b2a))) (q (q (w 0x92a41ac10f19ca 0x211619c852d0822 0x213627d867708ed 0x27b2433cc030a39) (w 0x1fa431748a98aba 0x31dc0ac87010f72 0x23823dcc1cf0e4a 0x2a341f247e997f6)) (q (w 0x333465749d583fe 0x23bc215884113b3 0x1cec346868111ce 0x2ebc3958a4591e2) (w 0xbc41ca89d511ae 0x1e1c57f88eb11ea 0x235c63a8a4494d7 0x23ac53583e703fe)))) (q (q (q (w 0xd643c38aff05e2 0x9dc13787e919ba 0x286050826919be 0x28fa522cc710ee5) (w 0x225c4394a6b8aaa 0x2861aa80a090e7 0x1e1c39d89450121 0x253c1708505104a)) (q (w 0x254c395896d11fa 0xe641cb80e5022e 0xce457f873706ea 0xc944b48787066a) (w 0x2844a08223044e 0x2441ac88da8123 0x14aa048c3550142 0xe3c15440a18b4e))) (q (q (w 0x3e463542e1873a 0xa841d448978e52 0x188432a4a99852e 0x2ad62828c84953b) (w 0x5b45a9c02d0a59 0x14da5bbc70d022a 0x10ac1354bf98856 0x312a135c9910aaa)) (q (w 0x300e1da873f1036 0x26823e8c80f0fa1 0x297c6614c1386a2 0x264c43a888b0e6e) (w 0x315c135842b1082 0x1a34340899b1322 0x1cec4cf898f18ea 0x304c1aa898b0f0e)))))) (q (q (q (q (q (w 0x9d42fa8b290122 0xd5400f826f04ee 0xd5463e80911826 0x7e1a880911826) (w 0x24400f835911bd 0x110c426401f86a2 0x9ae39f8c4a8123 0x1ae43588c9d0671)) (q (w 0x2a4c2988a670e36 0x24d213ac1170b4e 0xc241f34277827a 0x1c443204443872a) (w 0x1c5434f8764909b 0xe641f1833719d2 0x27bc2008a2090eb 0xbc160824a9117))) (q (q (w 0x29260188a4894bf 0x99252fc22314bd 0x1a843674265844a 0x113e1fa844e8d9f) (w 0x112a226c3f50899 0xfcc211444b87ea 0x10761f9841c8847 0x108220fc3f3083d)) (q (w 0x894133442187e6 0x1afe34f86be84cf 0x922125c2230495 0x88c12642498446) (w 0x2ca63508b44849b 0x1ce25a2c72d0e65 0x88c58e4c618e5a 0x31be3c18ade963b)))) (q (q (q (w 0x1aba63bc10f1495 0x1a5c35646af8d2e 0x31f638783368d5b 0x102a12dc21d04b5) (w 0xfb421b440b87d6 0x10d61f68434886f 0x1b1a11bc21b046d 0x1a6c30f46c78d32)) (q (w 0x301e2a98c068c3f 0x2102642c72b193d 0x4bc40f48418cc6 0x31ae3908c6a903f) (w 0x2d2262fc3a318bd 0x154c41c4b4987e6 0xf2e2a983ca9073 0x334a646c2a5191d))) (q (q (w 0x12345304c8f83fa 0x297638f8a5c94c3 0x2f9261ac58f1869 0x1c7c3d34be58e42) (w 0x21262eb88488f4f 0xbba64bc699192d 0x3c05542ef83fa 0x1ee607887b88157)) (q (w 0x92000c7950001 0x1f9414a40258f36 0xa563f382948f2b 0x11f21b4c80306d1) (w 0x208c23e479b9042 0x1f9e414847c8fcb 0x15aa23ec82b08f9 0x213c2b548039096))))) (q (q (q (q (w 0x2086430861e8ad7 0x1c1a30fc8630c3d 0x224c3834823911e 0x1f2e45587ca8e0f) (w 0xda2012c8a10049 0x228440143699142 0x208e45088229007 0x15aa3e7c85d0f9d)) (q (w 0x203c3e4456b90ba 0x1eb640787ac8f93 0x1e6a3cac8990f29 0x226c3ea479b9132) (w 0xa5644d82948fab 0x1ec23f2c89b0fc9 0x22543eb47b1912a 0x203e44a88108faf))) (q (q (w 0x2082408c89510f5 0x21443df4821912a 0x642880008f7f 0x1ea23f3c8510fcd) (w 0x201c3ed47a9900e 0x1f0640387c08fb7 0x1eca3eec8070fb9 0x201c3e947b3900e)) (q (w 0x121e24380148fa7 0x521fbc3f70029 0x250c00a43f387e6 0x20a64e98014900f) (w 0x521f4c3e90029 0xfe400a43f587ea 0x1206240801487f3 0x52246c48d0029)))) (q (q (q (w 0x273400a482b92ea 0x213e4df80149097 0x52428c9c30029 0x277400a485d934e) (w 0x218e4e3801490c3 0x5243dc9d10029 0x272c00a488f91ca 0x22564c780149127)) (q (w 0x5244cc8c50029 0x4c2484015920a 0x226e4a384908027 0x1242004c0090921) (w 0x259444d400f801e 0x201e10c88068923 0xfa2414c9631051 0x8a41fc43e9928a))) (q (q (w 0x187e110861e87f3 0x20aa410c2211041 0x256c425482b9272 0x213e4a5884e9097) (w 0x2172428c94f10a1 0x25b4430485d9282 0x218e4a9886290c3 0x223a43dc95f10f5)) (q (w 0x255c449488f91b6 0x225649e88949127 0x5244cc8bd1131 0x154c613401591fa) (w 0x22862418a609137 0x2e72455c1db1735 0xc05548bd8d12 0x23163318c468157))))))))) (q (q (q (q (q (q (q (q (w 0x11e2048c06b0121 0x239627d86830822 0xce43e2802b0495 0x3c0098b1e920b) (w 0xe9a4a1ca2b0012 0xce431e831f0d6a 0x1a1411f80c1067a 0x8fc1908338928b)) (q (w 0x41408a882a928f 0x13ec348847692c7 0x2644215899a92cb 0x1434216879292eb) (w 0xce24c7c5390a7a 0xe0448049a7847a 0x13ac30749bf86fa 0x271e28983f29387))) (q (q (w 0x6ea4e5c5311526 0x6ec05281b91926 0x27462b089fc939b 0x274e16f82e90191) (w 0xc7c4eec0330669 0xb7c1548a61991a 0x21d41f383e318be 0xcf452f81b29737)) (q (w 0x14242838b82973b 0x309e078851c9707 0x311e2c480f10a49 0x2fba5c2cb8508c5) (w 0x147428d80e50e02 0x22145238bef8e4a 0x1d9c15e8b16991b 0xe645cd42bd8ed6)))) (q (q (q (w 0xcc161824a962f 0x1d9c38a8335066e 0x298419b4b9b8ed6 0xbec1544c93863e) (w 0x4a43c94c9d860e 0x327e1d583de8253 0x2cda656c3bd124d 0x3640bc4b378b92)) (q (w 0x5e6389854c81b3 0x48a657c2530f55 0x52c0714cb1806a 0x5fc1908cb58a2e) (w 0x32744684cc3820e 0x17f2662c9691456 0x172459b8ccf9556 0x17242fe4cd38af2))) (q (q (w 0x147a673c57919bf 0x214c4428a6d1486 0x1d9a674c5fd10aa 0x15f466f4ced8e96) (w 0x33d615c824a99bf 0x107a67bc4ad013d 0x174c3b94cf9806e 0x4742954cfb877a)) (q (w 0x2b4a67fc5b519fb 0x47c2954d018b62 0x17b42f589429a07 0x39e07380009a0b) (w 0x1dc2683c06704e5 0x4c40944d098772 0x4c60a68ada8253 0x342e45a87d10371))))) (q (q (q (q (w 0xe22686c5870c05 0x1a743a94389900a 0x343e2f68548900b 0xdec688c7430ead) (w 0x52c0a68b1e9a27 0xb3c169876e9a2b 0xfbc1f5851a9a2f 0x1e6c43e86ae9a33)) (q (w 0x20b2357c2af0d2e 0x2e223cdc4e30f36 0x20b611286a105ce 0x3442402c6971009) (w 0x1043284d1186ee 0x14742038b829a37 0x245a68ccd190a3e 0x346a68ec399072e))) (q (q (w 0x18743154d1b807e 0xcec38a87669a3f 0x12743574d218732 0x1a7434c876c8d5f) (w 0x348e3a387708d3b 0xb3e16782d10375 0x1952168c49d0c55 0x187468d449d887e)) (q (w 0x349627e84729a37 0x1d52693c50f19f9 0xdc1f94be797ce 0x34ae35c824a9a53) (w 0x2182696c5d30bf9 0x25b46434d2f823e 0x7f41394c878732 0x34a61118d289a63)))) (q (q (q (w 0x18aa699c8830d8d 0x16fa34dc6970d36 0x33269ac52d0952 0xfd269bc0af09de) (w 0x21fc3564d398026 0x2224363487f8fce 0x1d4c35386f29113 0x34f61bf87f49a77)) (q (w 0x4c004800f10c5 0x2e042314d3f9412 0x1f144224b818c02 0x350653c83210216) (w 0x18aa6a1c40508bd 0x1aa424a875316c2 0xeec59f4b618e3e 0x6ec3d480a69a8b))) (q (q (w 0x1ea621f8476814f 0x13cc4a14d478cee 0x12a420f4d4989ce 0x42c6a5c52b0a5a) (w 0x1d2c3b24d4d800a 0x18a631487529a9f 0x1d92667cccf1475 0x35461548b890d72)) (q (w 0x152c2a3804f029d 0x355639f8bbe9aa7 0x3c6944d578ba6 0x12a4004841e9ab3) (w 0x21e26adc52b0a5a 0x17245f448798ffe 0x3c46744d5d8ba2 0x29fc4294d5f8b12)))))) (q (q (q (q (q (w 0x3586559883094ff 0x358e3bb83a50b6d 0xbbc62c82eb17d5 0x17f2177c1fd191e) (w 0x163c2fe4d658b0e 0xc2417e82a89acf 0x35ae2708b809ad3 0x35b611382230669)) (q (w 0x2fca6b7cd6907c1 0xcf26b8cc8d06ea 0xbbc4634d73872e 0x35d64a589eb124a) (w 0x27ec49382ef1191 0xc4c1f348c9929e 0x23f41cb8d6c9aef 0x287417788ce91fb))) (q (q (w 0x10e42208d38919f 0x35e62878a789a73 0x35ee58d842308e9 0x19e03384fd08ed) (w 0x35f623b802d08dd 0x147a6bfc10b0a59 0x360e2fe8d81957a 0x1eaa4eec9dd066d)) (q (w 0x145c1fb47ab8d82 0x17f4555876c9b0b 0x362626b85fe9b0f 0x362e08e83a1066d) (w 0x24a26c6caab1475 0x34ac19a4d8f825a 0x1c24387876513ba 0x364e0788c6a9b23)))) (q (q (q (w 0x1c7c1ff86a90c55 0x365e2b289ec9b2b 0x146a6ccc4ab083d 0x18ac37e886d159e) (w 0x2d8624a86a916c2 0x1c7c35484071481 0x35c26cdca55110a 0x9c0664d718e3e)) (q (w 0x1c7c5b04d9d819e 0x367e15a823696c3 0x368620480f30a39 0x5146d1ccab1055) (w 0x16f26d2c1fb0282 0xcda2dec5c30906 0x104412545c3822e 0xef409e8b4e9b4f))) (q (q (w 0x36ae3c2873a9b53 0x10ac4bb8dad8d1a 0x13843004daf8a7a 0x27a6d9c1e71b63) (w 0x9e06680cf004e 0x29f42c084bb0d5d 0xf3c28d862b08b2 0x291c40e8ccd1166)) (q (w 0x210c5d6880d110a 0xdd429b8847107e 0x10ac392861d0802 0x25dc4bf8d910aaa) (w 0x26044b98c6f0d02 0x23fc3a783b10e56 0x198438487791686 0x25e4396897b0a0a))))) (q (q (q (q (w 0x1de449c82750e76 0x43c19b44bb930e 0xe044b788ff0d5f 0x36d6387837506fa) (w 0x17a46dbc4e50c2d 0x71417480b49b73 0x36ee24485e3038e 0x36f61e0834f12e1)) (q (w 0x1cda6dfc8231159 0xa841e24dc18ef2 0x2a641e343c38786 0x370e266844e878b) (w 0xaa435883710ec9 0xe641f382df18be 0x5b21b8c939130a 0x2ad26e2c0750226))) (q (q (w 0x31bc4c34dc78bba 0x372e2d385309b93 0xf8a6e6c6b10ec5 0x26141cc8b1706e2) (w 0x25fa1b8c7811272 0x2cd44208dcf8d02 0x29a46528831068e 0x2bfc395897b1302)) (q (w 0x3e44c38dc10e76 0x23fc1b8896f0e52 0x37244bb85770b5e 0x1b5c30c43718f02) (w 0xf242fa873b1512 0xdc61b889870f02 0x261c39d86d71511 0xdc44bc85a70c32)))) (q (q (q (w 0xdc62fa83c90f02 0x2a2630c86d70ec5 0x2cd429d83471081 0x1c9428d8831149a) (w 0x15dc340897f0802 0x14142aa842b1512 0x1c244bd898112f2 0x1cec57f872b04ea)) (q (w 0x261c4b787791b82 0x24e41b88971069e 0x12ea13acdc912ee 0x370457f897b0bba) (w 0xd3c4c3896f0ef2 0x7ec107891d12e2 0x25ea13ac275039a 0x26243908aff0cbe))) (q (q (w 0x23fc0fd891d04ea 0x261c1078971040a 0x1a042d28cf886e3 0x2bc45498ceb0672) (w 0x1c34387834f12de 0x25e44c3873b0e6e 0x83c4b88dc906e2 0xdc43c1898686e3)) (q (w 0x2bc4482816c86e3 0x1e942a444bb92de 0x25ec0a4816b0092 0x228c5368ac914d2) (w 0xe042ca8b65113a 0x44c39088ff1056 0x394578810f0206 0x29c232fc73f12de))))))) (q (q (q (q (q (q (w 0x25e437c89cb0aee 0x10ac5bd8a750a7e 0x32e451e8981115e 0x2474482897b0bba) (w 0x20ac0a080e10286 0x1e9602281271272 0x25bc655870f194d 0x1e940708b9694d3)) (q (w 0x1141d88a691056 0x25bc32f816702da 0x37244bb8987069e 0x3861b882751312) (w 0x197e37d87011991 0x112a534ccbb130d 0x19845344a75898a 0x2a26070897114d3))) (q (q (w 0x51c47f87eb12f5 0x24e44c283c71912 0x25ea3f5c12706d6 0x434415814919e6) (w 0x1fac6de8a99123a 0x9d44c48dc912ee 0x25c43c483e707ca 0x5ac06d80e501c2)) (q (w 0x1fae4b7837102da 0x2e5e0708baf12e1 0x258c08881450789 0x23fa1e2c36b022e) (w 0x32943f58595072e 0x25ec38f83c512f2 0x394093898112fe 0x5ac63a86810e5a)))) (q (q (q (w 0x261c65d8b9702da 0x37244bb83e507ce 0x1e241b882751312 0x25ea1e2c0e112e2) (w 0x15dc65287eb95fe 0x31d437289810c32 0x3944b887891976 0x25dc4c38721024e)) (q (w 0x38413a89891b92 0xdc40b5816d078a 0x36541198c96972f 0x2adc434864d065e) (w 0x2ade30e872310e6 0x228c05186a90eb1 0x10ac2bb8849156e 0x1b944c0897f0c32))) (q (q (w 0x261c65d8c750d02 0x74418b83bd0bba 0x23fc48e897b070a 0x44439181450292) (w 0x2e5c4bc8af112c6 0x5b40b580e5024e 0x25dc4c18973126e 0x2a243c483711b92)) (q (w 0x22fc13a89890e7e 0xf146b483630626 0x3844b88939130a 0x135c5a08758878b) (w 0x229419784630c4e 0x2b3c3d18ab3103a 0x148441d8831106e 0xc5c6e787210802))))) (q (q (q (q (w 0x155439f83e306ea 0x23fa372c7870a0a 0x15541ba839b18ce 0x1b945468ccb0a0a) (w 0x25dc02a8939130a 0xdb40c746e58f0e 0x7240e183e30bc6 0x2143878043197e)) (q (w 0x43c17781030e6e 0x1e1c65d86e512de 0x59c62a80e5130e 0x26246e48939130a) (w 0x3844b8837104ea 0x1c3c39b46e5878a 0x18746e74a899b4a 0x10ac29d883f1046))) (q (q (w 0x2d0463a89809683 0x32ec544896f062e 0x1cfc39080e112e2 0x25dc2aa82751312) (w 0x1b9409385051b92 0x2a261ba8b6a8dcb 0x261a372c6e5130d 0x25c43728b418f0e)) (q (w 0x33cc48e46e581c2 0x26246e489770dca 0x12422646e584ea 0x38463c897096d7) (w 0x29a44c386e512f6 0x33aa372c0e112e2 0x25bc57884bb0fbe 0x305c48e47df92f2)))) (q (q (q (w 0x20ac47f8141070a 0x14ac02285770b52 0x107a534c72302ce 0x18642508af18d02) (w 0x2ddc3868a690a4e 0x29a639b8aff12f6 0x2e5e11587a3065d 0x1f4455b81730371)) (q (w 0x2ebe1c288a71146 0x28c6b48363156d 0x1d6435386a90dde 0x4f40e88849175e) (w 0x13442f4891d077a 0x13ac4bf86170b8a 0x18c1c288bf0d02 0x3944b1800f11fe))) (q (q (w 0x15dc2cc85a50b52 0xc5c53485290a5a 0x1cfc21587df0e46 0x1c3c395897b1302) (w 0x1cdc57f86610e1a 0x25e44c387871976 0x3844b883c50dca 0x25dc13a898906e2)) (q (w 0x25cc49b89851b92 0x712070c9391306 0x66c2ff816f0b8a 0x25dc45f81e109c2) (w 0x5ac035804300c6 0x216c529891d028a 0x227445287c914da 0x163c39f8757114e)))))) (q (q (q (q (q (w 0x1942021c723070a 0x14dc29e8701068e 0x22fa13aca4d166a 0x154031846109c2) (w 0xacc26e8c96868f 0x67c2fd817302ea 0x1e5a159c1d50336 0x5c423e8c6d0462)) (q (w 0x6e4261858d0afa 0x6ec53e82db0566 0x7543e88ccd1166 0x211c4218bad077a) (w 0x49c0a2853d123a 0x214c197834702d6 0x9d43e187ef102e 0x25cc49b85590856))) (q (q (w 0xec070897d1306 0x1c9c6e74231862e 0xace36c876484eb 0x9d4118837507ce) (w 0x1cac4c0868d12ee 0x1cdc4bd8c210e12 0x10c4c4877b15fe 0x25f41a78971130e)) (q (w 0x23fc4b180e501c2 0x2622118c6610222 0x261c39d877b0086 0x3844be834f12e2) (w 0x44447f896301ca 0x943fa40438462 0xd34043825704b2 0x22b447f87ff0356)))) (q (q (q (w 0xe14195832d116a 0x28ec1ba83790706 0xef44c4872314e2 0x37c4b8891d0ef6) (w 0xd3c18b80d30282 0x260441583fb0aee 0x14b4610897b0a56 0x3184386872b16ee)) (q (w 0x25cc49b873b0e72 0x154070897d1306 0x5b40b38045024e 0x1e1439b40878086) (w 0x2bc2118cb7701a7 0x14b4295846d0952 0x25c4118882b0a26 0x1144c38087069e))) (q (q (w 0x10e021816d02ce 0x22fc0fb8da91239 0x5a402a845b09c2 0x2dfc215853d024e) (w 0x215c4c08a4d14da 0x107c2fe8cb910a6 0xfec0e684510ab2 0x14b429584a90aee)) (q (w 0x8c652b85fe810f 0x247212bc34f17c1 0x1cb42a581470ba6 0x1714070897d0a1e) (w 0x9d6070897d1842 0xd1e2fe8aa90a71 0x30721b1c42b1585 0x25dc2ac842b09c2))))) (q (q (q (q (w 0x22fc48e813d0d1a 0xd3c4b8820b03f2 0x1cec4bd872b1302 0x3844be8aff0e6e) (w 0x10e12b8043039a 0x10a12bc68d083d 0x2e34456404384ea 0x28ec1b8c73f04eb)) (q (w 0x1b662c78385078b 0x2efa021c043130d 0x1ca444b83850dfa 0x161c2fe8855110a) (w 0x1d66037816c8dcb 0x1ce23e1c77b0e6d 0x19d439c47df8d02 0x21263bb87368feb))) (q (q (w 0x17f42c389639312 0x2b5429c4a578abe 0x147a534ca4d14da 0x22744188757065a) (w 0x1ca42c3873f14d2 0x1d92196c5530a0a 0x2f1c1cf83e3077e 0x10ac3468976877f)) (q (w 0x26041df88ff1136 0x1f0c39d87090e56 0x308419689890ef6 0x25c449c898503f2) (w 0x3844be8987069e 0xefe4bd804312f2 0x1cec5af87090565 0xace3bd87c3073e)))) (q (q (q (w 0x23fc1598a531311 0x2eb444288b3176a 0x4f42e78539107e 0x14142a983bf123a) (w 0x25e4070897d12f6 0x261c1a789710086 0xace03583f68087 0x2bfa1dfc6870e71)) (q (w 0x261c0218a7d8f0a 0x31da021c34f12e2 0x11466d882b0642 0x80c5ab839702ce) (w 0x1ac4bb4aa9821e 0x336c646882b0802 0x35542fe837510aa 0x153255bc5870e4a))) (q (q (w 0x154c5b8897b08d6 0x152c4bd4ad592f2 0x258a578c5c50b9e 0x198456a8af1156e) (w 0x1c6c19089870e72 0x7bc482891d0e1e 0x25f40b38169039a 0x10c4b7810f01c2)) (q (w 0x212255bc97912fe 0x26241d283370e1e 0x2b3256ac96f021e 0x25dc20084e11ae2) (w 0x2b3633085870d1a 0x241403783211055 0x43c100816d008a 0x174c6da8d5495e3)))))))) (q (q (q (q (q (q (q (w 0x1c940ed8acd0e72 0x1c3c6d14b778b0e 0x1ce40f78141028a 0x7ac5bb8acd123a) (w 0x1ce25bbcaa912e2 0x25ec5d7c72d0d1a 0x2b545bb855316e2 0x262256ac96f12f2)) (q (w 0x2b544c34b778b0e 0x25fc55b8af1117e 0x10c4b780e112fa 0x14142a98346956f) (w 0x2b56396897b1842 0x26242c38af18fbe 0x305e0f58979074a 0x1f7a63ac42b1839))) (q (q (w 0x25c460b83370e1e 0x261c08781271552 0x10c4b780e112fa 0x4f460b4ca7956e) (w 0x1c3c396833712f6 0x1f7c5548971021e 0x43c0b381ef123a 0x3844be8ca7130e)) (q (w 0x2ade021896f156e 0x173c1d28b77068d 0x25ec19b81db0a0a 0x5040a18321123a) (w 0x1ec037882b16e2 0x59c0b68127008a 0x25c455b88bf0402 0x3844be810f1552)))) (q (q (q (w 0x2aa64bc804312de 0x25e42c4812715e1 0x13342264ab783c6 0x145c2a68af18a96) (w 0x14141b14b778e5a 0x174c5bb897b06c7 0x1bc4bb8b711056 0x2adc0b4807b00c6)) (q (w 0x26040f189790b12 0x1bc4154ab79972 0x59c0b68141028a 0x329e48e8c1783ee) (w 0x5140b54ab7956e 0x33ce03181f71993 0x154c2e7813d068d 0x1cb43ef4cf98a0a))) (q (q (w 0x247467c897b1b47 0x44c081882b19e6 0x78c4bc8589156e 0x295e2e98a56956f) (w 0x295c42a8d7112c5 0x25e44bb8b710802 0x1cb439c86610d1a 0x2adc4bf81e30b12)) (q (w 0x25bc55488ff117e 0x25e4070897d0086 0x258c67c897a92c7 0x2aa447f81e30b12) (w 0x258e4bc80e112fa 0x305c08981031055 0x258c48e8a5799e6 0x258e021896f117e))))) (q (q (q (q (w 0x25fc55bc6810e75 0x1c844c487770e4a 0x33e63968848982f 0x262260bcc1712f1) (w 0x21245b8897f159a 0x2b364bc868d0d02 0x2dc60f1872d0e72 0x147c44288551831)) (q (w 0x2dc44bd85050aa6 0x78c4bc858901ca 0x26241c08d5496e3 0x1ce43bb872d1842) (w 0x5a260cc1e30e76 0x2b544828da5824e 0x25e456686810e1e 0x1cb42a9897a959b))) (q (q (w 0x162456687391832 0x25f45b881e312f2 0x25bc55488ff01c2 0x261c60b89630086) (w 0x247452b88be92c7 0x2c0a52bc1d503c2 0xd8c4bb4acd8206 0x1a344bd8c211302)) (q (w 0x1e1439d8aff0cea 0x2bfa1b1ca570b12 0xd8c2a9897b17c2 0x36421b1c97112f2) (w 0x295e3e183990c6a 0x23fc4b18363130d 0x25bc070897d1552 0x1cec4c343638086)))) (q (q (q (w 0x258e01b824b0c6e 0xcdc19c87c50ebe 0x1c343878ceb1526 0x10c4b78363022e) (w 0x2b5639b89869553 0x13a40654b039552 0x514025877f042e 0xae4035816902da)) (q (w 0xdc52f824b083e 0x18dc39c898696e3 0x16c40078b71182f 0x2a4c67f8d290b3e) (w 0xcf438d832119d6 0x45c0708985066e 0x2aa4021896f06c6 0x305c1254b719606))) (q (q (w 0x14c438d8339006e 0x2dc43af83a31526 0xd8c08b8aa91606 0x92a554c04312de) (w 0x3552581c0370c6e 0x1c7c4bd85591842 0x11c433d844e96e3 0x11fc2518b7112ee)) (q (w 0x7340d380030b7e 0x25fc25d89050496 0xdd44c4851912fa 0x14c42bb850f0a22) (w 0x1c6c19c87c51606 0x12ee340896f022e 0x122405c86e10195 0xe9c2df82970576)))))) (q (q (q (q (q (w 0x51c0d3831f042e 0xc40b4816d0672 0x107c001802d006e 0x5240b4467b8952) (w 0x29e46a0846d1056 0x33ac08b89390cf6 0x7345b8467b9526 0x25dc20f802d02da)) (q (w 0x1f7c4bf867b0d1a 0x33ac54985770952 0x3844be83750976 0x2624021896f022e) (w 0xd8c4c387391552 0xdc25482568977 0x1c6c6758a930fbe 0x1ce425d8337067a))) (q (q (w 0x25bc1b18117130e 0x1140b642578086 0xf6c19e44bb82ce 0x19ee016803702da) (w 0x95c3efc785130d 0xef4653808484af 0x59c0b687a5008a 0x1cb44bd8c21010e)) (q (w 0x21144bb833706ea 0x33ac19c80370f8a 0x1c3438781171272 0x1e9637e8346810f) (w 0x21c4c34845977e 0xd8c070897d04ae 0x2aa44c4804312de 0xce43e28962810f)))) (q (q (q (w 0x45c386870f19d6 0x21c021896f06c6 0x3860a381668087 0x2b5212bc4131b4d) (w 0x18fa021c0870086 0x1f1412540878182 0x28ca4b1c33906c7 0x91431e4aa99936)) (q (w 0x135c0674ad58d6a 0x4f455a4b71815a 0x306609e8a6a982f 0x1cd2535ca4d14d5) (w 0x194c32b4c9b8cea 0x1bd453446538caa 0x173c3004ca790a6 0x1c945e44cff83b6))) (q (q (w 0x369e5198a9b1793 0x18f26d4c42b113d 0x293429c4db58c42 0x372634087349b7b) (w 0x373e086806f02c5 0x15326b2c5611ac9 0x42c4154dd18a1e 0x1ddc6e4482b823e)) (q (w 0x214c37e8dbc9ba7 0x2fea455c6011156 0x10c46e8dbd8792 0x309e2008c269bab) (w 0x22fa6ebc42b0a79 0x4742708b9d040e 0xd4c09a896f183a 0x37544b8804311ba))))) (q (q (q (q (w 0x1be451987ea9bb3 0xe3464e8bc68fd7 0x376e5cc85fc871b 0x1cb43638daf12f5) (w 0x1a04356873508f6 0x17f44298a4d0f0a 0x1884329447b92fe 0x35ba6eec72b0cde)) (q (w 0x11ec3118c9317c2 0x1e54440887d068a 0x28ec1d582d9052a 0x260c49b89851b0e) (w 0x29b46ea89711272 0xadc1ba85fd10a6 0x25bc39f8bbf14b6 0x29b451d8365130e))) (q (q (w 0x1cfc5df85fd10a6 0xa5602188dd06a6 0x1e1456f87eb12ed 0x25fc3608ddd1302) (w 0x1cfc14a871f1b0e 0x29344c38dd512e2 0x1cd214ac5fd10a6 0x36ba23dc72b0cde)) (q (w 0x1cac4bd8981026a 0x293402188dd0e5a 0x214c14a89890f86 0x261c6ea89710bfa) (w 0x19be3bd8afe852b 0x2e6c3f5c35312dd 0x16244c488ff073e 0x15dc02188dd0b0e)))) (q (q (q (w 0x37544b889870f0a 0x10c1a988dc97c3 0x25bc1cc8b9a9adf 0x25c43c285771ade) (w 0x261c14a86231baa 0x37641cb896e9adf 0x26242c788ff06a6 0x2bfc4bd842b1ade)) (q (w 0x19d44c08be112f2 0x25c402188dd0f0a 0xa542bb89871baa 0x36ac4b84be18c46) (w 0x2f865f089871baa 0x35be29e8abb0c99 0xd4c4b7811d1495 0x23fc34087350e1e))) (q (q (w 0x23742c3858f12f2 0x25fc14a87850086 0x37544b8898717c2 0x1ac45438dd29497) (w 0x1e145258989150f 0x37544b88be112fe 0xa5614a8577130e 0xa544bb8adf130d)) (q (w 0x261c6ea89710f0a 0x25ec5d78976852b 0x10c46e855b0aca 0x143c2944a4b930e) (w 0x1e141c68c8e97c3 0x79c45f81df11fe 0x292c14a81d7123a 0x261449c804311ba))))))) (q (q (q (q (q (w 0xa564c38dd512e2 0x2c921c6c7c51605 0x2fec46e4a4b8802 0x32741ef4b038086) (w 0x34c5814daf83fa 0x261c14a8c210e5a 0x2c0e2088528852b 0x308614a8c6f12f9)) (q (w 0x17420280ef0049 0x2bf43cb8235011e 0x5cc261847d04b2 0x1934420817102ea) (w 0x33340dc81bb1b2a 0x20fc42187d1148e 0x207c2ee83bd108e 0x275430e891d039e))) (q (q (w 0x10ac34082fd12fe 0x260409a8c2112ee 0x1cdc39d872b0cc2 0x23744c18973126e) (w 0xe5c47f83950086 0x24e44c28beb059a 0x2bfc4bd83991312 0xa544be89870f0e)) (q (w 0x17c0788158804b 0x84410488bf11fe 0x25f402188dd039a 0x1774535408f852a) (w 0x7fc047891d0f6a 0x92a047c29512fa 0x23c15c89770d0e 0x155c39d83e307c2)))) (q (q (q (w 0x2bfc4bd813512f2 0x1cdc387833513ba 0x1f7c02188dd130e 0x31bc4bb4235804a) (w 0x25ec2ab8135011e 0x25e414a897d15fe 0x10c46e87df130e 0x18d46718988811f)) (q (w 0x23c1f382b90496 0xcd411a8cbf123a 0x25ec387855713ba 0x1f7c4c38aff0e6e) (w 0x237449c898512f2 0x9414a897d0086 0x25dc641881e811f 0x92c2ee89890d0e))) (q (q (w 0x20ac15c891d19ae 0xcdc19a8cbf1302 0x1c24387872b13ba 0x24e44c287370e76) (w 0xa544be804311ba 0xf8c1d583e7011e 0x261c57f897b004a 0x92c14b83c6811f)) (q (w 0xcdc19a868114c2 0x1cdc39d870f13ba 0x169c3b54235930e 0x1ed627d86f28987) (w 0x23c0ff80250469 0x92a047c29512fa 0x277419a82b90d02 0xf8439b873b0e1e))))) (q (q (q (q (w 0x2d044c38025011e 0x23743f5829512fa 0x158c61340258086 0x23740128bfa811f) (w 0x100428e40258086 0x142c1a340438abe 0xa562bd85c7046b 0x14ea3efc4fb0c2d)) (q (w 0xd429547eb826a 0xef40dc482b8a52 0x294c2e988b50fa2 0x23fe0398b72917f) (w 0x34a248ec1df0c05 0x24e619e83370642 0x25e607885890a39 0x17f24bec68d0e65))) (q (q (w 0x154c2e6858903c6 0x260e3bd8b0e9303 0x4f42e781d5068d 0x29ae27d860e94c3) (w 0xcf25a0c38116c9 0x1cbc24e4bfb847e 0x30860fc8166893b 0x922613c72f0a99)) (q (w 0xc3c5af4c838586 0x335e03f8168997f 0x1e421b3c72f06cd 0x14b26eac3f107da) (w 0x13b430b4dd98822 0x152c266854c9bbb 0x378610781669bbf 0x58a6f1c72d0a95)))) (q (q (q (w 0x25e26f2c1f700f2 0x12a429649798ac2 0x34d42954de78a56 0x37563338dd49a6b) (w 0x2b726f4c1db0bf9 0x1cfc6df8deb8e7e 0x37b6330873a9b7f 0x37be2a3804f0a95)) (q (w 0x5346f8c4470a91 0x1cb42878dee9be7 0x5360a685509beb 0x18f2639c72d18e5) (w 0x1e0c55b4df78d62 0x37e60348a8a956f 0xfbc1f6855b0fd5 0x37f62e68dea9bf7))) (w 0x2de45be8785134a 0xfbc1f6877713b6 0x16fb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,1843241),(18,1376296),(19,515044718053547161499015979150),(33,102762421346446116274118676),(51,1044945627757289607),(67,8560320682280187363476),(71,102762421323924269040902169),(72,1040455222470844551),(80,1139534415078768788),(81,314292731255246468189317730161955249549109068986220561),(83,556749474090244277097970156648469169831942),(85,38884340957047103400135936313234882695),(96,124806717800596),(105,16712122561),(108,10404368998033204142103),(112,968361891486441620),(115,1002751380351690879196421210116),(148,14647012050794166018052),(152,999917328266420359),(166,74357129229057803179778183),(187,10404224882845128286229),(188,1130538760830238870),(190,1270082716897075218),(193,66499000599473590939918484),(203,16783410208714565355257269412828520470),(206,136904970149960),(208,837758051981418645),(216,66497856896837421320347788),(262,812120101089506725772176728081),(278,2535603289261842429467073706270749),(280,14056855885013754445856),(282,240188780772735502629034262550),(283,10773132750418941878276),(292,810742502202318980),(293,1026915284316102788),(294,1026919682631049348),(299,7859218307238809895077),(301,10847144907794660253702),(305,9150296698026378043465),(306,126455515512999),(307,126455515504774),(309,1720443782971269151),(313,62870636594538024132477063),(314,14130768977492932526140),(315,1134993975838171159),(316,2109625641027444646753116438708246),(330,37782510941183411803652118),(345,63778253305456582278062212),(350,633901773306272447823716139170),(359,86441664311034065799340054),(360,881448370657337264750505599044),(368,9335106449725394895010),(375,77379886400857008009109649),(377,37783211921961261162004511),(406,4612122919274128515125),(408,9298023808193663434908),(417,9445746393866908729503),(419,240188780772721991280060792854),(433,68915450241121649538793604),(435,1040449725517078678),(436,126035017979635242799349786),(440,1724947384545017916),(452,117268165960611931365933084),(454,70427197824966591354544276),(464,8633927506343123763357),(479,136905708314825),(481,12886466718),(482,4612208487667383910460),(485,4612122915425703477313),(500,80273342496835),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(517,11953940565911115702276),(526,954875284611965060),(527,1026932878649892996),(528,1026937276696404100),(529,1026937276964839556),(538,12027736546106405347334),(539,12027736550504854511622),(545,1153027619627049120),(549,963883583378350214),(550,1035941177416278150),(551,1035945575865442438),(558,1031423832416747653),(573,140754200355045),(574,15053020595190753755202),(576,923326993851793540),(579,932334193106534532),(582,986377388634980484),(584,119860593524899),(590,8781695141208057897161),(605,87971199090823),(609,9445872506202488479932),(654,12544200349672429617172),(658,2352999702199755993894608833871892),(676,122060220711062),(679,1013428127551529110),(691,16644571177),(692,210015110414430),(693,129661795582611912733114394),(731,1153060606586618013),(734,1135030266232471708),(737,959370086871089305),(783,1837524729771876418),(788,940872213290279995358088757317),(794,9445872513349582291125),(809,9187586565073144701154),(815,2535588435190223010516664742019092),(823,139104932782273),(829,77680752796699210191896709),(845,13134604256868827963460),(846,25636462686),(854,1639370194458083372),(855,846776247694631065),(861,9335097462319832735940),(863,1135037413527748780),(867,1648378493358686254),(871,131407076245678),(876,37783211944483107388170269),(882,309514329740854972839673200669),(899,15790962430028167135282),(910,9076816018191838306482),(920,17181909223),(940,720660062952104069),(966,14351864145614343290884),(967,136905708339393),(968,13208337187768711561257),(969,14647012050793696116740),(970,14352044302795457003554),(971,15089733908562725355524),(972,7748447747163028619411),(973,262470492148165809933201719312),(974,1445724207648047164),(975,93394131665628081068408852),(976,968391031027835033),(977,3547445),(978,304562569583731467790135328790),(979,2535603290470878943056945564057636),(980,8560329699926614810760),(981,13208945174268498190374),(982,3547409),(984,3252501),(985,3350805),(986,9445795942809799827632),(988,141574247927619700844751997859378682314760),(989,3547417),(990,10441334576763365851202),(991,3318043),(992,3350811),(993,139104933036225),(994,99517749108884),(995,3514653),(996,3547421),(997,3383583),(999,3514655),(1000,3547423),(1001,3350817),(1002,3219749),(1003,3252517),(1005,3350821),(1006,3350823),(1007,1153045214564786336),(1008,4612077878328575647773),(1009,130870057112246264401264648),(1010,14499618272979467206722),(1011,14942340130748496445506),(1012,105564391800896),(1013,12617969311018801217561),(1014,15089914065743839068194),(1016,117658348609669),(1018,16712122599),(1019,2535603292888287698282355087507488),(1023,3547447),(1024,9482639885309171630216),(1025,126035018123768025208995866),(1026,1711436585663029340),(1027,80273342496803),(1028,117659019165721),(1029,1967626490880917485956264448360480),(1030,3547457),(1031,3252549),(1032,3252585),(1037,14130498728526183006240),(1038,3481929),(1039,12618036865012607475737),(1040,1787985133870800962),(1041,15385134060406556999730),(1042,309511307094237514745600253972),(1043,107598678058756989319151652),(1044,80273342496875),(1045,120960574963845),(1046,1139542110049312935),(1049,2941269),(1050,41209739364325342132680246745442697281),(1052,35062427851553545898213396),(1054,66497856797758229383905413),(1056,13208332683068834390054),(1058,20771540433842114880613154476613959702),(1060,16980582646),(1061,1026900988382969956),(1062,1130533264211607716),(1063,900800198816596040),(1064,954843394345042004),(1069,3514721),(1070,864771401797632064),(1072,1134987379439861884),(1073,963850593599782998),(1075,1866199586675050474065357273464840),(1076,3449189),(1077,3481957),(1079,6896583820305423996690734640431124),(1081,3449191),(1082,77380587377131808972079252),(1084,2941239),(1085,1035908187637710950),(1087,269902968788186869195566759980),(1090,3416405),(1092,1837529677708247086),(1093,9298185943824139460677),(1094,103065206253218178899132484),(1095,684627416702812184),(1096,1153045214095073440),(1097,1008886589873487968),(1098,810728206269186100),(1099,102763306749625409194074141),(1100,657604719426961424),(1101,3579060210201176481821),(1103,29319845722928921512034336),(1104,9445872497405992804552),(1108,1117002664724062233),(1109,1967626490881175807928938180894742),(1118,77682671420237203461447816),(1119,4612122885185509474326),(1122,19275895277160943792953526191078539286),(1124,77379074744117759553290256),(1127,633894216007091187666863816720),(1138,1031448024021803144),(1150,106115020120092),(1151,761196308493181061),(1154,8412530547011919970441),(1165,968358042658701342),(1166,106389051208817216625811481),(1169,689133764974657566),(1180,887312492832915590),(1185,136354073264332),(1186,76170776109298042581254292),(1187,1031423831812767891),(1201,8412530547011919970436),(1202,1013420430365892744),(1210,8486403092793753395252),(1212,12544222866020157857817),(1214,140754200477897),(1216,12986944724889839869981),(1217,9335178538107838931125),(1223,65969876107670226027881696733656432644),(1235,815249400431542405),(1247,810733703222796349),(1249,1153045214564942031),(1251,7859263343234412232836),(1253,544757999263912821904232202372),(1254,26125523834744210752942738446213621525698821931025),(1256,1117009262330716185),(1257,7047444454062500708488),(1258,633896030576466281221019943071),(1260,1616840099679748127),(1262,103366241173637),(1305,103366958043230825345597513),(1306,9445602264932722991264),(1307,99517413433477),(1308,846776247090651269),(1309,210015110283326),(1310,210015110225951),(1311,12617996333166656921622),(1312,7708157486397560813708492415868996),(1313,210013029818430),(1314,197369719930942),(1315,3416421),(1316,108313439240333),(1317,19275915559573569796066474858685693972),(1318,3383639),(1319,103669226351078687398985736),(1320,2089320948503085798949074168365064),(1321,210015110307871),(1322,3416445),(1323,9445872513347166314664),(1324,13023964333070359560284),(1325,2535603292888878138225496202870816),(1326,309521885785522518650746675232),(1327,125355601207437),(1328,29319845722928921511714845),(1329,9445746396066401747101),(1330,12617996333166656643094),(1331,9445872506202152935572),(1332,15237560095721581633618),(1333,1153045214564942025),(1334,3383679),(1335,3137917),(1336,37783211921961260960677919),(1337,1013430327111630998),(1338,963885232645791878),(1339,959382182840926341),(1340,959382182841196677),(1341,1130520617948717189),(1342,16711868609),(1343,194071185047614),(1344,1067452076055625780),(1345,1157564209166024768),(1346,1157562001754161216),(1347,1153060609539743964),(1348,14020520895449146540148),(1349,1013397337601654920),(1350,8633945526239057166495),(1351,869282149525799048),(1352,13208364209916567396422),(1353,990909030104211609),(1354,140754200109225),(1355,1139547610023534761),(1356,1135011022027219100),(1357,2810197),(1358,9076870068535266418886),(1359,1116981224716894238),(1360,19275672069133640936976286897315938316),(1361,274854729019115366590001463342),(1362,869283249036984350),(1363,5645379301272462032926),(1364,59489889652982095774036266286032928806),(1365,3137889),(1366,14130642861308324216864),(1367,103669669072943054303297556),(1368,2352992273350557568511282491457556),(1369,15237560107816880586802),(1370,287230502265566441726428758036),(1371,16711983329),(1372,64987179143083960426365063),(1373,2941271),(1374,2892117),(1375,8707894651363880632489),(1376,103668968123693699798007840),(1377,240188780772721991280061104160),(1378,74357498236005668642955430),(1379,15790975944126792171580),(1380,3449173),(1381,210014103650387),(1382,103366240968851),(1383,3514709),(1384,103064505213886385210654752),(1385,990909030104408265),(1386,1044961022799421613),(1387,210015110414398),(1388,6863004042621361627236),(1389,999917328266346631),(1390,210014908956737),(1391,17181909193),(1392,689132662241525788),(1393,5940558740998611959838),(1394,12986944727638753280032),(1395,70729281728435107755532450),(1396,959379434061930644),(1397,1153027620096778400),(1398,67101249760377172994998414),(1399,1153045214430568608),(1400,609136020496080754009288392838),(1401,7379386762146062336052),(1402,1116976830227316788),(1403,1153060608197492924),(1404,1153060608666992819),(1405,959366236701114504),(1406,2150158270771006118241827568320546),(1407,17181909207),(1408,140750910832712),(1409,1031445275242807497),(1410,117110606307475),(1411,136905708085417),(1412,1153027620231151785),(1413,7933005284632488460420),(1414,846776247359185044),(1415,9445872513898734166197),(1416,120960709206164),(1417,8560185559446818193543),(1418,9445872513898734067869),(1419,5192923326925279062997258722361504),(1420,37782510954696409239257119),(1421,1044947826982305928),(1422,1053947328648847525),(1423,136349240836228),(1424,1153060607593390268),(1425,2924885),(1426,19275915559573569796066474858350149652),(1427,9297843613625530097688),(1428,131407076188334),(1429,1044941227764777096),(1430,725165861937872926),(1431,127554691555464),(1432,8302021239698682462343),(1433,1013428126947205270),(1434,3383655),(1435,210013231210558),(1436,9335052421375286984858),(1437,9445872500154973159629),(1438,9445872507302470000816),(1439,14905446625006743552034),(1440,14020088509750529499165),(1441,9445872513899069612189),(1442,140754200363223),(1443,8781695137908314874032),(1444,77379886544987041975279776),(1445,8560158544446727987336),(1446,9445872504002324045993),(1447,115465033769530252841173014),(1448,15237433991633413062678),(1449,959382179284066437),(1450,38884624925633510633441467725497163912),(1451,869294244422164616),(1452,703187724824897537175839735820),(1453,7822108621017824526366),(1454,905329639316308104),(1455,9445872482559699689625),(1456,2535558722513623083577969096663117),(1457,114852565098911131708653597),(1458,1711436585662906428),(1459,84122571907081),(1460,117659019165749),(1461,1035941177416278153),(1462,227057540538399),(1463,7822320290747717984280),(1464,53199193144132843315724369),(1465,720662262310830213),(1466,8560320698775009566884),(1467,75264118741668453634171014),(1468,12618009843965539008582),(1469,3449175),(1470,9482747903526145024067),(1471,3449161),(1472,2109610787560398836092709978243080),(1473,2150145892881844370974053398265860),(1474,2109610786955935926285395390889992),(1475,8744801622820511883400),(1476,9335106447525834768546),(1477,14020592917858611003452),(1478,15385147574505182036028),(1479,13023964333070359429180),(1480,2535603292888472287334577115463712),(1481,1153027620096827559),(1482,103064763441275221303656456),(1483,130872307921278477994967060),(1484,194071990353982),(1485,77380587534779238151790760),(1486,564567155771003225575670390932),(1487,105563317248024),(1488,19275773560420401101984635569293131793),(1489,8458052039456695282286245492465732),(1490,109413085282471),(1491,105563317149720),(1492,15827743316089871466576),(1493,4612122918174683955231),(1494,3514711),(1495,16711868617),(1496,103366241001619),(1497,210023566000190),(1498,102762273731957281459183645),(1499,140754200363239),(1500,8412616123095850721344),(1501,12581116359116990382112),(1502,12617996333166656921670),(1503,2535603292888472296343975930331168),(1504,633901471222454571343560704204),(1505,12654903335411828588576),(1506,3514697),(1507,77379886400854259230040221),(1508,102762421323925919114084425),(1509,12987449133546133454880),(1510,3121493),(1511,38552257109160264874569080884609851412),(1512,7708157486397560741648699153154068),(1513,1153052362330144849),(1514,633901471222454571343560442028),(1515,117658348167263),(1516,8412616116498780954676),(1517,1071984268623085677),(1518,12581242475301330321500),(1519,70730683680981960566825122),(1520,120960709206212),(1521,14610298719827390726178),(1522,309521886043754414385807376404),(1523,7708197100478817945883887129886780),(1524,14610298737421724516418),(1525,8633945525140149616802),(1526,109962437656601),(1527,59157542297214160414181783057531052100),(1528,14020088509750529646652),(1529,1032479775975929111078129664060),(1530,2352999700990719471290939779293204),(1531,2924873),(1532,103366958029716727928602697),(1533,1031427680908943508),(1534,12886376473),(1535,9335097462319832473764),(1536,864776896871931929),(1537,37782141889192951520952351),(1538,56497301374353818056886856690868830228),(1539,1540284404713824326),(1540,106389051217826615440678937),(1541,138549740404761),(1542,19275672138467955724088101795205906440),(1543,116561118134297),(1544,15772155929),(1545,16644472873),(1546,8560320698775009263749),(1547,287230502265566441726428831764),(1548,12617996332616766791711),(1549,66497856775239681491239059),(1550,240188780625143531241661005846),(1551,1031445275242299525),(1552,869282149525799060),(1553,117660629778473),(1554,117660630450262),(1555,1040449725517054102),(1556,9297861642867715055701),(1557,1139527817807241364),(1558,1157563659410440245),(1559,1157563659410440256),(1560,716156463458951304),(1561,157908964938879235701076567981177285410836),(1562,309521885637935051961304080413),(1563,116561118134325),(1564,1108007568553975958),(1565,106389051217826615441072201),(1566,905316444572688532),(1567,7084252354570109820981),(1568,117659019165761),(1569,20771662175342365051649850821272903697),(1570,118211795779732),(1571,2352999700990719471290939779293209),(1572,7416352313389977116820),(1573,1720442133703827487),(1574,2535603292888287801877792377241620),(1575,37783433260371048564957213),(1576,26599578134324323012624415),(1577,9445800442560800989344),(1578,87971199107205),(1579,125356405981225),(1580,633896029395861152452834492561),(1581,841837009925958029095454613524),(1582,102763306745121808962527257),(1583,1153060604975915181),(1584,16712007895),(1585,2535603292888140214412753074626580),(1586,309520071917123700996058619924),(1587,37782178872765186920652820),(1588,62870636662092569238446216),(1589,102763306749625409193877524),(1590,17613853160286055090968586459025743899),(1591,16711950537),(1592,3137895),(1593,136904768757975),(1594,2089328377956747197197808744792086),(1595,869294245831483545),(1596,136904298913985),(1597,9076811512392852299974),(1598,135802303979668),(1599,1108009218089869510),(1600,84630378686068663586553864),(1601,1067452079008948356),(1602,16711999689),(1603,869298644079460476),(1604,8633945525139679756445),(1605,102762421305909871135719444),(1606,8458230324885248585012813404741700),(1607,77379886400860856299806865),(1608,9445746381770938777757),(1609,1026924081684324520),(1610,107900466719729889510457352),(1611,274853821881965740856030101538),(1612,14020088509750059696157),(1613,140754200477927),(1614,8633945523490613641361),(1615,869298093987987519),(1616,16712007905),(1617,91819959591047),(1618,287233222348656069942127542292),(1619,13023928288878298587218),(1620,3189150858733221330172583010611119795462086660),(1621,815249399827603589),(1622,116558836432959),(1623,13208364209916567396393),(1624,7822306782151550607506),(1625,59155838735741777242160202555335680068),(1626,7932901679850289528979),(1627,1067447680156934276),(1628,16711999717),(1629,136904768757953),(1630,846776246755106969),(1631,9445872482559229927577),(1632,9445872500153832251552),(1633,968373436358566035),(1634,1116998822943662096),(1635,103065538357668497993728060),(1636,720663361822457991),(1637,77379886400860856299815071),(1638,3481959),(1639,37782510954696409776373792),(1640,138001327235220),(1641,3579078226249960112160),(1642,56497382744171945496208457852261122116),(1643,905316444102901908),(1644,14130629347210840154134),(1645,103366240837765),(1646,16644243497),(1647,12986944727089064181789),(1648,1153060609606852796),(1649,562998337772101663),(1650,6896633338210592205112010542325842),(1651,12986944727089064615968),(1652,2352999702804366491168060356165652),(1653,959382182505652377),(1654,1153060607593251003),(1655,124807187701924),(1656,25942836127355921462632720756362311845709443399697),(1657,87421443252359),(1658,1026918033095172228),(1659,887303695062114436),(1660,16980582615),(1661,210014103674911),(1662,990909030104211613),(1663,106389051190802268360810527),(1664,1139527817807634633),(1665,990909030104211589),(1666,1117015317564457119),(1667,62871559003799854343397511),(1668,1720442134173540383),(1669,115758115495227372037423126),(1670,106390084249003342833516576),(1671,968387732626989206),(1672,14020088509750529499195),(1673,14020088509750529450013),(1674,1117010915759415428),(1675,210014908588079),(1676,3791284592382776944835789979695616435442204676),(1677,13208337187768912502791),(1678,869298644079050780),(1679,107598678076773038438522948),(1680,77380587498735597255950484),(1681,210013029646395),(1682,8560194582591139094664),(1683,990910129817165981),(1684,108312969494662),(1685,9335119979764321132676),(1686,12986944727638819995679),(1687,76170185763930494244798588),(1688,62871263855894124295159943),(1689,1783486482179801134),(1690,76170591758968490734878868),(1691,7637744768021773295756),(1692,579421832775745762476176982148),(1693,7707949544813121051686121228894300),(1694,170158797070213366351379405195609278300164),(1695,981902380337037398),(1696,64383048432313003744182419),(1697,812120101569158100485777981445),(1698,14905446627756327927842),(1699,1040449725382860936),(1700,136354073288905),(1701,8412674679794329354372),(1702,8412674679794329624723),(1703,1153060608666992827),(1704,633901773896631307477961785506),(1705,74357129229057800495366290),(1706,309520072249205632218914324512),(1707,309520072249196622818757050399),(1708,70730204155725630730969234),(1709,579424855201015800836289790100),(1710,14610298741271156064322),(1711,2352999702804218903692025400631321),(1712,12581228961202705154098),(1713,1139547608681193629),(1714,106390084249006641368006681),(1715,106390084249006641569333277),(1716,1053948428160475298),(1717,2109610787560398804564761391538184),(1718,12617949347),(1719,2231322579063310946033274303594518),(1720,8458212976799737115084156371116100),(1721,869294244891959444),(1722,77378632022259989718745104),(1723,1153027620096704657),(1724,968391031363379333),(1725,70126110207819738898301060),(1726,1044949476249747589),(1727,959382182505652371),(1728,106691983639995675218427924),(1729,2352999702804366491168061698342932),(1730,968389929234120836),(1731,36876296218843253006073888),(1732,12987449133546267705376),(1733,70730019575680607756501149),(1734,194072191680574),(1735,963857187447447575),(1736,77380587620352029118341288),(1737,102763306749625409193877529),(1738,107599010100150317097787465),(1739,1117002665260949529),(1740,1067478469435760772),(1741,126035128835757664656597069),(1742,7674638256168252850309),(1743,10773389459995748507652),(1744,102762421323925919113617413),(1745,16711983319),(1746,84122572750871),(1747,17115859209289541455071325853751853129),(1748,255044967938511265550731649056),(1749,16712007873),(1750,16711753921),(1751,579414276066963901515499298961),(1752,106389051217824415410814993),(1753,106389051217824415410757649),(1754,1062977070912282788),(1755,9445746397715132653728),(1756,9445746389468392456351),(1757,557139212270719285252192338054),(1758,11274821657),(1759,37783211948986708357816370),(1760,139104933036257),(1761,1035950524204638342),(1762,905323041642455173),(1763,287229897655078177119402115092),(1764,140754200477925),(1765,1139534415078654100),(1766,1153060609606852828),(1767,5903665252851260727429),(1768,1108003720128938134),(1769,139104933036261),(1770,1612345296346964009),(1771,103366958029716727928528918),(1772,1031441426750709908),(1773,36875816589985437895344160),(1774,9445746397715132317841),(1775,1108003719927685270),(1776,1013416029299327124),(1777,1121518367436062870),(1778,6235715653377287422097),(1779,117112082899092),(1780,106389051217826615440973855),(1781,210015110283329),(1782,17181909097),(1783,1108007568553951367),(1784,999917328668999815),(1785,999917328669073543),(1786,1121518367436087431),(1787,1139538264443338916),(1788,8301796028927767134343),(1789,1540284404713676825),(1790,1720443783642538049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677564,get4 s2677564 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677564 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3a6ffc3551349 0x143c6804e0180d2 0x30ae0888c2a9c07 0x11e2702ca8d07bd) (w 0x38262118e0789ce 0x2a3a705c7130ecd 0x7342fe4e0d80d2 0x1c4c6f74e0f8aee)) (q (w 0x314c3b54e118e12 0x384e2f3813098a7 0x3856278840f08e1 0x2baa70bc30f0de5) (w 0x10442984e198732 0x38a70ec1171c37 0x50c08183210a2e 0x153c598800e9c3f))) (q (q (w 0x3886289852a9663 0xbe414482e307c9 0x353e3588d4e9c47 0x17946f8c1491be1) (w 0x110470a8b309c4b 0x3762598c06b0292 0x178459c4e158a26 0x389e3c08b0e9673)) (q (w 0x129429487130ec5 0x1a3c39d4e298942 0x26f46ea89ce9c57 0x38aa6eac68d0cea) (w 0x38be4eb8e2d8f06 0x25ca718c67d0e71 0xd9a717c01f1c5e 0x2ab43b943678a2e)))) (q (q (q (w 0xfbc2e68dbe955b 0xc5c71789c907e2 0x36fe5d789c50e46 0x3764719c07f1209) (w 0x45c0b4870d0e1e 0x14fc47181270e72 0x27044578b7b1bf6 0x26342e683cb1bd6)) (q (w 0x27241f783ed1b7e 0x2ebc4e2868d1c5e 0x27063bb8ade91c7 0x2692471c8e313b6) (w 0x28ca471c8e31b5a 0x2eb457f89c50b9a 0x25cc4e78dd510ee 0x1e1439d868f0cea))) (q (q (w 0x26f471789c907de 0x1a3c4b98dff11c6 0x273e0888b1092e7 0x2df24edc97318c1) (w 0x27244ed89c50ab2 0x1cec47189bd1c5e 0x25c06848e392e6 0x1324375409789f2)) (q (w 0x238c4eb49738de6 0x26f6134869491c7 0x11c24e2c43b08ed 0x5242a4806b098e) (w 0x276e2e785fc9393 0x15b45bec44d0a8d 0x36fe6f385bf0912 0x152a6eac1171621))))) (q (q (q (q (w 0x1c5c31d4dfb8a2a 0x38be08189469bff 0x320e31f8c830c75 0x13ec23c4e358e2e) (w 0x38560828e149c6f 0x59a71cc06b02d5 0x1df457b4e3b840a 0xca619488229c7b)) (q (w 0x14a271fc56d0be1 0x45c19c4e418b4e 0xb401a81689c87 0x391e24185f09c8b) (w 0x5a2724c07f02d5 0x12ac2114e339c66 0x21426bec46f1afa 0x27ec00780090026))) (q (q (w 0x40c08988509c97 0x152c2248d849c9b 0xcd2727c72f0a92 0x2b9a728c23f063e) (w 0xbe41474ae785ee 0x1242274e5384be 0x39562378479099e 0x395e01a85270845)) (q (w 0x16245da81d51775 0x1964397844a9777 0x9b422f4e598cae 0x2bf2136c8410856) (w 0x296a72dc3b70776 0x397639085870e7e 0x240a72fc0370491 0xb741464e61874a)))) (q (q (q (w 0x1cfc6c34e638522 0x1dfc3b54e658b0e 0x161c5f94e67873e 0x3c009888e97e7) (w 0x1e62734c8f50012 0x2ce2735c5130216 0x63a59cc59b0a2a 0x13c40074e6d86de)) (q (w 0xdac1544e6f89ca 0xcc01482869ce3 0x39b673681c49ce7 0x2d8e39f838516c5) (w 0x39d627081d90c01 0x9aa569c5a515a5 0x14144624e7794da 0x210455d853c918b))) (q (q (w 0xe045df4e798856 0x109429e4e7b8b1e 0x39fe2e98e789cfb 0x88410e842b0ca1) (w 0x3a0e00f89369d03 0x33ac4a64e858cfa 0x18bc28183fb0802 0x86c10f8a471046)) (q (w 0x47c4d3421b8442 0x40c0898806934f 0x2b2e5658538900f 0x2522743c77915fd) (w 0x3a263308e810d1a 0x2462745c71b0671 0x3a36093813d1516 0x1a40fd880702cd)))))) (q (q (q (q (q (w 0x49c09e8e8d1232 0x3a36344873a900f 0x24da744ce8912b9 0xf8a747ce2b06b2) (w 0x317c5464e9183f2 0x8640fc83e707c6 0x246210cc39912c2 0xd5449f8219077a)) (q (w 0x3a3c46c8e2b126e 0x1a1c6c8873692c3 0x3a04398895c9d27 0x1fec6668e931292) (w 0x246409e8961069a 0xd5449f83990432 0x87c10e8e8f11b2 0x1cec3308e2b126e))) (q (q (w 0x86457f89508433 0x24662878dd88433 0x38c210cc21912cd 0x1ddc4b349618e56) (w 0x44c19e42198432 0x2916522864e9c63 0x1ce2747c4ab0839 0xd5449b8e938d1e)) (q (w 0x3945e74e958e5a 0x3a5453e893e9d2f 0x3a6610783e49d2b 0x3a0e65d868f1d05) (w 0xd341aa8807126d 0x254410f821d0762 0x201e741893f1d2a 0x201c74dc35711b1)))) (q (q (q (w 0x3a22403ce83127e 0x1fec6668ca11d0a 0x1fee74a8951100e 0x87c39085051045) (w 0x1cfc10d42218442 0x2564740871f10e2 0x25ac33a868112ba 0x198474a89510432)) (q (w 0xd6446c868d1292 0x86c34789368437 0x1ce43878e428437 0x1cfc2e6876c900f) (w 0x1fc0938afa91b3 0x88449b834d129a 0x22d445683550ffe 0x1cfc2e683b115ba))) (q (q (w 0x3a544a8821f043a 0x8644b587fb12aa 0x36ac49f421d9d36 0x36aa10ec21b043a) (w 0x22b456e421f8436 0x254439f85cd0442 0x255410f893f1d2a 0x86610c896b0ff6)) (q (w 0xdc49b823f083d 0x1c346f3852d06aa 0x253439c8807022e 0x24fc10e821b0432) (w 0x87c49f8e9b043e 0x18fc359841c8433 0x1384301421b8c7a 0x87e2898d40843b))))) (q (q (q (q (w 0x88632c84c51cb1 0x39423fdc1f91c09 0x8644b349498716 0x25360eb89da8433) (w 0x24ea3fac72b0fe9 0x17e24a8c219069e 0xd4449d49558b9a 0x186210cc9370432)) (q (w 0x1e147154937898e 0x8644a8893f1277 0x24fe039816c8433 0x10721b3c14306cd) (w 0x13d43794951806e 0x16ac62949598d6e 0x16de1cf85b692bb 0x208210cc21912cd))) (q (q (w 0xfc430f482187e2 0x187e2548e5687e3 0x39324b3c50f1bc5 0x1dfc2db496b822e) (w 0x194e39586528b6f 0x2a1a4edc4a31c51 0x19e47294a878eee 0x22862cf88a095f7)) (q (w 0x366a10fc011043d 0x2c5bb4c538b22 0x35062b28db296ef 0x23125b1c72316c5) (w 0x45c4e548c58aaa 0x2e8e3928ba29397 0x197a467c95b119d 0xd433d465f8dee)))) (q (q (q (w 0xcb62e6832c8cf7 0x2f9a623c1df188d 0x16445b04be78e3e 0x2d860ef8d5e8b23) (w 0x1972455c5cd1155 0x32ba32cc6590e16 0x144c6a6465d8cca 0x231639288c4995f)) (q (w 0x1b62623c561188d 0x15845b046d98e46 0x11d401a8d7a96c3 0x261c0368b1e9a9b) (w 0x15e42c2847c9abf 0x86407780e69b37 0x3be0098d5881cf 0x4741d28cd11629))) (q (q (w 0x325c4104d598b6a 0xadc16c836517c6 0x20143a98a3b0eda 0x295441188031166) (w 0x35c51f883f175a 0x1c84471831d0272 0x2f8a410c2190a0a 0x1db415b82d906ca)) (q (w 0x22cc40287531476 0x14ec41f8bad14aa 0x1ec43c6842d027e 0x1ec610c88e30f5e) (w 0x28ec15b83651a89 0x295445988050ea6 0x351610c883f175a 0x1a743a982b717c5))))))) (q (q (q (q (q (q (w 0x208c55988ad113a 0x8641a583650776 0x3f40ca856a9b67 0x208c402832708fa) (w 0x1dc445688b314aa 0x109c21583f11b66 0x43cb8d450a6e 0x238c09f81350f26)) (q (w 0x1ab20cac2190f62 0xd941dd879510fa 0x20143a98a3b056e 0x20fc5d68a551166) (w 0x1c844108195147e 0x100c20085550a0a 0x2aca0cac21907fa 0x4e41a5879707e2))) (q (q (w 0x14e451d842d0856 0x238c5268a6d0a6e 0x65428f434b8432 0xd2c44e88310eae) (w 0x155439084010806 0x1fb444441958a0a 0x10ac1b283bb056e 0x1a743a98757084e)) (q (w 0x229429b8a3b0eda 0x20c45678a4d14da 0x155439081950a36 0x146a0cac2190a0a) (w 0x1c2439a434b972a 0x1d242d18b1487e3 0x1c247498b9a8ad7 0xe943bb8b1515ee)))) (q (q (q (w 0x1ec657f89ac8b47 0x26c44b882531082 0x2ee42af8c8d10e2 0x1a344d989b11352) (w 0x198434786750d02 0x1ddc39d83a50eee 0x16bc2da89af1356 0x21022d1c5a30aee)) (q (w 0x9b431748059066 0x2cd440e886b1043 0x14145e48831106e 0x20ce392861d0aaa) (w 0x7c4d747b18f62 0x26ac5dc87b10b12 0x19842d189030eee 0x19d44d9868f12e2))) (q (q (w 0x1a344d486811362 0x1ec6255876a8b47 0x1a3c3f44b95883e 0x33ac1c68e428fd3) (w 0x45c39b870d0e1e 0x1a3c2d187e9071b 0x168e3bb873b0eee 0x18f43f4c4a912a1)) (q (w 0x25463588a870c76 0x31aa543c1351949 0x1bfc3828757179a 0x18dc20f4d458e42) (w 0x33ac6f38db3806e 0x1a41fb4de3822e 0x88c38d802b120a 0x1936215864c920b))))) (q (q (q (q (w 0xe8c3b54e058c3a 0xc0924e298d72 0x10ac29d4e4d8016 0x1d5c0118d3c9ca7) (w 0x2954442851f0a36 0x1ebc07e4d3d8432 0x1d6207ec2190f1a 0x40c0b347598226)) (q (w 0xd8c721478d8286 0x83c0b64363822e 0x2fac12f8dbe8f5f 0xf5c24787f1050e) (w 0x20ac0b48d3503f2 0x1cc001800702da 0xcf41cb83990e1e 0x1c6c53c8117047a))) (q (q (w 0x16fc2974dbf934e 0x395e240848d07e6 0x395a72cc4e11755 0x24161118117120a) (w 0x4f42ee83bd169d 0x3a0612e8286969f 0x224a741c27d02c5 0x32ba742c1450282)) (q (w 0x12ec61e88931c5e 0x2a5450a4e89822e 0x38bc19b8caf07b6 0x36fc74481170642) (w 0x2a543868de29d2b 0xf6c14782870e6e 0x2c1c6f14e9b87ae 0xcf4387871b16aa)))) (q (q (q (w 0x13450a8e9b066e 0x224c03481690292 0x284c74481f91d2a 0x2d725aacdbf022e) (w 0xfcc03f8169009a 0xc846f3852d083e 0x2fec19b8d6d0e36 0x15645d54e89822e)) (q (w 0x27b428784e11416 0x24542c786911bc6 0x3a6c46889331462 0xa0c0b6820b03f2) (w 0xe5c1cc811704fe 0x9fe6df8b551d12 0x36fc1478e011209 0x241611f83970732))) (q (q (w 0x2d561eb828102d9 0xa3c482807f195d 0x241608b8b55047e 0x28ac15482e717a9) (w 0x9f40b683db0e76 0x8fc13f8b55120a 0xe641ca81170446 0x9fe6df8e890716)) (q (w 0x1a45738e810551 0xc8469a8e57091e 0x9fc19c82270e36 0xe541cc838b072e) (w 0x9fe6df81171d12 0x22ee45d81e111f5 0x22ec0ea81d91171 0x241649b86129177)))))) (q (q (q (q (q (w 0x4d409c813f01f9 0xba41628e70926f 0x71c57681ad035e 0x42c4a38cae838f) (w 0x134028854895db 0x114024854896ab 0x1cbc21f8c7e9b7f 0x10d640a843498ff)) (q (w 0x125e30084970bf9 0x31b240ac2191951 0x8640514c6d8432 0x32a610c8cf08147) (w 0x2e0a64bc219192d 0x8643cb4b838432 0x1e4e10c87928f2f 0x2cfa000c2190001))) (q (q (w 0x8644e64b3f8432 0x1fb610c87ec939b 0x1e525f1c21917c5 0x8644c747958432) (w 0x33c610c8d18931f 0x4a257ec21915f9 0x86472d41298432 0x34663bb89fe8433)) (q (w 0x378e080810d163d 0x38062a684cd1c7d 0x6e272bc001167d 0x2bf206bc0d501ae) (w 0x180424b879b05ea 0x1a4c03f82909cb7 0x27bc27088d29ce3 0x3a5636786ec9d13)))) (q (q (q (w 0x3a6e16182b90dd9 0x3a762e385791b05 0x292a74fc5cd0ee5 0x3c4494a4b8c3a) (w 0x3a8650980130012 0x104411832701f9 0x8c0cc862501aa 0x1d5c3a98537147e)) (q (w 0x29545bd851f0a36 0x236445688af110a 0x1414471873f1cca 0x11f2193c5cd0e4a) (w 0x10425b86258f2e 0x17e4011840701aa 0x147c28d8537147e 0x22cc4428b7b10b6))) (q (q (w 0x1c9428288ad115e 0x78c6b34ea38b9a 0x336c190888e9acf 0x32246484ea5866a) (w 0x3a9e58488dc9923 0x16ea3d8c4a90f61 0x3aa63b2876b0e92 0x3aae147802b0511)) (q (w 0x1862756c56313f9 0x8945ef4eaf841e 0x28fa758c65917bf 0x11342a44eb38aae) (w 0x35407e4eb59c9e 0xb4e16986c69d6f 0x189275cc2c90139 0xd40b64ebb87fa))))) (q (q (q (q (w 0x14c275ec41d005a 0x112a75fc413022a 0x19cc31e4ec18092 0x3b1638d8cea9d87) (w 0x45c25d83371272 0x536224814c9d8f 0x3b2634f86a50ec9 0x3b2e39f85cd0329)) (q (w 0x3b360b580db02d9 0x18ea767cc970edd 0x3b46351869f0822 0x2df2769c72d077d) (w 0x2df63968df50a1e 0x28aa76ac6870e75 0x122c2428d3f14fa 0x6540ce4ed7891e))) (q (q (w 0x16243b18a2f0e7e 0x1cec1c689fb0b76 0x1cdc3878c771226 0x3a842e6835911ea) (w 0x122c24286a5003e 0x26143c2869f091e 0x28bc6438ec88b77 0x16ec76b46a58546)) (q (w 0x4543d745bb9456 0x3b261a8899e9d43 0x16ee18789850b76 0x10d276bc1350a79) (w 0xd420e44358f2e 0x18f472f863a9db3 0x3b7628688229db7 0x14e276fc10d02c5)))) (q (q (q (w 0x7c0124ee18272 0xdd464c8c869dc7 0x50c0828168990f 0x3b961a7899e9933) (w 0x1a8451586750ca5 0x3741fa46538d46 0x164c5f44ee7806a 0x3ba63c980fd0b02)) (q (w 0xa8c50e8ad90c79 0xa8e351869f054e 0x8da351c04f089d 0xadc31640218042) (w 0x51c0b142b18562 0x3bae16c8afc95b3 0x284a776c5bb1821 0x69c1d34eef8f06))) (q (q (w 0xa040b683370ebe 0xa7440381171526 0x1c3439d85bb054e 0x26dc77287390e1e) (w 0xd3c4db4ef18b76 0x43c1d34ef38b76 0xa7477ac3350672 0x35146b04ef7854e)) (q (w 0x244c1c08c6b0b2a 0xe9a489c0e5021e 0x244c0b6833703de 0x338c4988ef70502) (w 0xa9c14e8a2f0e7e 0x1ddc28285bb136e 0x267c151861d0e4a 0x1c3c3968a091de6)))))))) (q (q (q (q (q (q (q (w 0x1cec77889fb0e72 0x194c5118eed11ea 0x154c777429d9456 0x282439d8ef113f6) (w 0x28ac14e87390e5a 0x23d42ad8eee8547 0x1ce43968a090546 0xa7614e8a2b0e76)) (q (w 0x2614151c355136d 0xa7614e82a78b76 0xa9a2ddc42b1551 0xcd214ec29d0d1e) (w 0xa7451542a78e1e 0x194e028844e853b 0x16ee5268b350b75 0x17f2489c05104cd))) (q (q (w 0x20ca498c5870aa6 0x1ddc39d499f8cce 0x22cc2bb8ba89553 0x45c3868deb0a56) (w 0x135c51789b70e72 0xa746d58aa90dda 0x28242e6869f0d42 0x29b46f54ba998c2)) (q (w 0x27ec2c385f910a6 0x135c51789b71752 0xa746d58aa90dda 0x28242e6869f0d42) (w 0x69c61e4a2f98c2 0x2a4c19b8d3506c6 0x1c3c08b8ed114f2 0x1ce44fd89eb0e1a)))) (q (q (q (w 0x282451785530ab2 0x17d4554848f18c2 0x3bbc6d589b71dca 0x36ac608448f8e76) (w 0x1932247c48f11ea 0x2dec4398a330e02 0x19362e688d9115e 0x123a47ac35911e9)) (q (w 0x1a9476449b78cea 0x123c34789850f0a 0x28ec63888408d4b 0x1cb450482530b9a) (w 0x82c1f283ab01a6 0x26140ce89b71446 0x14045098681143a 0x1a7c35087850dde))) (q (q (w 0x1a3c771848b053a 0x1a94247868d090a 0x123c347898511ea 0x18ac5fb8458833b) (w 0x14b408885be853b 0x1a3c4c244858a52 0x674151448b891e 0x4440b3419d8916)) (q (w 0x122e5e68bc88547 0x18c0b5448f8ea6 0x1a8620085208d3f 0x3b5a352c0330491) (w 0x367c31548f58b9a 0x1b0c3b6462b8c5e 0x179c30849858ba2 0x1e5443e49b78b52))))) (q (q (q (q (w 0x27ae286879290fb 0x4ae09581330f2d 0x1162099c58f1811 0xeb459f49fb87fe) (w 0x46c60f43ad8766 0x1ebe03987ae8767 0x59a1a5c4d70695 0x49c0b34a09821e)) (q (w 0x28760398ede9427 0x193a511c07b019d 0x5a216ac2d505b2 0xb420e464f822a) (w 0x93c1158286945f 0xa8e10182a29753 0xf7a413c401104d 0x6745154bcd83f2))) (q (q (w 0x28ae09f8796833b 0x4ac3cb84330a75 0x2d0e3be8b428867 0xb4620382d10a35) (w 0x39825fbc6ab0ea9 0x8244954c098732 0xec43b74c1183e6 0x2fde1bf8bf6983f)) (q (w 0x11ba638c77d15dd 0x21826a2c67709f6 0x367e0818d6180d6 0x2e7608783971739) (w 0x39861cc878107cd 0x245c5cec2031739 0x16042c986249d93 0xff423e458181ee)))) (q (q (q (w 0x164e1078e6087fb 0x11f2684c7471a11 0x1dcc3b884c10e8a 0x348e1db8d228e8b) (w 0x3b4635886830c85 0x23ea1fec3fd0a35 0x1c4431d4ed783f6 0x160607585809dbf)) (q (w 0x3b96310866d0c75 0x2aa154c19d0551 0x6745a440ab833a 0x2a360ce8a8c9693) (w 0x2f525e3c19d178d 0x6741d04bd5833a 0x2fae0ce8bea8743 0x2f02644c19d1911))) (q (q (w 0x6746654bc1833a 0x2c760ce8b1c9997 0x2752647c19d191d 0x67417049d5833a) (w 0x2e260ce8b8885c3 0x2262cc19d18b1 0x67458b4009833a 0xaf60ce82bc962f)) (q (w 0x3a64ec19d1939 0x674009400f833a 0x35460ce8d508027 0x362a6adc19d1ab5) (w 0x6741774d8b833a 0x35a60ce8d6885df 0x2cc269cc19d1a71 0x6746d74b31833a)))))) (q (q (q (q (q (w 0x2b9e0ce8ae69b5f 0x71a737c19d1cdd 0x6743fd41c7833a 0x3be0ce80ee8ff7) (w 0x3ac2648c19d1921 0x6745ef4eb1833a 0x2f7e18d8ab2833b 0x2f7a776c14110c1)) (q (w 0x2444a47438e86 0xe263ca838897bf 0x21723cacd6d162d 0x3c43d4eef8206) (w 0x2baa778c0090026 0x2f22779c3970412 0x12e422c4ef7910a 0x110c4ea4ef9897e))) (q (q (w 0x394a77dc789061e 0x1a4471b4a9b9536 0x1a140434efd80fe 0x7fc47d4eff847e) (w 0x2f7a608cc11121a 0xce25efc013001e 0x190a780c2270446 0x8ee342823b0d6a)) (q (w 0x3c0e11f8e2317d5 0x1bcc1fd80550695 0xa421a5c23b0522 0xf7a782c41d00e6) (w 0xf92783ca8d15ce 0x39b40e44f0995ce 0x21a059c1450166 0x30f2043c23f0d16)))) (q (q (q (w 0x1fc4b24e6d840a 0x1a1435886429e17 0x3c3e216853a9e1b 0x18ba788c1fb1879) (w 0x9741464f138c3a 0x3c3e09f8f0e9e2b 0x3b5e5968ed71219 0x1ed278bc07902d9)) (q (w 0x37c0d74f198d22 0x3c7605680c89e37 0x3c7e080810d1125 0x3c8617c83050551) (w 0x2d0a791ce491351 0x2d0e1d286af0e2a 0x14a504c1ef1411 0x71a792c25d0162))) (q (q (w 0x46444741c782fe 0x200a08cc8d5020e 0x1b423948038e82 0x3ca61fd8efc9e4f) (w 0x3cae27d86910de1 0x11f2796c4df0c49 0x339c24b812b096e 0x17340aa80f30c02)) (q (w 0x1dfc1f0412b87da 0x6060c08f0682ab 0xdd45c54497835e 0xc3404d44b78c7a) (w 0x125c0d583df0962 0x386204dc181151a 0x395479541818f02 0x2c3a24bc30f0d22))))) (q (q (q (q (w 0x30ca258c39919a2 0x3bca5c5c5770d4e 0x1e5c1fe4c338f12 0x51455343fd8b02) (w 0x1a2c57382908b03 0x58a668c23f1292 0x71a70cc069028a 0x3ac1fe41c78282)) (q (w 0xc0454643fd81ee 0x275272ace9107ce 0xe741c78e9195ce 0xf7a779c7811caa) (w 0xa1a783c33d0502 0x932797c25d00d2 0x3cc6143828f0d0a 0x3aea12dc2d704b5))) (q (q (w 0x30425b44038806 0x1cc42744b7867a 0x984339828c9d77 0x3cce03f8a8a8ce7) (w 0x325c72d82b1079d 0xac630e87730d8a 0x18563be84eb0c29 0x396e3c4830f178d)) (q (w 0x293e2158a4f0a6d 0x1a1476fc6b11dbd 0x7fc77d4f359b9a 0x39b60878e6c9e6f) (w 0x225c2ca8385198d 0x3ce6141816c998f 0x2aee7298abb1081 0x3cee48a80f111ed)))) (q (q (q (w 0x3cf6510888b0c5d 0x3cfe48680f111d9 0x216c51f812b0a6d 0xe22095c505175a) (w 0xd9416c8389856e 0x28ec2b487570ea6 0x310a7a0c73f0b0e 0x16246c04c4386ea)) (q (w 0x318a6c0c5051302 0x21ba631c73f0702 0x2eda402c999100a 0x2aec512467d8cfa) (w 0xbe4143824f04be 0x8f451c80730742 0x25a40a08145163e 0xd5c47b486f824e))) (q (q (w 0x2d92437c86f1e87 0x3d161c085950916 0x27b47a2886f1229 0x21be67189330a0a) (w 0x21bc7a3ce6d1e85 0x3947888f3a9e93 0x21bc7a4891518c6 0x21be67189330a0a)) (q (w 0x3c460a08145163d 0x1d5c6f581991e81 0x20fc5d68a551166 0x161c55a8a3f068e) (w 0x3d0639f85050b9a 0xe5c51c8b0d0135 0x26e454f8efa8137 0x49c7a08a1510de))))))) (q (q (q (q (q (q (w 0x21be671893312d2 0x18ba586c6cb0cad 0x289430e842b192a 0x8ac141827d161a) (w 0x1c5c19b83390742 0xc840bf80e30e1a 0x58c02a8073163e 0x32564b4810f1c32)) (q (w 0x3d0a2cec59d1285 0x7d44f68401192a 0x32567a38ce31266 0x3d0409a8a0911ed) (w 0x338c4998c95142a 0x335c4f64c9590de 0x318c7a280e51e76 0x21bc2828c95122a))) (q (q (w 0x3d046198a14992b 0x26c08788f7026a 0x338c499896903e6 0x3cda77dcc951372) (w 0xc3c64f4f3792d2 0x22947928a3b190e 0x20c4567842514da 0x44c6728839163e)) (q (w 0x1fc0b380e50206 0x4d44f688f703f2 0x28542e68f411d96 0x3bec48a85951e6e) (w 0x24cc4378c951372 0x250a437c50519c6 0x872276c4ed09ee 0x173c51f421d83d6)))) (q (q (q (w 0x1a4473144f7827a 0x173c0ed8346992b 0x3cde12e828e9df7 0x4f477d4f4785f2) (w 0x7ec6e28f109df7 0x24ca7a4c9ed11ee 0x2d0c7a14f4b94c2 0x27b47a48f329e9b)) (q (w 0x3d3e2f489429e93 0x28944628ba91575 0x2ea617c850515f6 0x1b2c7588a750de1) (w 0x8ac14188c5144a 0x2c7c19081030672 0xbe45d4807300d2 0x25a42998b890726))) (q (q (w 0x17a430a4a7593da 0x1d2435b89430c2b 0x38a453a87670ed6 0x2ea60fd8c710efa) (w 0x28c47a18a150aee 0x3d4603c8a8a98e3 0x44c1998e81163d 0x36ea740c1630206)) (q (w 0xa0c4ac4dbb830e 0x40c6dd83391286 0x1cc0348b1f0642 0x25a45c482f91d02) (w 0x36ee518877d03f6 0x1dac3a486b71285 0x1df430a8dbb0ece 0x18567a881fb1462))))) (q (q (q (q (w 0x31c4093813511ee 0xcd2638ca150aee 0x196453a831f04f6 0x1b245a68eb10de2) (w 0x394c2128a250cf2 0x2f244188a4d0a76 0x17a427587df13da 0x2ea42cd85ab1286)) (q (w 0x9ee0fd85050efa 0x1bba5a6c1531e91 0x1d8417c8dbb8d9a 0x2cc58f4e819712) (w 0x32cc059c1030226 0x250c2f484eb1d02 0x1df430a859b0b56 0x28c40fd8b4312d2))) (q (q (w 0x20dc435827b024e 0x14145a684011792 0x3d0c6388a151462 0x282451c8f108bd3) (w 0x17341a34b43874a 0x78c2c4850518e3 0x2c7a7a4cb43122a 0xb443a24f5180d2)) (q (w 0x1bec3cb8885148e 0x227c3b880f710aa 0x260466985cd1d46 0x162428283b11b02) (w 0x4e409f82d183c6 0x334e5a189151e92 0x15dc2c48b151229 0x17a46698f429d47)))) (q (q (q (w 0xa3a2f4ca3111c6 0x1fc3488f2b105a 0x25a45c48a7505f2 0x33646254a758efa) (w 0x1d9c39e8c4b8bba 0x334e3be8e2914ea 0x20fc4f68f291919 0x3a042ee8a3f032e)) (q (w 0x24544a181d309d6 0x15dc2d7859b0b56 0x3d0c3be896919a6 0x2f220cbc3af027a) (w 0x285254dc5051536 0x17a44998a31032e 0x35c35082b0832f 0x342416d817b0d8e))) (q (q (w 0x221c0ed83af19f6 0x12f46cd87c10fce 0x22cc0dd81b919fe 0x1f444428a4710a6) (w 0x16242c28579101a 0x211c41f8a4d175a 0x173c0ed8a3f068e 0x24cc09e83af032e)) (q (w 0x35e47185050bd2 0xef42ee8cd90ee1 0x5ee09e8e270e7a 0x4f40bd85771b8d) (w 0x82454f820f1e76 0x5ee4dc8a150302 0x2eb475188b31765 0xeac0e68a3f068e)))))) (q (q (q (q (q (w 0x1dfc1f08aeb0b9a 0x65e1cc8505061e 0x7340eb809b1265 0x2ad41a380e51e76) (w 0xac647b89690a0a 0x28c40bd81971371 0x7e43bf8e5482f7 0x4f409a893311ee)) (q (w 0x35c4dc839902f6 0x35e4b4886f1462 0x18f425582f91e09 0xcf40608eff0742) (w 0x1a1411f8e6d021e 0x15e60238b1e875f 0x28942158f0b13d9 0xa34339853b00a2))) (q (q (w 0x2c7c4188069149a 0xebc4a2811319ca 0x25a428285190d0a 0xf24717874f047e) (w 0xebe50a8f43143e 0x38640b18073163d 0x7ec71788350a77 0x4f409a893311ee)) (q (w 0x141450a83af024e 0x1d3c4a243af943e 0x5f42e587bc8b0b 0x359c3ab875b093e) (w 0x21544528b590336 0x20ec4428acf0f92 0x16140728ce51d3a 0x282448a838103c6)))) (q (q (q (w 0x4d409c893311ee 0x161c7a08127027a 0x238c28283c9075e 0x26a0bec0d7143e) (w 0x3c3c1fe43af821e 0x22744518a4d1592 0x2fec1ba8b6518ce 0x3b0a1fec5950a0a)) (q (w 0xdd43538a2519de 0x3946338be5194a 0x6542ed85d507fa 0x2d341d789150b2a) (w 0x83c39f8ce31266 0x65611f89690a0a 0x6541fecf411429 0x9a46af8cd0832b))) (q (q (w 0xcf40838a3912d2 0x32c224fc23f072e 0x33bc19a86410642 0x1d5c3538375067a) (w 0x1cfc2c2c51917ca 0x16546358acf114a 0x141461989151e76 0x6541fe8a1f047e)) (q (w 0x26e406b8a1f11c6 0x1a14148419582fa 0x14ec0898b1f00d2 0x24cc47b81f91c5e) (w 0x654093813d026a 0x5f44dc894915ce 0x35c50f823f12d2 0x6561ab89b882fb))))) (q (q (q (q (w 0x43c38a88f71c4e 0x16bc1d2833d066a 0x17a63be8dcc87fb 0x8fc2bb83390e2a) (w 0x3c4430a46a1943e 0x14841fd8f0c8eb7 0x177451f883f110a 0x394089875b1266)) (q (w 0x8fc28285770d42 0x18f2350ca1f1462 0x3043adc6b10d0a 0x287c41ac23f0f7b) (w 0x2d347298a2490df 0x1a44998a4d0ce6 0x147c58f85dd1062 0x21bc0728113156a))) (q (q (w 0x28c411f85050d42 0xaa2350ca1f1c5e 0x48c35e8e7305c6 0xf8438a83210eca) (w 0x1e04573833d066a 0x3d0c4dc83991292 0x25a428c83fd0d42 0xff65188a1f047e)) (q (w 0x31c2350c3a51979 0x16240cb89b903c6 0x8fc28286a1122a 0xa1c03288d0832f) (w 0x27b458f825d1a82 0x1af424f8a390552 0x16244298769122a 0x28fc1588a4d0aee)))) (q (q (q (w 0x25244b48ae711ee 0xe6419a83210e2a 0x3d0c4dc85cd047e 0x287c1fe8a15032e) (w 0x37e458f41979462 0x38bc0fd853b0226 0xff65ff82a88563 0x19445c4861b1ca2)) (q (w 0x1a14146824f04ba 0x19cc2fe8a250a6a 0x22140348b3510aa 0x44c28f8b1f1062) (w 0x14140f1883501ca 0x28542c48e2f12d2 0x1a8448a81270562 0x12a420e449f847e))) (q (q (w 0x1af434587690c82 0x1fec089871517fe 0x2b9c19e8cef066a 0x127c4dc83991292) (w 0x4f409a893311ee 0x8fc0be8a31032e 0x25a428c80d7143e 0x3c2c3488b1281af)) (q (w 0x1f84499417d80fe 0x27b47368915169a 0x23dc2a98a150aaa 0x5f40a841978aae) (w 0x26e41078e491d9a 0x2d3403f8533032e 0x154c50a855513da 0x24520cbc55711ee))))))))) (q (q (q (q (q (q (q (q (w 0x2d7224fce6d0fc2 0x83c7668b1f1946 0x65c11e849f1372 0x27b45a6893300fe) (w 0x23dc2a98a150aaa 0x32545c441978aae 0x127e03f8969067a 0x5f6089817d163d)) (q (w 0x28544f6849f0206 0x155c47b85550aa6 0x60229ac1971462 0x120c2f9453b841e) (w 0x183c21184cd0d7b 0x1df477e8f0b09f6 0x20d42d58422906b 0x188c29988359dfa))) (q (q (w 0x27b428c8535047a 0x28545a681971462 0x155c47b85550aa6 0x38bc0be849e8a6b) (w 0x28c429a8a1f047e 0x23dc50a89ed032e 0x35c2ab85530aaa 0x3c4408987bc81af)) (q (w 0x5f650f823f0562 0x5f4499813d1895 0xff20bec53b1372 0xb745c48e5119de) (w 0x1a2c0cbc28d0522 0x36a2158c23f00fe 0x19cc0b58a25039a 0xff658f8f1100d2)))) (q (q (q (w 0x5b409381cd068d 0xff4089807302d2 0x1414717823f0b9a 0x16244b482b113da) (w 0x3d2c11f86a1122a 0x24540be8a150b12 0x287c11f85050d42 0x23dc1cc819482fb)) (q (w 0xff4677875a87fb 0x357c78a43fd847e 0xc8401a83f30552 0x33bc19a863f17fe) (w 0x25a41348e51067a 0xff224fc68b047e 0x1c8451886f502fa 0x27b20bec725143e))) (q (q (w 0x155c2aa88f70562 0x1c945188a1f02fa 0x35e4b480d70e42 0x3aea0bec48b0ead) (w 0x38b406b43fd8642 0x14d63478e628917 0x24ac70c889300e6 0x14140be8587165a)) (q (w 0x3c0419e83a106ea 0x19ce08783390642 0x17343ab8a6f1bd5 0x19cc4f189a90b0e) (w 0x43c19e8375072e 0x293a339cce30e7e 0x15dc50881c70b8a 0x1c3438b817d161a))))) (q (q (q (q (w 0xdd41d0805504fa 0x5fc5d881630f32 0x24ac70c88930282 0x8f40878505165a) (w 0x161c76541c78802 0x58c14181c68d43 0x24ac70c88930282 0x1cfc08786a1165a)) (q (w 0x2efa0e3c23d19c6 0x37941ba88c703d6 0x49c42789a91762 0x17347a08e19075e) (w 0x24944f181ef0b0e 0x338c339823d038e 0x43c780848b0e7e 0x1e1472a41c781ae))) (q (q (w 0x26bc1ba8aa5075f 0x24ac2ca8f4502fa 0x14143508957121a 0x58a339cce30e7e) (w 0xff619c8e1907fa 0x213c34780691655 0x7e41fe81030226 0x231c6218f068f7b)) (q (w 0x21be0fc8de502c6 0x2a344378333075d 0x7e43de82230472 0x4e409f82d11352) (w 0x16242e68f41024e 0x19cc48389e3124a 0x35c471873f19c6 0x21820e3c48b038e)))) (q (q (q (w 0x14d41d7c07300d2 0xcf419c83a10642 0x3a0a339c10f12da 0x49c13b865b03de) (w 0x2de451f861b084a 0x22bc5238b7b0c5e 0x1e144dd8add115a 0x1734282872b176e)) (q (w 0x24da30dc68f0456 0x23145258a4f0032 0x3a0c32c47bd8a0a 0x109409386c103de) (w 0x2de451f8773126a 0x21945268a6d169e 0x1bec4dd8f3d0762 0x1a3c5db861b0f0a))) (q (q (w 0x1734311888b0a0a 0x8ac3de8a270456 0x27bc47185cd0ce6 0x64c50b86231116) (w 0x1e145db461b821e 0x28cc34789bb144e 0x215428285cd1302 0x2f244188885149a)) (q (w 0x285c30d89170b12 0x141424581c713de 0x50449641c781ae 0x22f439a448b9096) (w 0xce4449870f00e6 0x8fc7178e190182 0x283c596892b0d12 0x7bc1fe461b821e)))))) (q (q (q (q (q (w 0x27944928127047e 0x338c30d86a11e82 0x71c06b8e2d021e 0x1cd43c283a687fb) (w 0x18f4387831f058e 0x1a245fd80c10672 0x1a84507461b847e 0x186c4f28e2d0ce7)) (q (w 0x318c2c0892c8c37 0x243c425806919c6 0x1c2c10d45818a0a 0x17d42c086890e72) (w 0x19cc4f2421b8a32 0x2a941ec8f028ee7 0x2f3c4d7829119de 0x224c2ca8c6300d2))) (q (q (w 0x1ef639f8957121a 0x1a47928beb1351 0x10941148cef18c6 0x241c4278925024e) (w 0x1a847a08839179e 0x1cfc67187bd0b0e 0x86c3b986890a0a 0x186c07281030226)) (q (w 0x86e06b81c707fa 0x24b470c848b02cd 0x39408185808917 0x338c49681fb0916) (w 0x8fc11e87730bea 0x86e0e383fd0436 0xff608783a10679 0x1ce439d870b1179)))) (q (q (q (w 0x288471783af0d12 0x35c0e3821b0917 0x1c84392848a838f 0x38220e3c0d7038e) (w 0x122e227821b88fe 0xbe46bd828f00a2 0x1abc19c83a1047a 0x160603f8b2f021e)) (q (w 0xce416e89131a99 0x1fc3498e71051a 0x186e583872b0e1e 0x2c9430e8ce3125d) (w 0x7ec306847907f6 0x1abe390872b0a0a 0x18745088587113d 0x1b9c23c83fb164a))) (q (q (w 0x73439585050d5e 0x318c4d846af8e42 0x141439086af121e 0xfec23c46af87ba) (w 0x187450b8b250c1a 0x288451387251b02 0x39435789171376 0xa3c719816b07ba)) (q (w 0x86c2278051009e 0x8ac11e8d7b084a 0x1cec45e85810c36 0x1fc385870f0e56) (w 0x14640e38693160e 0x71e06b85050a66 0x3352306c68f1551 0x1abe3928cb31646))))) (q (q (q (q (w 0x2f2477c80191dd1 0x2f145678bbd08be 0x4fc432886d149a 0x292c462862f0272) (w 0x1c94282861d0856 0x18340e340198802 0x2af45e441c781ae 0x1ef62c489810ee7)) (q (w 0x35a437ce2d13c5 0x2cbc0cb488b8c1a 0x1a4c5544197847e 0x15542a9886e918f) (w 0xe041d887f69227 0x24344d7873f0b2a 0x7343928c6f142e 0x24b23fbc07f02d6))) (q (q (w 0x243c4d88f330fc2 0xf743fb8a21141e 0x13c147816b05e2 0x35ec10d844f00a2) (w 0x22f42c0861b047a 0x2a54385870f0e56 0x244c3498b0700fe 0xf762a985330a32)) (q (w 0x15541ee88c710dd 0x71e06b81c70aa6 0x1cd21eec3571351 0x160606b87830d1e) (w 0x3d0230dc3571361 0x239c4f789e3026a 0x27943398a208fef 0x21be74980d68ce7)))) (q (q (q (w 0x381422c86c117a5 0xb3436348c78856 0x2444443876f0742 0x16542bf87e70432) (w 0x1cfc3f5817d084e 0x1aa4463895f11e2 0x14145f386a70d56 0x1c941ba872b11c6)) (q (w 0x10ac3f547e78802 0x1f9c47c8a27110f 0x29b440e886b114a 0x20dc5678a4d166a) (w 0x141420085211062 0x27523f3c7250e56 0xc3c1ca8289044a 0x338c49283571352))) (q (q (w 0x1e0c3f388e713de 0xce407282a70d1e 0x35c43781c70e1e 0xe5c1ab8bb88fcf) (w 0x1654442890f0a42 0x4d47298a87107e 0x28844778a190e42 0x231e072850513ca)) (q (w 0x221e47688871421 0x1a84513842b180d 0x14844188a4d110e 0x1c9439585050802) (w 0x231c39287e70fee 0x1cac153833901ca 0x71c06b886f0e1e 0x6600c88f08fcf))))))) (q (q (q (q (q (q (w 0x24441cb83571365 0x21be07280f118fa 0x1f743b7825b0699 0x1aac354847d0432) (w 0x3acc31884270baa 0x29b44358f0f0fd6 0x20dc38187ff149a 0x1484592883b1062)) (q (w 0x4d4462873f10de 0x8ac47185050032 0x6620087250e56 0x23e451381351189) (w 0x66395822b0032 0x31f4483839707b9 0x241a12dc0e501e2 0xd5c63589a91866))) (q (q (w 0x10cc18e8ab31062 0x3acc21885d508fa 0x1cfc09a85050fd6 0x325c60f89a887bb) (w 0x241c2bf86ab1866 0x31ac28f862d0636 0x221452388231166 0x10241ee883f175a)) (q (w 0x187412d8b25080e 0x239c4f789e70e7e 0x9a428287250032 0x1f9c11581c711c6) (w 0x96e06b85810e56 0x31744878c330c35 0x4d4729883f110a 0x279451088ef1432)))) (q (q (q (w 0x14142c0872b04b6 0x3a4a12dc1c701ae 0x1f9c06b82690032 0x96c39287f7038e) (w 0x222c12d8673038e 0x18f401a8e8e8033 0x1c3c19c825b8c7e 0x8fc39c83dd8e16)) (q (w 0x35c28c80190d12 0x10ce06b8c6f0033 0x22b421a84091ae1 0x161c1e58deb0982) (w 0x1e1447044358b9a 0x4e4478867d086a 0x10d62c38327027e 0x22b452a8d111a79))) (q (q (w 0x2a522c0c73f1bd6 0x1b142c088e10f0a 0xc9c09c813f086a 0x238c2828f410b9a) (w 0x1c9406b801908a2 0x23b447c858711de 0xd1a09cc433038e 0x3ac0f182d1027e)) (q (w 0x173439285050b12 0xc9e63e8e9285a3 0x39416888d5074a 0x10f42738f2685a3) (w 0x31f42118e690232 0x1ddc7498d630ad6 0x23541d28a390d26 0x1c9428c82d11b02))))) (q (q (q (q (w 0x73467442d191de 0x3a9c57585770756 0x1c2463e876701ca 0x23841cc877b0e6a) (w 0x1a4c13485cd05a2 0x23b409c88ef0e4a 0x35c00c81c711c6 0x8e415441398866)) (q (w 0xb4619b833d063e 0x304404d44358742 0x255c07280f11e7e 0x86476745819256) (w 0x1aac3548a6d0e86 0x2f9441885db0baa 0x18742ca8c6b156a 0x19f45e38a11121a))) (q (q (w 0x255c2828785061e 0x338c495873f0e42 0x283c4d78ce30b02 0x16061ab8135142e) (w 0x3cda30dc7211e81 0xc8417b886100da 0x245c19b8a39086a 0x3940788f011a3a)) (q (w 0x93c3d58a268c63 0xc3c5ae867d17aa 0x2d2c51086930f0a 0x28e45d8886100da) (w 0x2ad42c48d1d122e 0x28844dd87250c62 0x3acc4218ccd0c36 0x4d41ab85810b9a)))) (q (q (q (w 0x6434981c711c6 0x160609c843301ae 0x260c11580e51715 0xa9c63e861d0eca) (w 0x1cd41cc8a110e12 0x2a0c4d787250cfa 0x30241934631941e 0x260a193c0e501e2)) (q (w 0x168c1f8c77b07e2 0x233a339c6930aee 0x79c4d8892d0ef6 0x147c1a3894d0e4a) (w 0x214c41f88850a0a 0x4d43398eb3149a 0xd5c31885cd064e 0x141421981390b02))) (q (q (w 0x4e606b80190d26 0x295428f80e5096d 0x173451d88ad110a 0x1c8428283b10e7e) (w 0x1a4c47c88ed0b0e 0x2c1a193cc6f047e 0x10ce11f83390e1e 0xc9a25bc07d11a5)) (q (w 0x41c2c2432786ae 0x2b3c447873f114a 0x334428f806d00ee 0x23b447087210b0e) (w 0x31bc11f88db11f2 0x30322c0c43301ca 0x41c486859503ba 0x1dc03e8893119a)))))) (q (q (q (q (q (w 0x4d4668805500da 0x285c4ab89af0e42 0x2182083c0e50a0a 0x334451c8bb100da) (w 0x25b44dd8d1d122e 0x12da2c2c5870b12 0x26ec1a38cd103ce 0x141430d85cd12da)) (q (w 0x16040838585026a 0x14146378433064e 0x4e406b8019038e 0x26046538d80820f) (w 0x46447088ed0b9a 0x3a944a3839901ca 0x46611f8505111e 0xe64193c357135d))) (q (q (w 0x8fc4498321066a 0x240c5d8885c8867 0x15dc2c483f11812 0x22e45d88898896f) (w 0x31c40ef81e71812 0x10cc1ab84b7026a 0x1dc03e8a970232 0x4e4083819700da)) (q (w 0x35c28280190d26 0x31bc4734019838e 0x155c2a9855511da 0x6606b81c70032) (w 0x265a06bc1411129 0x1a844d081079c5a 0xf9a08cc0191322 0x4e60ff89d5057e)))) (q (q (q (w 0x268a0e3c78717f9 0x240208cc0190232 0x39444a8c63021a 0x3ccc61e8ecd028a) (w 0x262c671891f03f6 0x1a4c39085051976 0x26fc5df41e780fe 0x5a40e68ae31316)) (q (w 0x49c48f816b151e 0x173430d873f19c6 0x146a219c5870e42 0x10cc4cb44b7911a) (w 0x268c4d0807f03ce 0x2a520f3c1190032 0x237c08c89a1038e 0x265a08cc01903ce))) (q (q (w 0x237c09a81190c36 0x183400c89a303ce 0x41a08cc0191342 0x644d081190aa6) (w 0x41e2758e808033 0x1a2411f83dd0e69 0x83c27d8b488233 0x9ea0e3cefd1e16)) (q (w 0x29d20f3cba90aee 0x20fc4428cd50746 0x79c49985dd147e 0xfe20f3c7250a0a) (w 0x65c3ad807300d2 0x9ee11f8e2f0d0a 0xe8e41a87f11c89 0x190a219c5ad0b39))))) (q (q (q (q (w 0x1bc22c0c6b3081e 0x33bc12d458585f2 0x100425b459d97f6 0x16b611f82a6896f) (w 0x3bb230dc34f0031 0x13142274631828a 0x35ba339c47508f2 0x250a218c5db0862)) (q (w 0x7d40b345db89e2 0x10b621686248e07 0x10543a1c70b0c7d 0x173c6f4475b8482) (w 0x1f762828da68f57 0xa343f3c2dd04cd 0x3b5c47f47eb8522 0x40448147f7921a))) (q (q (w 0x6ba41acc4f10ba 0xe1463341af8382 0x23fc07289150383 0x1414788807302da) (w 0x338c499820f0032 0x383458f486f942a 0x245450e87030202 0x21bc72489ed189e)) (q (w 0x83c39f8ce31266 0x1c0e00c8a151372 0x240c0e0c0e50381 0x217403988ff02da) (w 0x24840fd81450282 0x21be282878719c6 0x224c39f8c4f0fed 0x338c49581450282)))) (q (q (q (w 0x6430d870310de 0x30f40e087f6910f 0x504449888713c6 0x338c4958aa5028a) (w 0x64282886f135e 0x59a0e0c61b0e06 0x1cc0348f23106a 0x338c4908aa703f6)) (q (w 0x3c7a3fbc7870e7e 0x24345478c2100d2 0x338c495873f189e 0x1c0c0e087f7135e) (w 0x2a3a41ac0190c36 0x24ac41a89e300fe 0x7043fb89af19c6 0x70630d80190e06))) (q (q (w 0x64381c35311ed 0x2ff447047f78382 0x6419287f70f0e 0x1ce23fbc1c10c36) (w 0xd4c47648358d12 0x7060e080190fee 0x186c0e08a851461 0x28ec1ba8c9e8383)) (q (w 0x295445987f78eae 0xc3c0e6883f175a 0x1cfc2e68347147e 0x161c4dc87290a0a) (w 0x186c00c81271462 0x22943fb486f8382 0x147c4188acf14da 0x1cfc282816701ca)))))))) (q (q (q (q (q (q (q (w 0x80c37289148fef 0x173418787f7039a 0x23dc51885870e52 0x186c4dc81c10032) (w 0x7341ef46e590de 0x1d5c6b283ab06ea 0x1cfc2e68a3b061e 0x21544188a6d1372)) (q (w 0x147c56788a5110a 0x1414518858701ea 0x186c00c86e50e52 0x21f435646e58382) (w 0x26ec19680188d5b 0x1b943c281c10c36 0x28543c489b88383 0x1b9630d81c10aa6))) (q (q (w 0x1b943c28e2d135d 0x70630d81c10aa6 0x13ec7858b491df9 0x1fde30d89b88dcb) (w 0x21be5b28a6f1bf9 0x189c50f86850695 0x20c455987a3065e 0x165466383171076)) (q (w 0x245416380f9112e 0x1ca472d89d50272 0xc3c1f3837512d2 0x1bc42758ec08697) (w 0x289433c8afb1d62 0x22cc1a687750c96 0x20fc5d687ff1046 0xa5c1758a3f108e)))) (q (q (q (w 0x17741e38317027a 0x14cc39f834b1266 0xdac22887290a0a 0xc3c1f283ab07ce) (w 0x2b421a5c8f7041e 0x24544688bb509c2 0x192e0e682030416 0xd2e1a586a11429)) (q (w 0x27b447b81c71429 0xd2e1a5832d10fb 0x62443c2e907c9 0x1fdc51881c10696) (w 0x222e27a86188697 0xd2e00c83530695 0x21f2446c34f1371 0x1fdc2a985550382))) (q (q (w 0x2f521a5c34b0aae 0x8cc57e47f785d6 0xd2c0e08e2a9173 0x88c11282888383) (w 0x23163c0888c8697 0xd3c463c77f1371 0x117a467c1c10032 0xfec558401b8036)) (q (w 0x173450a48ff884a 0x26e2487c9b90f02 0x1774499491386ba 0x166c2d589429293) (w 0x83c7798948929b 0x257e47b89691372 0x184c6dc859b1285 0x257a4c1c9ed1982))))) (q (q (q (q (w 0x17340e08a150c36 0x285466089ec9413 0x292e65f8914943b 0x100443e4a4f81f2) (w 0x20fc4428a4f0a42 0x141430d89b9147e 0x233c0e080190e52 0x250a527ca0911ee)) (q (w 0x24ca53acdb90bc6 0x83c7798a83827a 0x2854527861b1372 0x293e47b89690382) (w 0x20fc4428bb51495 0x26e4525c505147e 0x233c0e080190c36 0x28265278a0911ee))) (q (q (w 0xe741c78a8d1e11 0x24cc527c1f91caa 0x282430d89b9027a 0x23dc46789690382) (w 0x23dc0fd89829413 0x3e448a4983942a 0x260c50e8a74950b 0x285447b81fb13da)) (q (w 0xe7c17b82bc9307 0xfec79a4a1d96be 0x287448a80f90a42 0x282450f87290a0a) (w 0x28fc41f88850032 0x3bcc49988cf027a 0x26e44b488f7041e 0x70450a861b12be)))) (q (q (q (w 0x16bc5428ab48a43 0x24cc09e85210aee 0x26e44af820f1de6 0x643948a150c36) (w 0x148647b89690382 0x292a3adc68b0eb5 0x1734504c933027a 0x25a4101839f1caa)) (q (w 0x24cc2e78c1694eb 0x245407c8589149e 0x148430d89b914ea 0x70400c872911ee) (w 0xd740e0c8cf12d2 0xd4c0e045218032 0xd7447641c18032 0x5040a2885c8c37))) (q (q (w 0x29d61a88024919f 0xb7c15e4a858c1a 0x2a1e00f88ec857b 0x8323b9c7730bf1) (w 0x1a0450c420d89c2 0x7342fd4a198cea 0x2b7c4c84a9787ca 0x2a7a558c399153f)) (q (w 0x18d44c84a9f9b22 0x2ac43e18a9f1daa 0x1f0a54fca850c1a 0x2ac646f839918fa) (w 0x266c357c4010d5d 0x208250cc6751432 0x210c523881d199a 0x2de4392861d107e)))))) (q (q (q (q (q (w 0x25bc4cb899917b2 0x208621584510a0a 0x24b4628825312fd 0x2c5c18a81f90d5e) (w 0x10ac4108f01066e 0x370439a85051432 0x19d44cd46af9ba6 0x1abc1cc8dd31042)) (q (w 0x20ca357c7351b82 0x25fe228899917b2 0x2a0250cc1271bc1 0x266c2bb897f0c46) (w 0x31f43b2876712de 0x1abc39587090e9e 0x208450c8aba92ff 0x3b6a410c5051332))) (q (q (w 0x286634086231502 0x25bc4cd82531042 0x1cac4bf839d0732 0x1d3c55886af0e16) (w 0xf8c62f8a8c8d5f 0x20cc4cd48219cc2 0x36444cc8bd912de 0x1d9c2bb8ce108a2)) (q (w 0x25fe3e1872b0e12 0x28644cc87251009 0xe644b7899b04a6 0x1c2c395897f073a) (w 0x2a7c35780e50f86 0x1abe542860d0e9e 0x1abc3e1c5a31315 0x1ac77746af950a)))) (q (q (q (w 0x3714467816b02ce 0x1abe3bb86ae900b 0x924bfc35f0049 0x1abe357860d06b2) (w 0x1e521f5c3eb0805 0x1dec107853b0c6a 0x108c23944038732 0x1abc33087328f2b)) (q (w 0x1dec6f647338eee 0xf8435c8a8c9433 0x28643574a818eca 0x2a16134897e9433) (w 0x19944b8c60d12e1 0x26a43bb8ed4953f 0x2a7c4d889710cce 0x286439589b30d5e))) (q (q (w 0xe743d846af8e66 0x18f401b8e5f083a 0x1884358866d0c76 0x25c61a889868e67) (w 0x2a7e3578a198382 0x80c558c5891229 0x7c50a464b8c96 0x80c08788749577)) (q (w 0x317c5468f4a957b 0xe644b483e307ce 0x29840fc893295a3 0x25a455e891515a2) (w 0x2af448a858915c7 0x23dc2828a9f1342 0x1cca54fc6af12d2 0x2c4e28c8451064a))))) (q (q (q (q (w 0x4f42708ac1147d 0x7e4105893311a2 0x17342828ad1039a 0x25a455e89150b12) (w 0x261c54f8aba9583 0x2a7e3bf86af0382 0x261c504ca4f1411 0x1abc4b488f706a2)) (q (w 0x304c4c34abb8b9a 0x2aee3bf8aba95a3 0x28543c0887d1dc5 0x2c967718a14962f) (w 0x1fc409285af1439 0x1fc61e8e491d9a 0x1e041078983164a 0x14cc28c8abb142a))) (q (q (w 0x27b4192896911ee 0x19a450f49838d5e 0x28244c38b13143b 0x2872504c9690b9a) (w 0x1cce22889870e66 0x3e47118b97108d 0x24541ba82e1147e 0x24cc5af83e7027a)) (q (w 0x1ccc527895f061e 0x1ca44b48661062e 0x23dc1078519064a 0x23dc5048a150d5e) (w 0x2a7c4c1877f0d5e 0x2b8a399c6af144a 0x2af448a85890a0a 0x14ec592495f92d2)))) (q (q (q (w 0x260e47b895f142a 0x282620a82470c7d 0x1ccc4d0877f1305 0x139c37947338d5e) (w 0x1d246b4840f01de 0xa3a077c63d0c76 0x3ba4c1cb2f15ce 0x1ac46708d4f0e22)) (q (w 0x1abc514873281df 0x28665148a188e67 0x2c9250ec50514c1 0x28a40e088f712be) (w 0x287a4afca191342 0x19844b4866501de 0x24542c48a1c94c3 0x24cc43e830f16be))) (q (q (w 0x261c4b488f7149e 0x27b4399895f14c2 0x268243ec77f0d5e 0x1abc43e83991432) (w 0x135c42a8a9692bf 0x1bac379888505d6 0x1ac42e68589176a 0x199450f8d69162e)) (q (w 0x286633089690a0a 0x83c09e8a4b1429 0x260c2ee82e307ca 0x293c573807f1266) (w 0x25a447b8a19130e 0x1ccc4af866113da 0x24544b482e1071e 0x21f41cc89a1073e))))))) (q (q (w 0x1ec5b8495f8d5e 0x78442a88d10bf2 0x2ed44998d83110a 0xf6c50a8bbb0b12) (w 0x257c3c0890f07b2 0x268417080f90e52 0x23dc4b489ed122a 0xe641cf86af0a0a)) (w 0x87d90fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,6235476935654773530676),(13,812120101089475198925517660165),(15,1843241),(16,10773132750418941878293),(18,1376296),(19,515044718053547161499015979150),(33,102762421346446116274118676),(51,1044945627757289607),(67,8449514117048363720852),(71,102762421323924269040902169),(72,1040455222470844551),(75,7563957791726800871560),(77,477899565293223516106281689236),(80,1139534415078768788),(81,38365811920806453636391324482660539411576364630033),(83,556749474090244277097970156648469169831942),(85,4422080338314117699579800034803847),(89,41210571104068828448885010119166992533),(96,124806717800596),(105,16712122561),(107,54407528636407517608443956),(108,10404368998033204142103),(112,968361891486441620),(115,14942159953224739758086),(119,633901773232526011073423704226),(126,163423802254450952530827460612),(131,5192923324204937777502104847720610),(140,77380439965325850861543593),(148,1787965337627713540),(149,8701416192574814622396865967235093),(152,999917328266420359),(153,106390084249006641569308697),(156,77379554359460932659462303),(166,74357461301979076927676551),(170,1139516821349040304),(187,10404224882845128286229),(188,1130538760830238870),(189,41209739403931867271272329443778494486),(190,20771662175343573903664473109309235260),(192,9335065917328211648672),(193,66499000599473590939918484),(202,16644571161),(203,9335097462316812542088),(206,1040433780048076967),(208,837758051981418645),(215,544751350430150354575589302420),(216,66497856896837421320347788),(224,74959636293042663672438869),(227,9445746386169320775833),(243,23386847579159557009573376345785092672535195582486),(262,812120101421584147895967621137),(268,32039854985043497655459884),(269,70126110207823037634510980),(270,106389051208817216156344337),(271,959377233696587923),(272,589329584920792349826102902918),(278,2535603289261842429467073706270749),(280,14056855885013754445856),(282,240188780772735502629034262550),(283,10773132750418941878276),(285,125907236135081),(292,810742502202318980),(293,1026915284316102788),(294,1026919682631049348),(299,7859218307238809895077),(301,70126147164364328548991125),(305,9150296698026378043465),(306,126455515512999),(307,126455515504774),(309,1720443782971269151),(310,487338849888236706186831970438570788069413),(313,62870636594538024132477063),(314,14130768977492932526140),(315,1134993975838171159),(316,2109625641027444646753116438708246),(317,1139536611954204825),(319,8265100717857529208985),(330,37782510941183411803652118),(334,19275996696640531701773554442528407620),(337,959372834039341206),(339,135802303979684),(340,102266259734690),(344,76473007604734096521314457),(345,63778253305456582278062212),(350,77380587498734498214191266),(359,86441664311034065799340054),(360,6936791018916199809172),(361,1648378493358686257),(362,13208337187768711503919),(368,1139516821281816738),(375,9445602259984048185489),(377,37783211921961261162004511),(403,123158187999257),(404,1032478869281591418403330236437),(406,563003285574426677),(408,9298023808193663434908),(417,9445746393866908729503),(419,240188780772721991280060792854),(421,127555161366691),(433,68916630846258663591714948),(435,1040449724912705683),(436,126035017979635242799349786),(440,1724947384545017916),(452,269902967459890680502558244892),(454,77380439983340797851664537),(464,851279847053607069),(465,42041460313225300093534883711301173401),(470,1819512527936544812),(471,9297920205609078169724),(473,1031445275242373253),(479,136905708314825),(481,12886466718),(482,4612208487667383910460),(485,4612122915425703477313),(494,74659729681894429093699748),(500,80273342496835),(501,262470492295739760873408970758),(504,9335174025162362724533),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,6678505071188846551193),(513,9335174021312259989657),(517,11953940565911115702276),(526,954875284611965060),(527,1026932878649892996),(528,1026937276696404100),(529,1026937276964839556),(534,17614096576439607659686152916426702852),(536,272378244514564321168350371862),(537,1117016417478754461),(538,6678505073937625620628),(539,12027736550504854511622),(545,1153027619627049120),(549,963883583378350214),(550,1035941177416278150),(551,1035945575865442438),(558,1031423832416747653),(573,140754200355045),(574,15053020595190753755202),(576,923326993851793540),(578,623989487689469876103349305497),(579,932334193106534532),(581,38552277396536743466215520819259424900),(582,986377388634980484),(583,20771662175345689855908208085115224137),(584,119860593524899),(587,5192866378962872400102625258250409),(590,8781695141208057897161),(591,76473708707120683442151593),(600,9445872497404247711892),(603,19275996696640531701791573239889805385),(605,87971199090823),(609,9445872506202488479932),(630,1117016417277452433),(635,12618009843965539033119),(654,12544200349672429617172),(656,614069340512605500804619214913),(658,2352999702199755993894608833871892),(666,1121492525825425544),(669,9335065917328211648665),(676,122060220711062),(679,1013428127551529110),(691,16644571177),(692,210015110414430),(693,1153060607526084765),(700,1116984526607818884),(704,1044961021390299300),(706,9445804950007913504937),(712,309516445619338753120351690829),(713,9335065917328211706009),(718,574473397053909695618010652836),(721,1139547607808778304),(726,1112515014659842217),(731,139101979811997),(733,1022569908321500267456127115302),(734,1135030266232471708),(737,959370086871089305),(749,9150598490336890831049),(756,1139548160047980764),(774,16980582569),(778,5030594721220891247617668860264572),(781,1008889885857685557),(783,125359158239381),(786,262470492037476332790507159556),(788,940872213290279995358088757317),(789,59156568563266547544185103954687098884),(792,9297875169613139968124),(794,9445872513349582291125),(805,337592178876816052010961189441386756775989),(806,37782990615084370416558153),(807,959350843336884357),(809,1035945575865442471),(812,1071984270166769830),(814,1612349146651205673),(815,309517654471344368206515503124),(823,139104932782273),(825,70126184003803232857030790),(829,9482513769128321556613),(830,140754200354985),(845,13134604256868827963460),(846,25636462686),(847,720660063086321799),(848,563003285574426697),(849,1035945575865442455),(850,810742502202318997),(854,32947139744644019507281964),(855,9335173945988599160896),(861,9335097462319832735940),(862,1004420378473898142),(863,1135037413527748780),(867,1648378493358686254),(871,131407076245678),(876,4612122919272450531357),(882,9445746386167710089369),(897,16644243509),(899,15790962430028167135282),(910,9076816018191838306482),(920,17181909223),(921,626455994312730980595054149656),(929,1112516666678870180),(930,1010274528383776625181474701374),(940,815239503753126021),(941,1112515015532159109),(953,2048763558749591434808852929445961),(966,968373436425642131),(967,136905708339393),(968,13208337187768711561257),(969,1787965337157812228),(970,4706083592785844875715963922743428),(971,1842008532686258180),(972,7748447747163028619411),(973,262470492148165809933201719312),(974,1445724207648047164),(975,93394131665628081068408852),(976,968391031027835033),(977,3547445),(978,304562569583731467790135328790),(979,2535603290470878943056945564057636),(980,8560329699926614810760),(981,106389051208817217095868447),(982,3547409),(983,8301904120816382148741),(984,1153060606586691772),(985,3350805),(986,9445795942809799827632),(988,141574247927619700844751997859378682314760),(989,3547417),(990,2048763556936018224433723318214685),(991,3318043),(992,3350811),(993,1139547607807819828),(994,99517749108884),(995,3514653),(996,3547421),(997,3383583),(999,3514655),(1000,3547423),(1001,3350817),(1002,3219749),(1003,3252517),(1005,3350821),(1006,2089338282383977228402261456756809),(1007,1153045214564786336),(1008,4612077878328575647773),(1009,130870057112246264401264648),(1010,14499618272979467206722),(1011,126455716831366),(1012,995412079304810661),(1013,8560325171035266678918),(1014,1842030525603495980),(1016,117658348609669),(1018,2040039),(1019,633901471001066598317803561132),(1021,58337607564905675761115289),(1023,3547447),(1024,9482639885309171630216),(1025,126035128804232467466305562),(1026,60755606800598924652650560),(1027,9187523500931043066009),(1028,117659019165721),(1029,1967626490880917485956264448360480),(1030,3547457),(1031,3252549),(1032,3252585),(1034,389300641935207681905832873525591345864708),(1037,14130498728526183006240),(1038,3481929),(1039,12618036865012607475737),(1040,5192923324203904674261184871137439),(1041,15385134060406556999730),(1042,309511307094237514745600253972),(1043,881448370657337257603008897060),(1044,80273342496875),(1045,120960574963845),(1046,1139542110049312935),(1049,2109625644956638050465994297081897),(1050,136905708314793),(1052,35062427851553545898213396),(1054,66497856797758229383905413),(1056,13208332683068834390054),(1058,20771540433842114880613154476613959702),(1060,16980582646),(1061,1026900988382969956),(1062,1130533264211607716),(1063,900800198816596040),(1064,954843394345042004),(1069,3514721),(1070,864771401797632064),(1072,1134987379439861884),(1073,963850593599782998),(1075,1866199586675050474065357273464840),(1076,3449189),(1077,3481957),(1079,37783211944482009554362428),(1081,3449191),(1082,77380587377131808972079252),(1084,2941239),(1085,1035908187637710950),(1086,626455993796217641831175290904),(1087,269902968788186869195566759980),(1090,3416405),(1091,9445602257236141539471),(1092,1837529677708247086),(1093,1153045214430601376),(1094,16644571189),(1095,684627416702812184),(1096,1153045214095073440),(1097,1008886589873487968),(1098,810728206269186100),(1099,102763306749625409194074141),(1100,657604719426961424),(1101,3579060210201176481821),(1103,29319845722928921512034336),(1104,1153060607526346952),(1108,1117002664724062233),(1109,240186967199489087704200896534),(1116,17614319690372888063741565640496234533),(1117,711654512695975969),(1118,77682671420237203461447816),(1119,4612122885185509474326),(1122,1157564209099972661),(1123,141304224743488),(1124,77379074744117759553290256),(1127,7084265880767993774144),(1132,1720443784515035223),(1137,67),(1138,1031448024021803144),(1146,12618009843965538910233),(1150,106115020120092),(1151,4036687294564478007268518392381460),(1154,1153045214430617760),(1161,136352327180313),(1164,1031442526463664276),(1165,968358042658701342),(1166,106389051208817216625811481),(1169,689133764974657566),(1176,106390084249006641502658592),(1179,26296571781038489540403204),(1180,887312492832915590),(1181,16711688361),(1183,761196308224704645),(1185,136354073264332),(1186,76170776109298042581254292),(1187,1031423831812767891),(1188,136350045823063),(1190,1139547060267884750),(1192,76473745614135025456545992),(1194,12986944727638820446288),(1196,9445872504003465158832),(1198,9445872500153832145056),(1200,16711999657),(1201,8412530547011919970436),(1202,1013420430365892744),(1203,1121518367436087446),(1205,815235655193903188),(1208,16644374581),(1209,1153051262549876912),(1210,8486403092793753395252),(1212,12544222866020157857817),(1214,140754200477897),(1215,11274723353),(1216,12986944724889839869981),(1218,1720442134777831503),(1223,8052963392049588138169152433209348),(1231,255046176864326375480163336233),(1235,959366238378991749),(1243,68010010412655666762342557),(1246,9150634525732254580777),(1247,810733703222796349),(1248,16980582601),(1249,1153045214564942031),(1250,8560329696078257004680),(1251,7859263343234412232836),(1252,64987400661665223802036359),(1253,66498779207020608142491780),(1254,3189150858733424164177580376726053472253952017),(1255,990910129816969369),(1256,1117009262330716185),(1257,7047444454062500708488),(1258,77379554359460933129224351),(1260,1616840099679748127),(1261,1153060607123661005),(1262,103366241173637),(1269,14647106653327127003140),(1277,812120101569158104334538973254),(1284,8560320698774204096645),(1289,87971199090711),(1297,62871559003799853940744334),(1301,15089828501747421822980),(1303,954875284611965065),(1305,103366958043230825345597513),(1306,9445602264932722991264),(1307,99517413433477),(1308,846776247090651269),(1309,210015110283326),(1310,210015110225951),(1311,12617996333166656921622),(1312,7708157486397560813708492415868996),(1313,210013029818430),(1314,33249297426094277888819238),(1315,3416421),(1316,108313439240333),(1318,3383639),(1320,2089320948503085798949074168365064),(1321,210015110307871),(1322,3416445),(1323,9445872513347166314664),(1324,13023964333070359560284),(1325,2535603292888878138225496202870816),(1326,309521885785522518650746675232),(1327,125355601207437),(1329,9445746396066401747101),(1330,12617996333166656643094),(1331,9445872506202152935572),(1332,15237560095721581633618),(1333,1153045214564942025),(1334,3383679),(1335,3137917),(1336,37783211921961260960677919),(1337,1013430327111630998),(1338,1376309),(1339,959382182840926341),(1340,959382182841196677),(1341,1130520617948717189),(1342,16711868609),(1343,194071185047614),(1344,633901773896446660992415580319),(1345,136350045757463),(1346,3557105689),(1347,83569326497816),(1348,14020520895449146540148),(1349,1013397337601654920),(1350,869299742987010207),(1351,869282149525799048),(1352,13208364209916567396422),(1353,990909030104211609),(1354,140754200109225),(1356,1135011022027219100),(1357,255046176864330880180107681814),(1358,9076870068535266418886),(1360,19275672069133640936976286897315938316),(1361,274854729019115366590001463342),(1362,869283249036984350),(1363,5645379301272462032926),(1364,16980582632),(1365,3137889),(1366,33249039131139350811099168),(1367,103669669072943054303297556),(1368,1116978476005171285),(1369,15237560107816880586802),(1370,287230502265566441726428758036),(1371,16711983329),(1372,64987179143083960426365063),(1375,8707894651363880632489),(1376,348491185592923165821293080979514879287369),(1377,240188780772721991280061104160),(1378,74357498236005668642955430),(1379,15790975944126792171580),(1380,3449173),(1381,115465033841591145481297942),(1382,103366240968851),(1383,3514709),(1384,16644473000),(1385,1013427028241260745),(1386,1044961022799421613),(1387,210015110414398),(1388,7932820615056929751176),(1389,999917328266346631),(1390,210014908956737),(1391,17181909193),(1392,689132662241525788),(1394,12986944727638753280032),(1395,869296994543542434),(1396,959379434061930644),(1397,1153027620096778400),(1398,959376683940782227),(1399,1153045214430568608),(1400,609136020496080754009288392838),(1401,7379386762146062336052),(1402,1116976830227316788),(1403,1153060608197492924),(1404,1153060608666992819),(1405,127005338443912),(1406,262470492037476332793191841836),(1407,17181909207),(1408,140750910832712),(1409,1031445275242807497),(1410,117110606307475),(1411,136905708085417),(1412,1153027620231151785),(1413,7933005284632488460420),(1414,9076843046387410395302),(1415,9445872513898734166197),(1416,120960709206164),(1418,9445872513898734067869),(1420,37782510954696409239257119),(1421,1044947826982305928),(1422,105015844151461),(1423,136349240836228),(1424,1153060607593390268),(1425,2924885),(1426,16644374624),(1427,9297843613625530097688),(1428,131407076188334),(1429,1044941227764777096),(1432,8449622213886123122823),(1433,1013428126947205270),(1434,3383655),(1435,210013231210558),(1436,1139534415481462938),(1437,9445872500154973159629),(1438,9445872507302470000816),(1439,1819512527466643500),(1440,14020088509750529499165),(1441,76473708490930307195969689),(1442,140754200363223),(1443,8781695137908314874032),(1444,9445746390018014355616),(1446,74961702666184630088179784),(1447,1720563080050171935),(1448,15237433991633413062678),(1449,959382179284066437),(1450,122060220457095),(1451,869294244422164616),(1453,7822108621017824526366),(1454,905329639316308104),(1455,9445872482559699689625),(1456,35062427860559644097486873),(1457,1711436584387518493),(1458,1711436585662906428),(1459,84122571907081),(1460,117659019165749),(1461,1035941177416278153),(1462,227057540538399),(1463,7822320290747717984280),(1465,720662262310830213),(1466,8560320698775009566884),(1467,9187514494832574906515),(1468,12618009843965539008582),(1469,3449175),(1470,75264118773201901591314632),(1471,3449161),(1472,2109610787560398836092709978243080),(1473,262468981064678267941168398340),(1474,2109610786955935926285395390889992),(1475,8744801622820511883400),(1476,1139514621721690274),(1478,15385147574505182036028),(1479,13023964333070359429180),(1480,2535603292888472287334577115463712),(1481,1153027620096827559),(1482,633901773084911525537613578372),(1484,194071990353982),(1485,77380587534779238151790760),(1486,68916889154720540321357977),(1487,105563317248024),(1488,19275773560420401101984635569293131793),(1489,1032474637598514425730978979908),(1490,109413085282471),(1491,105563317149720),(1493,4612122918174683955231),(1494,3514711),(1495,16711868617),(1496,103366241001619),(1498,102762273731957281459183645),(1502,12617996333166656921670),(1503,2535603292888472296343975930331168),(1504,77380550686333686760734924),(1505,12654903335411828588576),(1507,9445602257235269116061),(1508,102762421323925919114084425),(1509,12987449133546133454880),(1510,7121298999746992791705),(1511,38552257109160264874569080884609851412),(1512,7708157486397560741648699153154068),(1514,77380550686333686760472748),(1515,117658348167263),(1517,1071984268623085677),(1518,12581242475301330321500),(1519,981897982156111924),(1520,120960709206212),(1521,1783483730447679532),(1522,309521886043754414385807376404),(1523,940942028867007175288410374204),(1524,14610298737421724516418),(1525,869298644079460514),(1526,109962437656601),(1527,59157542297214160414181783057531052100),(1528,14020088509750529646652),(1529,1032479775975951629076266516540),(1530,2352999700990719471290939779293204),(1531,114852565098911131977130029),(1532,103366958029716727928602697),(1533,1031427680908943508),(1534,12886376473),(1536,864776896871931929),(1537,37782141889192951520952351),(1538,56497301374353818056886856690868830228),(1539,1540284404713824326),(1541,138549740404761),(1542,19275672138467955724088101795205906440),(1543,116561118134297),(1545,16644472873),(1546,8560320698775009263749),(1548,12617996332616766791711),(1549,66497856775239681491239059),(1550,240188780625143531241661005846),(1551,210014909087809),(1552,869282149525799060),(1553,117660629778473),(1554,117660630450262),(1555,1040449725517054102),(1556,9297861642867715055701),(1557,1139527817807241369),(1558,1157563659410440245),(1559,1157563659410440256),(1560,716156463458951304),(1562,309521885637935051961304080413),(1563,116561118134325),(1564,1108007568553975958),(1565,106389051217826615441072201),(1566,905316444572688532),(1567,7084252354570109820981),(1568,117659019165761),(1570,118211795779732),(1571,35062427820024499074736153),(1572,7416352313389977116820),(1574,2535603292888287801877792377241620),(1576,26599578134324323012624415),(1577,15385147562958430838861),(1578,87971199107205),(1579,125356405981225),(1580,77378373754332164943773841),(1581,841837009925958029095454613524),(1584,16712007895),(1586,309520071917123700996058619924),(1587,37782178872765186920652820),(1588,62870636662092569238446216),(1590,2150128559605231334346751075393563),(1591,16711950537),(1593,136904768757975),(1594,2089328377956747197197808744792086),(1595,869294245831483545),(1596,136904298913985),(1597,9076811512392852299974),(1598,135802303979668),(1599,1040455223679312073),(1600,84630378686068663586553864),(1601,70126147164355531113824388),(1602,16711999689),(1603,940892767501369921841075494941),(1604,869298643609600157),(1605,102762421305909871135719444),(1606,8458230324885248585012813404741700),(1607,9445602263832338882705),(1608,77379554359460933263442077),(1609,1026924081684324520),(1611,33551491928950896100589612),(1612,968391028141875336),(1613,140754200477927),(1614,869296994543485073),(1616,16712007905),(1617,91819959591047),(1618,287233222348656069942127542292),(1620,3166850113202627131669033295454382120826470417),(1621,815249399827603589),(1622,116558836432959),(1623,1026937826452086931),(1626,7932901679850289528979),(1627,1067447680156934276),(1628,16711999717),(1629,136904768757953),(1632,9445872500153832251552),(1633,968373436358566035),(1634,1116998822943662096),(1635,2535603292888878097688151082835997),(1636,720663361822457991),(1637,9445602263832338890911),(1638,3481959),(1639,37782510954696409776373792),(1640,69218419633349396719222920),(1643,905316444102901908),(1645,103366240837765),(1646,16644243497),(1647,12986944727089064181789),(1648,1153060609606852796),(1649,562998337772101663),(1651,12986944727089064615968),(1652,2352999702804366491168060356165652),(1653,959382182505652377),(1654,1153060607593251003),(1655,124807187701924),(1656,462803294968600701273900144005811613515780),(1657,87421443252359),(1658,1026918033095172228),(1659,887303695062114436),(1660,16980582615),(1661,210014103674911),(1662,990909030104211613),(1664,1139527817807634633),(1665,990909030104211589),(1666,1117015317564457119),(1667,62871559003799854343397511),(1669,115758115495227372037423126),(1670,106390084249003342833516576),(1671,968387732626989206),(1673,14020088509750529450013),(1674,1117010915759415428),(1675,210014908588079),(1676,1157562007659970644),(1677,13208337187768912502791),(1679,107598678076773038438522948),(1680,77380587498735597255950484),(1681,25636356155),(1682,8560194582591139094664),(1683,990910129817165981),(1684,108312969494662),(1685,9335119979764321132676),(1686,12986944727638819995679),(1687,76170185763930494244798588),(1688,62871263855894124295159943),(1689,1783486482179801134),(1690,76170591758968490734878868),(1691,7637744768021773295756),(1692,65894390187793823386845316),(1693,7707949544813121051686121228894300),(1695,981902380337037398),(1696,12986944728737324933137),(1697,812120101569158100485777981445),(1698,1040455222471213252),(1699,1040449725382860936),(1700,136354073288905),(1701,8412674679794329354372),(1702,70126110207819738898407560),(1703,1153060608197230779),(1704,77380587633839737786450082),(1705,74357129229057800495366290),(1706,309520072249205632218914324512),(1707,309520072249196622818757050399),(1708,1153060607123431581),(1709,68916815457832183499653268),(1710,14610298741271156064322),(1711,9150490364358582894632),(1712,76169742915970285777748092),(1714,106390084249006641368006681),(1715,106390084249006641569603613),(1716,106115355779234),(1717,2109610787560398804564761391538184),(1718,12617949347),(1719,2231322579063310946033274303594518),(1721,869294244891959444),(1722,77378632022259989718745104),(1723,1153027620096704657),(1724,968391031363379333),(1725,70126110207819738898301060),(1726,71637415128354257066598598),(1727,959382182505652371),(1728,287231408812352695408152256532),(1729,2352999702804366491168061698342932),(1730,968389929234120836),(1731,36876296218843253006073888),(1732,12987449133546267705376),(1733,7859128224801036189853),(1734,194072191680574),(1735,963857187447447575),(1736,77380587620352029118341288),(1737,102763306749625409193877529),(1738,107599010100150317097787465),(1739,1117002665260949529),(1740,1067478469435760772),(1742,7674638256168252850309),(1743,623982535000677781013844230268),(1744,102762421323925919113617413),(1745,16711983319),(1746,84122572750871),(1749,16712007873),(1750,16711753921),(1751,58337681405932862709162129),(1752,106389051217824415410814993),(1753,1049450876786745509),(1754,1062977070912282788),(1755,9445746397715132653728),(1757,9445795929614452129967),(1758,11274821657),(1759,122060220211335),(1760,139104933036257),(1761,1035950524204638342),(1762,905323041642455173),(1764,140754200477925),(1765,1139534415078654100),(1766,1153060609606852828),(1767,5903665252851260727429),(1768,1108003720128938134),(1769,139104933036261),(1770,990910129817165977),(1771,103366958029716727928528918),(1772,1031441426750709908),(1773,36875816589985437895344160),(1774,9445746397715132317841),(1775,1108003719927685270),(1777,1116979029519540358),(1779,117112082899092),(1781,210015110283329),(1783,1108007568553951367),(1784,999917328669024391),(1785,999917328669073543),(1786,1121518367436087431),(1787,1139538264443338916),(1789,1108007568822427798),(1790,1720443783642538049),(1791,1062977070777917636),(1792,609134207402548785087855706262),(1793,1139528917520589001),(1794,108202919607636520111628361),(1795,1044948926493917320),(1797,1153060607593439420),(1799,12987503211926369583192),(1800,138003609215111),(1801,1013428127148531847),(1802,1031441426146336915),(1803,9445795942808658911401),(1805,1031445275242733716),(1806,8449599694788474871961),(1807,968373436022988947),(1808,120960574455955),(1809,77379812613877415105822880),(1810,1013428127551135879),(1813,17181909161),(1814,16711950505),(1815,1031423831812808851),(1816,846776246755074181),(1817,68916188124400893555818644),(1818,70126147096801536703266948),(1819,1044958822098567304),(1820,905311496300576903),(1821,1013396238090027156),(1822,1139536614907412668),(1823,1008928926910234782),(1824,1139534415078768836),(1825,959366238378950809),(1826,108312164221061),(1827,1008928925903593630),(1828,905316444572688534),(1829,981901280825409620),(1830,954862087519248519),(1831,8523395679379461947524),(1833,103366958002694580072947734),(1835,262463237744553761983627837444),(1836,37782510945687010491490321),(1838,37782916796577929780437024),(1842,37782990583554224618643488),(1843,1139540462862344349),(1844,981897982155882520),(1845,959366236768223379),(1847,1013429776953188487),(1848,9187383869000824160409),(1849,792726454291046533),(1850,106389051217824415410806801),(1851,1860055371419754527),(1852,255046176938117856474140295190),(1853,2535603292888472296341775363342365),(1854,12618469214426132832278),(1855,2089338282383755844947129179299862),(1858,8264857501485405077600),(1859,139104932864215),(1860,9298059812248247607377),(1861,116010624778388),(1862,140754200338601),(1864,633893309312749000191349375135),(1865,16712122537),(1866,71335183682455599869984942),(1867,38552257109160265760026323714493317205),(1868,9445746381771072995481),(1869,1071984268623061157),(1871,1720435537305329726),(1872,8301994206003068993669),(1876,633901773380077451713015414940),(1877,1044931881915957381),(1878,1117009261793714201),(1879,9445746396615688069273),(1882,549710364806472495737670254724),(1883,163423802254450953630540414980),(1884,1067465272343003277),(1886,7822338331541218001049),(1887,990909029500002437),(1890,959374484917608601),(1891,959370086870941849),(1892,5111731787276176417501019619950620),(1896,1139536613296603300),(1897,136904567349449),(1898,140754200338633),(1899,725163659088871452),(1900,954875284611965077),(1901,71335183677961894102401192),(1902,126035018222850515277332499),(1903,1139548710005153988),(1904,12617996333166656897043),(1905,1843368),(1906,129757876101316),(1907,7342691439533838475398),(1909,2251609936497372893390938420232236),(1912,1035947774888738918),(1914,623979815102177205570130706585),(1915,126034243351507530727178313),(1917,29319845722928921511993375),(1918,1013420430231675033),(1920,12148039828),(1925,1013420430365892761),(1928,1116980129031184516),(1929,107598678058758090038738980),(1931,761196308224704657),(1932,9445795938959898312873),(1933,66497856775238581576958099),(1934,53199193144132843315757192),(1936,102266461036706),(1941,9445804946159153053865),(1942,17614238560735380225211535125561524228),(1943,6494042136800291659911),(1944,54408155911284314405404804),(1948,8596943937406124630164),(1949,1116978479696093205),(1953,16644243521),(1955,1044931332159897735),(1958,9335169517711827116097),(1959,9150598493086273863839),(1960,9150346253019401756804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677564 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243e0cf808d1951 0x83c50a85cd0c95 0x2bac4c3464b8a0a 0x23dc43e864b06a2) (w 0x15dc419495f8d5e 0x9a431184011736 0x2b0450a48338cce 0x25a46a78d690b26)) (q (w 0x287a2c9c833143e 0x261c00c866304f6 0x1ccc4af89a10b26 0x1abc47b8a2910fa) (w 0x10ac44d8b248b27 0x2cf2419c9a104d2 0x198c1f28a1f05d6 0x261c0e08ae70cc2))) (q (q (w 0x24544d0864b1066 0xe3c1cf839905c2 0x28a443e87330b26 0x1dfc357896911ee) (w 0x164a325c3530b27 0x4d40bd473386b2 0x1c9435785930e9e 0x1abc24f817b943e)) (q (w 0x192c4d08733130e 0x268224fc6af13da 0x164c24f839906a6 0x1a0c077449f8d5e) (w 0x164e187834a81df 0x192e357864b1341 0x20ce37586cb05c1 0x167243ecd4f1ad1)))) (q (q (q (w 0xe64330817b047e 0x127c28c84510c96 0x28a439989870382 0x5ee35789b90d5e) (w 0x5ea24fc40f0d75 0x1b046c3459d86aa 0x1abe35c82a88c97 0x1ba235dc2ff18d1)) (q (w 0xafc31e47338d9a 0x1c243858ce11db6 0x226e34087770d62 0x36d24afc59d0049) (w 0xafc32049838cda 0x28760188cf69433 0x1602259c4b31d71 0x1df44ac45818d06))) (q (q (w 0x7d60fa89b692b3 0x3f24dbc3ef1705 0x238c75b40fd91c6 0x23d62ad88f49497) (w 0x10d2527c5551535 0x88c09c44359e02 0xb466b682d08273 0x2fca455c1db1155)) (q (w 0x154c6c04a618e42 0x2a6e3918cc6952f 0x25423eec5530fb9 0x1df408349518d02) (w 0x2a7e3928cf0820f 0x1d12136c66304d9 0x1224059474587da 0x27360e889cc8167))))) (q (q (q (q (w 0x14aa55dc3a51761 0x4742da83370e36 0x2b7c20f45b5874a 0x12ac39d86331056) (w 0x169c3b1870d0a52 0x1de63bc87370e12 0x267a55ec6631c09 0x7cc04d499f8802)) (q (w 0x1a7634e87448137 0x322a059c10f0165 0x1c2c4a847458802 0x1d2c35749519ba6) (w 0x5ea357c7670ed6 0x18344af4ac1869e 0x2b9e3fa899a95c7 0x154c2aa89c113c5))) (q (q (w 0x18345718ee31383 0x178e2f18f4e95c7 0x2c4e5718ac11341 0x141478588ff1df9) (w 0x2c5e035847691ff 0x2cb65718f4302f5 0xf24597c567130d 0x23fc5a68948967b)) (q (w 0x3d1c58f48ff88a2 0xe9451c8bb105a2 0x2a5c48a810f1293 0x1a4403f88ff142a) (w 0x2b8c589817b12be 0x2cba47fc725165a 0x2cb447f8a1f0562 0x5ec58983c912d2)))) (q (q (q (w 0x2d3c49948ff95c6 0x24545268a6d1686 0x1c943a28a971062 0xd544c3827b143e) (w 0x23fc4f68b130a0a 0x2b8c50a8b2d02f6 0x2cc2c282d08e8b 0x250c27581070d92)) (q (w 0x18542d5859b0bc6 0x4f4512893303f6 0x100433181e7024e 0x1d3c3be827b143e) (w 0x5ec290866112d2 0x3b8c47b80b39452 0x23fc4f6874506ae 0x41e589817b15c6))) (q (q (w 0x2b8c08385531649 0x5b430f847083cf 0x79c3728a1485a3 0x155c2a988f713da) (w 0x148657181070aaa 0x2854290820f1119 0x41c2ab88f70aa6 0x28544628ae31342)) (q (w 0x2b8c4d081070aa6 0xe8e1d18efc8a43 0x28545a685190a66 0x155c47b82b10aa6) (w 0x41c2aa89ed12d2 0x41e2908ae303ce 0x257a0f3c3550049 0x15544f142b19382)))))) (q (q (q (q (q (w 0x154c2ce45218aa6 0xac61588987142a 0x19422c2c3931925 0x199c13c459d8dee) (w 0x3b8c158427984a6 0x105403683f28563 0x21e0438947032e 0x65e10d86a31af5)) (q (w 0x1a722f1cae31e85 0x4fc28d8797080e 0x227c1a3888514da 0x78c2c4885510a6) (w 0x245407b80eb1302 0x178c03f83b11292 0x21c50f87250b9a 0x275c08380e50a0a))) (q (q (w 0x704330817b12d2 0x27b450a8a290562 0x3d42043cb1315c6 0xe944a48abb1472) (w 0x4fc3de8914827f 0x14142f1827b143e 0x19840bd810701ca 0x285451482b10382)) (q (w 0x2b8c56089a1010e 0x5ec5718f4c810f 0xe8a09fcb13010e 0x5ee13d89ed169a) (w 0x14cc28c80870166 0x41c09f8f3b0562 0x2682043cae31626 0x81448a80f902f6)))) (q (q (q (w 0x23dc50a89ed187a 0x21c2ab85530aaa 0x41c07282b115c6 0x1072043c5190a66) (w 0x15d2059c4650942 0x43c21a41078312 0x2e2467682a8827f 0x4c00483f882f7)) (q (w 0x1c443b34189801e 0x35e0a280d68383 0x305413dc0330a61 0x130477542b18836) (w 0x24c08d81b28747 0x166c2d58e4a8237 0x18843388b748367 0xf8c15e83e688cb))) (q (q (w 0x3aac161824c857b 0x16c44a145e38512 0xb7c15446158b3e 0x1d24680894285bf) (w 0x1dec33e469d8e26 0x1b96250841e8cfb 0x2ff23a2c1091835 0x1e5e1a989a10cfa)) (q (w 0x1e5c1a9835912dd 0x23a23dec8f70f2f 0x2e7c46f48c58ef2 0xd4446e48ff8f2e) (w 0x1ef446f88ff0cfa 0x11fc35e467d8f2e 0x3c00983f28d7b 0x105e20d84170922))))) (q (q (q (q (w 0x118c23083ff0859 0x263c2608d3287ff 0xaf2216c53d1596 0xb6452142bd8412) (w 0x10b62168acb0a72 0xaf61cf87810579 0xe7e5268a6d0859 0x10b62ea850b0a71)) (q (w 0x224a29cc50d1dc1 0x3d423cbc105022a 0xfcc72047bd80e6 0x24009849107ee) (w 0x241445084f5001e 0x1df42d38aef0c32 0x1fb63f6888891ff 0x26ba444c41f1c81))) (q (q (w 0xb8c1704947869e 0x92a4a4c3e507ce 0x1c6c6a88a79052e 0xcf419b85850e2a) (w 0x257e13f839901de 0x10443418dff1bb1 0xe3439d49818d62 0x167c2888528871b)) (q (w 0x270603f8b5c931f 0x67437586b10bc5 0x94c2dd419d8cf2 0x27ee26e89fa8bc7) (w 0x2a3438a82390669 0xe641878b091502 0x234402f89ec9473 0x14e40ba83fe9503)))) (q (q (q (w 0x1f445268b7f0372 0x217c4298857002e 0x1ae42fd86690496 0x12d42708061143e) (w 0x4f44688ce10eca 0x15dc30a89ed077a 0x257c19e820b0e2a 0x45c43a83370962)) (q (w 0x25a451489d70bea 0x356448a81d50b9e 0x261a1ffc9870732 0x257e47b84b186b2) (w 0x24cc4c383ff19b9 0xa5c14d83c687ff 0x7e408b88749583 0x2b8e09e827890eb))) (q (q (w 0x2c4e09e813511ad 0x168a592c97f173d 0x83c47f45a394ae 0x2d0e3898528965b) (w 0x1a9632086a50a5d 0xe3c1708d691b75 0x2d3612988409697 0x19a411784050c5d)) (q (w 0x1abe17086ae845f 0x207a5a7c4e708ed 0x20ac444481f949a 0xe642d648898b4e) (w 0x2d6610789048b5b 0x183a312c50b0c49 0x36c0904b7189ca 0x94c4ec8b4c9707))))))) (q (q (q (q (q (q (w 0x2e2e24883f693b3 0x9a5cbc2fd05c1 0x2e62013c0cd058a 0x3361f085fd0756) (w 0x14da17fc2ff0551 0x170a1f6c3ed07de 0x2d0c3b343ef9d8a 0x2e666b6893c9687)) (q (w 0x28aa5cdc06302c5 0x1bb21f6c3ed0a72 0x290c5fc45398d82 0x8944e0894a9457) (w 0x2ea63bf8e16973f 0x104403f868b08f1 0x29345368a2a9767 0x116400e840a9457))) (q (q (w 0x13a44e2401d88c2 0x27163bf8a388817 0x28e6345841108e5 0x129625284a10c75) (w 0x2400783f90c75 0x276c2648013082e 0x1dfc5d486eb1142 0xfda264c6b1061e)) (q (w 0x2d344c849db8012 0x2ea64b7899b1332 0x38d2352ca190d49 0x1242374a19822a) (w 0x47c4474bb788f2 0x139c27980089773 0x17602e8d429777 0x27b2463c777118d)))) (q (q (q (w 0x304a5e2ca150ab2 0x79c46380250e76 0x2fe41a28a4283cf 0x17345d688b11cf2) (w 0x94c2ac8877199a 0x2b9c4cb89911752 0x1a540128c5714ea 0x23720f3cee303ce)) (q (w 0xffa46ec987071a 0x159c1ffc96910ea 0x237450a8bc511ee 0xd542d1487583ce) (w 0x21d60f388dd10ea 0x36f42d144b18962 0x79e0f388750962 0x79c46387771679))) (q (q (w 0xffc66e41e79dc6 0x2f144c38ad1165e 0x1dfc2b343ff942a 0x326a1ffc98707fe) (w 0x79c1ff872b0eee 0x143c2a341e79dc6 0x12c63488ee287ff 0x2a722d1c4010d35)) (q (w 0xe145df469b8d92 0x14c450c852890eb 0x261e0f5860091bb 0x152c2a685ed0899) (w 0x195c5d286549433 0x2b462ee8c18953b 0x2754573c38b1ad1 0x28c2597c4431996))))) (q (q (q (q (w 0x28d2131c08704c6 0x68c0c54a3585c6 0x2cf60de80df06da 0x29aa5d2c4fb1141) (w 0x2e944fe4ba98b36 0x1874353829c974b 0x289439284010cc6 0x1cbc2128a1f0ec6)) (q (w 0x37ec2a48ead0bd2 0x2ce45d481bd13da 0x2e9428c80871416 0x183c26b874911ee) (w 0x6f62cd861303f6 0x166c3b186d70e75 0x183c0de829d8e92 0xa940c541bd8b36))) (q (q (w 0x1524005844c8daf 0x1d9c1b68b3d0316 0x2ce40d187668317 0x68e2cd87490c26) (w 0x37ec6f780df029d 0x145459c818b0e5e 0x8240de87490912 0x13fc109859b0c26)) (q (w 0x6f42cd860f0c26 0xa7450540df8346 0x21c2cd860f01be 0x68e2cd860f09f6) (w 0x282c14ece2d1dc5 0x37ec59e8766974b 0x2ce40c5c18b0e5e 0x68c1028ba9174a)))) (q (q (q (w 0x184c3a48489010e 0x62a0d1c1bd0b36 0x122459c80df040a 0x6f42cd86130e92) (w 0x15d41b681a081bf 0x166c3a485110142 0x22cc521853e8143 0x6e43e687cf16f6)) (q (w 0xef42ee813d0856 0x1cac2ba89f702de 0x277c4fe8dc10e1a 0x1d9c050892713e2) (w 0x184c0e6874901be 0x13ec0d181bd0b36 0x1b5a050c59b0c1e 0x21c4ca40df8022))) (q (q (w 0x231447b418b9326 0x6f621c85468347 0x27b236bc5e516e1 0x347a395c5191d5a) (w 0x17940de47cd8802 0x23162f28db6837b 0x3bc41f98d391a89 0x290e00780130012)) (q (w 0x2ce669f80871c95 0x2cf6262800f0899 0x4a5b8c5e51bb9 0x4940ae844d14e6) (w 0x2cb4798819d1c9a 0x28d415082970302 0xbdc1f282eb16be 0x4961078ee30f02)))))) (q (q (q (q (q (w 0x4942d584f51d5d 0x50c58f41258f02 0x2bfc09281670976 0x24fa092c20f0f02) (w 0xbdc51a81251ce6 0x496771820f0f02 0xb82050c5e10141 0x1e0457f895d12d2)) (q (w 0xb84575415d841e 0x284092815d0922 0x496771820f0f02 0x1e04092820f1121) (w 0x34e47858ee2824b 0x28466080090922 0x1e041078125118a 0x5762f3814e824b))) (q (q (w 0x250c39685470a9a 0x28469c8125090e 0x1a2c771419d8f02 0x36fc23884770846) (w 0x1b5c2f285a712bb 0x34e40ce8e6f001e 0x53a0cec7810142 0x1244462854f03fe)) (q (w 0x17944ae46d7801a 0x143c1fb8e6f001e 0x49436b8d39033a 0x3b8a0cec7810142) (w 0xe641eb824d050e 0x11c43d8840f073a 0x33042788045009a 0x5e21ebc4410f02)))) (q (q (q (w 0x1b5e3b181798e12 0x12ac238806d1dc5 0x13c43c085ab0dae 0x22521ebc3d70882) (w 0x223c1118d2106a6 0x82409183d70902 0x6742d58e031982 0x240cec1250f02)) (q (w 0xf5e3c080a10026 0x17c236bc003029d 0x15c62a4854d0ae2 0x2a323d8c211019d) (w 0x1c6c6f3495d873a 0x91c0608c14946b 0x1c3c38d854695d7 0xfd41fb85469753))) (q (q (w 0xe04570833697a7 0x58a5ecc32506ea 0x17545fc4bf3810a 0x128474a45d58a16) (w 0xc3c14344a188fe 0x894114865a97fb 0x196e4a9872f087e 0xd2a5ffc6811905)) (q (w 0xa6477a434b8d1e 0x30261528223044e 0x1d3c604834f1129 0x34003801110ba) (w 0x304467c896c9823 0x3024043896a9823 0x88c00682270672 0x21724b5cc1112a6))))) (q (q (q (q (w 0x25ac44a8c09869e 0x44003800d12d2 0x1ac44c1496b91b6 0x88c1138e429823) (w 0x10a621484589827 0x2bf260acde7083d 0x142428f44bf897e 0xd2e187834a982f)) (q (w 0x30664b58a7512d2 0x8a4111868316e9 0x30ce0f08db09837 0x2e62621c4c50899) (w 0x25a2625c93d0732 0x213a627c96b1b5a 0x254c2828c4f104a 0x1c008878715fe))) (q (q (w 0x390c4a788fd001a 0x89c19c80e512da 0x25a45cc83750446 0x25ac60c893d1896) (w 0x1a0412d482591b6 0x228c564804312b6 0xa7c1148223190e 0x3944b685950e42)) (q (w 0x23f45cc894f08a2 0x312c4b483391c86 0x24f411388db12d6 0x20944ab82231832) (w 0x20946d6894a904b 0x2502412c96b12d2 0x3c0449e48fd9896 0x3b8c3c38a9492b7)))) (q (q (q (w 0x313e2d485309833 0xe9a1a1c1ff0685 0xa645cc8339023a 0x24f41528223044e) (w 0x17842cc86128533 0x25ac0878d72854b 0x349a5ccc22311b6 0x16642484c578b52)) (q (w 0x51c5994c5d8b4a 0x3a407980009667 0x3ce1a9888e81d3 0x317e1f18b1d07cd) (w 0x37ba247c721091d 0x17846f74c638bca 0x21c3908a3098d3 0x1bec37a84b698d7))) (q (q (w 0x45429644b78dfa 0x12de25b875298e3 0x320e081811310c5 0x321e037806310c5) (w 0x322e034807310c5 0x32566f38db30a59 0x1c146264c9b867a 0x1c843cf832f0dfe)) (q (w 0x291c413851a8dff 0x33aa3cfc725110a 0x162c3014827982a 0x111434d4c1589ba) (w 0x1c6c3468c9a8d37 0x313663e83370e72 0x38d213dc03704f5 0x132c0644c9f8822)))))))) (q (q (q (q (q (q (q (w 0x3722064c20701a2 0x327c6ec44cb8f0a 0x329e2f58dfa993f 0x307263ac55918e9) (w 0x13222e5c5cb09b2 0x13442a344c98d0a 0x1522654c72f0caa 0x31ea658c4cf09a2)) (q (w 0x222a63dc72f088a 0x15bc0c8488b8b4a 0x32ce2898d7e8323 0x180c2fe84b909c5) (w 0xb061608a1c8973 0x3512271c5e11bf5 0x104c6384a1d887e 0x32f62d0852a98e3))) (q (q (w 0x313a286c50d0c49 0x42c29546258222 0x179c75a4c4f8a26 0x5ac0348ee2997f) (w 0x14ac01689c69983 0x16a431284bb02da 0x50c2a645a9840a 0x11fc24485be8c4b)) (q (w 0x331e2e68d54938f 0x361a669c5611a19 0x10e400447a58f4a 0x128c5ef4cd59a72) (w 0x14aa66cc56d098e 0x14642bb858f15c2 0x26fc1b88dea99cb 0x2e617680b886e3)))) (q (q (q (w 0x16a2176c36b078d 0x50c44a45a98222 0xd544c549bf8292 0x33c617582a899db) (w 0x26444d1877b15bd 0x268c306896f19da 0x33fe30689a299ef 0x79c44d8dd31345)) (q (w 0x62c67b845119fe 0x262a0c5c9a30a66 0xc090489b86ae 0x62c57f899499ef) (w 0x25bc67689a30ef6 0x81c6bb418b99fe 0x32ec3478ee299ff 0x1bc41638cf09a03))) (q (q (w 0x117a678c36b0de6 0x1c2c39c4d09885e 0x344649d89a09a1b 0x33341a288b11475) (w 0x1a044cc8b4d1cf2 0x1cc44cd82530e76 0x15642e6818b12de 0x2bfc4ca8d01132e)) (q (w 0x22c64d08d110f0a 0x173439085531569 0x22c46d689909a03 0x55c1a348b19342) (w 0x161c2828d0102af 0x1c842828d829a03 0x2e3c2fc4d118b0e 0x34763908587171f))))) (q (q (q (q (w 0x21f268fc375198d 0x28ea43ec2fd05c2 0x1cbc34d481b9036 0x2e626a80b88d37) (w 0x310a26ac0d702cd 0x14727854908d2 0x5fc2df4d218016 0x71606b81c5030e)) (q (w 0x1eae3d58e7710a5 0x31c03181c51129 0x128c66c80c500de 0x24f44df8d20818b) (w 0x31e031806f112a 0x31c4ca85590f55 0x33642bb88b11316 0x31448f89971322))) (q (q (w 0x10452540c59346 0x146c29b8a3f0046 0x214c4428a4d0a3e 0x14142e685f910aa) (w 0x71639783fe818f 0x268229bc5d31631 0x17fa3d5c997053a 0x22562e983b51b1a)) (q (w 0x62a44dc8b11135 0x214c53689bf9bfa 0x51c44a891e9497 0x22560c5872d1bf6) (w 0x26542e68a4b0bfd 0x37ea44ac8df112a 0x265458cc72d028e 0x31c4ca4d218aa6)))) (q (q (q (w 0x264c3908d211632 0x76c480891f0b42 0x226c46f889503c6 0x1eac66c857709ae) (w 0x22c44c589a10316 0x22c4525898a818f 0x7ac57289a10f56 0x22c44c5857709ae)) (q (w 0x3140b648958f56 0x2254460820109d2 0x237c2df811117be 0x1eac2fa80c70b72) (w 0x26840c5874f0946 0xffe39683fe818b 0x16e466c80c5132a 0x62c3a787ab0bea))) (q (q (w 0x31c5ef84c51342 0x292c30140c58946 0x7a41ff89950ab6 0x2f7c2dc84c5018a) (w 0x33642bb84d7018e 0x1eac2fa874f0946 0x22c44c589a10316 0x31e36d8768818b)) (q (w 0x9a274c77f10f9 0x9e17d81fd015a 0x11d22dcc147151d 0x1d415947ab9a52) (w 0x21f623f8e468567 0x116234dc66d0d35 0x174426c876d0982 0x118c01e84368edb)))))) (q (q (q (q (q (w 0x13642fc403d88b2 0xb1404f44598ba2 0x118e5708c3c858b 0x28e244ac449184d) (w 0x2fa2460c06d087a 0x1b0c51989eb93d6 0x4545a94a398b9a 0x2b9627085369497)) (q (w 0xfd25a9c20302d9 0xffc6fa896701b6 0x259e0c28cb487ff 0x15d2613c00b19ed) (w 0x6c265ac5291dce 0x6c617d8c9d1912 0x143c41583ff1621 0x163c39188749623))) (q (q (w 0xdbc16f48758e7e 0x291c52a8be686df 0xc4256841c97cf 0xd9c21f87aa8063) (w 0xdac15d82de883b 0x15342358b6a8577 0x78c73d42df9bbe 0x142c68d8a3888d7)) (q (w 0x18bc5fc853d080a 0x291c5bd88731b2a 0x1c7c2e688ad115e 0x198c326842b0c3a) (w 0x28e4202801a895b 0x14f46ca803f0a16 0x198c4208bf9157a 0x291c2e6842b095a)))) (q (q (q (w 0x21cc5bf8b7b115a 0x190200dc61d115e 0x282a01fc2470832 0xc432044059152) (w 0x23a404388ea8063 0x12b620b863a8833 0x18be4fe80871415 0x14b429485a1184d)) (q (w 0x15fc40146418a22 0x454243457f8a0e 0x42c5dc47ab820a 0xfcc33b84749083) (w 0x13cc23c4a3987ea 0xd941c44abd881a 0x2dae1088b708713 0x7fc1cc87811041))) (q (q (w 0x11fc24185ee9043 0x3b943f48c108bdf 0x5145cd47e98d62 0x1ac4341863c96e3) (w 0x15a2114c2290446 0x250a5cdca3b05b2 0x6ca5dcc5990b4a 0x17ac58c41b38b4e)) (q (w 0xc8e19189669633 0x71a420c1171081 0x47c57541c78f12 0x168e39285a292cf) (w 0x1892575c51518d1 0x1dfc07746258a2e 0x1abe3bf86ae81df 0xaf24a4c2251291))))) (q (q (q (q (w 0x1c943e642bd8b5e 0x30462228ca88f9b 0xe22634c2bb19e1 0x1a643f643898d2e) (w 0x10c636184308fdb 0x2cba5a5c77f1695 0x12445214b2f8f12 0x128625584a09487)) (q (w 0x3442413c117104d 0x109c2e54ca98aa6 0x1e7e200879e8b97 0x4aa0d8c2070361) (w 0x1c9425b412b8aa6 0x12de0e8890e840f 0x1f7a0e3c1c71dc5 0x2a723efc789041e))) (q (q (w 0x195e376865705ba 0x83c3ef856d15dd 0x2a762c78a70921f 0x1a6c63f840f1485) (w 0xcc250ec645143a 0x1cb45834331852e 0x31fe347878e9487 0x3366501808713e9)) (q (w 0x146c011834f126d 0x360c1a38855110a 0x161c2a985051262 0x33c6156862c926f) (w 0x224a49fc113127d 0x2b1267bc1430292 0x19c639786210ce2 0x1dfc358884d19c1)))) (q (q (q (w 0x277c4d38826909b 0x2c044f480191d1a 0x198439b870f0e1a 0x1e0c77189910e76) (w 0x34460848e20958b 0x91c11f80b30cad 0x260c310872f0caa 0x31ca059c66d1dca)) (q (w 0x12465f46558d02 0x2ccc0fd8c5502d6 0x13c42264657828e 0x11fc3078e110a8e) (w 0x1fb2226c7130e12 0x1a346394b3386ca 0x6fe0df83c298e7 0x2abe2828aaf1ca5))) (q (q (w 0x26ea65fce2d1311 0x7c65f4d1b86ae 0x2d265a48e36997f 0x28c2690c3bd1269) (w 0x36b44f74d33997e 0x28c44c486691a73 0x34fe1aa89ba9a7b 0x268a69ec9891a7a)) (q (w 0x199c69c49a394ea 0x26ec3c2847b144e 0x28c469e8a2106aa 0x1e14665447b9312) (w 0x34cc2e68a169a7b 0x19643608e9e9a87 0x29345368bbd084a 0x19d46998a170aa6))))))) (q (q (q (q (q (q (w 0x34fa33acd431462 0x28c44c487310f0a 0xd544c44731944e 0x15dc2c48ec8977b) (w 0x3940878c049a87 0x351603a8d60980b 0x26ec6a1899f1a71 0x34cc50b8a2106aa)) (q (w 0x302c47c89890e62 0x59a69cc9a31462 0x350e0fc8a8f1b3e 0x2a5c0f186f51bb5) (w 0x154c072810f122e 0x43c6148d33142e 0x28246a18d3e952f 0x262434387390e16))) (q (q (w 0x268c5188c0b11f2 0x30a613b81271a72 0x1184744878505dd 0x11860fc816300aa) (w 0x1bdc60283551376 0x20c44218ccd0ca2 0x10ac2dd8a33102e 0x49c13b8c2913de)) (q (w 0x285c2a9850512da 0x1cc4129847b1a66 0x28c460588f91312 0x25b423042779346) (w 0xf72230cd2113de 0x1a042658631048e 0xcfc2308c51126a 0x14644f7842b04f2)))) (q (q (q (w 0x2624129847b0a0a 0x268c5188c0b11f2 0x28fc421881d1a72 0x285c2a9873104ee) (w 0x26ea19fc9bb1a66 0x167460244619b5a 0x11844f7833f0856 0x2624129847b0a0a)) (q (w 0x268c5188c0b11f2 0x210c666883f110a 0x154c3988277147e 0x26241aa8d33142e) (w 0x9de6998a170b9a 0x9dc7158c2d1461 0x19846d5433f9462 0xcfc13b8a2d0032))) (q (q (w 0x19d451344619462 0x180413e866310a6 0x3a2419c8a2103d6 0x40c1908e2f11a6) (w 0x1fc1d7807913de 0x154c1ab83b111f2 0x11844dd8a2d0032 0xcfc13b818b0b9a)) (q (w 0x9f66998a171462 0x23e41d885cd152d 0x28c419f818b06ae 0x11844dd8d33142e) (w 0x27bc2458d7a88f7 0x8f45138a210cc6 0x3d1c29a8afb047e 0x36941a3448b8cc2))))) (q (q (q (q (w 0x10d448b858903c6 0xd5c47c847b0916 0x11844dd85cd04fa 0x9dc19f818b0032) (w 0x34cc50b85531462 0x14cc51685190a0a 0x13f418886ec84ef 0x271c31886cf042e)) (q (w 0x2a4c7198c3d0d7e 0x8e411e88271bce 0x201c198870d0e1e 0x1a3c4a28c4d0e72) (w 0x27fc4b08cbf04fe 0xcfe518827d84ee 0x1ce4675846d1929 0x170c63e833d0e36))) (q (q (w 0xe340b3816907b6 0xcfc13b89ff1462 0x28c43c2838c88c3 0x11b613b89ff067e) (w 0x11ee525871b1955 0x87c6e284bb10c1 0x5240a188608917 0x209c38d83628997)) (q (w 0x2a4a1b1cc851972 0x285a29ac5110b32 0x2bb41d7459d9a66 0x16ee08b8c3d02da) (w 0x294451383631461 0x24d42e7855907f6 0x21843188a0d1966 0x15423d89ef0996)))) (q (q (q (w 0x12ec0b6848b024e 0x26242ce811702ce 0x87c6a243638b76 0x11ee08b816919ae) (w 0x34d4042856d1b7d 0x37543d0850f005a 0x82c1018461141a 0x5a41b1859d0bea)) (q (w 0x11ec4c48d3f022e 0x2bb41d78168810b 0x21623d8085022e 0x15b41d7c7f516f9) (w 0x24e40d389c71a6a 0x143c0a484cb0826 0x17d408b8dd50f42 0x11861b180850b3a))) (q (q (w 0x28c223dcd3f1311 0x1e84265867b071a 0x11ec5ab846d141a 0xd8c042815f022e) (w 0x3d1c0d389ca88db 0x45c21a8693189a 0x27bc7448c74886b 0x173c13e8201086a)) (q (w 0x11845138a0d0fe2 0x57c2368a3112c2 0x25b449a8085024e 0xd8c0e6859d022e) (w 0x57e19f8bbc810b 0x45c525802b1d15 0x7bc08b815e84fb 0xd8c04281f91376)))))) (q (q (q (q (q (w 0x34d458c8a3082bf 0x7bc0af8a0d0a1e 0x17d408b8363010a 0x7dc5b840858b3a) (w 0xcfe369849c82bf 0x31821b1c5730319 0x283451884358d1e 0x118604289ff04ee)) (q (w 0x147c283850907d5 0x52471c446d8a3a 0xd546178a3088f7 0x9dc5068a3115fe) (w 0x11844c4808513fe 0xb4634182d0810b 0x2e6a230c11102d9 0x22c4676448b8b9a))) (q (q (w 0xbfe18582fe8997 0x3922185c4cf1781 0x174c6ed457383de 0x18c61da85bb83b6) (w 0x10d621a84cb12dd 0x141c2bf81771b05 0xdfc1d68c970f7e 0x376c732885506ee)) (q (w 0x1cfc2fe8bbf08d6 0xac5ba41778e42 0x2c1a1bfc7171c6a 0x31446e85290e1a) (w 0x237c343841108f2 0x353462443ad9136 0x18c42128901123e 0x1cfc2e683cb08d6)))) (q (q (q (w 0x226c46f88b11316 0x154c0c585870e42 0x265c21a89951326 0x19d63118693053a) (w 0x173406b857306e1 0x2c1c3ad8efb123e 0x22c44c586751332 0x161c390889b11be)) (q (w 0xa744cb85530316 0x10d44ca89930a0a 0x133c7908bda81af 0x11dc5ef83730ea6) (w 0x69c0d28a550e7e 0x6fc38f80c50b42 0x2664672852b115a 0x1c3c4df846319ae))) (q (q (w 0x2ba41d687090e1a 0x35c39c85190222 0x132c4b7807f0d26 0xa744cb893d1322) (w 0x2654458898b0316 0x240444d88df086a 0x266c00d8dfc818b 0x62c4c6899d0fea)) (q (w 0x3142ac88b11316 0xa744cb8435132a 0xf2c0c5401b9332 0xa744cb88b11316) (w 0x265400d8cb912ea 0x35e0628451086a 0x106c48f81cd09a9 0x339429685bb1bb6))))) (q (q (q (q (w 0x1c3439f85cd0762 0x264c57086810e72 0x3142ac801b01ae 0x262c0c5829d132e) (w 0x237c21a89951162 0x17346b3401b9136 0x62c4df88b310b6 0xa744cb88b11316)) (q (w 0x31600d8435132a 0x265c21a89950ab2 0x2ecc4b740d7853a 0x1c7c26b899906aa) (w 0x216c2e683710bfe 0x154c4c989bf1166 0x265406b8991018a 0x64c44d88df086a))) (q (q (w 0x163c458898b03c6 0xa744cb818b0036 0x3162c7891c8037 0x162c2fc84990ea5) (w 0xc4c27e8d0681af 0x64e097853c8317 0x1ffc5bd8a650699 0x26820dfc8b5115e)) (q (w 0xb2465b401b8036 0xdc602382668593 0x218a1d6c49119a9 0x33cc49181670206) (w 0x7e40da89290eb2 0x10d60ea85368837 0x274c06784a7013d 0xe5415d82e908c7)))) (q (q (q (w 0xbec23142bb97d6 0x1bd46744463852e 0xeac0728bd71bb6 0x75408b89f10b12) (w 0x242c500841b1252 0x36b44f0441b821e 0x27c4500841b0abe 0xc34771441b822e)) (q (w 0xaec20d878707ce 0x82c089810f12a6 0x316215dc103190e 0x254c10582bb0f0a) (w 0xf8c57383e48577 0x324c6b4441b8f0a 0x1266187839909d2 0x129e3bf8a571415))) (q (q (w 0x129c265c60d1415 0x7541de8dda894f 0x15ce5a5876489ab 0x125a2ddcbeb0035) (w 0xe6400d449789f6 0x19d60858d2e8bf3 0x2a345f582450679 0x318c007467b8782)) (q (w 0x19b456a46d395d6 0xedc1b446f58c42 0x27fa1b4c7470636 0x1df459d46f78b12) (w 0x32240d88f1c8e63 0x60e2d081828363 0x2e423a3c1491129 0x1c841c28bb50dfa))))))))) (q (q (q (q (q (q (q (q (w 0x161c3018855110a 0x2eb44598a528eb7 0x21c19682768f0f 0x1efe1a88976865b) (w 0x7e40f08d1f1a79 0x148467189251aea 0x278c2c387851296 0x1c9463b89071602)) (q (w 0x1cdc4ef89ef0e1e 0x1efc00d838d14ae 0x27943478977003e 0x1efe3c2873b0d02) (w 0x332244ac3bd0db1 0x36b43df489b80d6 0x1cec3478bec8f7f 0x27fa458c78511ce))) (q (q (w 0xf9a469ca0d04ee 0x22c246ec3990932 0x55c55a48b19b5a 0x22c63df88b082af) (w 0x99a28fc5870a3d 0x173465448df85c6 0xb640208e569203 0x3ec6ed838306f2)) (q (w 0x331c732834701da 0x1734480889f0e7e 0x3b62c385050e52 0x17341a386fd1bb5) (w 0xde617586ce81f7 0x31121c1c43d08dd 0x50c66b49079272 0xc6476e491d8206)))) (q (q (q (w 0x12be25786be8633 0x3b8a32dc6770cb5 0xc4c3d8491f92ca 0x24962e98a3a8f63) (w 0x38c249ac08511f1 0x163c48442438486 0xa4243493d8b0e 0x252e0438a00928b)) (q (w 0x14f24b0ca7f0bf9 0x21c485496d9786 0x355c49a496f9212 0x1dca1ccc3750732) (w 0x78443a47738abe 0x22bc5bd853c92eb 0x26265c6883e92ef 0x27d24c5c4fb1691))) (q (q (w 0x1dca4c6c7210e3e 0x1d5a4c8c5050b9a 0x28ec46c8b9b1666 0x20c45678a6d114a) (w 0x13642478bc90d56 0x1c7c2e689910a0a 0x123e2af85870e7e 0x1c8428285530a3d)) (q (w 0x1afa46cc08704ee 0x42c19d4991858e 0x31ec6ad49938642 0x6c08e8d72932b) (w 0x15ec3a08b8e932f 0x5f6390817c8e83 0x173443783cd126d 0xf362c3872111c6))))) (q (q (q (q (w 0x27ca49bc38110dd 0xd544d7494b9296 0x241e483801a9333 0x266e106879f1031) (w 0x6a4cec1471a1d 0x174c26a49a197de 0x268e2888cbc89ab 0x18c219bc3370035)) (q (w 0xdd453046318e7e 0x2fd24dfc587191a 0x1c945b049cb83c6 0x16540788be493df) (w 0x288609a8d8e81e3 0x13c42728e6f13b5 0x276e0048b8a89e3 0x340c08f827b1d15))) (q (q (w 0x26b41c0890a84f7 0x15842b289de944f 0x276e00789da945b 0x8d62e3857d0469) (w 0x35ea2e3c8b11351 0xa3c11e821b0ca6 0x1fc34987f51ce2 0x154c2c3851a8ca7)) (q (w 0x1c3439c451b8a0a 0x28ce20886870a5a 0x29460438c5b04ed 0x3672532c4130ce5) (w 0x17ac0834a7f85fe 0xe5c00d41078a2a 0x145664b8774872f 0x2a5e396850f0379)))) (q (q (q (w 0x6a1c6c38d0035 0x77c3d24ae79d8e 0x1e962e6855b026a 0x6a575c1471841) (w 0x10e44ce49dd93ba 0x15fe2bf8afc933b 0x2bee1f28b9707c5 0x6a4e4c4391391)) (q (w 0x47400d4b1998ae 0x1cc627a8730823b 0x6a087c10f0035 0x18dc4b143218642) (w 0x14c413d8e8b0e72 0x258e295871b0e1a 0x1c8441d88a717a1 0x2ccc3e4819e9667))) (q (q (w 0x8e400d4b338b2a 0x2cee63b801a8473 0x6a19ac3350035 0x28dc00d43398672) (w 0xe2e1c5801a946f 0x6a1cac3950035 0xcec00d4117822e 0xcf619e801a8677)) (q (w 0x6a090c3250241 0x42c00d41038206 0x44e089801a8217 0x6a08fc11f0035) (w 0xc941d4423d847a 0xc7e18f801a8753 0x6a1c8c3910035 0x8fc00d43938726)))))) (q (q (q (q (q (w 0x916122801a847f 0x6a123c2470035 0xc941244a7b94f6 0x936192824c8493) (w 0x6a199c3330035 0x2a4c00d43a5874a 0x2d265ab801a9527 0x6a58acb150035)) (q (w 0xe8400d48bd917a 0x18d631a801a8743 0x6a221c4430035 0x33ac00d4b4b99b6) (w 0x1e863d0801a96af 0x6a3e2c7c50035 0x117400d4b619712 0x2df662c801a88bb))) (q (q (w 0x6a5c4ccef0035 0xc9454c40c18182 0x2e2e661801a9533 0x6a5c6cc8d0035) (w 0x87c00d4b97995e 0x29e653c801a843f 0x6a416c82d0035 0x232400d4bb39b16)) (q (w 0xbbe177801a9193 0x6a5decd910035 0x349c00d4bc19b8a 0x2f4670e801a9787) (w 0x6a5edcbfb0035 0x2c3c00d49399272 0x2f7e70f801a961f 0x6a4d3c9a70035)))) (q (q (q (w 0x1e6400d4beb9c66 0x2fb6735801a8f33 0x6a5f7c3251c69 0x375400d4bf59af2) (w 0x3016717801a97f7 0x6a605cc7d0035 0x201c00d456b8ad6 0x9fe13f801a900f)) (q (w 0x6a3c6c78d0035 0x356400d47598eb2 0x2bb6576801a9843 0x6a614c3251c99) (w 0x2e7400d42a7854e 0x30b6668801a973b 0x6a624c3251e61 0x26c00d41818302))) (q (q (w 0x14ee29d801a8137 0x6a1f8c3f10035 0xf7400d43fd87fa 0x2ec65d8801a87bb) (w 0x6a08cc1190035 0x16d400d4805900a 0x100e201801a8b6b 0x6a55dcabb0035)) (q (w 0x282400d45858b0a 0x170e2e1801a9413 0x6a2d6c5ad0035 0xc9433e4a5794ae) (w 0x5ee0bd801a8cfb 0x1a924e2c9c50035 0xfbc00d46a5864a 0x2f665ec801a87df))))) (q (q (q (q (w 0x6a4b3c9670035 0xc945ff4b2f965e 0x304e609801a97ff 0x6a5c1c3251705) (w 0x313c00d4827904e 0x313e64d801a989b 0x6a5cccb990035 0x2c1400d4c519966)) (q (w 0x2086410801a960b 0x6a01fc03f0035 0xc943204ad595aa 0x2106420801a8c83) (w 0x6a613c325184d 0x2cc00d45358a6a 0x24fe49f801a8167 0xdfa042c0850035))) (q (q (w 0x38c400d437f864a 0x9f613e801a98af 0x6a49ac9350035 0x106c00d48dd91ba) (w 0x129e253801a8837 0x6a62ccc830035 0x4fc00d42bb8576 0x19ee33d801a827f)) (q (w 0x6a4c9c9930035 0x19d400d42438486 0x126624c801a8ceb 0x327a566cacd0035) (w 0x247400d4325864a 0xe661cc801a923b 0x6a37ac6f50035 0x9ec00d49bf937e)))) (q (q (q (w 0x316e67e801a84f7 0x6a329c6530035 0x1fd44fb401b92c6 0x98c4f6496393fa) (w 0x3b8a63aca0b18c7 0xb4423b4c3d987a 0x83c27d878915de 0x1a0476f8ce085a3)) (q (w 0x1f34591808e95df 0x1d943b386a70aee 0x249c04389289647 0x258c0438a0498ef) (w 0xc7c1c8833a98fb 0x15be2b7818c8723 0x10cc53185db0c31 0x9c2dd4433918a))) (q (q (w 0x7e469b8bf2804f 0x27c1d3894305fa 0xdb40bf81870552 0x2c7c4b48f110f32) (w 0x176e2f28bb8813f 0x1e662b684a31285 0x8c62c7823116c5 0x298e37c86fd08d5)) (q (w 0x2e0a569c50f15a5 0x2fce2878c391056 0x15240088cb50025 0x20ac5c181210a9e) (w 0x30e6569850f0e12 0xcd2641cc73163d 0x1b8c06582c50582 0x1c3c2a480670096))))))) (q (q (q (q (q (q (w 0x13ec36984411b7e 0x138c1d6854c8097 0xb060de86d3029e 0x37c24885e10ae9) (w 0x1c240a783f30a9e 0x29cc00740df8582 0x84a162c4410a9e 0x29ac30887890096)) (q (w 0x14a44158ad309f6 0x37c16285450a1e 0xb0441585290242 0x37ea025cad30a1e) (w 0x153c00985e11872 0x2b4c0058c4d01b6 0x1cb44158b1e81bf 0x37c0258e130a1e))) (q (q (w 0x384c5fa8c828427 0x12c2f3821317e6 0x524162404b81be 0x414412852907e6) (w 0x2b4c28781531d7e 0x2c64396870281bf 0x7d2109c0df0096 0x42410982c109f6)) (q (w 0x2b4c28780df0096 0x3c62025c50f0a56 0x26e44c882810f12 0xd5c582833912ca) (w 0x1c0c5d488f71dc6 0x153c0a180db1232 0x33540098a970bca 0x169c00885a50b32)))) (q (q (q (w 0x36fc4a240df8096 0x247a0fac52708e2 0x153c06f814f008a 0x29dc24342138872) (w 0x7d621c850f03ea 0x12c1098e1312d2 0x179463984fb01be 0x37c441281f48427)) (q (w 0x12c2f2821302a6 0x11ba0fac4fb01be 0x241fa83f30962 0x13ec0fa800f18ba) (w 0x12c2cc85a501be 0x13ec3c483428097 0x7d614e89fc81bf 0x27f2109c2af19e1))) (q (q (w 0xfc04e42af8c1a 0x80c10583950966 0x105419e80390182 0xfe1238bc100ea) (w 0xcea03ac13d1cfd 0x213425487151db2 0x1dfc57b8ce101de 0x21c13b42c18bf2)) (q (w 0xb165d4833884ef 0xce21d6c78315fd 0x2e7448a44b18e1e 0x138e0ea8d2c8967) (w 0x11fc24485c11209 0x5240898b1e8a4f 0x1e343de816b02da 0x22444a686188a8b))))) (q (q (q (q (w 0x1acc341863a8b33 0x5240b2440f881e 0x2bea2d2c06b02cb 0xb0c12445c18efe) (w 0x1d0c31d852d0066 0x190a2f3c70b0e1a 0xf7a308c68b047e 0x11e217dc2fb0416)) (q (w 0x332a371c6831776 0x1d0e3bf8afb12ba 0x22f2426c4b10e6d 0x282c1a78c051916) (w 0x22f6505868f1a1a 0x26da482ce931415 0x2e4459984df0112 0x289c01d85d118ca))) (q (q (w 0x31646ed88cb1216 0x5a40e681f703de 0x247e39f8a0702d6 0x248c0a2823d0fd5) (w 0xec43fa8a01123e 0x22f4501871f0d1e 0x6d450589ad174a 0x10042708ba08fd7)) (q (w 0x1fc03c89e11196 0x280c38f8a010fd6 0x1fae4d68ba5117a 0x7ac513879d079d) (w 0xc4417c88cb027e 0x5b209fc9ad05e2 0x232c072807903ee 0x2154494821d0fd6)))) (q (q (q (w 0x157c20089bf0c62 0x146432989e10cc6 0x1c7c09f87f5140a 0x26b41d888bd1406) (w 0x194e5d28a011416 0x2fac44e8b6d1245 0x45c4d3882716ca 0x280432989f117b2)) (q (w 0x2414387870d0e3e 0x26b45d288bd1406 0x33942c389f08ca7 0x24143868a010ca6) (w 0x194e4d6834f174a 0x1cec426870d1929 0x1e7654a81170e6e 0x1e43758b8717a9))) (q (q (w 0x8743b788cb0d82 0x1a3c09f8855115a 0x280c3318401137e 0x4642c387210abe) (w 0x27841a7879d13e2 0xec439f8653152a 0x1d3c50587f5140a 0x4fe5d28a01135a)) (q (w 0x2832329c5131a95 0x108a09fc13f0996 0x21ac78944cb8942 0x282c3c2813e8f3b) (w 0x129a09fca0b1c56 0x308c09f897b06a2 0x1fae506813f12f6 0x163c2ff84e11161)))))) (q (q (q (q (q (w 0x80c105890b1196 0x6d45eb81cd1416 0x1fac52988b310b6 0x4fc6128ba51402) (w 0x21ae09f8c408fd7 0x1fac49481f9135a 0x22f644280428fd7 0x161c570801b13e1)) (q (w 0x2e9450085770b1e 0xcda00dca0b027e 0x26b2482c3a5021e 0x2eaa253c86b094e) (w 0x22c449484e10abe 0x2e9450089531a7a 0x129c506801b0fd6 0x26b450582bb1196))) (q (q (w 0xaee08b89f110d6 0x21ac4d687851415 0xcdc19e831f18be 0x21ac4d687eb0576) (w 0x1cfc13a8a528577 0x28344a98a8d1252 0x27c4390841b06ea 0x4fc5d28a01071a)) (q (w 0x283400d8a0b0fd6 0xaec1ca8953094e 0x282c3c2886b135a 0x2da200dc86b135a) (w 0x5b200dc01b027e 0x7fc597413f821e 0xaee0888dd884eb 0x306c159868308f1)))) (q (q (q (w 0x25c2253c4111c2a 0x104408a8bef0d0e 0x21ae25185be8fd7 0x13c443587eb1c35) (w 0x306c70a8511094e 0x1c345838d4889e3 0x26e23f5c4a70a22 0x444519834f16a6)) (q (w 0x385460d82b309e2 0x131400444f18fd6 0x1c5c23a8bef093e 0xacc20884f10d06) (w 0x38542888c1b094e 0x139c4ed42b38fd6 0x129c1598bd10946 0xfd2159ce150a22))) (q (q (w 0x127e23c846f00d6 0xfe423a807f17fd 0x385460d83f5163e 0xacc638841116ae) (w 0x1b9c62444a78d06 0x1ce211dc23b152a 0x127c5ab823b0bce 0xacc60d8e1518e2)) (q (w 0x1a0c035847500a2 0x173c118423b8822 0x285446881e11266 0x2a3c44644c5922a) (w 0x8ec518801b098a 0x11d42cf8441009e 0x2d5c253806b001e 0x2c0c25184d70576))))) (q (q (q (q (w 0x127c27384fd09f6 0x38541598c710d06 0x12b211dcc1b0822 0x6262df81890d62) (w 0x77c3918385198d 0x285448a8a0b0ab6 0x1b6c54a88f71462 0x104427d823b157e)) (q (w 0xaee1df87028567 0x1524159870b0476 0x376401480811706 0x624288856d0b3e) (w 0x128c27d84fd09ce 0x8ec208847508de 0x125a159c5770d06 0xa404044978f12))) (q (q (w 0x185c1bf82111bb2 0x8ec2088dc3092e 0x1e2447284fb0d06 0xa41bf8dd8892f) (w 0x9221bfc41100ee 0x2d1438142498502 0xcc23c86430db6 0x1a0c11d84110052)) (q (w 0xffc381449f9232 0x246411d8c1b093e 0x127c2a082ba893f 0x244a15dc2b30476) (w 0x125e22789c7092e 0x8ec47b82bb0566 0x156c0ef8cc6893f 0x127c21d8bb9142a)))) (q (q (q (w 0x15dc5188723070a 0x245411d88f70566 0x1bb221dc2bb1416 0x133c3398e9b0492) (w 0x185433e8d490066 0x10ec4c789810d62 0x8ec15986830822 0x3b4424b42498576)) (q (w 0x104447b824908ca 0x92615d82b30476 0x38b43c185e712f9 0x1ba221dc6830822) (w 0x10ec4e386b10eee 0x19cc2278469099e 0xacc15d82490fea 0x16fa124c6830822))) (q (q (w 0x1c5c036840f11ca 0x19046ec8981064a 0x10441248003184e 0x482124c6830476) (w 0x14c438b85130562 0x8ec20882490a52 0x381c00742498d06 0x2fbc1fb840f00da)) (q (w 0xecc68887170a22 0x1a0c2088c1b0a52 0x139c46042b18492 0x144c4ed8bef07ee) (w 0xace34184111836 0xaee00784e70705 0x18ec36d8adf163d 0x4241fa83f908de)))))))) (q (q (q (q (q (q (q (w 0xaec60d82b31bb2 0x92415885b30b42 0x1b8a084c4110d06 0xac42d0810906fe) (w 0x42634184110492 0x276c15d8a09090d 0x2ba46ec89a30e2e 0x31443418c1b023a)) (q (w 0x622124c4110212 0xfdc237852909f6 0x306c1fa8481090e 0x10440848c510d06) (w 0x13cc5db41898492 0x1c5c53c42498576 0x9240c442b19412 0x1a0c08482b10822))) (q (q (w 0xace11d895e8313 0xacc30886df051d 0x1c2c39c804900a2 0x306c158848d176e) (w 0x1a0c084818918a2 0x1b44af42b38822 0x1c2c39c82b308ea 0xac40c4848d0476)) (q (w 0x1a0c0848c511836 0xf9c60042b38822 0x2b7c4af42bb839a 0x2dd431d823f0db6) (w 0x6242468bb70566 0x306c0848c510562 0x426341823b0822 0x626289851113b5)))) (q (q (q (w 0x32a158c10b0671 0x1ccc5b042b38592 0x1b3437643258ebe 0x8ec345895e86ff) (w 0x8ec66e8d5e8707 0xecc1a98c508767 0xe0c5ba802b0767 0xe0e11d88f70822)) (q (w 0x1c5c6ec80290765 0x8ec47b84110706 0xece11d87028707 0x8ec60d8c2d12bd) (w 0x8ec47b81950706 0x173456543838766 0x261a1d9ca6d149a 0xec6c2440f89c2))) (q (q (w 0x14cc21284370aa2 0x592208c72f0c8a 0x113459e416580c6 0x10de38985470c1e) (w 0x9da21dc7e104ed 0x16ac59043cd879a 0x11960438ba4889b 0x11a62328b2d03e9)) (q (w 0x11a62348c1911ed 0x151a237c8731521 0x1dac38487130c0a 0x2ebc47b44978eca) (w 0x23da234c469024a 0xf8224fc8f10fea 0x1a4404044a79582 0x674211800b08e2))))) (q (q (q (q (w 0x10e46be878116d6 0x12b602583d709ca 0x16b2262c0050dad 0x18cc23b44f186a6) (w 0x6f4278808108e2 0x674256800b0a2e 0x153c5b58343098a 0x1adc1eb843909ca)) (q (w 0x20623481530f02 0x125c0cec3530bf1 0x11a43c08439118a 0x6743b541bd8102) (w 0x2040de83d70b56 0x11a2040c4690f02 0x18bc7168a5706a6 0x3a040c0810f02))) (q (q (w 0xfcc5358f2b09a2 0x103477188fd061e 0x2c3c5a1874914f6 0x1e041e485f9189a) (w 0x11a41a980810b4e 0x27b46eb8a0a8103 0xd4c3bc88f6833b 0x6f63c085a716b2)) (q (w 0x6f420c8e8711ed 0x49423281f48687 0x6f61a981bd0686 0xd0e4a187f51de1) (w 0x7d21ebc1250e05 0x105c35241f5810e 0x17a438887130e92 0x7d40f386b11c7a)))) (q (q (q (w 0x23aa0d9c0870366 0x6cc5d241f59012 0x68a0d9c1bd0102 0x68e5d2808706a6) (w 0x83c71688ff0c5d 0x250a0d1c1b30346 0xf5c0d141b38bc2 0x286a0d1c1a31d0e)) (q (w 0x3b8a0dec9e90b46 0x18ba1ebc1a30a76 0x23a41ac80251c5a 0x31e44fe440d87ae) (w 0x2222206c40d082f 0x130c04086b71c7a 0x169c58787130bf2 0x103620687810346))) (q (q (w 0x1c242f28c7b086d 0x1cac47b44378e26 0x2f4c0ae817888cb 0x24009849107ea) (w 0x1c4c21b86b70da6 0x204587876b0e12 0x2840d183d70bf2 0x17944a6415d8f02)) (q (w 0x3ad221bc15d18f2 0x240098491029e 0x88c19d414f801e 0x11a62438123044e) (w 0x12466708d2b0ec9 0xc8424bc5f9066d 0x1c246708bbc895b 0x2892261c5f90a96)))))) (q (q (q (q (q (w 0x23dc48a89ed1646 0xc3c3788661143e 0x32c43848ce10986 0x31ec25680db0a96) (w 0x68c63c85f90a2e 0x53c27585af081a 0x2840ae85ab086e 0x130e3c0808107ae)) (q (w 0x11a42238ba9066d 0x68c2fc84c30246 0x53c2d7840d0a32 0x2840ae85ab086e) (w 0x111e04083d70f02 0x8f45a588df17f9 0x1bbc35886951612 0x32c422284990de2))) (q (q (w 0x1c00184c50a92 0x10dc0a784eb088e 0x31e41eb85f90102 0x16ac3c080a10346) (w 0x604771414f82ba 0x53e0d1814f03fe 0x2043c081191dc5 0x103428c81a30c5e)) (q (w 0x17c3dc415d829e 0xcd4108822b1196 0x2c8c01287150302 0x33641ac84010cc6) (w 0x31dc510896f02ba 0x1fd45028821057a 0x27844a9862f0ac6 0x1464043814f0832)))) (q (q (q (w 0x68c2fc83d7081a 0x23da02fc7810102 0xd5c4754081832a 0x82c5114087935a) (w 0x1e403d81e6829f 0x198c3ce883682bb 0x60639280430802 0x68e0a48adb13d9)) (q (w 0x2c7a0ffc6a104ed 0xaf6012807100ca 0x1f321ebc0291889 0x1bdc48b440d8cc6) (w 0x7843ad4419927a 0x221452a8a40886f 0x183400d81f4888f 0x32740fe83e483eb))) (q (q (w 0x21e00d808688d3 0x2f7a261cd0b0ee1 0xfcc1cb838b0ade 0x1e845fd8c131272) (w 0x16fa262c11715d6 0x37442b68c0b0bf2 0xa8c10780491b7e 0x45c0a484bb02d2)) (q (w 0x12a65fd87a10952 0x92268ca7d1429 0x134400d44e58522 0x13c66b483e489a3) (w 0x44c26887af1dc5 0x1e3463c8b1e8a63 0xe5c19e453b841e 0x2b341ed878c8a83))))) (q (q (q (q (w 0x14ec4498a1515fe 0x108a298c01b0a62 0x131c4e484770c6e 0x1ac0a485490006) (w 0x151e38c83368a77 0x922a7c30f0049 0xbf41f3456d847e 0x83c66042fd8f12)) (q (w 0x6c298814909a2 0x14c638d833689a3 0xce22a0c10f0a81 0x16b608185a38642) (w 0x28e2121c3950485 0x7e456c45af8cb6 0x17863bf88dc8b7f 0x315a256c1030959))) (q (q (w 0x12a44834247848e 0x312c2f045e7822e 0x8f45858d7a8bd3 0x1a445cf8b2b185a) (w 0x1816228891d00fe 0x3361cc85d30199 0x54c5cc810f0135 0x2e2401882ca8137)) (q (w 0xe663968c7e8063 0x1e40b280b9019d 0x138433088d10dda 0x2eac4df86a709ae) (w 0x10042c388ad088e 0x287c0428a530e4a 0x26c5ed85e11266 0xc3c08783970406)))) (q (q (q (w 0x27b44fe855f12d2 0x17d413f86050732 0x16242af84d48137 0x1a143de8290888f) (w 0x1512148cc05047e 0x1cfc223893303f2 0x15162fa827f13fa 0x174c37e84e10ee5)) (q (w 0x82c49980cd11a2 0x231c2f089c5039a 0x25a41e48153010a 0xa4450f87250abe) (w 0x17d413f89fd061e 0x26c48a85890a8a 0x18141cc89fd13da 0x13442fa827f0036))) (q (q (w 0xd3443c87908137 0x24542238932819b 0x2d7c0fc89ed0e7a 0x12642f080ef19c2) (w 0x13444b483c9118e 0x6c2f389fd143e 0xf8c18f8b1c8733 0x150459d854587ce)) (q (w 0x295469d46058406 0x27b445684d70d06 0x24cc2238a530a6e 0x161c0e681f907a2) (w 0x27b21e8c73f0e42 0x2f7c2238b1f08f6 0x332c1f3836f1266 0x181448a83d10886))))))) (q (q (q (q (q (w 0x179c4fe824712d2 0x1e3458f436f8e7e 0x24ca23dc47b07a3 0x59433d88d11cb2) (w 0x1ad4018416592d2 0x111c4998a8d048a 0x157c0b2810f122a 0xf541e9847b13da)) (q (w 0x27f42c3896906de 0x2b3458f873f0bce 0x1f8c42f4031848e 0x180c115866704a6) (w 0x13840f08335144a 0x234418f80b300c2 0x35a436886dd0abe 0xf7c4f682f10626))) (q (q (w 0x27f4123896908f6 0x2c2c23b40b38bce 0x14dc4f684d70d06 0x7e40b08933088e) (w 0x1cfc2c38969039a 0xf8a0b0c10f122a 0x43c48a81610166 0x179c4fe8587048e)) (q (w 0x5a2059c031159a 0x245422389ed00d6 0xf7c5e682031266 0x2cc19b831f1ad2) (w 0x2b3458f80310292 0x27f41cc80850e7e 0x134400d85e7048e 0x287c4b4809b004a)))) (q (q (q (w 0xe0c39089fc8063 0x138452a89ed0eae 0x23445298537115a 0x7340fc820b1266) (w 0x12a426240b38e7e 0x70c2f5818e82c3 0xf4400580b10392 0x111c499891b151a)) (q (w 0x11ec4f6816113fa 0x1cfc2dd838b072a 0xe5c48a858f0166 0x25a41ba85f9010a) (w 0x13843ac88d08017 0x2bac49981d50a6e 0x27b2058c1130b1e 0x2c08980b1007e))) (q (q (w 0x21448a858f0166 0xc41ba85f9072e 0x2e268801b143e 0xc65758a531265) (w 0x163c3ab889d14da 0x44c1ba8397122a 0x22b4529403f8e7e 0x19a42af8401137e)) (q (w 0xef41c389cc8163 0x17fc468875709be 0x49c3e88a5510b6 0x22cc0e6820b122a) (w 0x2d240b488b5115a 0x2c44f680311782 0x16fc2c389330ba6 0xfc2f38b4b13fa))))) (q (q (q (q (w 0x6c471873f0e3e 0xc60898a2909a2 0x5c40ba80a51e59 0x6e40dd85ff04a2) (w 0x1ffc3e8885b069a 0x33201fc8b51166 0x2a8c212866104a6 0x136c26f847108f2)) (q (w 0x22c06140a589ae 0xd3440a826f04e2 0x217c3ff87d10f5a 0x2cdc37d80a50bfe) (w 0x162401f8cfb0ee2 0x82c48a812711a2 0x17a45a48169039a 0x125c18a8a2911c6))) (q (q (w 0x174c2fc85e713fa 0xfe2df8933077a 0x29610589d305f5 0x23440ec80611ad5) (w 0x19a42af8401014a 0x24cc2e9803f13da 0x27f452f85bf059a 0x179c62b8b4b0552)) (q (w 0x2142fc85851272 0x5c08982430062 0x94268801b0006 0x1532018c62312d2) (w 0x5244b489ed1616 0x1384292403f963e 0x186392855f0802 0x18401f871b0669)))) (q (q (w 0x394081858903c2 0x1504153833d122a 0x6c0b089fd09a2 0x2ae43978264807f) (w 0x21f429d80b70ae2 0x27b40d18b0b0b72 0x16240f0814900c2 0x43c0818915163e)) (w 0x25a426885f501ca 0x234400d816113fa 0x188c018824b052e 0x52c09b0016)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(5,9150454339407371223092),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,6235476935654773530676),(13,14362550358),(14,54504919585414888494128214616442478662),(15,1843241),(16,10773132750418941878293),(18,1376296),(19,4219246335433220278669468278857780),(24,614076596355140154841344163892),(30,54504960150234700260387877024921362500),(31,41209982839900923207615241083467235345),(33,102762421346446116274118676),(37,123709488275657),(46,812120101569158100485778120709),(47,16980385985),(48,250093207781356225952315768849),(51,1044945627757289607),(58,255046177048798320916397604895),(64,16644571288),(66,138548733771828),(67,14362869846),(71,102762421323924269040902169),(72,1040455222470844551),(75,7563957791726800871560),(77,869287647083413556),(79,188591442872216996605201000558870588676313071985131572),(80,1153060607929049303),(81,38365811920806453636391324482660539411576364630033),(82,5030515476434613855830556403220532),(83,556749474090244277097970156648469169831942),(85,4422080338314117699579800034803847),(88,309515538777341534515086303263),(92,131402243891334),(96,124805576818740),(98,106390084249003342497554457),(99,9482766002046153400508),(100,62569032400989367489888392),(105,16712122561),(107,7708187196958725059795520710180941),(108,10404368998033204142103),(111,1013428127148810399),(112,968361891486441620),(115,14942159953224739758086),(116,14942245541958624911366),(118,2535563673064485448083316647829536),(119,9335083936125573103778),(120,309521886043736398337828691993),(121,684627416702812213),(125,29319845722928920169545750),(126,15717068780756244143063044),(129,84122639949876),(131,9224362949183750496415),(132,15369674953),(133,117107988783156),(135,86321931657268),(137,84122639835188),(139,117108257234996),(140,77380439965325850861445172),(141,66498779238544706290983045),(142,117108525670452),(143,117107988668468),(144,5756068780064155664437),(146,1139534415212847257),(148,1787965337627713540),(149,1062184593820167800035664404501),(152,999917328266420359),(153,106390084249006641569308697),(156,9445746381770133381279),(159,720662262310830132),(166,74357461301979076927676551),(167,62871559080369843699064974),(170,1139516821349040304),(171,19275773565373370295657770284702965782),(174,76472970765273749857050711),(175,716156463324733575),(176,7933059324528877928500),(187,11419163621355655139142638510523558522571645517854),(188,138003139313814),(189,77380587498725151291490356),(190,2535603288354815978322932972199996),(192,255046177048816334215395442708),(193,66196547783641049131622548),(196,117112150016204),(197,7416460400330923974791),(200,995397782834733202),(201,103366625961301252495368217),(202,16644571161),(203,4706088549381926692653258597531780),(206,846825948168123455144152727574),(208,837758051981418645),(215,544751350430150354575589302420),(216,36557684857128993526488914619855372424),(217,9150598493086072553676),(222,13135108711154585501781),(223,115758115612351200999292950),(224,1153060608063275196),(226,1040453574143418566),(227,123708548587673),(243,9335079439123485098071),(250,139104932773974),(255,53332153114697),(259,7707625167042290613445145379119177),(262,812120101421584147895967621137),(265,107598678058756990325628973),(268,32039854985043497655459884),(269,70126110207823037634510980),(270,106389051208817216156344337),(271,959377232824000564),(272,589329584920792349826102902918),(276,139103590490275),(278,2535603289261842429467073706270749),(279,107598678045244540498288645),(280,37782510954689810357551133),(282,29319808829440770737152022),(283,10773132750418941878276),(284,95119098552372),(285,125908377215129),(286,92919806599220),(287,125905424130100),(289,869289846107054132),(290,125905692565556),(292,1044954973807870087),(293,1026915284316102788),(294,1026915284114505781),(299,7859218307238809895077),(301,70126147164364328548991125),(305,1116979574845644873),(306,126455515512999),(307,126455515504774),(309,1720443782971269151),(310,59489605696771159777096836939048624165),(313,62870636594538024132477063),(314,1013416029903380532),(315,8322211925),(316,255042247670922662602304987158),(317,120960574332980),(318,959350842464444468),(319,8265100717856723771444),(328,9150616481642971340852),(330,37782510941183411803652118),(332,1135024216971960372),(334,2040033),(337,959372834039341206),(338,9445746396066402181280),(339,135802303840308),(340,102266259734690),(343,139102449377364),(344,959364588171845684),(345,586846449257846766231025156228),(349,77378189223827284806606873),(350,1116972981668618280),(352,76473007654280289156612148),(354,8191322751509583790132),(356,130302598029444),(359,86441664311034065799340054),(360,8301940165559004110984),(361,1648378493358686257),(362,13208337187768711503919),(367,74357535124984168784773257),(368,1139516821281816738),(374,105016045453470),(375,9445602249538486280244),(377,37783211921961261162004511),(382,1013416031648342176),(383,102266460979345),(389,633901471001066607665733009607),(396,126035018222850515277357075),(399,12550823988),(400,12013690932),(401,968376734893375635),(402,5132034007548267252140013348208692),(403,123158187999257),(404,1032478869281591418403330236437),(406,53332153114677),(408,1135012671898640540),(409,103914923008052),(410,103366039732276),(411,103366039601204),(412,97867541938228),(413,846774597487591476),(414,103365100077108),(415,70126220951342273258922161),(417,119860593524838),(419,240188780772721991280060792854),(421,136902151053475),(433,1004404982089482395),(435,1040449724912705683),(436,229252201406490),(440,126455515504777),(444,131407076245695),(447,8707908152267560583343),(449,136354811519177),(452,32945590051500394952376348),(453,106115557187636),(454,9445854479155769581620),(456,842263300809064500),(457,139100906020916),(458,106115557072948),(459,106115556941876),(463,8376887734489157882420356874158084),(464,851275997957562420),(465,2251609936497299083896645445173292),(466,139100905775156),(468,9298010295745312423989),(470,16711950551),(471,9187478466036428816584),(473,15237506054175320629270),(479,136905708314825),(481,12886466718),(482,4612208487667383910460),(485,4612122915425703477313),(486,436896998315532316),(491,968391031027474565),(494,74659729681894429093560372),(500,80273342496835),(501,262470492295739760873408970758),(502,123625283051928999770120196),(503,959374485387157556),(504,9335174025162362724404),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,6420205617060791918644),(511,75263823593770421912248452),(513,9335174021312259760180),(514,1117010368754556953),(517,8560329695528098078856),(518,13134568225872584286281),(519,106389051217824415411085329),(520,6612637526191910222123033483132999),(523,1013428127887007828),(524,1135023664799686749),(525,9187347847899916795956),(526,574474001627504458328219648134),(527,1026932878649892996),(528,1026937276696404100),(529,1026937276964839556),(532,812120101642945080629511397444),(534,1540281106246066198),(536,31435871780660690543042582),(537,77380403053824954267336861),(538,4612122918174146682909),(539,309514329519480530407497375761),(541,391859901187743773),(545,1153027619090071604),(549,963883583378350214),(550,1153060607928934588),(551,1035945575865442438),(556,12986944727638820380745),(558,1031422181135917108),(560,959354692097482888),(561,3914977999496187675971710406951044),(562,1117002668951937109),(564,77378373754334913722835089),(565,309521886338924840862033125405),(566,56494542842844045061542538519756570630),(567,15532653963203970900038),(573,74961333821370200239407156),(574,15053020595190753755202),(576,923326993851793540),(578,623989487689469876103349305497),(579,932334193106534532),(581,1720443783642538031),(582,986377388634980484),(583,37782695453665092975632457),(584,77380587633840836425588868),(587,1139516820543406132),(588,1139516820476411956),(590,8781695141208057897161),(591,10201382936),(592,8560325190828690899118),(594,1044961022799651021),(595,9445602263833278521502),(598,1139516818865676340),(599,1135037413527888044),(600,135800693096500),(601,614087176374703329742453899292),(603,386578382959305066761281567924922548912145),(604,7140240105511633487697038190837776),(605,87971199090823),(607,2150170653798176453410861072367660),(609,36875705765372818387845142),(612,9335083942723112673449),(613,574473699875714457777005248644),(616,869278847165186100),(618,4501442453732426244125),(625,12986944727638819987485),(626,1044931881580167208),(628,1139536612759576738),(630,1117016417277452433),(632,9445602264933461147808),(635,12618009843965539033119),(646,262469585527588075255755751428),(650,63473111507745439605254032235312922668),(653,102763306875732796166021188),(654,12544200349672429617172),(655,841837009926003066741801500692),(656,1008916273667170389),(659,77380550627775895078961308),(664,116011094409268),(666,1013430326977044532),(667,4612122918174146691103),(668,1062977069368344687),(674,77378373745323866378731572),(675,124807187431476),(676,122060220711062),(679,12953460776),(691,16644571177),(692,210015110414430),(693,1153060607525888052),(694,125905154768936),(695,995397782834741403),(697,633901773896640326773589418146),(700,1116984526607818884),(703,4649875532691273095368191056345694518378856474),(704,125907840344228),(712,309516445619338753120351690829),(713,127556302217379),(716,77380587624853981290430624),(718,16912449632),(721,90169886793780),(722,7933005263191407755399),(724,1013427025019642009),(726,90170222338100),(727,69822882331462787459481686),(730,139102516387892),(731,139101979811997),(732,968380033428299912),(733,869298643609600052),(734,1135030266232471708),(735,7932969233844632977544),(736,1139516821348827296),(737,959370086669557812),(739,136902620020800),(741,29319698144468333557448726),(746,12618036867212637823049),(749,9150598493086475280597),(752,1139516819469762612),(753,1022569908321500267456127115305),(756,139101174235188),(759,123160269340877),(764,139101174472756),(774,16980582569),(778,1139547059999383758),(781,1008889885857685557),(783,125359158239381),(786,1108003719121936531),(788,940872213290279995358088757317),(789,59156568563266547544185103954687098884),(791,139104865665236),(792,4612122918174683832351),(794,9445872513349582290996),(805,72237819164428925395468320),(806,37782990615084370416558153),(807,959350843336884357),(809,8412674674293281546372),(810,136904567431383),(811,68010010381126071458455705),(812,1071984270166769830),(814,1612349146651205673),(815,309517654471344368206515503124),(823,139104932782273),(824,1040457422434017446),(825,70126184003803232857030790),(826,9298118361792853803060),(845,127008962699471),(846,9335183041157240832201),(847,720660063086321799),(848,563003285574426697),(849,1035945575865442455),(854,32947139744644019507281964),(855,1139531664957227170),(861,7674633752569565028488),(862,122609909473438),(863,1135037413527748780),(867,1648378493358686254),(871,131407076245678),(876,4612122919272450531357),(882,1026935627428962436),(890,127008962355252),(895,309512818362206001125912772628),(897,16644243509),(899,15790962430028167135282),(910,9076816018191838306482),(920,139103322226893),(928,309520072249205631669158674492),(929,1139516819469762719),(930,66498779238544706425299091),(931,1040449725516685447),(940,720660062750679092),(950,7748692594136784169319252900782148),(963,188574633566239),(966,968361891083739188),(967,136905708339393),(969,1787965337157812228),(970,4706083592785844875715963922743428),(971,8265100695865148883040),(972,1117015317967151310),(973,262470492148165809933201719312),(975,1032473428561973812063675949092),(976,968391031027605556),(977,3547445),(978,4058720595963329880089),(979,2535603290470878943056945564057636),(980,8560329699926614810760),(981,7859245309593845407878),(982,3547409),(984,8301971688004395319432),(985,3350805),(986,9445795942809799827632),(989,3547417),(990,1116985626589282441),(991,136902150922312),(992,3350811),(993,1139547607807819828),(994,97868145918004),(995,3514653),(996,3547421),(997,3383583),(999,3514655),(1000,3547423),(1001,3350817),(1002,3219749),(1003,3252517),(1005,3350821),(1006,255046177048825345263880806473),(1007,1013431975439507609),(1010,14499618272979467206722),(1011,126455716831366),(1012,9335092958719869878472),(1014,4095636594410358423596),(1016,117658348609669),(1018,2040039),(1019,633901471001066598317803561132),(1021,58337607564905675761115289),(1023,3547447),(1024,9482639885309171630216),(1025,126035128804232467466305562),(1026,60755606706022782318673972),(1027,9187523500929902125108),(1029,1967626490880917485956264448360480),(1030,3547457),(1031,3252549),(1032,3252585),(1034,389300641935207681905832873525591345864708),(1037,37782400143611083771740192),(1038,3481929),(1039,15237474523479363805209),(1041,15385134060406556999730),(1042,1335320),(1043,68916630976875146406559796),(1044,80273342496875),(1045,120960574963845),(1046,1139542110049198132),(1049,5192923327529889717900547305373858),(1050,136905708314793),(1052,35062427851553545898213396),(1054,66497856797758229383905413),(1056,959348643239198744),(1058,20771540433842114880613154476613959702),(1060,16980582646),(1061,1026900988382969956),(1062,1153058404811571252),(1063,900800198816596040),(1064,954843394345042004),(1069,3514721),(1070,864771401797632064),(1072,1134987379439861884),(1073,963850593599782998),(1075,1866199586675050474065357273464840),(1076,3449189),(1079,37783211944482009554362428),(1081,3449191),(1082,37782510954694208404062237),(1085,1035908187637710950),(1086,123160269267102),(1087,269902968788186869195566759980),(1090,3416405),(1091,9445602257236141539471),(1093,1153045213960839328),(1094,16644571189),(1095,684627416702812184),(1096,1153045214095073440),(1097,1008886589873487968),(1098,4612122919271846371357),(1099,102763306749625409194074141),(1100,657604719426961424),(1101,905311496703254663),(1103,29319845722928921512034336),(1104,1153060607526346952),(1108,1117002664724062233),(1109,29319698144468882776383510),(1112,16711688264),(1116,17614319690372888063741565640496234533),(1117,711654512695975969),(1118,126034243374027727887212564),(1119,4612122885185509474326),(1123,17249050688),(1124,77379074744064431091859472),(1127,7084265880767993774144),(1129,138552828133500),(1132,1531277205459083284),(1135,126456656355462),(1137,67),(1146,1540284404713701401),(1152,4612122915425703165972),(1154,1139508572796952628),(1155,7933059321779763331124),(1159,9445746396065462493337),(1170,1720443783642333215),(1176,106390084249006641502658592),(1178,138546787024920),(1179,37783211944482009554362397),(1181,16711688361),(1182,954848891298914397),(1183,761196308224581684),(1185,136354073264332),(1187,123158187999285),(1188,9445872482559699771552),(1189,1139533865390080096),(1192,1139547610292060360),(1194,12986944727638820446288),(1196,1139538264174731440),(1197,10939957300),(1200,33249039131141550371225632),(1201,14227914836),(1203,1044961021926613044),(1205,12886237208),(1206,240188780772721991279255486486),(1209,1153051262549876912),(1210,37782510954694208404037649),(1211,14130629347210840031254),(1212,12544222866020157857817),(1215,11274723353),(1217,129757876101284),(1218,1720442134777831503),(1220,12655029451596168396860),(1221,77379812758006898846072968),(1222,125358553669749),(1224,1135037413527748797),(1225,959370085729984564),(1226,4685801187111571103467229456957588),(1227,959372834509135924),(1228,123158187999273),(1229,141574248110178724484604095163747841376273),(1230,968387732828315801),(1231,31133566511758590756855849),(1232,59157542297190888481433202407789592628),(1233,120410818715796),(1243,32039670540121858879045636),(1246,9150634525732254580777),(1247,8458074321168365901035524510482484),(1248,905329639316308121),(1249,1153045214564942031),(1251,1135030266232430748),(1253,2352999700990719471290941993885716),(1254,389300641935232441916208542080267184160785),(1255,990910129816969369),(1256,1117009262330716185),(1257,7047444454062500708488),(1258,77379554359460933129224351),(1260,31133566489232895031713823),(1262,103366039478324),(1269,2150158273491347520844867620093956),(1271,30528956037004784692338713),(1277,812120101569198641129231818822),(1289,87971199090711),(1292,609136020496080754006604038278),(1294,1040457423105220809),(1301,124825391327876395779563582),(1302,954873078675611673),(1303,954875284611965065),(1306,117111747141780),(1307,95118292983860),(1309,210015110283326),(1310,210015110225951),(1311,12617996333166656921622),(1313,136903627710633),(1314,33249297426094277888819238),(1315,3416421),(1316,108313439240333),(1317,959382179619610757),(1318,3383639),(1319,31133566511758590756855830),(1320,102762974703728482190598164),(1321,210015110307871),(1322,3416445),(1324,13023964333070359560284),(1325,2535603292888878138225496202870816),(1326,309521885785522518650746675232),(1327,125355601207437),(1328,126035128817741066922393660),(1329,37782510954694210417598493),(1330,574473699359210129509103747205),(1331,9445872506202152935572),(1332,15237560095721581633618),(1333,1153045214564942025),(1334,3383679),(1335,3137917),(1336,37783211921961260960677919),(1338,1376309),(1340,959382182840803380),(1342,16711868609),(1343,62871005538427247334113413),(1344,1117002668414541833),(1345,136350045757463),(1346,3557105689),(1347,83569326497816),(1348,14020520895449146540148),(1349,1013397337601654920),(1350,869299742987010207),(1351,869282149525799048),(1352,13208364209916567396422),(1353,990909030103982132),(1356,1135011021691519029),(1357,309521886043736398337828888605),(1358,309520072249174090526969028637),(1359,56494340006368608151984496294695583748),(1360,19275672069133640936976286897315938316),(1361,274854729019115366590001463342),(1362,869283249036984350),(1363,5645379301272462032926),(1364,16980582632),(1365,3137889),(1366,33249039131139350811099168),(1367,2353014556271264705351282738774036),(1368,1116978476005171285),(1369,15237560107816880586802),(1370,287230502265566441726428758036),(1371,16711983329),(1372,64987179143083960426365063),(1373,139098758209588),(1374,1044952225297277064),(1376,12819210398),(1377,240188780772721991280061104160),(1378,9187491968584946090036),(1379,15790975944126792171580),(1380,3449173),(1382,103364361871412),(1383,3514709),(1384,1540278907021369375),(1386,1044961022799355956),(1387,210015110414398),(1390,210014908956737),(1392,689132662241525788),(1393,255042247670922662602304987167),(1394,37782510945678761402818577),(1395,959370085461598260),(1397,968380033428299924),(1398,959376683135295540),(1399,9445872513349582356668),(1400,609136020496080754009288392838),(1401,7379386762146062336052),(1402,1116976830227316788),(1403,1153060608197492924),(1404,1153060608666992819),(1406,262470492037476332793191841836),(1407,17181909207),(1408,140750910832712),(1410,117110606028852),(1413,7933005284632488460420),(1414,9076843046387410395302),(1415,9445872513898734166068),(1416,9187478468785342161058),(1417,86871619854359),(1418,9445872513898733871156),(1419,8560226109437932413063),(1421,1044947826982305928),(1423,136349240836228),(1426,105564391800885),(1427,9297843613625530097688),(1428,131407076188334),(1432,8449622213886123122823),(1433,309511609325593316669022961676),(1434,3383655),(1435,210013231210558),(1436,9335034403677772824780),(1437,869292595154722868),(1439,1819512527466643500),(1440,14020088509750529499165),(1441,9445872497405590012092),(1443,8781695137908314874032),(1445,103363288014900),(1446,13208332683068834390057),(1447,1044948926493933704),(1448,15237433991633413062678),(1450,122060220457095),(1451,959382182505422900),(1453,7822108621017824526366),(1454,905329639316308104),(1455,9445872482559699689625),(1456,1139514621251829812),(1457,1711436584387518493),(1458,1711436585662906428),(1459,84122571907081),(1461,9445746393866841890961),(1463,7822320290747717984280),(1464,5903674260050381250695),(1465,720662262310830213),(1467,9187514494832574906515),(1468,12618009843965539008582),(1469,3449175),(1470,77378373754321719448969268),(1471,3449161),(1472,2109610787560398836092709978243080),(1474,2109610786955935926285395390889992),(1476,124807187562548),(1477,968361341596360756),(1478,8458230301613315836432163663282228),(1479,2535603292888472296343975930495036),(1480,2535603292888472287334577115463712),(1481,1153027620096827559),(1482,633901773084911525537613578372),(1483,1026937826451808308),(1485,210015110283311),(1486,68916889154713392757547060),(1489,1032474637598514425730978979908),(1491,105563317149720),(1492,122060220711091),(1494,3514711),(1495,16711868617),(1496,103364630306868),(1497,7859114711802325475380),(1498,102762273731957281459183645),(1500,1117016417478811854),(1502,77380587620352029118234676),(1503,2535603292888472296343975930331168),(1504,905311496300437556),(1505,990910129816969268),(1506,1117015866312695895),(1507,9445602257235269116061),(1508,102762421323925919114084425),(1509,12987449133546133454880),(1511,38552257109160264874569080884609851412),(1514,77380550686333686760472748),(1515,117658348167263),(1516,53802844239533690669473844),(1517,1031427680103465012),(1518,12581242475301330321500),(1519,968358592548855860),(1520,120960709206212),(1521,1783483730447679532),(1522,309521886043754414385807376404),(1523,126035128867289459990233148),(1524,14610298737421724516418),(1525,68916188110876350577016884),(1526,959351393092788276),(1528,14020088509750529646652),(1530,968391031362986036),(1531,114852565098911131977130029),(1532,103366958029716727928602697),(1533,990910129816936500),(1536,864776896871931929),(1537,37782141889192951520952351),(1539,1540284404713824326),(1540,864771401797632053),(1541,135802303709236),(1542,19275672138467955724088101795205906440),(1543,116561118134297),(1544,8560329705974398599375),(1545,117108928356404),(1546,106390084249003342296588320),(1547,102762974726248130400124947),(1550,240188780625143531241661005846),(1551,210014909087809),(1552,1153060607123234868),(1556,954848892909838389),(1557,1139527817807241369),(1559,1157563659410440256),(1560,716156463458951304),(1561,106389051217824415410790417),(1562,309521885637935051961304080413),(1563,116561118134325),(1565,106389051217826615441072201),(1566,1013420427815624852),(1567,7084252354570109820981),(1569,1035942826683719814),(1570,118211795779732),(1571,35062427820024499074736153),(1573,139101174259764),(1574,120960574447668),(1575,70427788251393435223883828),(1576,117111142899764),(1577,15385147562958430838861),(1578,87971199107205),(1581,990909030104014900),(1583,9445602263833949544608),(1584,16712007895),(1585,1117002669354573909),(1587,37782178872765186920652820),(1588,9445777915214869012642),(1589,136347294294101),(1590,2150128559605231334346751075393563),(1591,16711950537),(1592,959382182840967301),(1594,1117010368755122261),(1596,136904298913985),(1598,1139537163924963430),(1600,84630378686068663586553864),(1604,869298643609600157),(1607,9445602263832338882705),(1608,77379554359460933263442077),(1610,8597142120531425009812),(1611,33551491928950896100589612),(1612,968391028141875336),(1616,16712007905),(1617,91819959591047),(1618,287233222348656069942127542292),(1619,1108005919286091926),(1622,116558836432959),(1629,136904768757953),(1631,138555177050236),(1634,1116998822943662096),(1635,309520072249196622820569219104),(1638,3481959),(1639,37782510954696409776373792),(1641,106390084249001693230137369),(1642,8043748802220925706402),(1646,16644243497),(1647,12986944727089064181789),(1649,562998337772101663),(1650,64383048216109430539526196),(1651,12986944727089064615968),(1657,87421443252359),(1658,1026918033095172228),(1659,8265109703064537825376),(1660,16980582615),(1663,1153027620096680081),(1664,309514329740854973941332254742),(1666,1117015317564457119),(1668,812120101642945076780481970183),(1673,14020088509750529450013),(1674,1117010915759415428),(1675,210014908588079),(1676,1157562007659970644),(1677,138551351017497),(1678,309521885637935051963451965500),(1681,25636356155),(1682,8560194582591139094664),(1684,108312969494662),(1688,62871263855894124295159943),(1690,76170591758968490734878868),(1696,12986944728737324933137),(1699,1040449725382860936),(1700,136354073288905),(1701,8412674679794329354372),(1702,70126110207819738898407560),(1705,74357129229057800495366290),(1709,68916815457832183499653268),(1710,14610298741271156064322),(1711,9150490364358582894632),(1714,106390084249006641368006681),(1716,106115355779234),(1719,2231322579063310946033274303594518),(1725,70126110207819738898301060),(1726,71637415128354257066598598),(1729,2352999702804366491168061698342932),(1731,36876296218843253006073888),(1732,12987449133546267705376),(1737,102763306749625409193877529),(1738,107599010100150317097787465),(1739,1117002665260949529),(1740,1067478469435760772),(1744,102762421323925919113617413),(1745,16711983319),(1749,16712007873),(1750,16711753921),(1751,58337681405932862709162129),(1757,9445795929614452129967),(1759,122060220211335),(1765,1139534415078654100),(1766,1153060609606852828),(1767,5903665252851260727429),(1768,1108003720128938134),(1773,36875816589985437895344160),(1777,1116979029519540358),(1779,117112082899092),(1781,210015110283329),(1783,1108007568553951367),(1784,999917328669024391),(1785,999917328669073543),(1787,1139538264443338916),(1790,1720443783642538049),(1792,609134207402548785087855706262),(1797,1153060607593439420),(1799,12987503211926369583192),(1800,138003609215111),(1809,77379812613877415105822880),(1810,1013428127551135879),(1819,1044958822098567304),(1821,1013396238090027156),(1823,1008928926910234782),(1826,108312164221061),(1831,8523395679379461947524),(1833,103366958002694580072947734),(1838,37782916796577929780437024),(1842,37782990583554224618643488),(1843,1139540462862344349),(1844,981897982155882520),(1850,106389051217824415410806801),(1852,255046176938117856474140295190),(1854,12618469214426132832278),(1858,8264857501485405077600),(1859,139104932864215),(1864,633893309312749000191349375135),(1867,38552257109160265760026323714493317205),(1868,9445746381771072995481),(1872,8301994206003068993669),(1876,633901773380077451713015414940),(1878,1117009261793714201),(1886,7822338331541218001049),(1887,990909029500002437),(1897,136904567349449),(1898,140754200338633),(1899,725163659088871452),(1905,1843368),(1915,126034243351507530727178313),(1928,1116980129031184516),(1929,107598678058758090038738980),(1931,761196308224704657),(1933,66497856775238581576958099),(1943,6494042136800291659911),(1948,8596943937406124630164),(1949,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677564 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce0a18149163d 0x6c05980a502d1 0x26c01888d1007e 0x162425940a58016) (w 0x10044cd40b78aee 0x152a061c6690abe 0x3366058aeb06c6 0x2f7c06681f90341)) (q (w 0x1ac1018b1f0a2e 0x29406189ed08f6 0xfc115824b0536 0x27f405b80b3004a) (w 0x188c00d803102c2 0x2344268809b0016 0x157c200820c807f 0x7e423d89ed0cd2))) (q (q (w 0x29b45bf8a531266 0x1cfc3ab889d1146 0xfc1ba85f9010a 0x2dc392802511a2) (w 0x6c018816113fa 0x134404d800b0c46 0x2bf42e28d22807f 0x1db41168d950392)) (q (w 0x141c4348a8d015a 0x24cc40c88ad0e02 0x2c4530817d1146 0x2454166873f0eae) (w 0xe5c1ca85bb010a 0x28a447183750bf2 0x19a4105872512d2 0x1fea052c4010abe)))) (q (q (q (w 0x21a44d040c38626 0x2a458f40cd9592 0x1542df80cf0206 0xf420884d708be) (w 0x157c0598969144a 0x1344105847b13da 0xf600d816113fa 0x344c37681ed1795)) (q (w 0xf43228c970d2a 0x11f43f287d31026 0x1b0410386a70d52 0x1cfc51d876f0b8a) (w 0xf240a988e3010a 0x206405d87251452 0x334451885508b2 0xeac59b83070556))) (q (q (w 0x25a4061829b1b5e 0x2945c688ad036a 0x2dc01286690166 0x27b42af84010c46) (w 0x134401f820b08f6 0x2c018816113fa 0x25a42f0801b0136 0x21201ec03f0416)) (q (w 0xf449980b10bc2 0xfc105847b13da 0x2c018816113fa 0x94268801b12d2) (w 0x2e00d8a7d0136 0x1532018c20b0d3d 0x5240b480490a62 0xfe28d8276807b))))) (q (q (q (q (w 0x3cba04dc127147d 0xb642bf40a585ee 0xadc1dc81b70982 0x331c52e893310aa) (w 0x376c6c383471586 0x7340fc89311cba 0x1c842c389d71452 0x173439f85530a0a)) (q (w 0x146c22989ec8153 0x2934564814f16f2 0x347444e88a309ae 0x1c8428285530eae) (w 0x722058c73f0b9a 0x9c53f85ef1e22 0xe2c1cb800b0a66 0x7e44b485bb015a))) (q (q (w 0x6244b3809e804f 0x9c27784f90dc2 0x27f457a823b16e2 0x2df405682910162) (w 0x7e42fa88d1198a 0xe2c1ba8a8d0016 0x24542c789690b76 0x27e2fc8a31072e)) (q (w 0x331c37c8a13068d 0xdd42e685f5178a 0x2c648a81e10b1e 0x87c44d8bc1163d) (w 0x27f457a827f0162 0xe5c00581f90bea 0x331a058c5f91462 0x2c405bc7210aa6)))) (q (q (q (w 0x163c1ba800b03c2 0x17e45188397122a 0x1c7c5e28b8e8163 0x9c50f84d709fa) (w 0x163c05888d1013e 0x28c448a8a8d0e7e 0xdd42fc8397072a 0x2c2e685f512d2)) (q (w 0x7e47888166804f 0xcf411187fb0486 0x1fea04fc33d19ea 0xcf41118239061e) (w 0x1fec18f8d688163 0x88c04f8245066e 0x5b204fc0b1067a 0x27e0fc809f1696))) (q (q (w 0x2e72058c715066d 0x92061c1ab0322 0x297c061414f906a 0x2792061c203067a) (w 0x2c7a0b0ca0f03fe 0xcf401584bb159a 0xcdc3c2854482cb 0x5c40b2816c82e3)) (q (w 0x140429c4165867a 0x325424486391b0e 0x34d42968a3519ca 0x27f439f874f0e36) (w 0x7342998a1517ae 0x59410581f90406 0xc7c6b4800b178a 0x27f20b8c33d0446)))))) (q (q (q (q (q (w 0x14cc3f881711a96 0x1c6c005816503f2 0x24542c784d482e3 0x5a20c7c73f1266) (w 0x2c2998c7502e2 0x3ea0b8c16503f2 0xeac50a8933027a 0x1dfc3b383e10aee)) (q (w 0xc7c6b48171010a 0x73419e82230162 0x2c5e2816503f2 0x27f40548a1e82e3) (w 0x5c419b40a9942a 0x80c0c78a1482e3 0x5940058bc503f2 0x1dfc3de849082cb))) (q (q (w 0xac0b28085095a 0xae058833d02e2 0x1cfc5eb84191bb5 0x302c069802a82cb) (w 0xef409e81be8057 0x59a069c92714a6 0x22bc0e68b7b0136 0x161c39f8771199e)) (q (w 0xeac05483de8137 0x9fc12780d30136 0x2f5c5ed89c1061e 0x27c50a800b0a66) (w 0x63a04dc02b1b5a 0x3dc3c940a98406 0xd941c4804117c6 0x35434b82b705b2)))) (q (q (q (w 0x399405b889f068e 0x141466789011cba 0x2cec45d40b78b0e 0x88c6b48313063e) (w 0x66402080fc81a7 0x28fc60380d50046 0x2dec46c851b0eae 0x22b4457888514aa)) (q (w 0x34c1ef83ab0ee2 0x31ac2c380a9016e 0x2c0a988e30792 0x63a011c73f1b5a) (w 0x170c11d831f0186 0x26c01189fd160a 0x27c50a8bd7067a 0x2c299802b1b5a))) (q (q (w 0x234426f89cc8047 0x33941558537122a 0x734101820b0fa2 0x2b9c45a871b04ae) (w 0x4f413f85c307de 0x24cc4fe8a3d077a 0x238c5eb85531452 0x28546d6800b0a66)) (q (w 0x36b404f833d0046 0x29e431740238056 0xf1c5c989c10922 0x125c1f0871b063e) (w 0x8c042877f0932 0x14cc0158dad013e 0xcf411180b10016 0x317c18f83368047))))) (q (q (q (q (w 0xcf4011820f0f12 0xae29385f28047 0x3a42020c20f1879 0xe2c1ca8c6312d2) (w 0x3ce4426409b8016 0xf9204fc20f1976 0xa0c14085bb0fee 0xe542fc8223047e)) (q (w 0x164c71185ba8187 0x54457689fc81a7 0x2d6a06ac00b0a66 0x3540da8a8d1826) (w 0x30c069828507ca 0x12ec0b68167127e 0x27c04d820f072a 0x8c0208ee30f12))) (q (q (w 0x26e609894e8083 0x24ac48681d11199 0x2f5c1e2409f9176 0x30e39085330b0e) (w 0x27cc13f838d1429 0x2f141c689de81a7 0x15640b6807b00f2 0x23240ea816480f7)) (q (w 0x82c78b40d59212 0x35629980d481fb 0x3f406a838d031d 0x2df406983ab00f6) (w 0xe5c005809b05de 0x10401185f9010a 0x9e203dc20b0176 0x36b44588a110a42)))) (q (q (q (w 0x24ac09e8a150fea 0xeac07e80250186 0x2141ba831307ca 0x82c02080230bf2) (w 0x1ee005807b0a0a 0x1ee03d895b05dd 0x13c2013c0271429 0xe2c1ca895b151a)) (q (w 0x287a04dc1f90046 0x2f144fe871f0706 0xef40c780c3153a 0x24cc50a80bb922a) (w 0x2141cb83750016 0x26c02080230bf2 0x34e13f838c8187 0x2f5c05b8cad02c9))) (q (q (w 0x9205bc5590a66 0x293c13c81610232 0x14142aa83bd027a 0x27cc4958a110b2a) (w 0x36b406980b7121a 0x27c06187f51162 0x238c1e4807b0136 0x17e404283970016)) (q (w 0x285203dc0410046 0x26e020807b0f0a 0x2c3c280bb1265 0x17e4042839706ea) (w 0x26c03d80410046 0x1043c280268137 0x8e04d802300f6 0x9e3ef890f0055))))))) (q (q (q (q (q (q (w 0x267c652813d1259 0x165457188fa8057 0xae28285550056 0xac49389d913e9) (w 0x2adc1d58025131a 0x10ac13a841b1276 0x2c2018cbf1162 0x8c08b810f01ca)) (q (w 0xae1078153104a 0x1e2413a802718c5 0x14cc015862f15ea 0x8c08b810f0016) (w 0x9e1078153104a 0x62c46881e11201 0x293427b893303f2 0x2c7c2a988d91062))) (q (q (w 0x44c0728a15122a 0x1efc0118103021e 0x2c13b802708a2 0x114401187bf15ea) (w 0x10657a80228057 0x25441578bbd1091 0x8c08b802b0bf2 0x333a03dc0410f0a)) (q (w 0x7e40f0841b0756 0x1cfc26a89271192 0x1e1403d80850832 0x54c412810f0b9a) (w 0xac579855915c2 0x104005802713e6 0x20e2020c023022e 0x1ee13b8721127a)))) (q (q (q (w 0x2a9420d84431519 0x29345fc85dd1256 0x1ec4868a511062 0x8c08b810f01ca) (w 0x1c842828153104a 0xac020852104ee 0x2c3df842b004e 0x10ac4f6409b8f0a)) (q (w 0x45c08780e500f6 0x2c01580410046 0x9c04d8a150136 0xae0348024804f) (w 0x1ab2020c27518c5 0x1d5c06b8d13070e 0x1734245848f17ca 0x28a428280270e7e))) (q (q (w 0x20c453685550b2a 0x2b3c452888510aa 0x1c8407289ed14a2 0x8c087891504ee) (w 0x25a402040698016 0x1060058069142a 0x7340f0818b11a1 0x28542a98901031e)) (q (w 0x245413b80e50122 0x2c7c0138a25021e 0x10401181030226 0x8c08b89630016) (w 0x1a66d68041804e 0x20945688275125d 0x29444188a4d02a6 0x1c84072806913ce))))) (q (q (q (q (w 0x45c63e808513ee 0x1043fa89110a66 0x2c0138023021e 0x1a435089e680f7) (w 0x45c63e808513ee 0x284400580230a66 0x1043fa802700f6 0x8e49d8a750017)) (q (w 0x9e3fa814316ed 0x10609e89771479 0x1a442cf861f0491 0x93405240698d5e) (w 0x2a03dc00b052e 0xa8c48a81cd0462 0x83c50a89ed09c2 0xc401188d102d6))) (q (q (w 0x2282048c5c50292 0x26e2f883c9118e 0x16e426680911462 0x8c0a4816b041e) (w 0x14c269809a8123 0x24541188a310b72 0x28544f684e10546 0x171401888d1041e)) (q (w 0x5240b581cd0016 0xf6c3b440538046 0x107c35880a58ec6 0xcac31640b78a52) (w 0x1b143e48a47096e 0x17fc522885f10aa 0x198c30e8727077a 0x2e4c13284c9143e)))) (q (q (q (w 0x238c353875d0ec2 0x28c44998a251452 0x2c4f684e10462 0x2ee2bb824f0046) (w 0x2ec1e488c70ae5 0x26c25a84c7016e 0x21f41188a3100a6 0x2c2e2809102f2)) (q (w 0x5a407281cd001a 0x16e43a382a3122a 0x83c50a89ed09c2 0xc401188d102d6) (w 0xa3401240318292 0x29425580b680a7 0x1b6451886150a52 0x38446f883bd0ba6))) (q (q (w 0x24544998a150062 0xa8c2dc80230016 0xc60a4816b041e 0x1a2048cb5d0049) (w 0x28c411d816900f6 0x16e449983bd0db2 0x24540b5820f142a 0x15242e2800b0546)) (q (w 0x5240068c991616 0x2c0188a750046 0x14cc1b385ae8063 0x1d943a58d6880d3) (w 0xc24165407b8de6 0x185434e87668137 0x163c0ef8b90814b 0x78c0ed88fa816f)))))) (q (q (q (q (q (w 0x14141c08c668177 0x27cc4a58a01010a 0x22dc0f488cc8187 0x7940f588ec81a7) (w 0x3f63be844c81ab 0x25a208cc59310b9 0x1ba20b0c3f3053a 0x1fd4346829f0d9e)) (q (w 0x290c012416587e6 0x5dc2e6886306c2 0x1ddc43085870c62 0x25042b081e902ca) (w 0x1fd4458882510f6 0x224c1f983e91052 0x13cc228885102c2 0x12ac249847f0842))) (q (q (w 0xa620b2cb1f0846 0x1cdc3478785164a 0x25a43968cf90e72 0x218c0b283f302a6) (w 0x5c60118b1e82cb 0x5940bbc8db12d6 0x5dc1f9416587e6 0x25020bcc35902ef)) (q (w 0x154146418b86ae 0x9434782251a52 0x6461f9896902f2 0x207444c88591a81) (w 0x10ac250845f0622 0xa7c1fd884f083e 0x9434781770ab6 0x25a43fa887b02f2)))) (q (q (q (w 0x224c2e6819107e6 0x62a0b2c16502c2 0x59422881799162 0x5961f9896902ee) (w 0x1fd443d866302f1 0xfcc0b281771096 0x3d419c4165963e 0x20942b08bcf01ca)) (q (w 0x161c39f83f3044e 0x21840b0889310a2 0xfe469481651bee 0x25fc1ae811881eb) (w 0xfcc41281650d02 0x37dc6d582988233 0xfcc34083f91a52 0x1a0407a811902ca))) (q (q (w 0x25aa07acb1f02ca 0xd2c58f41198316 0x5965428c4a82c3 0x223c0b281610049) (w 0x466430811902e2 0x21843bf83531841 0x10ac09a896c82c3 0x14bc43185770b9a)) (q (w 0xd0c1fb80f5188a 0x12344a188b10aca 0x77c08c8481090e 0x17c4498161002a) (w 0x18340f3401590c2 0x17e4577866f10c6 0x11440b080150242 0x3d40a989431162))))) (q (q (q (q (w 0x464240848d090e 0x39a200ac8610efe 0x1234243801502e2 0x302400ac1190902) (w 0x4641fb80f516ae 0x5861ab885c8243 0x56090888f002a 0x2ce2090c6910049)) (q (w 0x1204246801519f2 0x564308119090e 0x41a08cca2d16dd 0x17b46f941078e9a) (w 0x5c6263879882cb 0x9da069c0d501a5 0x1fd45bb40d58796 0x3be11480ee82ef))) (q (q (w 0x9da0bcc2011b9d 0x13fc3d8418b9202 0x66662584988323 0x9da0d0cce304ed) (w 0x15642e541a39262 0x6de38f8bf68357 0x29fa0dcc7210a3d 0x163c27141bf800e)) (q (w 0x74600588048387 0x2aba0f2c37d17b1 0x199c2f141e78aaa 0x7b634c8aa283d3) (w 0x118a103c69710fd 0x156403a421f85d2 0x4ae2e6812a80eb 0x6c2076c0ed04ed)))) (q (q (q (w 0x1d8419241b183fa 0x10343a883288447 0x9400c861d149e 0x210c666881d04da) (w 0x79c2288623037a 0x394c41f8a471e26 0x1c8433185050aaa 0x9200cc40104ee)) (q (w 0xc0401241bd8d1e 0x896181802483cf 0x92113c3050049 0xbdc01242298472) (w 0x8e61868024845b 0x9211fc6890049 0x1a1401242438d26 0x91e3458024848b))) (q (q (w 0x92128c6790049 0xc4401242578cfe 0x9be17c802484db 0x9203cc0790049) (w 0x1fc012407d80fa 0x1ce039802480ff 0x92038c0710049 0x1b4012406580ca)) (q (w 0x8f611e802480db 0x9212ec25d0049 0x984012425f84be 0x906120802484c3) (w 0x9203bc0770049 0xa2401242718506 0x9fe143802484f3 0x92140c28f0049)))))))) (q (q (q (q (q (q (q (w 0x9a413240258516 0x92e134824a84cb 0x18fa00ac015163d 0x1fc23a42698ada) (w 0x48403e8d248507 0xa1e54c82ec850b 0x26c44d4823b1355 0x1fc09084748513)) (q (w 0x9a612282688517 0x218a146c1bd1941 0xa2c4278c6103fe 0x121442881bd07ea) (w 0x1d3c07a83f70902 0x224c0a98825091a 0xa2e00a8b1f051a 0xa2c011835510b9))) (q (q (w 0x3ce079828b963e 0xd7c147c1bd18c1 0x2f5416182788523 0x39e4360824f0dd6) (w 0x22c43c286630c9a 0xd5c2e6885d0a9e 0x3d40de82691096 0x3cc00a874f07f2)) (q (w 0x156c09a87f510f6 0x223c1ac828b111e 0x6f439d40158516 0x224c3c1835901eb) (w 0x2c7c145888f002a 0x6f43c78160802b 0x218c396828b111e 0x223c1ac8b1f002a)))) (q (q (q (w 0x1fc14040158516 0xa6627d87a882c3 0x254112807101a1 0x3a460b8000812b) (w 0x23c401189b281a3 0x9bc15440e98fea 0x231c57b4225844e 0xa8e0018a64853f)) (q (w 0xaae03f812108ed 0x282c202842b0325 0x17940d9419393da 0x1e2412286f28367) (w 0xabe27a86b30a9e 0x5215bc0731d41 0xac01842c38056 0xb2e08280148063))) (q (q (w 0x5160a281410029 0x66a16cc23f18c1 0x85a176c1d318da 0xbde0b4816700f2) (w 0x139217cc0730c9d 0x90c39c42fb84da 0xc0e5788dd08603 0x2802182c3590ad9)) (q (w 0x22c43c28aff0aba 0x2a2419b4307935e 0xc1c50a43098a56 0xc360158aa6860f) (w 0xc6001850f0061 0xc1c47680231429 0x1ddc07a4307935e 0xc462b68806861f))))) (q (q (q (q (w 0xc4e27286dd0c79 0xcf218ac34f060d 0x24aa192c113047a 0x15dc38f82f3028a) (w 0x2a4c0f28169141e 0x146408b823b0546 0xc3c50b87f5060e 0x280439c870f0e1a)) (q (w 0x285418a81bd18c2 0x5b40d383368477 0x65a194c5bd021e 0x5a419c856d047a) (w 0xfec2ba8248832f 0x2b74291816f0b8a 0x1f245368ac90336 0x229c44e88a3039a))) (q (q (w 0x165449587571136 0x5448683810876 0x394081810f0226 0x1c842828329032e) (w 0x1c243fa823b13e6 0x280439c870f0e1a 0x1cfc18a81bd18c2 0xc1c1aa830f142e)) (q (w 0x8f4413416f942a 0x14844f98311100e 0x31843868a0102de 0xc1c1aa81bd0e72) (w 0xc1a0b7c315142a 0x5bc0cbc8ed06ae 0x8ee1aa830682df 0x3742124c50f0605)))) (q (q (q (w 0xb41eb43038092 0x1e5c30d8c50862b 0x31140b783151126 0x1141814329860e) (w 0x37442338328808b 0x114449814b02ee 0xc0e0b783150e5a 0x2f841ff80db1c01)) (q (w 0x36e396850f188a 0x1cb40bb84671ba1 0x5dc67b819682ef 0x114449830301b6) (w 0x5bc4ab872d062a 0xd8403640db942a 0x27cc476856313c6 0x5de183816f01b6))) (q (q (w 0x5bc0bb823b0055 0x541aa807282ef 0x5bc1838a15004e 0xd5403f417782ee) (w 0x5de0bb816f060e 0x5dc4768361060d 0x28544f1872d0602 0x27cc0bb88ed0ac6)) (q (w 0x1e5c32940db81b6 0x1cc449852113e6 0x28040b7802b00fe 0x188c0cb823b01b6) (w 0x27cc1a7831082ef 0x1fc5e28521047e 0x5bc0bb8a0f032e 0xc1c11d80db1402)))))) (q (q (q (q (q (w 0x5be1a7811681b7 0xc694834f0961 0x5bc6a5852d000a 0x26bc0de87390e1a) (w 0x8c4a340058046 0x1411f831082df 0xf7439c400582de 0x24320b7c23f0ada)) (q (w 0x36c072810f0186 0xdd42ca817c8187 0x30c0b38c0b1dae 0x26bc06d87390e7e) (w 0x4f40de89f30046 0x5bc5078019024e 0x278c3fa8a110a66 0x144f9850504ee))) (q (q (w 0x1601189af069e 0x6627287e700a5 0x620bbc22709c9 0x14cc0018673006e) (w 0x14121807f0fea 0x1443738476832f 0x1fd402984e50032 0x89e121873b00fe)) (q (w 0x8c4d7834f0ad9 0x30a11dc005044e 0xa040b482b9049a 0x86c2278051009e) (w 0x8c4d787f51af6 0x13e113824300fe 0x285c495871f05e5 0xdd42bb875f1d0a)))) (q (q (q (w 0x45c2e18a9302d2 0x1ce4386870f069e 0x26bc11d8a0f009e 0x90c39d807f0046) (w 0x162998005032e 0x285400280231331 0x30e1288280809f 0x1cc13885ad0029)) (q (w 0xd5c47641978056 0x1c417d4227809e 0x15a416a84be8477 0x187464b876f1522) (w 0x153c5af42718e7e 0xaa411484e48573 0x2b0216ac25d008e 0xe741f383e103f2))) (q (q (w 0x2bdc07787e885f7 0x13a433686b11066 0x94412f8b0c8607 0xc463538e66860f) (w 0x2400780130029 0x3e2d5859b0013 0x892009c5e51385 0xca637486ef137a)) (q (w 0xd2e122856d0c85 0x9e21aec20f07cd 0x222c004435f85aa 0x2f521b0c891054a) (w 0x16ec36583070c42 0x153c128844307ce 0x1964024828086c7 0x1c2c365825f0442))))) (q (q (q (q (w 0xf9c1b185bb18d2 0x1262a7825107ca 0x3ce015807301e5 0x52110c04f1401) (w 0x9bc1af84e500e6 0x91408783fd0722 0x221b1c56d0b5a 0x80c5b940af815e)) (q (w 0x5de114817686cf 0x5209fc205027d 0x1e0088007001a 0x221452a8bf10371) (w 0x1fc09f400d8b0e 0x14c02880188023 0x8e403e84e480a3 0x83c4c582d08473))) (q (q (w 0x23b2168c12100fe 0x105403442218442 0x10fc12b807f0506 0x3ca034c67104c2) (w 0xce20a0c16d0282 0xc1c12d82a9063e 0x1c31086f50ada 0x97c140425784a2)) (q (w 0x1c72141c25104de 0x1424559436f863e 0x2c477431d863a 0xf448343839362) (w 0xf65fd81170ebe 0x921c4c59f0011 0x1392012c56d048a 0x90603b82470482)))) (q (q (q (w 0x379a145c1150515 0x2af21c6c50f022e 0x30fa1c8c12100fe 0x754490439986fa) (w 0xae21dcc0bb1206 0x2bc06742b98efe 0x1e413681f1012e 0x1c0fc8742812f)) (q (w 0x7c610183de815f 0x174426c86c31559 0xf1e38a8768878b 0x135c270809711a1) (w 0x1b342528008812f 0xf2e37986eb0e22 0x521e8c23f0e69 0x9920bcc15f02f2))) (q (q (w 0x13d40d942dd85ba 0xf4e3be85990c26 0x1cc405080130011 0xa4447043d58efa) (w 0x26ea148c34f14fa 0x3d21ebc9af0b0e 0xf5c4d540f58f0a 0x373435883ca87af)) (q (w 0xf6e59388e88797 0xf2a121c2430e75 0x153c6e682450e92 0xf2e00388c70d5e) (w 0x6c2148c2910e05 0x7cc08d809300e2 0x1cbc0a64071800e 0x46e22a8a908127))))))) (q (q (q (q (q (q (w 0x14ac41580310595 0x2ca0a6c9fd0a1e 0x2ac40a641b180e6 0x28c41a885770572) (w 0x28541a789b90522 0x59c0a180f287d3 0xd441f7c29102da 0x27f448a81110406)) (q (w 0x28541f485870b1e 0xfa61a789b90522 0xb2e01882b70595 0x378c059802b02d5) (w 0x27f42ca8915021a 0x28c410783ef0596 0x26e414883e9024a 0x4361f4801f069e))) (q (q (w 0x26bc2c7830f1375 0xd3c148810d0046 0x273c18783d68597 0xd3c2bb82cb1206) (w 0xd44148810d0046 0x1852086c10d053a 0xf2c12286b112e6 0xa461e488c70a9e)) (q (w 0xb2e2d985a10011 0x81a1e5cca70011 0x180c67384950ba2 0x217c28e87531aca) (w 0x1edc3dd888514aa 0x13b430c42078e7e 0x8445b582a51772 0xaa600382a8854b)))) (q (q (q (w 0x2f1a1f4c0071519 0x1c1d043ef800e 0xfce00385ba8743 0x323a1fac0071911) (w 0x1c4ea43f9800e 0xb8600382e087fb 0x2df21ffc00716c1 0x1c1fb4403800e)) (q (w 0x10160038bb287ef 0x393a208c00719a9 0x1c6484415800e 0x5ee003817a8837) (w 0x1eaa20fc0070d5d 0x1c5884421800e 0x110e00386568847 0x170217fc00705fd))) (q (q (w 0x1c1774447800e 0x9d6003827485df 0x16a2160c0070581 0x1c111444d800e) (w 0x114e0038b0a8447 0x1ea22ac00708d1 0x1c1b1407b800e 0x126003804886c7)) (q (w 0xd7a112c0070449 0x1c194435f800e 0xc0e00383028653 0x1392003c00705a9) (w 0x38da16ac643145e 0x5403b84e51a52 0x82421944638242 0x2bac08280f28867))))) (q (q (q (q (w 0x52233c147151e 0x143c0188c9918e2 0x2052234c07f13fa 0x291c3e78f130466) (w 0x23441a687f90ffa 0x49c13f820b049e 0xbe41fd803702da 0x352c62280171496)) (q (w 0xef421087270cc6 0x24cc30a8a1f0ba6 0xc4057814d0522 0x24544eb8a290a9e) (w 0x143c18b89b913da 0x28541a8870313fa 0xd442334031944a 0x22745368a531266))) (q (q (w 0x27f40188a3116c6 0x28544dc89150e06 0x22c37e85148063 0x2ed40ba81730936) (w 0x29b40cd819f0a3a 0x215442987c9110a 0x3e427085fb10be 0x67e2e981d50abe)) (q (w 0x9fc1708033043d 0x252422383e702c6 0xce2a7820b00f2 0xa7c75484a300f5) (w 0x60450f82450d62 0x28544dc83750656 0x231c48a80f90a32 0xb8401789d280f7)))) (q (q (q (w 0x111c1f380b304fe 0x82c03c80331292 0x1ec0cf402f8a9e 0x24cc1de802f11a2) (w 0x275c08688c7015e 0x1c0c50a89151372 0x1e421b88d08067 0x91432884e508ae)) (q (w 0x1c0450f8259085e 0x14745da804308da 0x21c41158ac908b2 0x3437f88a310aa) (w 0xcc518838516c6 0x1c0c514810d0a9e 0x245407c87291372 0xc41a88a150abe))) (q (q (w 0x712018ca2513da 0x1b2422286f102e2 0x153c4fe814d0c2a 0x22f442a403384a2) (w 0x157c18185fb143e 0x1384019851901f2 0x24cc468809f0ba6 0x43446380af005e)) (q (w 0x26e43818a15122a 0xfa468281ca8067 0x1acc05a82a9030a 0x97c03c80f30d6a) (w 0x139434d86430076 0x287c1fd83eb04f2 0x116411585090a0e 0x1bfc0dc80430a3a)))))) (q (q (q (q (q (w 0x119c4fe80f90abe 0x216c5298933028e 0x228c4528a6d1592 0x28c41c28b63113a) (w 0x4342a782510066 0x26e448a87031452 0x27b40188351142a 0x110c143835c8063)) (q (w 0x2244092854f07ca 0xc400f8789041e 0xc61a789b90e06 0x99a019c4d90851) (w 0x46148b3f059a 0x4ec09b817302d2 0x1f1c4e6819b024e 0x22c04680890f96))) (q (q (w 0xcbc55087ef0fe6 0xc46f407b862e 0xdd407783e1049a 0x3e439488d100f6) (w 0x11a401782fb0a32 0xef436c8a310efe 0xa0451489d7021a 0x4842a784e50456)) (q (w 0x24cc2e9891503aa 0x1c0c018807f0b72 0xd3c50a83511372 0xa04130841c805f) (w 0x19dc2a7807f09ca 0xc401789b906a2 0x1c0a017c34f0e06 0x2234018802f038e)))) (q (q (q (w 0xc61f483e2805f 0x5ac0b3810101e5 0x2cc079836680f7 0xbc101807b0286) (w 0xd3c1a889b90e06 0x139c21c82aa805f 0x7cc0f38030813f 0xc74418403187de)) (q (w 0x2d647180d10f26 0x34613c837109c9 0xbe0178351051d 0x234454081dd02b1) (w 0x5b408a8f108203 0x33a086c1f9151e 0x135c03c820b110e 0x39d4300841f11a2))) (q (q (w 0x2d4407d88530aee 0x24540ea85cd0a9e 0x27b405789330572 0x231c1de85f5178a) (w 0x33e4dc80af1266 0xbec12687f105f1 0x33c03f812109ca 0x2bc2a788c71416)) (q (w 0x18bc4dc82910e06 0x28c41a880cf805e 0x2a60fc80a8822b 0xfbc018822d07e9) (w 0x1c60388f108063 0x2e6c2608c3b03d9 0x216c0ce853d085a 0x22945268a6d0766))))) (q (q (q (q (w 0x275c2c78b63113a 0x17342fa8bc513da 0xc62092c02f1416 0xcbc07f801d0c8e) (w 0x1aac15a87b3101e 0x261410c847d17d2 0x22cc3aa8a3b0ad2 0x2eb43d18a55103a)) (q (w 0x674423883f1086 0x54c51489d70856 0x2f144f687230e06 0xbc50585cd0bea) (w 0x20f200ec3170e7e 0x94414184e507ea 0x2344270801d144a 0x15dc2bd858b00e2))) (q (q (w 0x3c4400b851913da 0x49448a811102c6 0x7638181f90a9e 0x2274526819d073d) (w 0x3c4400b801d0eae 0x27b439189d702c6 0x17340fc85f5178a 0x44439f802f1416)) (q (w 0x5e3818125122a 0x14bc0d6839b1491 0x760bf85130e8a 0x138400e8577171d) (w 0x5c079807911a2 0x2f144f687230222 0x282c2e681f90bea 0x49448a873f005e)))) (q (q (q (w 0x7fc4fe40178e06 0xbc505801700e3 0x3c6c58f401793da 0xa043f883f504c2) (w 0x67451282510506 0x17d45e2854f0f0e 0x4440b189330b9e 0x32207fca0b0406)) (q (w 0xeac46881f10352 0xb2c6638a7103b2 0x2f142a780ff0aee 0x32649985f51416) (w 0x29b41d98b9b03d9 0x3074429858b0856 0x39d43a08b910356 0x1cfc2e784e103b2))) (q (q (w 0x1e4064807081ff 0x49448a80ff11a2 0x27b45e280171266 0x1c0c0178a0b13ae) (w 0x27f200bc7230bea 0x262451f4071821a 0x1c4064c5530b0e 0x245207fc5cd0e7e)) (q (w 0xbc50585cf112a 0x118406489fc821b 0x173c39f810d0406 0x5c03f80ff1266) (w 0xbc50587030e46 0x5e1a881151372 0x26e451880af1505 0xbc5058703002e))))))))) (q (q (q (q (q (q (q (q (w 0x3cc03c801c8193 0x27f448a811102c6 0x7e42bb85870b1e 0xd1451d401d8e06) (w 0x1cfc3ab889d14da 0x1c8c0178a0b0b9a 0x5c09380c9003a 0xbc5058a831372)) (q (w 0x1c45414017802e 0x1fc0178a0b04ee 0x1bc1fb40718e06 0xd4400b406380c6) (w 0x2bc54180ce802f 0x26e4381802f1416 0x15dc0d7801c80df 0x4440c1809712aa))) (q (q (w 0x216c4fe8385122a 0xf7c1d58a3b1166 0x1c0c2fa8bc50152 0x5c1ba89b90a9e) (w 0x7fc0378a310b9a 0x760178a0b13da 0x93c51280790185 0x39d41a6819d11a2)) (q (w 0x216c00e8933027a 0x22bc45987ff16f6 0xf7c1d58a3b116a 0x153c0378a310152) (w 0xdd44dc8703062e 0x17d45e289ed002e 0xd440178a0b0b9a 0x26e403880ce803b)))) (q (q (q (w 0x1be1a88a31003a 0x1fc230832d13f9 0xe1448a8203003a 0x282c38189b9002e) (w 0x5e1a8806f005e 0xe440c4843d162d 0xd3c00b401d8242 0x1be082828a802f)) (q (w 0x78c2c78a631585 0x33cc037816c80e3 0xc340378166812f 0xadc10781b51e22) (w 0x2852037c9b9142a 0x5d440140a9889a 0x91416a40af8bae 0xcbc3138a1f055e))) (q (q (w 0x20ec41887a31566 0x3e42aa8a9b112e 0x1cfc03789fd0a0a 0xc5c0178a0b1582) (w 0xb444f68a310e46 0xafc163891506ea 0x17c74c836b0752 0x1c0c3c4854f06ba)) (q (w 0x1be4dc8017142a 0x2a40188c6313f9 0x26e43c482d100de 0x2854381802f1416) (w 0x3c42037c34f002e 0x7c03740a980e6 0x18ba00bc017142a 0xb940e5406f8b4e))))) (q (q (q (q (w 0x25e03c80968187 0x32647980231369 0x26aa04bc0971185 0x23aa067c8e90046) (w 0x7d450640f38036 0x7bc0a0807a81f3 0x1dc036801480f7 0x239c01189a880ef)) (q (w 0x248401188d681ff 0xff414b80d0820b 0x1ddc617410d8272 0x36e2ad80da822b) (w 0x1ea092c4f90011 0x73404b407b8222 0x1ec481887512ea 0x5c3c2811511c2))) (q (q (w 0xbc1a980f30b9a 0x6f4067873b012f 0x45209bc353002e 0x10ac2e6873b0082) (w 0x3cc0748137020a 0x5c0de802f06a6 0x14aa020c351069e 0x216c08884611c1e)) (q (w 0x294c61a88b31206 0x25c386873f020a 0x1fc18085cd022a 0x3cc07f88e10486) (w 0x5c458802f06a6 0x22c461b8041069e 0x1061a88041002e 0xd4c04bc28d0441)))) (q (q (q (w 0x88400f8017005e 0x10601783530082 0x3ca08ac29d002d 0x104017835303fe) (w 0x5c0178097026f 0x434589409786a6 0x88400f8096821b 0x25e0178353026e)) (q (w 0xa1456483fb007d 0x2d9421280d31146 0x8842c380d501da 0x239c479872911c6) (w 0x25c45888e106fa 0x3cc0208277002e 0x239c637802f06a6 0xd6c1a98017012e))) (q (q (w 0x5c04b88b111c2 0xcb4027403f86a6 0xbc1a980f3007e 0x88201fc1150082) (w 0x22c407a8559003e 0xfc01780f311c2 0x22e2020c353002e 0x137c26d832f0a16)) (q (w 0x8c446187a31566 0x229c44e83b70776 0x1b640e681f701ca 0xe640b5816916c6) (w 0x238c03d88cf1206 0x1cfc39185cd0192 0xa2430e830f1376 0x1fc15180e90046)))))) (q (q (q (q (q (w 0xc5c0de87f501fe 0x142ac8553019e 0xbc0798041051a 0x13e00b8353007e) (w 0x69414083730449 0xd34295824f034e 0x240c3ff811108c2 0xef452986d9116a)) (q (w 0x13c08283c3027a 0xc5c384870d0e1e 0x3fc067807f0602 0x15642a985cd1376) (w 0xa340de8005061e 0x8c01780f3007e 0xd4400b83530082 0xfa422a4005869e))) (q (q (w 0x5e1fc838f073a 0x2d1a011c5b10711 0x1fc14c402f8a9e 0x26741e5403f84a2) (w 0x16c6844041828e 0x24a46fe8920809f 0x3046fb405b94a6 0x1ee002856d048a)) (q (w 0x1d1c22286250029 0x45c03d40978e5e 0x26e203dc355000a 0x2c042807b0f86) (w 0x141b7407b800a 0x19d42d18014810b 0x259c13c84e5008e 0x142b682450a9e)))) (q (q (q (w 0x974032802481a7 0x2aa2012c00504de 0xa444dc40d5847e 0x1ec47b835706b2) (w 0x34c4dd40ed9462 0xd6403d88f906ae 0x3b2069c07b11f2 0x18d206ac0d301aa)) (q (w 0x3b406985f90ef6 0x35403d8ba7000a 0xe9a03dc0d506b2 0x14122836315aa) (w 0x30419e8339063e 0x45c00585670ada 0x34e002807b0e9e 0xa9c13f822d07e5))) (q (q (w 0x146f78dbf16aa 0x34e06988f681ab 0x2be2858583015d 0x265a076c3210561) (w 0x140764111800a 0x13942bc827881db 0x3b4122854f12ce 0xd5c4dc80050ada)) (q (w 0x342069c0d306b2 0x18f408e83310dba 0xa9c39d870b0962 0x1d3c2b6823f029e) (w 0x1406987f500f6 0xf641c5835e822b 0x1439c873b054e 0x26b44b38015026f))))) (q (q (q (q (w 0x15b416c823f01da 0x45209cc00501a6 0x15b40768015026e 0x14069823f12ce) (w 0x10d208ac35501db 0x368c07941378b1e 0x45409c835901a6 0x17f45b3845e8273)) (q (w 0x45c5ab8ce507f6 0x1cec386878511c2 0x205c42980050e72 0x199c21585cd03d2) (w 0x42434085c70ab2 0x3b406980e900f6 0x3b203dc139022a 0x23b203dc07b06b2))) (q (q (w 0x7c4d783590016 0x1403d811501da 0x5408188f680f7 0xe4c01a826f06be) (w 0xd2c5c480c107fe 0x9142b686b11bee 0x41c10b4035800a 0x2403382251946)) (q (w 0x14427280530032 0x27c034807f0b02 0x141b182450ada 0x96c38b854c80cf) (w 0x89418f833900d3 0xac0a484e500a2 0x9142b683dd04ae 0xf241b185bd00ce)))) (q (q (q (w 0x34e002807b0bea 0x6600a80730031 0x19c1ee825701a6 0x1ec1b185ad0b7a) (w 0x17d41e482450ada 0x3cc01a88f7000a 0x3ba01ac3c90ace 0x2c4dc40678bf2)) (q (w 0x1401a80d391ee 0xf340f18cce806b 0x161c2a985cd0762 0x1ec4fe80ed84ee) (w 0xd600280d3006a 0xe5c5d88b4b0029 0x2e2474b40d3800a 0x1b412d40ef867a))) (q (q (w 0xcf45c484e501a6 0x15b403d83970a9e 0x654069c005048a 0x3be00280ee820f) (w 0xd40a98cdd020d 0x19e0028066820f 0x99c68a80dd0185 0x304036807711be)) (q (w 0x9e41208d050c42 0x153c2c08bcf09ca 0x1a0c03d89fd0ada 0x30e00280671462) (w 0x1edc10383870019 0x37639081df0b12 0x63c39f8cdd0185 0x16244e880671462))))))) (q (q (q (q (q (q (w 0x62c50583571372 0x41c79d891503be 0x1ec4fe803502a6 0x1ec18282c080cf) (w 0x320450c40c3800a 0x1c5c3108055008e 0x2f3c272827907ba 0x1ec2b682450a9e)) (q (w 0x1cfc06e8cdd000a 0x19c0618a31031e 0x2744311818b1416 0xd5c4dc81df0b12) (w 0x54c03d89fd1e76 0x238c01a8107122a 0x19e1918014806b 0x3ca061cd190e75))) (q (q (w 0x1a1c061827718c2 0x1ec4a840c380f6 0x1401a80c3126a 0x15b403f83128187) (w 0x1c2c1aa80dd800a 0x33c474873b077e 0x53a083c68700f6 0x1a1c39d80dd0e16)) (q (w 0x37407688e081bb 0x37601a8ed301e6 0x214c0e881cd0345 0x17340d08a69020a) (w 0x14142a983550e7e 0x374769801b000a 0x114445880c3020e 0x22c45d34109806a)))) (q (q (q (w 0x22c406e810908a2 0x37601a810708a2 0x17341b180711211 0x277c1aa85590856) (w 0x6c03d8963019e 0x1c6002868118c2 0x41e0ff80ed01fd 0x6c06180dd00e2)) (q (w 0x1c601a868118c2 0xcc40128b8b0029 0x22dc136823b01a2 0x2d94452885b043a) (w 0x1c842b680ef06ea 0x238431888d70e7e 0x7fc079872d0f1e 0xd43fa868111d2))) (q (q (w 0x143a7807b07b6 0x1cb43c788e106aa 0xd434081ff01e6 0x23a406e811911ce) (w 0x96061807b00e2 0x80425d87590029 0x303a038c005021e 0x114445880c380f6)) (q (w 0x9dc76980f881bb 0x376012803501ba 0x42603d895113fd 0x1e3c1ab87c31375) (w 0x42413b80f90e5a 0x9406e80050d02 0x4ac56340dd806a 0x4d40778ab506ea))))) (q (q (q (q (w 0x3b4c4d6873f0b9a 0x1c842b086810ada 0xd6400289b50b0e 0x114445880c306ae) (w 0x30e012803501ba 0x1403d816f0069 0x9601280c306b2 0x230c0b5806305bd)) (q (w 0x240c1dc81e1028e 0xd600281cd0016 0x38446181d90209 0x9c01a810f00e2) (w 0x2c3fa872d18c2 0x27f201ac005039a 0x9403d89f3156e 0x37600283348187))) (q (q (w 0x28da077c0050671 0x1419b40f9800a 0x426002838a820b 0xcea08ac0050729) (w 0x1419e412b800a 0x476002811c8273 0x42a081c0050205 0x14089410b800a)) (q (w 0x47e002811e8227 0x8da09dc0050641 0x1418f4141800a 0x53e0028392829b) (w 0x17e20b7c0050665 0x141d24171800a 0x6060028ae082ff 0x2bd20c1c0051525)))) (q (q (q (w 0x1458a4185800a 0x66e00283a08317 0x1e820cfc00507e5 0x143e241a3800a) (w 0x6a600283fe834b 0x100a0d5c00508b9 0x1406041ad800a 0x6be0028b8a8183)) (q (w 0x2e5a0dac0051719 0x1453c41b9800a 0x72e002882c838f 0x2f020eac0050809) (w 0x144ee41d9800a 0x7860028bc283bb 0x2f7a0f3c005161d 0x145f541f1800a))) (q (q (w 0x7e60028bec83eb 0x2fea100c00517e9 0x146054203800a 0x82e002856a840f) (w 0x1e32107c005100d 0x14610421f800a 0x8c600287c2845b 0xfc2119c005054d)) (q (w 0x141ee4237800a 0x74600281d08477 0x5ea11fc0051575 0x142da417b800a) (w 0x90e00285c28483 0x3132126c005104d 0x14627424f800a 0x99e0028ce484b7)))))) (q (q (q (q (q (w 0x18aa142c0051609 0x144204287800a 0xa2e0028ac48513 0x241a13ec00504f9) (w 0x1449a4291800a 0xa7e00285e88533 0x662151c0051325 0x1437a4199800a)) (q (w 0xac60028c5a854f 0x26fa15ac0050a69 0x1417742b7800a 0x43e002810e8573) (w 0x9ea08bc005022d 0x141cb427b800a 0x9d600282748583 0x2412162c0050589))) (q (q (w 0x1411142c7800a 0xb4600284b08447 0x2a16ac0050ad9 0x14066400b800a) (w 0xb7e0028acc819b 0x2c2170c0050a8d 0x1411e40b1800a 0x8a60028228847b)) (q (w 0xd8a172c0050b59 0x140cb42ef800a 0xbe60028324832f 0x4fa008c0050021) (w 0x140bb413f800a 0x126002804882ef 0xd7a17dc0050611 0x141344303800a)))) (q (q (q (w 0x86002802084d3 0xe0a003c005000d 0x1412b4305800a 0xf6002803c84af) (w 0x62002c0050719 0xb5417282471662 0x88416c8a14848f 0x91c11d806885b3)) (q (w 0x14c026805100f6 0xb5417280190056 0x10ec545893280d3 0x1a407989151372) (w 0x53407782d9051a 0x13940298225009a 0xbbc17280190056 0xb5432280250016))) (q (q (w 0x3b5411d404d848a 0x23b447b878307a2 0x1ec16a8245009a 0x2662026c0c3004a) (w 0x7c005804d004a 0x940268a87009a 0x540818166809b 0x14e44d81d9028a)) (q (w 0x9450887f51429 0x1ec12b4069809a 0x289450e872f003e 0x14c75e41d98caa) (w 0x1acc21d893303f6 0xbbc1348983122a 0x2adc310807b05aa 0x30c0ec80f3003e))))) (q (q (q (q (w 0x1a455b804d144a 0x1a40058ab71372 0xc9a026c04d093e 0x94340872d0f1e) (w 0x1a60268025142a 0x26ba061c025044d 0x1a450080c31b56 0x960128a150d02)) (q (w 0xd0a034c3570099 0x260c15486b3010a 0xa9c34d872f060e 0x21616a8a250c42) (w 0x1ec3c1823b07a1 0x9e2061c24505aa 0x153c01780d105ce 0x2ea401481aa83b3))) (q (q (w 0x13ec27f8c430106 0x13940d981d9008e 0x153c157864504f2 0xb5412289b9010a) (w 0x1954034804d02a6 0xa60268359004a 0xd64023cc6f0185 0x73c60640839372)) (q (w 0x21649980550b2a 0x13ec63588a90a0a 0x43427289151e76 0x76450589fd04ea) (w 0x914023854f01a6 0x234c3c4815305aa 0xd64023c07b00be 0x1a401486450106)))) (q (q (q (w 0x26e2041c04d004a 0x212061c9b30fea 0x9d427289151e76 0x54c16a854f01a6) (w 0x282c2ab85050e42 0x22c4505813506b2 0x17c46984510d06 0x21603d89630186)) (q (w 0x914023823b04ad 0x2141ac807b05aa 0x1a401480830186 0x412012c04d004a) (w 0x1c446840298582 0x239c14589ec808f 0x1a620b89aa809b 0x1ee4d98c791449))) (q (q (w 0x81409f81b102cd 0x13bc0924083821e 0xa5c05540858196 0x2ae410b826505ba) (w 0xa8a035c5a500d6 0x15bc14d836d0496 0x30e012820303e2 0x5246f884d300d5)) (q (w 0x80427380c3002a 0x88a035c005022e 0x1c3c10b812b09de 0xc4de824902d6) (w 0x352c18a81a3006e 0x80c2cf802300d6 0x30e01281170a1e 0x85c36684ef0651)))))))) (q (q (q (q (q (q (w 0x6a40a7875f0ec2 0x352c13e82f902da 0x8c08b850f013e 0x85a065c0250406) (w 0x9f4111816d09de 0x5246a589bd0522 0x8c06580c300d6 0x143c08b82030b3e)) (q (w 0x69c0b6406b804a 0x27c6a5827d05f2 0x80c16581170a1e 0x1c7c5a0409f804a) (w 0x9450f89150187 0x24cc1da89248197 0x15dc065889d14da 0x159c04f40d38406))) (q (q (w 0x27c06989b8813f 0xbfc10b409f8532 0x1d840b684c70dde 0xa4413e81c5029e) (w 0x25c3648445007a 0x8c035872f0e8e 0x45c101809f1856 0x285407988f70a1e)) (q (w 0x31c052403d93fa 0x11dc6a484e70e92 0x80412784531abe 0x2d3c30a406b8242) (w 0x48403584531abe 0xf2035cd970402 0x4c400a403d832a 0x1c3c0fa40978402)))) (q (q (q (w 0x51c7228d4b0082 0x143c08b81a3000a 0x27f447b8041804a 0x8f42098038813f) (w 0x7bc0fb8145013a 0xe44029816902ee 0xe608b807f0242 0xf41ab809f01e5)) (q (w 0x8f4077403d9372 0x114c6a6409d823e 0x1fc0b481030226 0xa1a04fc0250242) (w 0xcfc6a340a58fb2 0x8f400c84e50182 0x5240a180b30226 0x6603f809f0242))) (q (q (w 0x17f442a86fd1ded 0x5e2060c55f1bb6 0x24cc4688147035e 0x644f640c783d6) (w 0xa02069c8f70033 0x89436a802b000e 0x5341e380150316 0xb1c11f82f90162)) (q (w 0x15dc2c3829902fe 0x76c0634007821e 0x1c47b40b1821e 0x1cc1614007942a) (w 0x51c0d781ef02c6 0x1c06085d31266 0x146408780d30162 0x28541d88a1f007a))))) (q (q (q (q (w 0x1e012856711ee 0x159c47b85190031 0x189c0524019807a 0x291c3cf8ba30002) (w 0x215407b80eb00b2 0x138410e8061170a 0x157c0f185890e4a 0x135c13940018802)) (q (w 0x40c08989cb002a 0x1e40fb816301ca 0xb6c05f407984da 0x220c04686c705a6) (w 0x116c02c8793136e 0x140c60f8551084a 0x28945e4872f0dfa 0x1eb44428a6d16fe))) (q (q (w 0x215c07b80eb0cc6 0x442f885510a6 0x2344270821d00c2 0x16243928a2900f2) (w 0x287c200855f03c6 0x17444998025028e 0x6406085c50ba6 0x1c48a858903c6)) (q (w 0xec447188f70ace 0x9450a803d143e 0x18045558d228003 0x61ab8000800f) (w 0x660e681d10771 0x650580011371 0xb040f983e907bd 0x5c42a78154807b)))) (q (q (q (w 0x1e611e813880b3 0xa14144808d802a 0x1b412e8090814b 0x2fe0c38d348163) (w 0xfa4063c22901a1 0x47c03c40d18782 0x8f400a4079802a 0x236142808c81a7)) (q (w 0x1e2014c11d0051 0x9840484079850a 0x19c154409180da 0xb84114823d060e) (w 0x1472033c72f0272 0x3ae4428a550c52 0x7742a8814b0245 0x2cca077c7190e2e))) (q (q (w 0x342045c3870116 0x3462a780590242 0x8a435c8af901b9 0x5c43bf805907d2) (w 0x8f4273879481bb 0x82c27284110012 0x153c3bf81210b6e 0x1de012823f00ee)) (q (w 0xaa2079c23d09c9 0x234114814d0162 0x47408882c10052 0x1aa44e6879a811b) (w 0x6ec3a984bd0d56 0x22b40ba87d114aa 0x294c09b88bf116a 0x1cfc2e9812d077a)))))) (q (q (q (q (w 0x40e2c781df0e3e 0x25c2298b1b1a09 0x7e204bc2011abe 0x345404b810b017e) (w 0x24540818933012f 0x28a44eb8121011a 0x143c2b28a31143e 0x23dc4e88d970402)) (q (w 0x40128a150016 0x2c47b83591416 0x7844fe40bf8002 0xef466785770b0e) (w 0x2c47b81d70ba6 0x2404c809a8207 0x34540b28ca70daa 0x3e400a82330606))) (q (q (w 0xc40d7829b0452 0xb040818933007a 0xc62a78a31142a 0x143c1008121012d) (w 0x1aa452c8c14807b 0xd1408040978e3e 0xf7c59f81fd01ce 0xedc1dd86ab0f76)) (q (w 0x333c52d885f0756 0x1cfc51489d70266 0x23dc0ef8a1f0e3e 0x9401d858f0016) (w 0x234415e8d308133 0x289204dc4d709c2 0x17142e4809304e2 0x25c51489d70132)))) (q (q (w 0x23dc0ef858f13da 0x9450f873f0016 0x17143258658812f 0x2894224809304c2) (w 0x29b404b86610cc6 0x214c1c3837b166a 0x1e404d80c5016e 0x287c38f873f050a)) (w 0x163c00588f703be 0x24e01289ed0a1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354475802710),(2,118211795853465),(3,3579091737048506654752),(4,14631420108),(5,1581209),(6,1032479775975951629076266450964),(7,139103322218702),(8,1013420427614298152),(9,1153045214430683343),(10,9798992004),(11,1153060605781074065),(12,60755606688005081516212257),(13,14362550358),(14,64383085357337342664302632),(15,1843241),(16,1315075283132653589),(17,139103053717710),(18,229),(19,1121514518138265747),(20,117110941827229),(21,84121834545192),(23,8781695137908314873896),(24,623996741465757490613163065384),(25,812120101642985617424204243012),(26,616559126706310396775321837592),(28,959377232220069928),(30,5111781306087485453199218400526376),(31,8523409190180961329192),(32,118211795476633),(33,102762421346446116274118676),(34,1108003720128438407),(35,1116979029519515664),(36,77380550654790894833893416),(37,123709488275657),(38,123708480487448),(39,812120101642945076780482240519),(40,8560325187527941095464),(41,110511657312409),(44,139101174480936),(45,14094276348198075211873),(46,812120101569158100485778120709),(47,16980385985),(48,250093207781356225952315768849),(49,950343643813781641),(50,79723788034088),(51,69823399029460680999747624),(52,1013428127886114880),(53,42041865936658269224089385002535813145),(54,110510113611816),(55,1139547060267884758),(56,86321931632785),(57,84121834528808),(58,31133566534276588088115231),(59,76472491145450625281794088),(60,117110605922344),(61,1035951623782580288),(62,110510650499112),(63,110511187370024),(64,16644571288),(65,9150598488684133294120),(66,8043573129395905331336),(67,14362869846),(69,309511609325525762674612404241),(70,959377234501804072),(71,102762421323924269040902169),(72,1040442027794292776),(73,22655672998691648505649595922580842679492906647581),(74,7674624745369370665000),(78,117109934825512),(79,7933054825327297216552),(80,1153060607929049303),(81,38365811920806453636391324482660539411576364630033),(82,959370083715842072),(83,556749474090244277097970156648469169831942),(84,9150301217023463596072),(85,4422080338314117699579800034803847),(87,15385147557460805148701),(88,905329639718707240),(89,1117010915356762244),(90,551323399825952340617554893241647636725764),(91,2535603292888472269315779217039385),(92,131402243891334),(93,711654509541597217),(95,1135043460572323926),(96,250093207855174734044367142944),(97,14020088501504192290845),(98,106390084249003342497554457),(99,8560325174884228767784),(100,136896378830872),(101,14020642474497143439425),(102,1042402336429189760513666097220),(103,1121512861085466648),(104,9335088439725200236584),(105,90719508283432),(106,67103316034425649930231848),(107,7708187196958725059795520710180941),(108,10404368998033204142103),(109,123151275712537),(110,139101174226984),(111,1013428127148810399),(112,968361891486441620),(116,136896043286552),(117,69288544883581628642586717369787916308),(118,53332153114689),(119,334875570397811155343792003865378615918741),(120,309521886043736398337828691993),(121,1044931879701094440),(122,16711688232),(125,29319845722928920169545750),(126,139103322087612),(127,1121506263210393624),(128,5679688767733557306678979216982036),(130,12617924756),(131,9187379321964983918616),(132,12953559227),(135,10537345173),(136,117110941712541),(138,12953559213),(139,14295441557),(140,954873082366664793),(141,886398317425758372754593751109),(142,14295474325),(144,15638011944),(148,1787965337627713540),(153,106390084249006641569308697),(157,1466515),(159,123705595469960),(160,1315075283132653572),(162,87421443301508),(166,1532083),(171,19275773565373370295657770284702965782),(174,76472970765273749857050711),(175,716156463324733575),(176,8560194570494497988648),(183,12684927125),(184,16980123837),(187,127554959769640),(189,1153060607593136300),(190,2535603288354815978322932972199996),(192,84122639433756),(193,120960574963865),(194,136349710721108),(196,117112150016204),(199,9150296715071358509144),(200,1013416028762390664),(201,846825948168123455144152260633),(202,16644571161),(203,128103373414440),(204,16980123825),(205,12685000861),(206,846825948168123455144152727574),(207,12953559214),(208,48384350789663),(209,118211795779737),(210,11946795156),(212,16980091054),(214,1153027620230922385),(217,1117016417613045964),(218,1032498816114906718314473103428),(219,14020088513049668362285),(220,125358621393043),(222,16712015912),(223,7674683292164526555269),(224,1153060608063275196),(225,12987070831177165430813),(227,117112082866309),(229,139104261480615),(234,117109935161501),(236,70126184053346676847706152),(242,6567730009708702474301),(243,1153060609606779073),(244,124825391341390493196558377),(246,33551455035463848864268334),(250,8412620619003460763796),(255,53332153114697),(257,120960709206169),(259,16577429652),(261,140754468692125),(262,812120101421584147895967621137),(263,1121523864859607193),(265,107598678058756990325628973),(268,32039854985043497655459884),(269,70126110207823037634510980),(271,118208238657683),(272,123159664394264),(273,9335097457920578281661),(275,123151745474625),(278,140754468642973),(279,107598678045244540498288645),(280,139104932593728),(282,29319808829440770737152022),(283,1139547610493452481),(284,8560194579840212541480),(286,11074052136),(288,16980287645),(289,117110606282905),(293,1026915284114505769),(294,8412674679794329395332),(295,14765695123),(296,15638257704),(301,8597142120531425198228),(302,96218475716648),(303,127005338427432),(304,127004801294376),(305,1116979574845644873),(307,7859258815443045720157),(309,1720443782971269151),(310,11879456808),(311,11879702568),(314,15101075615),(315,8322211925),(317,14765695109),(319,792724804889280552),(320,1044931881714384936),(321,127005338173480),(322,14295728275),(326,16711950376),(327,16711868456),(330,37782510941183411803652118),(332,16912449560),(334,2040033),(335,16980123808),(338,77380403053824955072913553),(340,12483674284),(341,936859236700463144),(344,120960574963869),(345,586846449257846766231025156228),(346,123709756711065),(347,1032479775533247790653750550596),(348,140750441668753),(349,77378189223827284806606873),(352,12953559197),(353,689131016531509288),(354,999917328065134740),(356,130302598029444),(357,121510330744989),(359,86441664311034065799340054),(360,16577233044),(361,1648378493358686257),(367,12617719955),(374,25942836127355921462632722268036149248402267545620),(377,37783211921961261162004511),(379,554655171869065638311988723752),(380,103364361756712),(381,940898812905217720990821204084),(382,1013416031648342176),(384,136905708085288),(386,125351036977176),(389,633901471001066607665733009607),(391,16980582440),(392,1139531664957087853),(394,118211795296389),(404,5192910948734107343373345679278266),(419,240188780772721991280060792854),(432,1153045214095122592),(436,229252201406490),(444,131407076245695),(447,8707908152267560583343),(456,959379434061897768),(465,2251609936497299083896645445173292),(470,16711950551),(471,9187478466036428816584),(482,31133418919787203719053344),(489,9335169517714444837024),(490,1139534415682830551),(491,9298167936027263213632),(493,9298113859840010592280),(500,106115691282591),(502,123625283051928999770120196),(517,8560329695528098078856),(518,13134568225872584286281),(519,106389051217824415411085329),(522,1040453574142902404),(524,1135023664799686749),(525,9445746381770133455005),(527,139102986444974),(529,1121518367771648213),(536,31435871780660690543042582),(537,77380403053824954267607197),(541,391859901187743773),(549,963883583378350214),(550,123709353599129),(551,1035945575865442438),(561,8301940153461221933096),(562,1117002668951937109),(565,309521886338924840862033125405),(567,15532653963203970900038),(574,15053020595190753755202),(590,8781695141208057897161),(595,9445602263833278521502),(599,1135037413527888044),(603,386578382959305066761281567924922548912145),(604,7140240105511633487697038190837776),(609,36875705765372818387845142),(613,574473699875714457777005248644),(618,4501442453732426244125),(646,262469585527588075255755751428),(676,122060220711062),(679,12953460776),(691,16644571177),(712,309516445619338753120351690829),(718,16912449632),(731,139101979811997),(739,136902620020800),(746,12618036867212637823049),(749,9150598493086475280597),(806,37782990615084370416558153),(812,1071984270166769830),(814,1612349146651205673),(815,309517654471344368206515503124),(849,1035945575865442455),(861,7674633752569565028488),(862,122609909473438),(863,1135037413527748780),(882,1026935627428962436),(899,15790962430028167135282),(973,262470492148165809933201719312),(978,4058720595963329880089),(979,2535603290470878943056945564057636),(986,9445795942809799827632),(989,3547417),(992,3350811),(996,3547421),(1000,3547423),(1002,3219749),(1003,3252517),(1005,3350821),(1006,255046177048825345263880806473),(1010,14499618272979467206722),(1014,4095636594410358423596),(1018,2040039),(1023,3547447),(1024,9482639885309171630216),(1029,1967626490880917485956264448360480),(1030,3547457),(1032,3252585),(1037,37782400143611083771740192),(1038,3481929),(1039,15237474523479363805209),(1041,15385134060406556999730),(1058,20771540433842114880613154476613959702),(1060,16980582646),(1069,3514721),(1075,1866199586675050474065357273464840),(1076,3449189),(1079,37783211944482009554362428),(1081,3449191),(1090,3416405),(1108,1117002664724062233),(1109,29319698144468882776383510),(1112,16711688264),(1137,67),(1146,1540284404713701401),(1179,37783211944482009554362397),(1196,1139538264174731440),(1200,33249039131141550371225632),(1201,14227914836),(1206,240188780772721991279255486486),(1212,12544222866020157857817),(1222,125358553669749),(1224,1135037413527748797),(1226,4685801187111571103467229456957588),(1233,120410818715796),(1243,32039670540121858879045636),(1251,1135030266232430748),(1254,389300641935232441916208542080267184160785),(1256,1117009262330716185),(1269,2150158273491347520844867620093956),(1271,30528956037004784692338713),(1277,812120101569198641129231818822),(1301,124825391327876395779563582),(1309,210015110283326),(1315,3416421),(1322,3416445),(1326,309521885785522518650746675232),(1331,9445872506202152935572),(1333,1153045214564942025),(1334,3383679),(1335,3137917),(1342,16711868609),(1344,1117002668414541833),(1359,56494340006368608151984496294695583748),(1366,33249039131139350811099168),(1376,12819210398),(1383,3514709),(1387,210015110414398),(1394,37782510945678761402818577),(1406,262470492037476332793191841836),(1407,17181909207),(1408,140750910832712),(1428,131407076188334),(1433,309511609325593316669022961676),(1439,1819512527466643500),(1441,9445872497405590012092),(1446,13208332683068834390057),(1469,3449175),(1472,2109610787560398836092709978243080),(1482,633901773084911525537613578372),(1491,105563317149720),(1494,3514711),(1495,16711868617),(1500,1117016417478811854),(1503,2535603292888472296343975930331168),(1506,1117015866312695895),(1508,102762421323925919114084425),(1514,77380550686333686760472748),(1518,12581242475301330321500),(1520,120960709206212),(1521,1783483730447679532),(1523,126035128867289459990233148),(1536,864776896871931929),(1537,37782141889192951520952351),(1544,8560329705974398599375),(1551,210014909087809),(1560,716156463458951304),(1561,106389051217824415410790417),(1571,35062427820024499074736153),(1577,15385147562958430838861),(1578,87971199107205),(1584,16712007895),(1591,16711950537),(1610,8597142120531425009812),(1611,33551491928950896100589612),(1635,309520072249196622820569219104),(1639,37782510954696409776373792),(1641,106390084249001693230137369),(1646,16644243497),(1647,12986944727089064181789),(1663,1153027620096680081),(1664,309514329740854973941332254742),(1673,14020088509750529450013),(1674,1117010915759415428),(1675,210014908588079),(1677,138551351017497),(1700,136354073288905),(1701,8412674679794329354372),(1705,74357129229057800495366290),(1709,68916815457832183499653268),(1710,14610298741271156064322),(1719,2231322579063310946033274303594518),(1725,70126110207819738898301060),(1726,71637415128354257066598598),(1729,2352999702804366491168061698342932),(1731,36876296218843253006073888),(1732,12987449133546267705376),(1737,102763306749625409193877529),(1738,107599010100150317097787465),(1740,1067478469435760772),(1744,102762421323925919113617413),(1757,9445795929614452129967),(1765,1139534415078654100),(1781,210015110283329),(1790,1720443783642538049),(1797,1153060607593439420),(1810,1013428127551135879),(1821,1013396238090027156),(1823,1008928926910234782),(1838,37782916796577929780437024),(1842,37782990583554224618643488),(1852,255046176938117856474140295190),(1854,12618469214426132832278),(1859,139104932864215),(1878,1117009261793714201),(1887,990909029500002437),(1929,107598678058758090038738980),(1949,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677564 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2b40df8d150391 0x13842e288d103fa 0x2dc5df83c109ae 0x24c1ba819f0212) (w 0x1c7c39f803d13da 0x77c0c7854f143e 0x24542c7800b11ee 0x945188a150062)) (q (w 0x234402b8158807b 0x368427e80b50252 0x22143768b3f17c6 0x1c041db83bb0f76) (w 0x215435386ab0d82 0x39946c18ccf10be 0x28a44eb81331cba 0x77c50f871f0e7e))) (q (q (w 0x11ca02bc0250b1e 0x110404880b10996 0x4842a7800300da 0x1c04078406d804a) (w 0x19a049c6a90b22 0x1cbc21f849d01de 0x2b5c36286c1144a 0x28a44eb821915fa)) (q (w 0x50431640678242 0x187404488690d4e 0x7b459988a30dda 0xa4c1bd8d130d82) (w 0x22c10c806715ae 0x24c6ae879b0fae 0x28a44eb84d700da 0x63c50f871f0e7e)))) (q (q (q (w 0x1714228858f03be 0x48402b85d10b92 0x153c48a89fd1e76 0x24e012800b11ee) (w 0x2214033803b153d 0x102442a838706f6 0x311c66980b7080e 0x1c7c39f8a290126)) (q (w 0x163c0ef818f143e 0x15c2e885c90b8a 0x24544fe8f3b0242 0x9400588f70a9e) (w 0x86412a834c8077 0xe1c094870515fa 0x364c54f8d131aba 0x2954629800d1b42))) (q (q (w 0x22d445687ff110a 0x17442e4858f0e3e 0x1aa45ee89788127 0x25e2c7871f080e) (w 0x2ccc1a680890251 0x2b5c18d837b0c92 0x22c036821900ce 0x215406284b909ae)) (q (w 0xec075866b0ff2 0x163c0ef818f0e3e 0x204404985c508a2 0x25c3f2882f1aba) (w 0x17442e48a1f0e7e 0x27f479d812100ae 0x2c47b854f122a 0xee01289d71452))))) (q (q (q (q (w 0x2243db812902b1 0x2ccc006879b017a 0x357401d8375016e 0x48402b85c90ba2) (w 0x1c7c51489d708a2 0x25c79d81df0a9e 0x23dc39f891513fa 0x360128a1f0016)) (q (w 0x2545128d150829 0xf7c56b83e9192e 0x171435583750432 0x337c68987530eae) (w 0x29b442a88a50266 0x2b3c26b84d903fa 0x311c4688831110a 0x27b42008061011e))) (q (q (w 0x27f479d8097001a 0x63c0ef858f007a 0x275c2a78031122a 0x1cfc00588f71452) (w 0x28545188a1f0e3e 0x282c05f8359004a 0x36000800b11ee 0x27440b8828500d5)) (q (w 0xd6450a800b11ee 0x3400588f71416 0x304451240318002 0x198433181c11c16) (w 0x3042708b810aee 0x234454085d30802 0x24cc4f681cd0012 0xa7c1058cff0756)))) (q (q (q (w 0x1642db80dd00ee 0x23dc50a8a1f0efe 0x9044fe81710016 0x40188a0b004a) (w 0x15dc4b04031801a 0x1bc417186c102f6 0x1f427e8ac10502 0x3743bf854f0242)) (q (w 0x2aa01dc0590756 0x8c2d8859f09de 0x1d241648084807b 0x107c0f3876b05d2) (w 0x2b040018065007a 0x1dfc2a7817100f2 0x27f201ec0dd00b2 0x8542e9803d13de))) (q (q (w 0x37414f83ab1266 0x23dc50a8a1f00b2 0xf601289150016 0x3202bc0e50201) (w 0x360188001007a 0x1bcc11e80b90565 0x13f411c86f100da 0xc62a7812100fa)) (q (w 0x2c47b83590019 0x3614780018002 0x21a01ec38102f9 0x51c618400d801a) (w 0x108c4e383ae80c3 0x143c08e8d4a80cb 0x3d40064067804a 0x2ebc000400d8002)))))) (q (q (q (q (q (w 0x1ac1aa89a880d7 0x3400088b100d7 0x1f61ac8ba680ef 0x318412d81a702da) (w 0x4741588067062a 0x1144000850f001a 0x271c71f406780ee 0x19403e80410406)) (q (w 0x19c4248001001a 0x1dc22880010e5a 0x32020c00114fa 0x7bc070406580d6) (w 0x2b944614067821e 0xd54490803507ae 0x1ddc038829900ce 0x340a98aff004e))) (q (q (w 0x32033c4510002 0xd64470406b86aa 0x34033806b00e3 0x152a033c0650082) (w 0x17140a3806100c6 0x70c2fe88c31242 0xadc40c8855041a 0x26ac48184010abe)) (q (w 0x10641aa89b1006a 0x9c33087770532 0x1cb40a98c6115fe 0x19c03e802508a2) (w 0x104000800d00ca 0x15dc18883da804f 0x206452381b5081a 0x199420088b7041a)))) (q (q (q (w 0x23bc478878519fe 0x114408c87f511d2 0x94160800b1162 0xae445b403586b2) (w 0x135440c88d7041a 0x23bc200873f056e 0x18601285890016 0x2f2402180f7136d)) (q (w 0x1a9c206886d159e 0x17ec26b84dd0dde 0x1b0415c88d70ba6 0x834027865d116e) (w 0x215c40c88710066 0x66406681b5039a 0x18414c8171053e 0x23bc200866511e6))) (q (q (w 0x1e1401285890016 0x1fd447488f111aa 0x2c45884510232 0x340208027006a) (w 0x600683590002 0x9e000806b135d 0x2c47683590019 0x23aa000c001004e)) (q (w 0x34000801b06b2 0x360128a1e8003 0x14440a88d490039 0x2f1417b8183049e) (w 0x5200dc1170a66 0x60c1278189087a 0x761c88ebf0556 0x96423e87d1014d))))) (q (q (q (q (w 0x13844238d6f05ae 0x10ac3318075078a 0x135c00e89ed033a 0x15f42c6801b1156) (w 0x238c2e685330aee 0x24540f18a290c3a 0x24cc09e89b90762 0x9b405540278002)) (q (w 0x139c111821700f2 0x8c2cf817702da 0x6c090807f0722 0x4f401380fb178a) (w 0x78c08b800d1266 0x26e41d88241122a 0x6a405240278002 0x5740fb815f0d76))) (q (q (w 0x180420784d711a2 0x27b45e28a2b10a6 0x78c1d880270072 0x45c12089151372) (w 0x23dc01280010b9a 0x414c827713fa 0x11dc1858008804f 0x48403f83911a92)) (q (w 0x103c0234033804a 0xcc4f68bc50372 0xd601281171346 0xd448a858f126d) (w 0xd66fe88b310b6 0x1c7c3a780010b9a 0x26e407688f713fa 0x34013874f0f16)))) (q (q (q (w 0x85a013c1950002 0x6c0b680230816 0x9045e2803900fe 0x90a00dc251022e) (w 0x5dc0d482a9029a 0x112a011c2510506 0xbd432c87ed096a 0x202c166825f0d96)) (q (w 0xdd40d48007155a 0x234405289ed09c2 0x8c0ae802b00fe 0x78c1d882510036) (w 0x90448a89b9144a 0x401385cd0a66 0xa644fe88f7004a 0x26e2003c00104ee))) (q (q (w 0x1e2c00085cd006a 0xd141a3401b8e9e 0x3b44b14023999e 0x23dc000801b1372) (w 0x9c00680070e3e 0x4840b04007832a 0x1c1878298801b 0x346c1ab82308037)) (q (w 0xdfa00dc0070036 0x9bc16584af09ce 0x75415881a51a96 0x9e012809d023a) (w 0xae2c7826711a9 0x7d415589c70d45 0xd601281170306 0x9447780c311a9))))))) (q (q (q (q (q (q (w 0xd405d8d888083 0x216c020824d0072 0x37ac45688b314aa 0x1fd400085cd0a66) (w 0x1c3c013802b013a 0x6f439c870d0e9e 0x29bc02d402b804a 0x1c7c08b803905f6)) (q (w 0xac4d888e101fe 0x156439c870d0e1e 0x6f439f80010a66 0x646634035804a) (w 0xdd46a58267004e 0x81c386870f047a 0x1c7c08b8739041e 0xd401589b111c2))) (q (q (w 0x943a78001037a 0x86200cc01b000e 0x1e9407d83870d86 0xa5452e858f198e) (w 0x1cfc2e68c011206 0x1c7c4da813511c6 0xae01283571362 0xc04386870f004d)) (q (w 0x14343834027837a 0x365402e8a3b0692 0x2eb4523881d1166 0x23d412c883f1086) (w 0x198c2158e790862 0x187401580271352 0x26c44da89b30e3e 0x6406d813506ae)))) (q (q (q (w 0x1c3fa80010b9a 0x238c00d873f0e9e 0x9742274019804a 0x8f40068d7b0436) (w 0x41416882f10336 0x10642fb81811036 0x79403f886f0b1e 0x23a44ef870f0762)) (q (w 0x154c2ac87391356 0x1d3c3fa85cd0a66 0x3601281bd131a 0x8f40938e7d1af5) (w 0x1fc08782d103ea 0x23a2013c0250e1e 0x3b4484402b81da 0x9e0138738806b))) (q (q (w 0xda409e87c101b1 0x325c29e847d06ee 0x10ac2ea81b70d86 0x27d44fc86630c9a) (w 0x9c08389df12c6 0x216c06b802b006a 0x22bc4598a5516f6 0x17346f5846b115a)) (q (w 0x944c688e30e7e 0x14c0e68022804f 0x68408380239242 0x23844d583d70a0a) (w 0x42e6800d004e 0x55a006c1bd0e9e 0xd5c4d583d70a0a 0x42e680db026a))))) (q (q (q (q (w 0x9e012898d0e9e 0x6c0038019001a 0x1a006c567000f 0x8c44dd401986aa) (w 0x1ce200dc00d0032 0x71c125402b840e 0x83c015870d057e 0x1a3401281170e72)) (q (w 0x17541f6847c8057 0x39e45d689fb045e 0x94c43b881710ca 0x18742e68b4d03d2) (w 0xd621585590cca 0xac4d4864d0d86 0x199438f89b5134a 0x944d887f51366))) (q (q (w 0x400d801900e2 0x8a003c00d000e 0x14142e688e10342 0x171c01389ab0aa6) (w 0xf5c4d989bb0fba 0x644d882311356 0x173400687f5000e 0x852003c0250002)) (q (w 0x1734068829f0076 0xaec048800b0002 0x28c40b8877f00f2 0x23dc06d808d0a9e) (w 0x8b2006c0010016 0x2c66e40198efe 0x36003800d0037 0x3ec2bb8b951685)))) (q (q (q (w 0x77c1d58933025e 0xc3bf805901ba 0x5c41208079122a 0x9400588f71462) (w 0x23dc06d800d0036 0x3600080070016 0xe8a00dc00b11ed 0x361c4b68365070e)) (q (w 0x8d44228a5d199e 0x1cfc2e681df0b1e 0x1c6c6a540238e3e 0x4740468029047a) (w 0x287c01189150222 0x6c06d81351452 0x1c006800111c6 0x6c003400d804a))) (q (q (w 0x27f2006c00d06b2 0x34000802384ee 0x4d468089fc804f 0x9c00d80db0b9a) (w 0x360038001001a 0x235c0de825300e9 0x22dc2bb8017046e 0x28ac4298c330bfa)) (q (w 0x23540e683e10756 0x5c400c829f0332 0x3a42ac800b0b9a 0x7fc0678785060a) (w 0x31a00bc0250792 0x153c0de8bd5052e 0x193436086c3006a 0x1fd400b82990e3e)))))) (q (q (q (q (q (w 0x3a433180c911c6 0x943c283c9060a 0xd6407a40179162 0x3400080170033) (w 0x89c0004007800e 0x644d7400d800e 0x28542998221001a 0x34a000c0070002)) (q (w 0x27c22080510286 0x13ec155812100fe 0xad44ca40078096 0x94287804b022e) (w 0x5e14e8a1e801b 0x59c0b680730289 0x9400b80008033 0x247128014802f))) (q (q (w 0x28407e82f905be 0x315416140098efa 0x7ec0a3821f02d6 0x1e01f8006802b) (w 0x3c3b084eb1b75 0x5a2007c1a90efa 0x9fc11e816f0166 0x256437781970396)) (q (w 0xf540d986070d6e 0x6a4137800f07a6 0x26743877d0012 0x3e162815b0a91) (w 0xba013c10f1c75 0x129a014c4fb0242 0x6e46a9402b822a 0x26e2017c0250a1e)))) (q (q (q (w 0x106a005c00b075a 0x1e2410482c105fa 0x11bc05140358a9e 0x109421f85c5144a) (w 0x1afc6be8a6b0926 0x1ed436088d1095e 0x48401480310056 0x28a4471874f0a9e)) (q (w 0x10cc48a859509f6 0xef402589fd0f12 0x9400080df1266 0x10cc33489ec8053) (w 0x23da018c789006a 0xd5c00f80398106 0x7c01a89b90002 0x2447b403b8002))) (q (q (w 0xfe000801f0013 0x53430584cf0651 0x2740b6800f1322 0xb401b84eb05f2) (w 0x346ad8d4b0bb6 0xad410181a3000a 0x7c0c289fd0a1e 0x1f6c0104005804a)) (q (w 0x365410982ed08fa 0xe0438f861d1e26 0x1f541568020801b 0x365444087a70cbe) (w 0x340f682d30d52 0x307c68b85df0bb2 0x29b443483cf1bd6 0x2274451880d0f92))))) (q (q (q (q (w 0x165420080cb114e 0xed41c0804d000a 0x24cc48a800703a6 0x400f88f71452) (w 0x1cfc47180170076 0x1bba006c03f0532 0x4c3728d9906f2 0x94000804b17c2)) (q (w 0x9840228280801f 0x23da009c72f04a2 0x4006800b8016 0x40408d8f12801b) (w 0x22bc3dd8a4710e6 0x1b0456b88b5115a 0x182406a86ef0456 0x191400785db095e))) (q (q (w 0xef4096803b122a 0x28c438f802b1266 0xf84152836100be 0xd5c4dc87890a9e) (w 0x1e40018d4b01ca 0x4025850f003e 0x4c03d4003804a 0x26e42a780790006)) (q (w 0xe000801f06ae 0x1f445f386ab1399 0x17143b788b5115a 0x3664377860f0d82) (w 0x2f8413d83fb0dca 0x12c39f85770b2e 0xb42007c0250002 0x2f546a980e5192a)))) (q (q (q (w 0x177c36085c5096e 0x1f245368ad71476 0x3c3ab88a7113a 0x6e4287871f0e7e) (w 0xb3401280010096 0x23440018375033e 0x54c02582a51602 0xec48a89d71452)) (q (w 0x28c449983bd025a 0x7c2a7802b00be 0xd5c4dc80010f12 0x644174819e8007) (w 0x8440d6805507ce 0x20ec3dd810102b2 0xa44f68465011e 0xc0348f3b0b2a))) (q (q (w 0x17c3c4854f1462 0x7c1ab812d1372 0x24540e781530002 0x5c00689330076) (w 0x5413a80808007 0x282c000801f0006 0xe000801f051a 0x3ca006c0b30829)) (q (w 0xbc42e2800d00e6 0x203453683cf1bd6 0x289406588a7113a 0x13400286630b2a) (w 0x24cc00381d3076a 0x245400a82990702 0xe447b80090016 0x1984000801f002e)))))))) (q (q (q (q (q (w 0x40188194800b 0xf840b780e2800f 0x76415082eb031a 0x120c21f8b290a86) (w 0x12bc35f8d7d14d6 0x118c3da813b0a2e 0x2f5402584fb00da 0x7c2a787890056)) (q (w 0x1bca004c0250002 0x2743038be11b32 0x9400f802f1772 0x165420088668017) (w 0x54c4fe8ead1e76 0x534540800b122a 0x1b2c02482a90422 0x198c03d872f0d92))) (q (q (w 0xac5ea800913da 0x17c3c4854f1462 0x7c1ab812d1372 0x73c0a986610002) (w 0x9400389151266 0x1c13a8194800f 0xc0008017000a 0x2782002c001053a)) (q (w 0x1fd46378a050cc6 0x5c00180051416 0x45c00c40038002 0x13ec00e400583f6) (w 0x372c533827b1b32 0x9408b877d00de 0x4fc0548026800f 0x23dc02989ec8013)))) (q (q (q (w 0x362ca803c8017 0x12bc35f86bd14d5 0x427d81210de6 0x1bc00e400f804a) (w 0x13ec29988f70532 0x23dc15a80328027 0x200400e4015803e 0x23dc27d811700fe)) (q (w 0x7c009874f002a 0x24cc0fd800a8027 0x4448a89fd0876 0x400f84510026) (w 0x1a005c35711ee 0x109c29f40078a66 0xb3c0db850315fa 0x1f4452a8b7b0306))) (q (q (w 0x15dc2c1859702e6 0x130c45a88ad115e 0x9ac0e982f31806 0xec41c085dd027a) (w 0x28a448a804d1266 0x1c14c873f0e3e 0x7c00b8005089a 0xd5c47b88e30002)) (q (w 0x2452002c0030016 0x98c2aa8009001a 0x1cfc4fe804d0a0a 0x23dc00580050046) (w 0x7c001801706ae 0x400f828d0002 0x153c015800e800b 0x1e000878904ea))))) (q (q (q (w 0x1672004c01b1371 0x2e2fa89b900be 0x1746ca89eb1045 0x21941a08259015e) (w 0x39e4218883f102e 0x198c2158193103e 0x1c7c39f85330c3a 0x22a409a8a29002e)) (q (w 0x3600185dd13da 0x5343dd80570209 0x1dd40cf82a9116a 0x2f5410886c10d96) (w 0x3451282510092 0xac45485dd077a 0x153c00389151266 0x4d43c4803504ea))) (q (w 0x2c3a7873f1372 0x238c000801f0a66 0x9400180050012 0x801f051a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h60 h63 h64 h91 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677564 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z4124,Z814,Z814⟩,Z1726,(R Z2460 u64 64)⟩,⟨⟨Z188,Z3820,Z188,Z188⟩,Z1027,(R u101 Z1890 101),(R u120 Z2684 120)⟩,⟨⟨Z486,Z3944,Z486,Z486⟩,Z1219,Z2059,(R u57 Z2926 57)⟩,⟨⟨Z647,Z4027,Z647,Z647⟩,Z1516,Z2336,Z3306⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4146,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1762,(R u121 Z2516 121)⟩,⟨⟨Z305,Z3875,Z305,Z305⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z506,Z3966,Z506,Z506⟩,(R u121 Z1271 121),Z2141,(R u57 Z2952 57)⟩,⟨⟨Z698,(R Z4047 u60 60),Z698,Z698⟩,Z1543,Z2362,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R u1 Z103 1),(R u1 Z103 1)⟩,Z925,Z1800,(R Z2592 u122 122)⟩,⟨⟨Z378,Z3901,Z378,Z378⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2806⟩,⟨⟨Z539,Z3988,Z539,Z539⟩,(R u28 (R u27 Z1343 27) 28),Z2213,(R u57 Z3111 57)⟩,⟨⟨Z762,Z4081,Z762,Z762⟩,Z1587,Z2380,Z3449⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,Z972,Z1843,Z2647⟩,⟨⟨(R u65 Z446 65),Z3925,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1158 85),Z2029,(R u120 Z2902 120)⟩,⟨⟨Z602,Z4006,Z602,Z602⟩,(R u28 Z1411 28),Z2236,Z3204⟩,⟨⟨Z792,Z4104,Z792,Z792⟩,(R Z1654 u92 92),Z2409,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z819,Z4128,Z819,Z819⟩,Z1732,Z2476⟩,⟨⟨Z258,Z3825,Z258,Z258⟩,(R Z1037 u92 92),(R u101 Z1895 101),Z2688⟩,⟨⟨Z492,Z3950,Z492,Z492⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z660,Z4032,Z660,Z660⟩,Z1521,Z2342,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4156 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1771,Z2553⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),Z2770⟩,⟨⟨(R u27 Z515 27),Z3971,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1296,(R (R Z2164 u108 108) u122 122),(R u57 Z2956 57)⟩,⟨⟨Z717,Z4067,Z717,Z717⟩,Z1551,Z2368,Z3390⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,Z930,Z1811,Z2601⟩,⟨⟨Z400,Z3907,Z400,Z400⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u120 Z2838 120)⟩,⟨⟨Z547,Z3993,Z547,Z547⟩,(R u27 Z1352 27),(R Z2218 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z775,Z4085,Z775,Z775⟩,Z1606,(R u63 Z2385 63),Z3458⟩⟩,⟨⟨⟨Z175,Z3778,Z175,Z175⟩,Z989,Z1851,Z2663⟩,⟨⟨Z463,Z3929,Z463,Z463⟩,(R u85 Z1169 85),Z2044,(R u120 Z2906 120)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4012 u60 60),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1470,(R u37 Z2296 37),(R Z3209 u122 122)⟩,⟨⟨Z796,Z4108,Z796,Z796⟩,Z1659,Z2417,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z823,Z4134,Z823,Z823⟩,Z1752,(R Z2483 u108 108)⟩,⟨⟨(R Z270 u5 5),Z3839,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u120 Z2692 120)⟩,⟨⟨Z498,Z3954,Z498,Z498⟩,(R u120 Z1227 120),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R Z670 u69 69),Z4038,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1532,Z2346,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z900,(R Z4165 u60 60),Z900,Z900⟩,Z1782,Z2567⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u120 Z2790 120)⟩,⟨⟨(R u27 Z520 27),Z3976,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1320,(R (R Z2169 u108 108) u122 122),Z3083⟩,⟨⟨Z721,Z4071,Z721,Z721⟩,(R u63 (R u27 Z1560 27) 63),Z2372,Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z944 27),Z1818,(R Z2618 u59 59)⟩,⟨⟨Z405,(R Z3915 u60 60),Z405,Z405⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R u120 Z2894 120)⟩,⟨⟨(R Z564 u91 91),Z3997,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u28 (R u27 Z1396 27) 28),Z2222,Z3166⟩,⟨⟨Z779,Z4090,Z779,Z779⟩,Z1640,(R u63 Z2390 63),Z3467⟩⟩,⟨⟨⟨Z179,Z3786,Z179,Z179⟩,(R u28 Z997 28),(R Z1866 u108 108),Z2676⟩,⟨⟨Z472,Z3933,Z472,Z472⟩,Z1182,Z2048,(R u120 Z2910 120)⟩,⟨⟨Z619,Z4019,Z619,Z619⟩,(R u85 Z1488 85),(R u101 Z2313 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z805,Z4114,Z805,Z805⟩,(R u37 (R u1 Z1678 1) 37),(R Z2432 u127 127),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z830,Z4141,Z830,Z830⟩,Z1757,(R Z2487 u108 108)⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,(R u85 Z1061 85),(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z502,Z3961,Z502,Z502⟩,(R u57 Z1245 57),Z2117,(R u121 Z2943 121)⟩,⟨⟨Z683,Z4042,Z683,Z683⟩,Z1539,Z2356,Z3328⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,Z920,Z1796,Z2586⟩,⟨⟨(R Z352 u69 69),Z3896,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u120 Z2794 120)⟩,⟨⟨(R u27 Z528 27),Z3982,(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R Z1338 u92 92) u122 122),(R Z2193 u59 59),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z747,(R Z4076 u60 60),Z747,Z747⟩,(R u63 Z1569 63),Z2376,Z3437⟩⟩,⟨⟨⟨Z148,Z3761,Z148,Z148⟩,(R u27 Z956 27),Z1839,Z2643⟩,⟨⟨(R u1 Z417 1),Z3920,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1144 21),Z2016,(R u120 Z2898 120)⟩,⟨⟨Z587,Z4001,Z587,Z587⟩,(R u28 (R u27 Z1402 27) 28),Z2228,Z3183⟩,⟨⟨Z786,(R Z4098 u60 60),Z786,Z786⟩,Z1647,(R u63 Z2398 63),Z3495⟩⟩,⟨⟨⟨Z184,Z3792,Z184,Z184⟩,Z1012,(R Z1870 u108 108),(R u120 Z2680 120)⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,(R u120 Z1215 120),(R u120 Z2053 120),(R u57 Z2917 57)⟩,⟨⟨(R Z640 u5 5),Z4023,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1507,Z2330,Z3302⟩,⟨⟨Z809,Z4118,Z809,Z809⟩,(R u101 (R u65 Z1704 65) 101),(R Z2456 u64 64),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z815,Z4125,Z815,Z815⟩,Z1727,(R Z2461 u64 64)⟩,⟨⟨Z189,Z3821,Z189,Z189⟩,Z1031,(R u101 Z1891 101),(R u120 Z2685 120)⟩,⟨⟨Z488,Z3946,Z488,Z488⟩,Z1220,Z2064,(R u57 Z2927 57)⟩,⟨⟨Z648,Z4028,Z648,Z648⟩,Z1518,Z2339,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4149,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1763,Z2541⟩,⟨⟨Z308,Z3876,Z308,Z308⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z507,Z3968,Z507,Z507⟩,(R u121 Z1280 121),Z2142,(R u57 Z2953 57)⟩,⟨⟨Z700,Z4048,Z700,Z700⟩,Z1544,Z2365,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,Z1801,(R Z2593 u122 122)⟩,⟨⟨Z379,Z3903,Z379,Z379⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u63 Z2823 63)⟩,⟨⟨Z542,Z3990,Z542,Z542⟩,(R u28 (R u27 Z1344 27) 28),Z2214,(R u57 Z3112 57)⟩,⟨⟨Z771,Z4082,Z771,Z771⟩,(R (R Z1602 u91 91) u127 127),Z2381,Z3451⟩⟩,⟨⟨⟨Z172,Z3774,Z172,Z172⟩,(R Z983 u91 91),Z1844,Z2650⟩,⟨⟨Z455,Z3926,Z455,Z455⟩,(R u85 Z1166 85),(R Z2034 u56 56),(R u120 Z2903 120)⟩,⟨⟨(R Z612 u92 92),Z4007,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1447,Z2238,(R Z3205 u122 122)⟩,⟨⟨Z793,Z4105,Z793,Z793⟩,(R Z1655 u92 92),Z2412,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z820,(R Z4130 u60 60),Z820,Z820⟩,Z1737,Z2477⟩,⟨⟨Z261,Z3830,Z261,Z261⟩,Z1038,(R u101 Z1896 101),Z2689⟩,⟨⟨Z495,Z3951,Z495,Z495⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨(R Z665 u69 69),Z4035,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1527,Z2343,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R Z4157 u60 60),Z883,Z883⟩,Z1773,Z2562⟩,⟨⟨Z333,Z3881,Z333,Z333⟩,Z1076,(R u101 Z1937 101),Z2771⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,(R u28 Z1299 28),(R (R Z2166 u108 108) u122 122),(R u121 Z3027 121)⟩,⟨⟨Z718,Z4068,Z718,Z718⟩,Z1553,Z2369,Z3394⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,Z932,Z1813,Z2607⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,Z1128,(R u101 Z1988 101),(R u120 Z2839 120)⟩,⟨⟨Z551,Z3994,Z551,Z551⟩,(R u27 Z1353 27),(R Z2219 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z776,Z4086,Z776,Z776⟩,Z1609,Z2387,Z3460⟩⟩,⟨⟨⟨Z176,Z3780,Z176,Z176⟩,(R u28 Z991 28),Z1854,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z466,Z3930,Z466,Z466⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R u120 Z2907 120)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4013,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u85 Z1475 85),Z2299,(R Z3210 u122 122)⟩,⟨⟨Z797,Z4109,Z797,Z797⟩,(R u37 (R u1 Z1666 1) 37),Z2421,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z824,Z4136,Z824,Z824⟩,Z1753,(R Z2484 u108 108)⟩,⟨⟨Z284,Z3840,Z284,Z284⟩,(R u21 Z1050 21),Z1905,Z2693⟩,⟨⟨Z499,Z3956,Z499,Z499⟩,(R u120 Z1228 120),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨Z671,Z4039,Z671,Z671⟩,Z1533,Z2347,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,Z1785,Z2579⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u120 Z2791 120)⟩,⟨⟨Z521,(R Z3978 u60 60),Z521,Z521⟩,Z1331,Z2170,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z723,Z4072,Z723,Z723⟩,(R u63 Z1562 63),Z2373,Z3420⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,(R u27 Z945 27),Z1819,Z2630⟩,⟨⟨Z406,Z3916,Z406,Z406⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u120 Z2895 120)⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,(R u28 (R u27 Z1397 27) 28),Z2224,(R Z3179 u64 64)⟩,⟨⟨Z780,Z4093,Z780,Z780⟩,Z1641,(R u63 Z2392 63),Z3475⟩⟩,⟨⟨⟨Z181,Z3787,Z181,Z181⟩,(R u28 Z1000 28),Z1867,Z2677⟩,⟨⟨Z474,Z3934,Z474,Z474⟩,Z1194,(R u120 Z2049 120),(R u120 Z2911 120)⟩,⟨⟨Z621,Z4020,Z621,Z621⟩,Z1496,(R u101 Z2317 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z806,Z4115,Z806,Z806⟩,(R u101 (R u65 Z1692 65) 101),(R Z2434 u127 127),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4142,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1758,Z2488⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1062 85),(R u37 Z1912 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z503,Z3962,Z503,Z503⟩,(R u57 (R u27 Z1248 27) 57),Z2138,(R u121 Z2944 121)⟩,⟨⟨Z694,Z4043,Z694,Z694⟩,Z1540,Z2358,Z3330⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,Z922,Z1797,(R Z2588 u122 122)⟩,⟨⟨Z353,Z3897,Z353,Z353⟩,(R u85 Z1104 85),(R u37 Z1961 37),Z2796⟩,⟨⟨(R u27 Z529 27),Z3983,(R u27 Z529 27),(R u27 Z529 27)⟩,(R Z1339 u122 122),(R Z2194 u59 59),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z749,Z4077,Z749,Z749⟩,(R u63 (R u27 Z1571 27) 63),Z2377,Z3439⟩⟩,⟨⟨⟨Z151,Z3762,Z151,Z151⟩,Z959,Z1840,Z2644⟩,⟨⟨(R u65 Z434 65),Z3921,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1145 21),Z2020,(R u120 Z2899 120)⟩,⟨⟨Z592,Z4002,Z592,Z592⟩,(R u28 Z1405 28),Z2230,(R Z3184 u64 64)⟩,⟨⟨Z787,Z4099,Z787,Z787⟩,Z1648,(R u63 Z2399 63),Z3496⟩⟩,⟨⟨⟨Z185,Z3795,Z185,Z185⟩,Z1016,(R u37 Z1873 37),Z2681⟩,⟨⟨Z479,Z3940,Z479,Z479⟩,Z1216,(R u120 Z2054 120),(R u57 Z2923 57)⟩,⟨⟨(R Z643 u5 5),Z4024,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1510,Z2332,Z3303⟩,⟨⟨Z810,Z4119,Z810,Z810⟩,Z1712,Z2457,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z816,Z4126,Z816,Z816⟩,Z1728,Z2465⟩,⟨⟨Z190,Z3823,Z190,Z190⟩,Z1034,(R u101 Z1892 101),(R u120 Z2686 120)⟩,⟨⟨Z489,Z3948,Z489,Z489⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z656,Z4029,Z656,Z656⟩,Z1519,Z2340,(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z61,Z3665,Z61,Z61⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4151 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1765,Z2547⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z510,Z3969,Z510,Z510⟩,Z1288,Z2143,(R u57 Z2954 57)⟩,⟨⟨Z701,Z4065,Z701,Z701⟩,Z1545,Z2366,Z3341⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,Z927,Z1808,Z2594⟩,⟨⟨Z386,Z3905,Z386,Z386⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u63 Z2824 63)⟩,⟨⟨Z543,Z3991,Z543,Z543⟩,(R u28 (R u27 Z1347 27) 28),Z2215,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,(R (R Z1604 u91 91) u127 127),Z2382,Z3454⟩⟩,⟨⟨⟨Z173,Z3775,Z173,Z173⟩,(R Z984 u91 91),Z1845,Z2651⟩,⟨⟨Z459,Z3927,Z459,Z459⟩,(R u85 Z1167 85),Z2042,(R u120 Z2904 120)⟩,⟨⟨(R Z613 u108 108),Z4008,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u21 Z1449 21),Z2241,(R Z3206 u122 122)⟩,⟨⟨Z794,Z4106,Z794,Z794⟩,(R Z1657 u92 92),Z2413,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z821,Z4131,Z821,Z821⟩,Z1749,Z2481⟩,⟨⟨Z262,Z3833,Z262,Z262⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u120 Z2690 120)⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,Z1225,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨(R Z668 u69 69),Z4036,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1529,Z2344,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z896,Z4158,Z896,Z896⟩,Z1774,Z2563⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R Z2776 u56 56)⟩,⟨⟨(R u27 Z518 27),Z3973,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 Z1300 28),(R (R Z2167 u108 108) u122 122),(R u121 Z3028 121)⟩,⟨⟨Z719,Z4069,Z719,Z719⟩,(R u63 Z1557 63),Z2370,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R u65 Z128 65),(R u65 Z128 65)⟩,Z934,Z1814,(R Z2615 u59 59)⟩,⟨⟨Z403,Z3909,Z403,Z403⟩,Z1129,(R u101 Z1995 101),(R u120 Z2842 120)⟩,⟨⟨Z556,Z3995,Z556,Z556⟩,(R (R u27 Z1367 27) u59 59),(R Z2220 u108 108),(R u121 Z3150 121)⟩,⟨⟨Z777,Z4088,Z777,Z777⟩,(R u28 Z1618 28),(R u63 Z2388 63),Z3463⟩⟩,⟨⟨⟨Z177,Z3782,Z177,Z177⟩,Z992,Z1860,(R u120 Z2674 120)⟩,⟨⟨Z469,Z3931,Z469,Z469⟩,(R u85 Z1171 85),Z2046,(R u120 Z2908 120)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4014,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u85 Z1481 85),(R u101 Z2304 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z798,(R Z4111 u60 60),Z798,Z798⟩,(R u37 (R u1 Z1672 1) 37),Z2426,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z825,(R Z4138 u60 60),Z825,Z825⟩,Z1754,Z2485⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2697⟩,⟨⟨Z500,(R Z3958 u60 60),Z500,Z500⟩,Z1235,(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z677,Z4040,Z677,Z677⟩,Z1537,Z2348,Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,Z1788,Z2580⟩,⟨⟨(R Z349 u69 69),Z3886,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1083 21),Z1958,(R u120 Z2792 120)⟩,⟨⟨(R u27 Z522 27),Z3979,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1336 u92 92) u122 122),Z2188,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z724,Z4073,Z724,Z724⟩,(R u63 Z1563 63),Z2374,Z3432⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,(R u27 Z953 27),Z1820,Z2641⟩,⟨⟨(R u1 Z408 1),Z3918,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u120 Z2896 120)⟩,⟨⟨Z566,Z3999,Z566,Z566⟩,(R u28 (R u27 Z1399 27) 28),Z2225,(R Z3180 u64 64)⟩,⟨⟨Z781,Z4094,Z781,Z781⟩,Z1642,(R u63 Z2394 63),Z3489⟩⟩,⟨⟨⟨Z182,Z3789,Z182,Z182⟩,(R u28 Z1006 28),(R Z1868 u108 108),(R u120 Z2678 120)⟩,⟨⟨Z475,Z3935,Z475,Z475⟩,Z1196,(R u120 Z2051 120),(R u57 Z2915 57)⟩,⟨⟨Z622,Z4021,Z622,Z622⟩,Z1500,Z2325,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z807,Z4116,Z807,Z807⟩,(R u101 (R u65 Z1698 65) 101),Z2435,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4143,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1913 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z504,Z3963,Z504,Z504⟩,(R u57 (R u27 Z1251 27) 57),Z2139,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z696,Z4044,Z696,Z696⟩,Z1541,Z2359,Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,Z1798,(R Z2589 u122 122)⟩,⟨⟨Z366,Z3899,Z366,Z366⟩,(R u85 Z1106 85),(R u37 Z1962 37),Z2797⟩,⟨⟨(R u27 Z531 27),Z3984,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1340 u92 92) u122 122),(R Z2195 u59 59),Z3105⟩,⟨⟨Z751,Z4079,Z751,Z751⟩,(R u63 (R u27 Z1572 27) 63),Z2378,Z3446⟩⟩,⟨⟨⟨Z156,Z3763,Z156,Z156⟩,Z968,Z1841,Z2645⟩,⟨⟨(R u65 Z437 65),Z3922,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),Z2022,(R u120 Z2900 120)⟩,⟨⟨Z593,Z4003,Z593,Z593⟩,(R u28 Z1406 28),Z2232,Z3198⟩,⟨⟨Z788,Z4100,Z788,Z788⟩,Z1652,(R u63 Z2401 63),Z3506⟩⟩,⟨⟨⟨Z186,Z3810,Z186,Z186⟩,Z1018,(R u37 (R Z1888 u5 5) 37),Z2682⟩,⟨⟨Z480,Z3942,Z480,Z480⟩,(R u120 Z1217 120),(R u120 Z2056 120),(R u57 Z2924 57)⟩,⟨⟨(R Z644 u5 5),Z4025,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1513,Z2333,(R u120 Z3304 120)⟩,⟨⟨Z811,(R Z4121 u60 60),Z811,Z811⟩,Z1723,(R Z2458 u64 64),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z817,Z4127,Z817,Z817⟩,Z1729,Z2470⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,(R Z1036 u92 92),(R u101 Z1894 101),Z2687⟩,⟨⟨Z491,Z3949,Z491,Z491⟩,Z1222,(R u57 Z2070 57),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z657,(R Z4031 u60 60),Z657,Z657⟩,Z1520,Z2341,Z3309⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4152,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1770,Z2548⟩,⟨⟨(R Z323 u5 5),Z3879,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1073 85),(R u101 Z1935 101),Z2753⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,Z1294,Z2161,(R u57 Z2955 57)⟩,⟨⟨Z713,Z4066,Z713,Z713⟩,Z1550,Z2367,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,Z929,Z1809,Z2595⟩,⟨⟨Z397,Z3906,Z397,Z397⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R Z2829 u56 56)⟩,⟨⟨Z545,Z3992,Z545,Z545⟩,(R u28 (R u27 Z1349 27) 28),(R Z2217 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z773,Z4084,Z773,Z773⟩,(R (R Z1605 u91 91) u127 127),Z2383,Z3456⟩⟩,⟨⟨⟨Z174,Z3776,Z174,Z174⟩,(R Z988 u91 91),Z1848,Z2657⟩,⟨⟨Z460,Z3928,Z460,Z460⟩,(R u85 Z1168 85),(R u120 Z2043 120),(R u120 Z2905 120)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4011 u60 60),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u21 Z1467 21),Z2276,(R Z3207 u122 122)⟩,⟨⟨Z795,Z4107,Z795,Z795⟩,(R Z1658 u92 92),Z2415,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,Z4133,Z822,Z822⟩,Z1750,(R Z2482 u108 108)⟩,⟨⟨Z264,Z3835,Z264,Z264⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R u120 Z2691 120)⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,(R u120 Z1226 120),(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨⟨(R Z669 u69 69),Z4037,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1530,Z2345,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z4159,Z899,Z899⟩,Z1775,Z2565⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R Z2777 u56 56)⟩,⟨⟨Z519,Z3974,Z519,Z519⟩,Z1313,(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z720,Z4070,Z720,Z720⟩,(R u27 Z1559 27),Z2371,Z3412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,Z1817,(R Z2616 u59 59)⟩,⟨⟨Z404,Z3910,Z404,Z404⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R Z2858 u127 127)⟩,⟨⟨(R Z559 u91 91),Z3996,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u28 (R u27 Z1395 27) 28),(R Z2221 u108 108),Z3158⟩,⟨⟨Z778,Z4089,Z778,Z778⟩,(R Z1630 u64 64),Z2389,Z3465⟩⟩,⟨⟨⟨Z178,Z3784,Z178,Z178⟩,(R u28 Z994 28),(R Z1865 u108 108),Z2675⟩,⟨⟨Z470,Z3932,Z470,Z470⟩,Z1180,(R u120 Z2047 120),(R u120 Z2909 120)⟩,⟨⟨Z618,Z4017,Z618,Z618⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z804,Z4112,Z804,Z804⟩,(R u37 (R u1 Z1677 1) 37),(R Z2429 u127 127),Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨Z827,Z4139,Z827,Z827⟩,Z1755,(R Z2486 u108 108)⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z501,Z3959,Z501,Z501⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z678,Z4041,Z678,Z678⟩,Z1538,Z2349,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,Z1791,Z2583⟩,⟨⟨(R Z350 u69 69),Z3895,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u120 Z2793 120)⟩,⟨⟨(R u27 Z524 27),Z3981,(R u27 Z524 27),(R u27 Z524 27)⟩,(R (R Z1337 u92 92) u122 122),(R Z2191 u59 59),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z736,Z4074,Z736,Z736⟩,(R u63 (R u27 Z1566 27) 63),Z2375,Z3433⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,(R u27 Z954 27),Z1830,Z2642⟩,⟨⟨(R u1 Z411 1),Z3919,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1142 21),Z2011,(R u120 Z2897 120)⟩,⟨⟨(R u28 Z577 28),Z4000,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u28 (R u27 Z1400 27) 28),Z2227,(R Z3181 u64 64)⟩,⟨⟨Z784,(R Z4097 u60 60),Z784,Z784⟩,Z1646,Z2395,Z3491⟩⟩,⟨⟨⟨Z183,Z3791,Z183,Z183⟩,(R u28 Z1007 28),(R Z1869 u108 108),(R u120 Z2679 120)⟩,⟨⟨Z477,(R Z3937 u60 60),Z477,Z477⟩,Z1213,Z2052,(R u57 Z2916 57)⟩,⟨⟨(R Z639 u5 5),Z4022,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1504,Z2329,(R u120 Z3301 120)⟩,⟨⟨Z808,Z4117,Z808,Z808⟩,(R u101 (R u65 Z1703 65) 101),Z2448,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3658,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4145 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1761,Z2511⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1065 85),(R u37 Z1915 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z505,Z3964,Z505,Z505⟩,(R u121 Z1268 121),Z2140,(R u57 Z2951 57)⟩,⟨⟨Z697,Z4045,Z697,Z697⟩,Z1542,Z2361,Z3333⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R u1 Z102 1),(R u1 Z102 1)⟩,Z924,Z1799,(R Z2591 u122 122)⟩,⟨⟨Z377,Z3900,Z377,Z377⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2804⟩,⟨⟨(R u27 Z532 27),Z3987,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u28 (R u27 Z1342 27) 28),(R Z2196 u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z756,Z4080,Z756,Z756⟩,Z1582,Z2379,Z3447⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,Z969,Z1842,Z2646⟩,⟨⟨(R u65 Z443 65),Z3923,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),Z2026,(R u120 Z2901 120)⟩,⟨⟨Z596,Z4004,Z596,Z596⟩,(R u28 Z1408 28),Z2234,Z3200⟩,⟨⟨Z790,Z4103,Z790,Z790⟩,(R Z1653 u92 92),(R u63 Z2402 63),Z3509⟩⟩,⟨⟨⟨Z187,Z3816,Z187,Z187⟩,Z1019,(R u101 Z1889 101),Z2683⟩,⟨⟨Z481,Z3943,Z481,Z481⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R u57 Z2925 57)⟩,⟨⟨Z645,Z4026,Z645,Z645⟩,Z1515,Z2335,(R u120 Z3305 120)⟩,⟨⟨Z813,Z4122,Z813,Z813⟩,Z1724,(R Z2459 u64 64),Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
