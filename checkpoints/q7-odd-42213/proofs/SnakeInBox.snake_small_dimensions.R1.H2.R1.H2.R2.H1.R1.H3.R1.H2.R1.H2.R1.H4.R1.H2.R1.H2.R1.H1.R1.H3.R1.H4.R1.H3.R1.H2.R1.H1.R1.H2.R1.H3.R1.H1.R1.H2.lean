import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2752700 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 52232641437727) (lf 92369177608216)) (node (lf 7748434236364146507923) (lf 833265998702641304) (lf 13429720636300764741676) (lf 15436374118)) (node (lf 828750302635262088) (lf 117111747289221) (lf 8389615675) (lf 15435874376)) (node (lf 99517145063557) (lf 102762974726246480931749908) (lf 3506487) (lf 99517145063557))) (node (node (lf 10000343173) (lf 1466419) (lf 128108474425541) (lf 10469269532)) (node (lf 117108525703317) (lf 8389107765) (lf 1958095) (lf 125355600674856)) (node (lf 121508719730843) (lf 4899528713) (lf 2048238) (lf 15772336214)) (node (lf 96218610196615) (lf 5839167561) (lf 3342667) (lf 96218610196615))) (node (node (lf 13355835527) (lf 93091568025196665124454420) (lf 128108608413863) (lf 98966650126366)) (node (lf 47832447000599) (lf 4228341791) (lf 974899) (lf 12214362166)) (node (lf 2214846493) (lf 14832771277) (lf 3514795) (lf 16912449643)) (node (lf 8560118005452542083208) (lf 8120770585) (lf 3539303) (lf 8560118005452542083208))) (node (node (lf 24740957921293) (lf 105015642742935) (lf 136904835915945) (lf 12214255651)) (node (lf 118208171532423) (lf 565315) (lf 7852564565) (lf 14362894422)) (node (lf 811043) (lf 15101206733) (lf 3457321) (lf 811043)) (node (lf 4094009381) (lf 121510733455517) (lf 83572547584016) (lf 4094009381)))) (node (node (node (lf 1597573) (lf 1450033) (lf 123709823778976) (lf 13087473688)) (node (lf 15944596496389) (lf 8254906427) (lf 15906676909) (lf 16643981347)) (node (lf 87421711769747) (lf 1630279) (lf 16980598971) (lf 16912449608)) (node (lf 6641602578041397330052) (lf 990909030104334484) (lf 3375425) (lf 6641602578041397330052))) (node (node (lf 11074183301) (lf 3959873587) (lf 1062977070778040484) (lf 10469531676)) (node (lf 99516339626117) (lf 139100906021045) (lf 16040960209) (lf 138549740404776)) (node (lf 1302559) (lf 1695949) (lf 16779165886) (lf 126458870415456)) (node (lf 6715398561535624495238) (lf 8120967255) (lf 3490133) (lf 6715398561535624495238))) (node (node (lf 40133315338247) (lf 846777897163571348) (lf 1908841) (lf 10603790366)) (node (lf 47832446984199) (lf 34638307647519) (lf 111830139851395718072385586) (lf 117659958689846)) (node (lf 88521357631641) (lf 14832738445) (lf 3473689) (lf 88521357631641)) (node (lf 1433773) (lf 14832853147) (lf 3342703) (lf 1433773))) (node (node (lf 17043571204103) (lf 855785096552431766) (lf 16712016041) (lf 1597603)) (node (lf 1253401) (lf 1614019) (lf 8121147479) (lf 15302418532)) (node (lf 1859747) (lf 1728595) (lf 3309867) (lf 1859747)) (node (lf 12685025453) (lf 123709890928797) (lf 100065222246416) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 26941055115281) (lf 15504023779) (lf 123155503644696)) (node (lf 46732801155093) (lf 16845873339) (lf 139104127590573) (lf 98967321215016)) (node (lf 981871590655615122) (lf 56630687883271) (lf 2072701) (lf 126458065109076)) (node (lf 30239724216359) (lf 5839052823) (lf 3178821) (lf 30239724216359))) (node (node (lf 4764803079) (lf 12148170899) (lf 1892455) (lf 123155772080156)) (node (lf 6641530511650192507012) (lf 139100905971869) (lf 15906709681) (lf 12080185396)) (node (lf 105014166282395) (lf 1794255) (lf 211114555015264) (lf 126459138850916)) (node (lf 10920940892388331929636) (lf 8120885273) (lf 3514795) (lf 10920940892388331929636))) (node (node (lf 22541666230281) (lf 1499191) (lf 57731273269289) (lf 125354929586206)) (node (lf 87421443301511) (lf 12819292319) (lf 1859795) (lf 12214689846)) (node (lf 123705863938201) (lf 16040730831) (lf 3490077) (lf 123705863938201)) (node (lf 1532079) (lf 1810525) (lf 3252619) (lf 1532079))) (node (node (lf 113810124955783) (lf 136901614297269) (lf 876643) (lf 14228414548)) (node (lf 101715094462613) (lf 1613893) (lf 7986667575) (lf 16643981379)) (node (lf 29139809902597) (lf 5839151123) (lf 3391797) (lf 29139809902597)) (node (lf 15906349229) (lf 139103053717709) (lf 117657408552976) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 11879702673) (lf 107598678076773038304280612) (lf 15771828248)) (node (lf 99516071190675) (lf 1548349) (lf 1648378493627121710) (lf 11274879016)) (node (lf 85837127663781805736280084) (lf 963883583311200390) (lf 139105000063164) (lf 123159664394326)) (node (lf 56627600613383) (lf 118211594469526) (lf 3162443) (lf 56627600613383))) (node (node (lf 10134560903) (lf 11363464594523139899412) (lf 108203214782563847118569510) (lf 138548935098396)) (node (lf 17044108140563) (lf 1135011022429847708) (lf 129757943038128) (lf 125356405981236)) (node (lf 855771900802187414) (lf 7315497029) (lf 3252619) (lf 136354877866086)) (node (lf 128104984289445) (lf 5704851481) (lf 3539301) (lf 128104984289445))) (node (node (lf 92918464454789) (lf 11437512780695877238806) (lf 15638257893) (lf 11274616867)) (node (lf 118207768879239) (lf 516157) (lf 8121131061) (lf 1597512)) (node (lf 1335331) (lf 44535388905489) (lf 3227943) (lf 1335331)) (node (lf 3288703013) (lf 123709890978005) (lf 3391869) (lf 3288703013))) (node (node (lf 10403094675) (lf 101716973658265) (lf 2056427) (lf 15033720928)) (node (lf 720660063086346376) (lf 55531042086981) (lf 2039992) (lf 14227767368)) (node (lf 55528894275589) (lf 14295916691) (lf 3522869) (lf 55528894275589)) (node (lf 7449485359) (lf 9298167940976811278492) (lf 85772107743256) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 1843297) (lf 98966247473176)) (node (lf 1220629) (lf 1116994424628641944) (lf 13429788191944845393964) (lf 1925155)) (node (lf 17044376608787) (lf 125908377182341) (lf 8255135803) (lf 876616)) (node (lf 125906229469349) (lf 120960574963908) (lf 3522871) (lf 125906229469349))) (node (node (lf 11074084997) (lf 3691421747) (lf 130307766132933) (lf 92369446043676)) (node (lf 99516071190661) (lf 8389107741) (lf 1958063) (lf 126455112319016)) (node (lf 121506840682645) (lf 4899512329) (lf 16779165886) (lf 136353804124246)) (node (lf 127005338443943) (lf 8120885333) (lf 3391821) (lf 127005338443943))) (node (node (lf 13355901063) (lf 11363716799950764670996) (lf 1071984270166999238) (lf 100066161770526)) (node (lf 30238650327059) (lf 4228309039) (lf 811091) (lf 13087719478)) (node (lf 2214846489) (lf 14832738501) (lf 3547567) (lf 138555109113976)) (node (lf 8560118009301034123400) (lf 104576584825608357357961242) (lf 3178861) (lf 8560118009301034123400))) (node (node (lf 42333143965709) (lf 855785096552530086) (lf 16712016101) (lf 12215148598)) (node (lf 118209782210711) (lf 581699) (lf 7852564533) (lf 15033172035)) (node (lf 1351843) (lf 123709085556881) (lf 3522857) (lf 1351843)) (node (lf 7315365933) (lf 139103053766813) (lf 9663963152) (lf 7315365933)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 15101198496) (lf 10201137176)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 16980484301) (lf 16644333688)) (node (lf 102815008792731) (lf 56630687899719) (lf 2056411) (lf 117661971955796)) (node (lf 8412490009117514285188) (lf 120960574849172) (lf 3408193) (lf 8412490009117514285188))) (node (node (lf 13221666949) (lf 3691405331) (lf 1044961022799544484) (lf 10469572636)) (node (lf 117108525670533) (lf 139100906021021) (lf 16040927441) (lf 100067638165556)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 1024121) (lf 15772418144)) (node (lf 8486285992611741450374) (lf 6510272537) (lf 3490135) (lf 8486285992611741450374))) (node (node (lf 22541666164743) (lf 828761849185206420) (lf 57731273498697) (lf 116558836432926)) (node (lf 87421443301523) (lf 12819325111) (lf 2056419) (lf 123157516910646)) (node (lf 123705863954589) (lf 1695823) (lf 3490073) (lf 123705863954589)) (node (lf 1417379) (lf 14698569883) (lf 3482023) (lf 1417379))) (node (node (lf 25840603766799) (lf 855784546461073558) (lf 1117020816129425576) (lf 589859)) (node (lf 1677893641) (lf 1630403) (lf 8121147447) (lf 15435874371)) (node (lf 1351717) (lf 6107603027) (lf 3326251) (lf 1351717)) (node (lf 15906250925) (lf 139103322218701) (lf 9664225296) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 3288702993) (lf 8634112179769926238370) (lf 125354526933016)) (node (lf 29139004465157) (lf 12819325083) (lf 139104127393965) (lf 100066832859176)) (node (lf 981886983952629915) (lf 127008023109831) (lf 8389615725) (lf 15772319828)) (node (lf 56628003282983) (lf 103367511432038389123694614) (lf 3227973) (lf 56628003282983))) (node (node (lf 2617434119) (lf 12550856883) (lf 108203214782563847118798918) (lf 125354795368476)) (node (lf 7822122132367603810436) (lf 139100905906333) (lf 130857723298000) (lf 116560312827956)) (node (lf 105014166282391) (lf 1925327) (lf 3162371) (lf 15301697636)) (node (lf 10920940888539839889416) (lf 6510256201) (lf 3375461) (lf 10920940888539839889416))) (node (node (lf 40134926016521) (lf 11437260579116744491030) (lf 66527500738633) (lf 126454441230366)) (node (lf 100615985504407) (lf 12819226783) (lf 1859763) (lf 136351656640566)) (node (lf 123705863938193) (lf 14027448463) (lf 3490079) (lf 123705863938193)) (node (lf 1532067) (lf 68725718605853) (lf 3449251) (lf 1532067))) (node (node (lf 7674638247921714299016) (lf 101717107875993) (lf 1941739) (lf 14362001443)) (node (lf 101715631349911) (lf 55530505183301) (lf 2039929) (lf 16644595832)) (node (lf 55528894308389) (lf 6107586579) (lf 3424565) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 121510330736797) (lf 125353990062096) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 11879686313) (lf 107598382910851810972958756) (lf 136349643374616)) (node (lf 117108257235091) (lf 68723570860085) (lf 1958119) (lf 116559507521576)) (node (lf 85837127663781805736230924) (lf 1035941177349128326) (lf 139104999932092) (lf 125358687682646)) (node (lf 56628540137479) (lf 14430027926) (lf 3195211) (lf 56628540137479))) (node (node (lf 11208302727) (lf 11363716799950764785700) (lf 108203214782563297027211302) (lf 10603487262)) (node (lf 17044108140551) (lf 1135011022027194524) (lf 974965) (lf 126455917625396)) (node (lf 855771900802154638) (lf 5167947789) (lf 3293443) (lf 138553901154406)) (node (lf 6789194545579406164104) (lf 8120868889) (lf 3359079) (lf 6789194545579406164104))) (node (node (lf 92919001325701) (lf 11437512784544503480342) (lf 136904835916005) (lf 11275624488)) (node (lf 118209782161559) (lf 516145) (lf 8389566565) (lf 14227767363)) (node (lf 303139) (lf 15101206735) (lf 3375401) (lf 303139)) (node (lf 4094042157) (lf 139103322218715) (lf 3416479) (lf 4094042157))) (node (node (lf 10403111059) (lf 136901614280873) (lf 1941613) (lf 15301640227)) (node (lf 828750302635278484) (lf 55531042021381) (lf 16712007864) (lf 14362001480)) (node (lf 88255274378863047984037892) (lf 14698602707) (lf 3359031) (lf 88255274378863047984037892)) (node (lf 7449468967) (lf 9298154428528259072156) (lf 86871619387416) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 11745419407) (lf 15101296848) (lf 100065759117336)) (node (lf 15944596496403) (lf 1531963) (lf 16980484325) (lf 1335403)) (node (lf 32437673631771) (lf 1026932878448541828) (lf 2072827) (lf 1925192)) (node (lf 125906229502117) (lf 120960574963860) (lf 3359035) (lf 125906229502117))) (node (node (lf 13221568645) (lf 3959857203) (lf 128108474179749) (lf 98966515908636)) (node (lf 117108257235077) (lf 68723570810909) (lf 16040911055) (lf 11275165736)) (node (lf 6936696433977169445004) (lf 99135754491495030974873608) (lf 2048190) (lf 138552827412566)) (node (lf 100616656707719) (lf 5839167513) (lf 3375445) (lf 100616656707719))) (node (node (lf 13356032135) (lf 103916265447573) (lf 1071984270166999206) (lf 10603749406)) (node (lf 47832446984211) (lf 4228309023) (lf 811059) (lf 12214403126)) (node (lf 2214830105) (lf 15906480325) (lf 3383707) (lf 2214830105)) (node (lf 8560118009301034107016) (lf 14832853203) (lf 3211631) (lf 8560118009301034107016))) (node (node (lf 95117487743109) (lf 855785096552530070) (lf 15638241449) (lf 1597475)) (node (lf 118209782145159) (lf 680003) (lf 7852433461) (lf 15033983072)) (node (lf 1368227) (lf 14027432081) (lf 3162411) (lf 1368227)) (node (lf 90673421238059478307602444) (lf 123709890928845) (lf 92368640737296) (lf 90673421238059478307602444)))) (node (node (node (lf 1335431) (lf 3288719377) (lf 123709823778976) (lf 116558433779736)) (node (lf 46731190542357) (lf 12819341499) (lf 16980484269) (lf 16912449571)) (node (lf 120407194837147) (lf 47833655336967) (lf 2056379) (lf 123159530176596)) (node (lf 8412526037914533249156) (lf 1761367) (lf 3440961) (lf 8412526037914533249156))) (node (node (lf 13221798021) (lf 12282405043) (lf 1062975421309026468) (lf 116558702215196)) (node (lf 117110136348821) (lf 103915996946589) (lf 16040927409) (lf 12080144436)) (node (lf 86441664369572614550765582) (lf 1794253) (lf 1024097) (lf 136354475212896)) (node (lf 8486322024707295297670) (lf 8120885321) (lf 3391835) (lf 8486322024707295297670))) (node (node (lf 22541666164741) (lf 846776247694688404) (lf 57731273498665) (lf 117658348077086)) (node (lf 100615582834835) (lf 12819325087) (lf 2056403) (lf 125356540198966)) (node (lf 123705863954585) (lf 7449731143) (lf 3391773) (lf 123705863954585)) (node (lf 1532077) (lf 16846119067) (lf 3359091) (lf 1532077))) (node (node (lf 43432789811215) (lf 101717107974313) (lf 893035) (lf 1335368)) (node (lf 10330320810210796666888) (lf 1728707) (lf 7986798679) (lf 15436636262)) (node (lf 29140078370853) (lf 5704933395) (lf 3391789) (lf 29140078370853)) (node (lf 12684992677) (lf 123709890863261) (lf 9664266256) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 1876069) (lf 126454038577176)) (node (lf 46732801187861) (lf 12550824091) (lf 9298226494919463764140) (lf 11274838056)) (node (lf 981886983818403986) (lf 118211393151111) (lf 114852565098911132447113276) (lf 136353669906516)) (node (lf 30239321546759) (lf 14430126278) (lf 3293509) (lf 30239321546759))) (node (node (lf 4764917767) (lf 12282388627) (lf 108203214782563847118798886) (lf 126454307012636)) (node (lf 7822230220957683957892) (lf 851282596235411612) (lf 130857723101360) (lf 117659824472116)) (node (lf 105014032031895) (lf 1794243) (lf 3187075) (lf 136354743648356)) (node (lf 10920940892388331929608) (lf 6510256153) (lf 3391845) (lf 10920940892388331929608))) (node (node (lf 40134926082057) (lf 11437512784544503578662) (lf 57731139051561) (lf 136350046027806)) (node (lf 118208171548823) (lf 860289795624386718) (lf 1728691) (lf 138550679928886)) (node (lf 123705863905425) (lf 16040714439) (lf 3227941) (lf 123705863905425)) (node (lf 1053944579064430754) (lf 68725718556701) (lf 3187075) (lf 1053944579064430754))) (node (node (lf 1543675923) (lf 136901614297257) (lf 1958123) (lf 14362632278)) (node (lf 101715631349909) (lf 55531042054213) (lf 2040040) (lf 16912449603)) (node (lf 55528088969221) (lf 14430150867) (lf 3473717) (lf 55528088969221)) (node (lf 3288719399) (lf 139103053717661) (lf 136349106503696) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 107598678058756990325784612) (lf 138548666662936)) (node (lf 117110136283283) (lf 4094074925) (lf 16040911055) (lf 117659019165736)) (node (lf 88521223397525) (lf 4899528773) (lf 1139548160517701820) (lf 126458199326806)) (node (lf 88858040197222780681601030) (lf 118211594469526) (lf 3244363) (lf 88858040197222780681601030))) (node (node (lf 13355786375) (lf 11363716799950764785684) (lf 128108608643271) (lf 10940039198)) (node (lf 30238650343447) (lf 1564735) (lf 958515) (lf 136351522422836)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 3326211) (lf 16643981419)) (node (lf 8560118009301034123428) (lf 6510157849) (lf 3408231) (lf 8560118009301034123428))) (node (node (lf 92919001391241) (lf 105015777091763) (lf 16712016103) (lf 12080021539)) (node (lf 118208171532435) (lf 1441185969645944864) (lf 8389566549) (lf 14228676692)) (node (lf 319523) (lf 123709085573265) (lf 3408169) (lf 319523)) (node (lf 3288702989) (lf 123709890977949) (lf 3383707) (lf 3288702989))) (node (node (lf 12013756563) (lf 136901614280857) (lf 68726792429645) (lf 15302156388)) (node (lf 828746454143238280) (lf 97926090784102505085681668) (lf 2056315) (lf 15033172040)) (node (lf 99517413531813) (lf 14430134419) (lf 3408183) (lf 99517413531813)) (node (lf 7449600047) (lf 53332690001951) (lf 10200834072) (lf 7449600047))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 15101296800) (lf 10201096216)) (node (lf 29139004465171) (lf 4228358203) (lf 15906676941) (lf 1925283)) (node (lf 50029859676187) (lf 1026937276495052932) (lf 16980599003) (lf 16643981384)) (node (lf 125906229436549) (lf 117112082825364) (lf 3391803) (lf 125906229436549))) (node (node (lf 13221601413) (lf 3557187603) (lf 1062977070778040516) (lf 100066027552796)) (node (lf 117110136316053) (lf 103916399665309) (lf 16040960233) (lf 136350717116456)) (node (lf 8117414157133615939732) (lf 12175328519692063703106) (lf 1949886) (lf 125359358771296)) (node (lf 127005875314855) (lf 6510272585) (lf 3473749) (lf 127005875314855))) (node (node (lf 1122313) (lf 846777897163571364) (lf 1071983720075411622) (lf 13087522846)) (node (lf 47832447049751) (lf 4228243487) (lf 679987) (lf 116560447045686)) (node (lf 2214830097) (lf 15906611405) (lf 3457287) (lf 2214830097)) (node (lf 10994736881380318609442) (lf 16846135515) (lf 3309935) (lf 10994736881380318609442))) (node (node (lf 95118293049477) (lf 828762948696850582) (lf 136904835899561) (lf 1335363)) (node (lf 6715326495144419672198) (lf 811075) (lf 8121147495) (lf 15301640259)) (node (lf 1466531) (lf 15101206673) (lf 3244331) (lf 1466531)) (node (lf 11879686309) (lf 139103322218709) (lf 98965710602256) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 3288703017) (lf 6913040483) (lf 117657945423896)) (node (lf 29138736029701) (lf 12685107355) (lf 15906480301) (lf 16912769148)) (node (lf 837756402579759250) (lf 56630687948871) (lf 16846119099) (lf 125358553464916)) (node (lf 1368103) (lf 5839151175) (lf 3473729) (lf 1368103))) (node (node (lf 1105927) (lf 12550840499) (lf 1062977070777794724) (lf 117658213859356)) (node (lf 117110136283269) (lf 139100905971885) (lf 15906709713) (lf 13087703092)) (node (lf 88521357615255) (lf 1695939) (lf 991329) (lf 138553498501216)) (node (lf 1384489) (lf 5839069209) (lf 3318163) (lf 1384489))) (node (node (lf 40134925950981) (lf 846777897163456660) (lf 66527500755017) (lf 123155906297886)) (node (lf 118207768879251) (lf 12819292335) (lf 2056371) (lf 126456051843126)) (node (lf 123705863954577) (lf 14027448519) (lf 3440925) (lf 123705863954577)) (node (lf 1433763) (lf 1126020867820241050) (lf 3539315) (lf 1433763))) (node (node (lf 113810124972175) (lf 101717107974297) (lf 909419) (lf 14227767331)) (node (lf 88520954929301) (lf 1859779) (lf 7986798647) (lf 1925187)) (node (lf 55528357437477) (lf 6107619411) (lf 3375413) (lf 55528357437477)) (node (lf 15906218149) (lf 139103322218653) (lf 116557896908816) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 11879702697) (lf 107598678076773038304280644) (lf 10201423896)) (node (lf 46732801122309) (lf 16845856923) (lf 1957999) (lf 13087604776)) (node (lf 981886983952621714) (lf 127008023044231) (lf 139105000063196) (lf 138552693194836)) (node (lf 56628540153895) (lf 14430126230) (lf 3424585) (lf 56628540153895))) (node (node (lf 79187223900077411688054791) (lf 1482805) (lf 108203214755541699262988326) (lf 136349911810076)) (node (lf 1237015) (lf 1135011022429913244) (lf 130857454665904) (lf 123157382692916)) (node (lf 720663361889681550) (lf 1053962173398220994) (lf 3227907) (lf 138553766936676)) (node (lf 10920940892388331913224) (lf 8120868937) (lf 3457381) (lf 10920940892388331913224))) (node (node (lf 92919001325703) (lf 11437512784544503578646) (lf 66527500509225) (lf 138549069316126)) (node (lf 100615582834823) (lf 4228358193) (lf 137454121795762) (lf 589891)) (node (lf 725166411895472272) (lf 13893165199) (lf 3309861) (lf 725166411895472272)) (node (lf 1417261) (lf 68725718491165) (lf 3219847) (lf 1417261))) (node (node (lf 10134659219) (lf 136901614297241) (lf 1925347) (lf 15033172003)) (node (lf 101715631349897) (lf 55530236715013) (lf 16712007864) (lf 16913031292)) (node (lf 55528894341157) (lf 14698586323) (lf 3506485) (lf 55528894341157)) (node (lf 4228259887) (lf 139103053652125) (lf 138548129792016) (lf 4228259887)))) (node (node (node (lf 4630683653) (lf 797232803100295312) (lf 107598678076773038304034852) (lf 86871887822876)) (node (lf 99516339658901) (lf 4094074909) (lf 16040911023) (lf 123156577386536)) (node (lf 103914654638235) (lf 40136939708425) (lf 139104060407996) (lf 14362173526)) (node (lf 100617059377319) (lf 6510272597) (lf 3293515) (lf 100617059377319))) (node (node (lf 11208351879) (lf 11363716796102272647188) (lf 131407277777095) (lf 92369580261406)) (node (lf 47830836387863) (lf 4228341815) (lf 1007735) (lf 138550545711156)) (node (lf 18144022470673) (lf 14027432133) (lf 3350935) (lf 16644923512)) (node (lf 8560081976655523119240) (lf 8120967193) (lf 3457383) (lf 8560081976655523119240))) (node (node (lf 756683911430455428) (lf 105015777091735) (lf 15638257833) (lf 12080930868)) (node (lf 118209782145171) (lf 1597507) (lf 8389566517) (lf 14362001475)) (node (lf 417827) (lf 14027448465) (lf 3424553) (lf 417827)) (node (lf 7315267629) (lf 139103053766869) (lf 3178881) (lf 7315267629))) (node (node (lf 14161240211) (lf 136901614182553) (lf 68726792429613) (lf 15435874339)) (node (lf 828750302635278472) (lf 125908377247941) (lf 8389615707) (lf 15301640264)) (node (lf 95119098552453) (lf 1744981) (lf 3473719) (lf 95119098552453)) (node (lf 11879702695) (lf 52232909938719) (lf 10939990040) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16d23a2c22d04c9 0x17742bd45b58bb6 0x17662ed85d88e8f 0xc123a4c4cd0a41) (w 0xe0c1c284850056 0x1d2e1bb85070a2e 0x47608e8079021d 0x145c3a6c4cd0709)) (q (w 0x31c11182568e9f 0x1d4e28285168ea3 0x523aac0d5072d 0x3fa3abc0cb01a2) (w 0x103c2194759829a 0x15362ed854c8eb7 0x153a3aec0a70709 0x162a2a7c5730ba6))) (q (q (w 0x141428d475f8bb6 0x15142e684c88ec3 0x9e413e86a68b9b 0x15ce2e985728ec7) (w 0x9543b2c7470add 0x1da616882648ecf 0x153e08d854f0481 0x1d7e16e875f0ae1)) (q (w 0x9fc35e476b8472 0x14623b1c7630d22 0x1d1c2c4476d8a0a 0x16342b982428edf) (w 0x15ce3b582dd097a 0x9523b5c17d03a9 0x88c11f457b8af6 0x90c25e82388ee3)))) (q (q (q (w 0x90e2a085508473 0xc9c2b485af0b3d 0x14fc2b54541838e 0x1d9c3b84551838e) (w 0x167e1ba83848ad7 0x15ae11184eb0ad5 0xe123b3c4c50839 0x79c0ea477387ea)) (q (w 0x1dde2ed85708eeb 0x1bce34586f30029 0x1de61fb848b0a3d 0x1dee34c827f0e0d) (w 0x1df62d485b10aed 0xe023bfc2cb03a9 0x16a2263c241098e 0x11ec28f45a98b62))) (q (q (w 0x1e0e1f384068f03 0x17742dd4785829a 0x99a3c4c5b30f0f 0x1e2421b478b89aa) (w 0x1e3e28383ce8f1b 0x71a3c8c3eb0809 0x53420545698ad2 0x1a7c13f872c8f27)) (q (w 0x1e5e1e484068f2b 0x191e31e86470029 0x1e6606a80d9019e 0x19d437087570c99) (w 0x110427a47578f32 0x1e6629687248883 0x1e6e38483b30e2d 0x1e7635883b30d65))))) (q (q (q (q (w 0x1e7e306827d0d65 0x1e8630182710c09 0x1e8413b827d0d55 0x1b141d986c68f43) (w 0x182c1d9860c8f47 0x15c42ed855c8f4b 0x157c2e9858c8ae3 0x143e28784d68f4f)) (q (w 0x14822cbc5d30b2d 0x14c2f047a98a0a 0x1eb62e885368f57 0x7523d7c0010ace) (w 0x174c2af47b1855e 0x174e15487b08abf 0xc9c00087ad0b39 0x1dae3b5824a8f5b))) (q (q (w 0xf3a3d8c2230475 0x952086c10d07c6 0xacc0ea47b38446 0x14fc29e47b58556) (w 0x14fe2d885aa8a7b 0x135a2d5c1730361 0x115420e47b78a0e 0x14b430e47b982e6)) (q (w 0x12dc0f584b28f77 0x1d4627887508f7b 0x1efe25987bd0929 0x18923e0c50d03a9) (w 0x14dc000408d811a 0x15142bd45378a72 0x42e08581388a73 0x91a09cc37b0a1d)))) (q (q (q (w 0x150c2b1450f845a 0x158e2a185828a8b 0x71a2a1c5430af1 0x159c0e345798f5e) (w 0x15ee2ce83268acf 0x160e15682a703a9 0x11e426782910ed5 0x1dae28585208b3b)) (q (w 0x9223d7c5b50ab9 0x24411f47c383da 0x24404647c589ca 0x14d42998000811b) (w 0x14ce2e585608123 0x1f1229ac4790f81 0x96a2b0c15b02be 0x148a3e0c4f1058a))) (q (q (w 0x130412947c58a0a 0x88c12c425384b6 0xd0c1ef833684b7 0xc641ba8387070a) (w 0x14b435444c185d6 0x1f2629686d48f8f 0x1f2e0b984550365 0x18fa05fc0bf0c91)) (q (w 0x1f2a3e6c64900aa 0x8d426b47cf80aa 0x17742ad47d186f2 0x1f5610a85f68fa7) (w 0xe5a3ebc2c50f65 0xa5426b47d986ea 0x7b415c4295852e 0xadc0e682ba83db)))))) (q (q (q (q (q (w 0xaee3b2823c856f 0xe1a3edc2f10715 0x131420c47dd86ea 0x1540da47df847e) (w 0x41408385408fc3 0x1f9622e84f68fc7 0x17b23f3c37b0729 0x91a028c05500a2)) (q (w 0x1fa60e6822f0316 0x1fae021804504cd 0x92a3f6c02d0315 0x8e05181010046) (w 0x25415283d5098d 0x1fbe23d8518898f 0x102a2dfc5cb0b7d 0x1f4c2dd47f186b6))) (q (q (w 0x1f4e03587e28b77 0x40c034806b0af1 0x4fc095812d020a 0x169c2ba84c680d7) (w 0x169e3be8380898f 0x3ea2dbc5cb0b6d 0x7b2010c0ff0042 0x7b61258249051a)) (q (w 0x1dd23bec4850a31 0x29c1c347758402 0x134e269824a8fe7 0x23f9c3750fe5) (w 0x7ac216453d8a7a 0x128c24d81aa83d7 0x1dfa3fac52304c6 0x74415c477f859e)))) (q (q (q (w 0x61e0c3824a8fef 0x10d23fcc47b0969 0x1f0c12547fb881e 0x1d163bf87448f87) (w 0x13b4185840f086d 0x1ffe1d787068ffb 0x110a400c3e70709 0x941c348038822)) (q (w 0x14942518534900b 0xa8c31548078a4e 0xaf429248098e12 0x12143f6824a9017) (w 0xe2c3a784d5091a 0x1fb605383e70eba 0x14d40ea82cd0a49 0xc6e175831a901b))) (q (q (w 0xc62209c2ef0825 0xba4182431985d6 0xc1e1748306860b 0x6b20d4c1650351) (w 0x5940d541ad82ca 0x6ae239849482cb 0x6220c5c1630315 0x58c0c6418982c6)) (q (w 0x12560b18774831b 0x1202241c46d0905 0x5740ce448188da 0x12662378498833b) (w 0x5ea17ec2e105f9 0x13643b8417b82b6 0x1dd622587fc8ee3 0x1ee22b5c4d90ad5))))) (q (q (q (q (w 0x31c3e047b989c6 0x131e26e84c68f83 0x1d2a26ec1d30fd1 0x14ec000474b866a) (w 0xde2a380368003 0x7920e3c565038d 0x161414541e58ada 0xa2e2c3828a8a77)) (q (w 0xc9a2a3c599064d 0x168419345658b36 0xcf62d1833c864f 0x13221e1c5ad0785) (w 0x177429d44c98b9e 0x7962ed81e48a77 0xcf2145c5db0515 0x176c1e1433d8bb6))) (q (q (w 0xde2e580368787 0x154a2a5c5b10a95 0x17540e345538b62 0x151e2ea8546838f) (w 0x15522b2c5d70ac9 0x17442ac45558ba2 0x15b62e885928ab3 0x22c2c5af0b29)) (q (w 0xcbc00a40018b5e 0xbb61768014865f 0x52174c2e90029 0xb7c00a45878cca) (w 0xbae175801485bf 0x52177c2ef0029 0xcd400a432b8656 0x164e34b8014866b)))) (q (q (q (w 0x522cac6e90029 0x1b7400a45998db2 0x168637b80148b37 0x522d1c6e10029) (w 0x1bb400a45ad8d86 0x16c630480148b5f 0x522e5c6e50029 0x4c19b40158d5e)) (q (w 0x173e33483368027 0xcda004c009066d 0x1a1c2e7400f801e 0x104e0b48412866f) (w 0xb7a2c3c1590b0d 0x5a417742df8cce 0x164e32d859285df 0x16622cac67d0b29))) (q (q (w 0x19c42cd45998cda 0x168634785a08b37 0x16b22d1c6750b45 0x1a042d745ad8cc6) (w 0x16c62ff85b08b5f 0x522e5c6790b95 0xcb43a540158cbe 0x173e0b987de865b)) (q (w 0x1284007800905d9 0xb722e8c3790e92 0x175616287510ede 0x8ea20fc173083d) (w 0x17422ebc1730ece 0x1d3c1bb84730916 0x18e2239c3e7070a 0x15e22e8c29f0542))))))) (q (q (q (q (q (q (w 0x175a2edc227044a 0x175e27187770b6a 0x2400780130de5 0x33437945dd8e7e) (w 0x31c12b460981ae 0xd842594665858a 0xae41244669890e 0x1a1e267850d0f86)) (q (w 0xe1a132c77f04c9 0xeb437c469785e2 0xce42a046af8746 0x106420e846d03be) (w 0x1ac418586ba8d87 0x149410382d48db3 0xcf236ec5050f52 0xf5c179806306b2))) (q (q (w 0xa8c312406388fa 0xd6c20242f38542 0x192416286c4867b 0x4ac3e9812c8dc3) (w 0x1752036c12d00da 0xaec3a8412b853e 0x1c52096c2c50446 0xbc41c442bb876a)) (q (w 0x8bc01482468bab 0x164417e402989ba 0xdb41b587ac89bb 0x64c0cc85788dcb) (w 0x1bb628285248dd3 0xa611780290491 0x6c237bc1970ff5 0x4323a5c15d02b6)))) (q (q (q (w 0x10da086c50706f6 0x1dbe2078767832e 0x23d6c0ad0709 0x65412c47d3810a) (w 0x1fa620c867a8fbf 0x1bca3fec15b02c2 0x120a407c0dd01c2 0x151e23685470b86)) (q (w 0x1ea2241c1df0905 0x56c0d948118936 0xd421b481382ba 0x7e40fa87fa806b) (w 0xce019803483eb 0x95201ac2d10a49 0x126c25b41f9857a 0x205620784168ff7))) (q (q (w 0x145a40bc0550365 0xb4174481988f6 0x207600e81b29037 0x15262a485330369) (w 0x105a40dc1631035 0x96220bc46d08e2 0xd0c1fc4471817a 0x12843d4481f870e)) (q (w 0xabc246876c9043 0x208e01481d4855f 0x2096105820f0ad1 0x4c004800f0b45) (w 0x1dfc29247218e42 0x1bb2413c505055e 0x1a2c41348298efe 0x208a415c7430e7e))))) (q (q (q (q (w 0x128c3d448238ba6 0x1a2c1578823105b 0x20ac14187430e7e 0x14bc0d780e90a5a) (w 0x208e27786f68e7f 0x6ca415c5bb0369 0x103c0cb841d0f5e 0x20be0cb81b28f5f)) (q (w 0x113437b834d086d 0xd360cb84ef081e 0x8a411582c90af1 0xb2605e847104a6) (w 0x5bc0d881df0831 0x16d423882c9097a 0x17042de85630a8a 0x2dc184839a8593))) (q (q (w 0x12f613884f888e3 0x19b429688270e11 0xc12418c0550e0a 0x20ce1c283870686) (w 0x146241ac005013a 0x12c40ea85d30a12 0xd7c039821d0432 0x1c2426084f500de)) (q (w 0x2bc1c380270a5a 0x10c41a80e70b32 0x19b41ba8397072a 0xb2437b40278e0a) (w 0x113420784ef032e 0x1ea424b849b0e02 0x1c2436b87030cd6 0x1340d787cd0a5a)))) (q (q (q (w 0x1be02a86c50096 0x1bb43d482071019 0x14b43848219855e 0x1c1433686ff00de) (w 0x1c22037c83100aa 0x14b439b42af8a5a 0x174c24685188593 0x10c07344b183aa)) (q (w 0x20d4260c397072a 0x2418246f786ea 0x148426584448e0b 0x110a3e6c45d0936) (w 0x126c22085210996 0x17023e6c45d0f9a 0x20de12a88318ac6 0xb7229cc5390ab5))) (q (q (w 0x20e60da87a78f4e 0x10da41dc7cd0e01 0x103c27781971056 0x85441d882b889a) (w 0xe1c01280270bda 0x3841848599015e 0x1bfc1cb83950dee 0x12f43628375106a)) (q (w 0x9e2a580ec804b 0xed41de80250df1 0x9639f80e900de 0x1be23a84790a41) (w 0x1d9a059c1230165 0x274175412389de 0x11e620984d688eb 0x94a209c4770825)))))) (q (q (q (q (q (w 0xa643f74477816e 0x1cfe1be82ec8def 0x1d4a3dfc4a10f7d 0x148a3f7c48b07e2) (w 0x1bea41ec4a305a6 0x96012883f877a 0x210605685830491 0xc12421c2bd0dd9)) (q (w 0x66c12c4845868a 0x2f41628252908f 0x110c2208444817b 0x21261aa831a8883) (w 0x24175484b887e 0xe1c1f283d900ee 0x45a426c0430706 0xf9c1c5484f80f6))) (q (q (w 0x214e242851690a3 0x148242ac5a90701 0x121c25c48579096 0x216e06d839690b3) (w 0xe5a08dc33b0235 0x14bc34f433b86fa 0x217e3c3843890bb 0x61624481850851)) (q (w 0x13da214c4110851 0xf9c28f486188c6 0x2196267852490c7 0x219e0ae815f04a9) (w 0x1b5c1d983850db5 0x21ae20386e290d3 0x1b8c2cf802b1099 0x1b5c1dc83bd0db6)))) (q (q (q (w 0xcc437786670c0e 0xe5c1ca82df0792 0x21a4435484d8796 0x21341cb80f301e2) (w 0xe5c03d83c90796 0xac1c2484d8796 0xee436b402b8706 0x54420348698db6)) (q (w 0x213642684f890db 0x93c12482311035 0x1b7c1d786d690df 0x1b7c1d386d690e3) (w 0x4aa43ac84d10e7 0x191431485eb042a 0x4f40a6815102aa 0x9fc20386ad0d2a))) (q (q (w 0x21d427c86e304fa 0x21c430386df0792 0x101a426c6c1109a 0x128c2904875829a) (w 0xa3c0f881d510ef 0x1bbc333851b0a2e 0x1bd443cc3c9079a 0x21f61b3840890f7)) (q (w 0x21ea43fc52b0de1 0x213642686f10a56 0x1d5243dc49b0a41 0x14bc371488186ea) (w 0x221629586f49107 0x221e0a8814d0221 0xa3c29587610de9 0x22260a8814d0226))))) (q (q (q (q (w 0x10241b0835b0011 0x213444188890dde 0xd841ad80129117 0x222c16f86ef0812) (w 0x222642688831112 0x1b5a445c4a10a4d 0xf9c446c6db076e 0xb7a447c52b0dea)) (q (w 0xd6c448c0130012 0x220c44788889127 0x102c1a9813a9113 0x225e04a823c912b) (w 0x1d9e17382e30ecd 0x1472449c3611125 0xf0436b451d87ea 0x226e14986ec9133))) (q (q (w 0x2264303489d822a 0x74440648899112 0x199c08a8111039a 0x20f408b41d18dde) (w 0xfd428d828f0f6a 0x1bbc333850503a2 0x227e1d986d69133 0x1b6a41ec5051079)) (q (w 0x22664268899113e 0x101a43ac8750c0d 0x45c08a814b07de 0xfbc3b04117851e) (w 0x1b8c0e88117113f 0x16e208bc84d1132 0xd543d441d18a86 0x13d422e84789133)))) (q (q (q (w 0x1fc3778519090a 0x15bc11e447980fa 0x141423c45198b9a 0x3ec09886ec88f3) (w 0x8f2450c07b00f2 0xb9427280950b4e 0x108418245a785c2 0x1b6c27a83f1070e)) (q (w 0x135c28b83d10b4e 0xad411181f10a0a 0x18a4450827d0d5a 0x1fc03c80050212) (w 0x1f6147829900fa 0x14fc1c983fd10d5 0x1ab411186650b02 0x31c158811f0242))) (q (q (w 0x13c403e86450226 0x1f614782e505c6 0x1b7c084c07b0675 0x1b8a03ec47900fa) (w 0xe9436d88010756 0x1fc03c81090dbe 0x1b0408b807d0c0e 0x1e644486f1109a)) (q (w 0x1f61c28343070d 0x1b8a03fc81f0709 0x1e603c86f50a5a 0x1d9a084c3130729) (w 0x149208bc4ef08a2 0x13d2090c2970526 0x125c21942978892 0xb9637788928563)))))))) (q (q (q (q (q (q (q (w 0xe4e0e68293100d 0x102c3c981510226 0x1e4426866705ca 0x108622d84f487fb) (w 0x1bc222dc3e50715 0xfa4015447989ea 0xe5c03d82df022a 0x11a434a42df86ea)) (q (w 0x48416f88688a7f 0x118c27a412190e2 0xff4090860685bf 0x102a03cc84d00f2) (w 0xd9c3228121829e 0x8542b185eb017a 0x1d9c0cb882b0b82 0xff6373844905c6))) (q (q (w 0x118c1fe845d0dd5 0x169e36086d700aa 0x10e1ca8043072d 0xed436d85eb86ea) (w 0x14fc03c85a70dc6 0x2d41f684068a7f 0x221c07f80f904fa 0x1b5c00783b30dc6)) (q (w 0xe6c1bd803d062a 0xc00586ef0086 0x181c2f586db01b2 0xe6a05ac0790a7e) (w 0x2d427a453f862a 0x104424d8442816b 0x13bc3e686ea8b4f 0x101a05ac6c1016a)))) (q (q (q (w 0x101a098c5250262 0x11a427b414b8296 0x1012322c27b0c53 0x11a427a4767895e) (w 0x221c068813a903f 0xebc303484d8016 0x1c4149884d10d3 0xfa40078111022a)) (q (w 0xf241d086db07ca 0x446371800b0dde 0x43a426c3af10e9 0x21a433381510726) (w 0x2c088884d080e 0x1e436b86df0dc6 0x2d44394111816a 0x137c11e40b58222))) (q (q (w 0xf3408a41118446 0x2843b943938a12 0x133428d43cd86ea 0x21a629786f0909b) (w 0x21e408a486b816a 0xf9c1c9851b051e 0x21ac37180790016 0xe4c1d186da8727)) (q (w 0x1ed21c9c0b50de2 0x199c282876110ee 0x1b8c1c983ef0dde 0x2c44e439390d6) (w 0x1b6c1e583968db7 0x2c44d810f01c2 0xf2e266804281c3 0x101c36dc11f0a35))))) (q (q (q (q (w 0x1b7c07083cb07de 0x1e443586e30726 0x1e605a86f1110a 0x224205ac00f05c9) (w 0x1bbc05a40e1801e 0x1bbc07040b586b6 0xb9610084b481c3 0x49a1c9c0d90a7d)) (q (w 0xf3a093c15107de 0x21ae1bb853f8a16 0x2d2438c3610809 0x1e4202836110d6) (w 0x13e203cc88d111e 0x45c37540b584fa 0x11e2435c45d0dae 0x15436b447980f2))) (q (q (w 0x13d4277846307fa 0x9ec13e86950c0e 0x45c3c487b887fb 0x11a436b86e70d2a) (w 0xff4356847908c6 0x1f3437582e705c2 0x13e436080790de2 0x10a03cc0790de2)) (q (w 0x9fc27c411786f6 0x11e6150823a87fb 0x1ab2375c5050ef9 0x16f42da87b9016a) (w 0xb9c36b86c110d6 0x118c37384690d2a 0x181a170c4f505c2 0x1b8c36b82e1077a)))) (q (q (q (w 0x1e444142e180f2 0x11aa03cc2e10de2 0xc6c1ca42e1835e 0x11ae053859e85cf) (w 0x1f62356c37b072d 0x21943b446c181b6 0x9dc43446e785a2 0x13e4378476980f2)) (q (w 0x13e23b4c7690a5e 0x219603c878984ee 0x21fa434c215036d 0x124c28b486b90ca) (w 0x1dfc1aa80e107d6 0x1bbc33386ed0f52 0x1bd41bd84cd00f2 0xe6c3b486e310d6))) (q (q (w 0x36c1cb807901b6 0xeb436b40e180f2 0x38436f88650de2 0x199e1f3838281c3) (w 0x92a371c3e70ea5 0xe8438b46ef814e 0x1efa3b4c7090e4a 0x166a3dfc32906b6)) (q (w 0x1c4c00780090026 0x264051859a8e27 0xe5c18b873e90cb 0x2b4125473f8736) (w 0x16c2435c22d04e2 0x1864004800f0026 0xf6c1bd878e8c33 0x45614981148f1f)))))) (q (q (q (q (q (w 0x1f12149c4cd0a49 0xa340ea47c58efe 0x21ce28d851703e2 0x4da2edc5db0479) (w 0x36c1cd4875822a 0x3243ef817a90ef 0x15a42b380010aaa 0x56c0af84788193)) (q (w 0x15560c1867a88f3 0x10da23cc4df08f1 0x5840ae84ed0616 0x21e629586888fbf) (w 0x5840ad82f50839 0x220e297868890ff 0x221604c80a30b0d 0x1a32443c0090b0d))) (q (q (w 0x1a0c0ac852b104e 0x1db2413c4bd0d12 0xaa400788898916 0x1b743d4811706aa) (w 0x223641386830736 0x2232447c4f90d11 0x1a0c0ac80d90432 0xd541be8886911b)) (q (w 0x221e341839b072e 0x161c20583510011 0xf6c44380cf01e6 0x1bb4103887307d6) (w 0x1a0c0ac85050f52 0x115e22b866a8b0f 0x19622c3c88d0b0d 0xf9c235488788ae)))) (q (q (q (w 0x60c2428428911b 0x114c227867b0cfe 0x219a214c66b0892 0xedc335444f9086) (w 0x161c447888d0cde 0x31c3ac863a88a7 0xe8c3374587816e 0x114c33981590fda)) (q (w 0x3ea3acc4f90d12 0x18ec02b814d110a 0x198405b80c70b0e 0x106c2aa4587904e) (w 0x1354178847b0dde 0xf9c40088510e9e 0x16d41d1866f014e 0x57c0ae82590afa))) (q (q (w 0x1984278816102b6 0x161c27c8689104e 0x106e22986730eb2 0x106c27c84290d11) (w 0x13e4344841b110e 0x18ec3c2866e8837 0x156c3a387c10746 0xd9c205442982ba)) (q (w 0x8542f1855582aa 0x196422b84290e96 0x106c13e82790d12 0x209c33084530ce6) (w 0x17f41e0866a8837 0xa5c34444298836 0x15433544538852 0x124425d87e888af))))) (q (q (q (q (w 0xaf43b6886708f6 0x20f437685d3101a 0x1a0c0ac80bd0c76 0x1d1c2ae85b502c2) (w 0x19ac02a81b30ab6 0x17f40ad815d08a6 0x106e41386610836 0x1962229c0c104b1)) (q (w 0x10a4344841b0c8a 0x10a622b81b28837 0x30412c857f0a66 0x19640ad815f02ba) (w 0x13c427a84490c8a 0x19aa248c8270cc2 0x12ee22e867f0fbe 0x124624880b50bf9))) (q (q (w 0x9f42fe84630049 0x196427a849109f2 0x161e20d86770c8a 0x19da141c1af0505) (w 0x1a2420d85e38a5e 0x1f3433f441b8b0e 0x209c33084ef0b0f 0x96423884368c8b)) (q (w 0x57c0ae87470f0e 0x156c214475982c2 0x19fc27a84490eb2 0x19840ad815d0f9a) (w 0x9ec32c8645104e 0x149a214c27d0bfa 0x10a427c4645892e 0x12ee22484ba8853)))) (q (q (q (w 0x13d422484571025 0x10a4248867288af 0x57c0ae84528853 0x126c21d867e8923) (w 0x10a443c443b892e 0x11e220dc41b0d1a 0x10a620d865d0eee 0x1d660ad815d102d)) (q (w 0x1a2413a84570cb1 0x9d6214855d0a56 0x57413a84530cc1 0x9d6214857d02be) (w 0x1e4c27a84ab0a4d 0x14b429586770d12 0x115e25d84f488a7 0xaf413a84530bf9))) (q (q (w 0x964063863b10ce 0x574214857d0cc2 0x9dc43c445382be 0x9d613a85fd08a6) (w 0x19ac3ef87e50cfd 0x1a2413a84290b7a 0x9d427b44298a56 0x10a4224852b0d12)) (q (w 0x10a624d844084eb 0x1a22220c2990f01 0x21fc33d44538746 0xb5c11d44bb8cd6) (w 0x15142a188670e96 0xfbc28d44f78ac6 0x25414c86210f03 0x56c0af823f0476))))))) (q (q (q (q (q (q (w 0x1f7e20d865d09ca 0x15bc3a3880b0f65 0x1e2433085050fbe 0xe7c1d286770bfa) (w 0x114c20d865d02ba 0xe22229c2750d1a 0x18841fa851d099a 0x1f6e04187da8a3b)) (q (w 0x1dd23f2c5430b81 0x19ac33f87590b76 0x57416f867b08ba 0x1e242fe84f50892) (w 0x11ec178851c8fd3 0x1074041808b0532 0x16d411f823b0ffa 0x1dd42e085bd0a86))) (q (q (w 0x19ac33d867f09c6 0x57c0ae846708c2 0x106c32e816102b6 0x9d434684530cde) (w 0x1962230c4f50892 0x1e242fe84610fd2 0x11841fe85fc88cf 0x56c0af84f688c3)) (q (w 0x1984224841b0cba 0x118432c84f508ce 0x11842e0845688c3 0x115e20d865d09c6) (w 0x115e22b82df0cf5 0x19da230c3f50a35 0x9d4346852f0f0a 0x115c34484530cde)))) (q (q (q (w 0x57412c80c70c76 0x2002233c5fd02be 0x178c27bc3e7109a 0x1dc411d80830532) (w 0x57c233857d0eee 0x1a34229866f02b6 0x115c34484d904ea 0x220a233c41b0cba)) (q (w 0xa7c310451d88ae 0x197414c84f70142 0x7c441444f78836 0x1a0c0ac87610ea6) (w 0x147433b863b87ce 0x114c33782750d1a 0x1982233c4670cc2 0x15bc3a384910c76))) (q (q (w 0xf9c3b082990476 0x114c337815b02be 0x1a2426c82750d1a 0x119c20d865d08ae) (w 0x9d428e867684eb 0x1a24276858684eb 0x10a213ac27509d2 0x115443f442988ba)) (q (w 0x112423184ba88a7 0x13942ba85b709ea 0x1d2a22bc41b0cba 0x158c2a287b305ae) (w 0x19fc22984ef0b72 0x1174330867b0cd6 0x13d413b844908c6 0x8ec2b085fd09f2))))) (q (q (q (q (w 0x56c0af815d08ae 0x197440f865909ca 0x13bc33042d78836 0x17f418f8277086e) (w 0x16dc0d98759083a 0x15bc2ba87870a66 0x138c0b0815b02ba 0x1882229c41b0cba)) (q (w 0x1a3414f80830ee6 0x114c23c823b047e 0x19ec335867f09c6 0x13d4224846308ba) (w 0x19740ad815f09f2 0xb5c33783750836 0x196216bc2750ce6 0x1a5a16bc2d7103e))) (q (q (w 0x13ac12c44538106 0x57405b80db0cc2 0x1a2413a867302be 0x18ec337445785ae) (w 0x1f7c266839688cf 0x9d433984f70cde 0x1a2426c815b0476 0x57c20d865d05ae)) (q (w 0x139c408867e88f3 0x10ea248c2d70d12 0x15bc18485210f0e 0x19dc28284790736) (w 0x5840ae84910a5e 0xb5c34482750ce6 0x10ee16b888282c3 0x141c310884f024d)))) (q (q (q (w 0x19bc3ef80950a12 0xa6421d867709ee 0x1ddc11f823b0106 0x58406a84570afa) (w 0x9d4339815b02be 0x197416b868909b2 0x118433741278836 0x57c11d85610532)) (q (w 0xb5c34484d902b6 0x19da0afc41b0cba 0x1a241df83bb08ce 0x123428f416185ae) (w 0xb3c3bf87b504eb 0x1a0c0ac83ef0dda 0x56616b86890bc6 0x1414227876502bd))) (q (q (w 0x17f40ac866109d6 0x56616b8689024e 0xaf42b581610cc1 0x1884045815d0dda) (w 0x1a2409385fd02b2 0x56c20d865d05ae 0x5661ba8800824f 0x21e2093c1270d19)) (q (w 0x181a093c12705ae 0x29c43240e181c2 0x5761ef832c82b7 0x107a0afc4f10cc9) (w 0x504095416189c6 0xb5e28286868257 0x173a196c3330f7d 0x11343d7433389c6)))))) (q (q (q (q (q (w 0x107e22688228837 0x2ca21dc3791069 0x1072059c0030016 0x113e207817309c6) (w 0x115e09380890fa5 0x119e02887ab0c15 0xa1c03a80330af1 0x6c411f823b03ee)) (q (w 0x15142a187b304b2 0x65c27782230ac6 0x76c11d41f7824e 0x15142a181f70362) (w 0x6c20edc1970446 0x11340fa81fd0a72 0x7d620f819709de 0x7c01980750001))) (q (q (w 0x1d1c11f841d04b2 0x15742ad87770b6a 0x94403c822309c6 0x11340b984ef081e) (w 0x8fa03ac127032e 0x88c2a181db0032 0x13220edc25100f2 0x417e84ff06da)) (q (w 0x6c18f83390906 0x16e420e84190d86 0x6cc0d8803103b6 0x71c2c285c300ea) (w 0x94403c84e30ad2 0x65c2268437069a 0x88c0fa840f09de 0x49c20f846f02e6)))) (q (q (q (w 0x140c1b984c880eb 0xbf437284c883eb 0x15ec2a3856d0a02 0x13720fbc1270672) (w 0x7d4264809106d6 0x77c03a81f70a06 0x107420c831f0672 0x1e427181db0b72)) (q (w 0x107c237834d04a2 0x10dc0d980310362 0x103c2778197089a 0x12c0d94031824e) (w 0xd1428f404b8332 0x8fc0e8841c8363 0x109418241db89c6 0x1ce2016c07d005a))) (q (q (w 0x10ca0efc4e909da 0x7de20781f58616 0x13c43ba883104b1 0xc7e0578474850f) (w 0xce6067809901f5 0xdae27484eb0d91 0xdac36984f10e45 0xe401e839a86d7)) (q (w 0xd8c1ae8008807b 0x1ae093806a86db 0x1ba21b9c1270fc5 0x49c0484425824e) (w 0x10ce093853c8123 0x2237c1270a6d 0x49c2b44001824e 0x1b6093806c88eb))))) (q (q (q (q (w 0x159a23cc1270aa1 0x49c0e34483824e 0x12460938540838f 0x176a25dc1271049) (w 0x49c06444c9824e 0x49e00084748193 0x136638d81730d39 0x5ee0bd80010aad)) (q (w 0x67624185590339 0x4c004800f0b95 0x10cc19344dd8e56 0x964262843489cf) (w 0x37c1cb44358f0e 0xd0c0d844e986fa 0x13ae0b9823e8363 0x13de34d83b90d31))) (q (q (w 0x140e1e083b90e29 0x8ec11e801d02f5 0xd3c24d831a803b 0x28c137818682f7) (w 0x14263bf8528830f 0x1476272829f112d 0x1abc37d83b70e15 0x14e622c84448a6f)) (q (w 0x40229ec173036d 0x1eca2a0c0ff00ee 0xdd41734547832e 0x29408045518bd6) (w 0x6dc2b8823a8aaf 0x156627181730446 0xe5a2b0c3750ccd 0x78c20c45678f16)))) (q (q (q (w 0x27c15c41e183c2 0x10920f1c2470496 0x113a2b4c225044e 0x3541cd456b85ea) (w 0x126423c85c88adb 0x15e6022831a88f3 0x8ea2bdc7650475 0xc6a2c2c17309c6)) (q (w 0x138c2bd40418082 0x161e111857b82e6 0x8ea216c16b0859 0x8a412a45c9844a) (w 0x71e0e385c28b9f 0x10722e1c425086d 0x11ba2edc17505f6 0x149a0cac483032a))) (q (q (w 0x8e22f1c49b05a2 0x8e22fec173053e 0x207214ec29d02ee 0x54c43e40198032) (w 0x169e22c85a68c0f 0x120a14dc29b0b91 0x1732241c2c1058e 0x14e2144c2550512)) (q (w 0x10e229cc4110936 0x1bc0ea45c9832e 0x173603787b483ab 0x12522c1c06f0b05) (w 0x1bc3bf449580de 0x174e03785d28c43 0x1d1231dc06f1019 0x1bc132465980de))))))))) (q (q (q (q (q (q (q (q (w 0x26037800884cb 0x4a007c06f001d 0x1bc10c401380de 0x12c603784b08433) (w 0x210232ec06f0e09 0x1bc439466180de 0x19ae03787c48ccb 0x14221b6c06f06d9)) (q (w 0x8a4144406f80de 0x142606585a08513 0x11d2337c0090029 0x4c2d044758586) (w 0x4c00785ae8ce7 0xb4c31d46778012 0x4c007866e8c77 0x19ee06986e68cdf))) (q (q (w 0x19fe00480130b25 0x1b72341c40f0831 0x21d409d4687845e 0x19ca038c0d100e2) (w 0x1662339c009001e 0x1a2600780090026 0x92a346c3db07d6 0x180a34bc16702c6)) (q (w 0x23604685f9012a 0x1cba357c5cd0a3d 0x88c0af46c38a56 0x1b9e1aa85208dcb) (w 0x12a625484a30d5d 0x1bb21e1c4ff0785 0x3c33f44ff8c42 0x34c0a680fa8cff)))) (q (q (q (w 0x196630486588d5f 0x1112033c0670249 0xf742ee4125893e 0x27c2c1824e893f) (w 0x1ba63c3875a8b07 0xe8c382c3a10e0d 0x127e1f6849e8e57 0x19ba3a2c52d0d6d)) (q (w 0x14223a5c3db07d6 0x1fac175450981a2 0x6b60ff81ac8eb3 0x42a0e3c1c70901) (w 0xd6c2ee410b859a 0x11be2378482859b 0x1b3a240c3610819 0x139a241c4ed09e2))) (q (q (w 0x11d2187c311061e 0x1e243674475857e 0x15143c3803089cf 0x5cc20c85b90b66) (w 0xa223b8c223081e 0x110419942898e8e 0x13b40fa43338472 0x11060b9873483eb)) (q (w 0x17fc159c2b309fd 0x1134341408d811a 0x1234253866a89ff 0x1db425387a88cd7) (w 0x139e27386148d07 0x10623b6c2ab0db9 0x54420647739032 0x1e240a586dc8eff))))) (q (q (q (q (w 0x14143c082ab07de 0xad614682b48557 0x17340ea84930a3d 0x1736111851c8927) (w 0x113a0c3c22d030d 0x13b40fb444f889a 0x15ae22a856a83ef 0x17222a3c4ef0a8d)) (q (w 0x13842ed45c989de 0x1a1e11686868bb7 0xc3a038c00b00e1 0x11343b842e385c6) (w 0xc60b98030861f 0x322036c13f00d9 0x112c0fb40c989e2 0x1c6198807083ef))) (q (q (w 0x182a187c4e3061d 0x1b1236ec3a50742 0xd4434647718f12 0x5343c987a9080e) (w 0x15bc3a3815f0c92 0x1ac40b98223047e 0x138436e87710d32 0xaf42a3415f8742)) (q (w 0x14742b787470a4a 0xaac210862b0e02 0x1a6435886ff0446 0x182c3c486c50a0a) (w 0xe941d086fd02be 0x1d942a3415f873e 0x1e1c2998030847f 0x94c1c884368557)))) (q (q (q (w 0x1a36276857d0b7a 0x57e0af80b50db9 0x57c36ec3fd0db9 0x1d96310880682bf) (w 0x8543b8c5550be9 0x57e0af87048f03 0xe7e1cf83a10df9 0x1962014c2a90051)) (q (w 0x9bc11681870f86 0x208426e41878d16 0x18ac04a86b08553 0x13e404682808cb3) (w 0x12bc3bf408d913e 0x14141f78517011a 0xe941cf865909ea 0x182a046c15f0742))) (q (q (w 0xe941d0808d016a 0xe8c38286dd0e0a 0x57e29786b6811b 0x5cc3bb85b50665) (w 0x8e40bc84c88667 0x18aa14ec4e3053a 0xa6414f851b07ea 0x118623085f88747)) (q (w 0x13261ed83eb0e25 0x1b761ef83f10bb9 0x13aa3bfc20103a9 0xa7c23044eb89c6) (w 0xec43ff44618532 0x3c00982e88f0b 0x1e2e18182ff066e 0x197400982ed0711)))))) (q (q (q (q (q (w 0x197619b800f0012 0x88c0b9816d0191 0x1de2064c25100f2 0x2942e5416d8566) (w 0x20c2ea47ab8136 0x8e22eac3330bae 0x199a3d7c5d70fb6 0x15c411c47b5860a)) (q (w 0x1efe11185848ae3 0x1c1a2bdc57b0ea1 0x1f161d48751874e 0x14cc34682db0b55) (w 0x103c0cb85750eee 0x112423186ff0b0a 0x141427a877b0746 0x1e24362822309f2))) (q (q (w 0x20443e287010c16 0xe8e1d383a90756 0x1ac2346c8210db9 0x1f1430586dd816a) (w 0xe8e1d583a70746 0x16fc27580930061 0x15f42bf87770a66 0x1a34332477b8446)) (q (w 0x1a36167868b0a0a 0x123624681e90969 0x1f160e481cd05a9 0xb4e28282d30cc9) (w 0x15142a1801909d5 0x5cc18784ff0b72 0x65c11184e3089a 0x6437b85848033)))) (q (q (q (w 0xb642c2430f8446 0x88c2b185430a8e 0x1dd42dd87ca85b3 0x5a421486808a8b) (w 0xd161a2838a8853 0x5822ddc831083d 0x133423d838905e2 0xe261d686fc82c3)) (q (w 0x161426684c50ee5 0x5cc2da83e70baa 0x218c0b0851a8bab 0xccc04185d50532) (w 0xe0a0b0c5b507ce 0x74411c4333899a 0x138c3bb816083a3 0x17560cb877482c3))) (q (q (w 0x11540ba82f70839 0xf7c1f884dc883b 0xec41d6860a87e3 0x1d3c245865c8763) (w 0x1fbc344465d82ba 0x1ed237bc3ad02ba 0x1bda3b9c3e70056 0x5742ee46f79042)) (q (w 0x208437b87b58fde 0x191615e86448def 0x17523e5c0770161 0x1ca416cc2d90b82) (w 0x1bdc05a87cd0d6e 0x1bdc1fe83a30d3e 0x1f6e1d786108fa7 0x1f6a3e9c3a30fa6))))) (q (q (q (q (w 0x1bdc3e986cb0f12 0xe8c37e83a30e4e 0x1dca1d1c6f705be 0x133433347d3899a) (w 0x2bc431851b108a 0x8540954667848a 0x3d4410865c8fb7 0xf9c12882810f06)) (q (w 0x198c23947df89f2 0x13e43c1878901ea 0x1f8e2ff84728cc7 0x8e2335c66b0dc5) (w 0x16e4266854308c2 0x11ec24584ff0ee6 0x113a230c17309c6 0xe0c2ba82f10b6e))) (q (q (w 0xa64266829d0dc7 0x20c23088630a2e 0x1dd40c981990fc6 0x185c30581610b7a) (w 0x1e8427386630c02 0x13e41f387cd0fbe 0x58607086f70746 0x197214ec65b0cd5)) (q (w 0x1d9a230c3e7067a 0x1b8c11c44e787ce 0x218c28b8299099a 0x5cc230808309ce) (w 0xa041f384f5053a 0x1c0214ec4f901d2 0xa763e6829d075e 0x13d414e865f0cd5)))) (q (q (q (w 0x13e40b080e90502 0x199a0b0c6f70746 0x58414ec46107ce 0x58637b83a309f2) (w 0x19442f987db0c65 0x5340aa81510d9a 0x184a230c7830f12 0x1bfc35c8461075e)) (q (w 0x58435084f9053a 0x13d423486f70746 0x58637b82df0dee 0x58214ec33705d9) (w 0x1c320b0c6f7052e 0x2340b086f9074e 0xe8e111857a852f 0x1ea437684a30cc9))) (q (q (w 0x141441084c908c3 0xa5c04681610ce2 0xa5e16283a282c3 0xe2211fc23f061d) (w 0x14c43443898752 0xcce199851a8747 0x17b21d4c49703ed 0xb4c14944c9842a)) (q (w 0x139e3a8872c85a7 0xe522bdc8490729 0xbd420b465d86ea 0x127624e8802882f) (w 0x8ea0c8c1910329 0x88c2b185430192 0xa3c08f810e8193 0x146c03dc12f00f6))))))) (q (q (q (q (q (q (w 0x145c25784f4823f 0x4c2097c50707b6 0xb4a098c50707b6 0x4c43c783cf0cea) (w 0x4c61ed81610a0e 0x43c1cd800b0635 0x21ec28d828f00f6 0x101c0a881310f1e)) (q (w 0x14dc1ed85070662 0x1b6c3c7400b86fe 0x1ee1ed8507080e 0x23433a84a90f51) (w 0x4c4203815700f6 0xf6c20283670016 0xeec1db860a8017 0x141c08f86ac80f7))) (q (q (w 0x47e3c783db080e 0x101408f812f0e45 0x2e005808d07b6 0x472097c1610e15) (w 0xddc40083cf051e 0x146c09783db0a0e 0xf6c2038507023e 0x135a005c00b0262)) (q (w 0x1ad208fc16702d2 0x1c1a097c6b3011a 0x5a61dd81318a06 0x5a20cac43d0825) (w 0xd5425a416986fe 0x1c8404687128477 0xd3c007831a851f 0xeee00180e685a7)))) (q (q (q (w 0xf3e25283130885 0x14e215dc3bf0575 0xe0a022c5a7008a 0x4521dfc78b07ca) (w 0x456203879707d2 0xe5221ec0ad0b3d 0xbb41ca444389aa 0x212c1ca44a985d6)) (q (w 0x6da283c4f5095f 0x14de10a80530f4e 0x1ad2331c7cd0e21 0x72c0f1466582c2) (w 0x72e0e9816302ce 0x1ea40f1c84b0735 0x19f2333c4f501aa 0xb1411f867188c6))) (q (q (w 0x141427a86670c8e 0x9f400a827f0b26 0x1c27c82770b5a 0x191e2148011001a) (w 0x15f43bb85850ce1 0x199e15082230fae 0x1d5426681e30a41 0xe34333863d0eae)) (q (w 0x9f400a827f0b26 0x3400382770b5a 0x191c34784f50022 0x16b4214819709de) (w 0x13e413f82770b26 0x78e00680070022 0x18f62a388310ba9 0x92c0e5808d02b5))))) (q (q (q (q (w 0x58c006816704fa 0x3220adc1e30cea 0x1704062804f0542 0x151434782c3057e) (w 0x58431e85d5050e 0x16b411181970b32 0x13e413f82770b26 0x138c0f186750d0a)) (q (w 0x1c006815b002a 0x5634584290022 0x1a2c00a82df0cf9 0xdd408f40158bfe) (w 0x316295868e809f 0x141402740c982c2 0x126c3d480c4809f 0x32400a40c58d02))) (q (q (w 0x14ac027868e8193 0xc6c26686e6823f 0x10c4006839b072e 0x1c2d180db018a) (w 0x1a3a062c011001a 0x101a0adc52b0dda 0x19e40a6816387d6 0xb54295852f0d1e)) (q (w 0x32406281d3039e 0x540ad85ff002a 0x2c4108336818b 0x14ac297868f0cf2) (w 0xc6a00ac015018a 0xaac2ba40c5869e 0x101a064c2230ade 0xfa421e415b87b2)))) (q (q (q (w 0x72e1f4838282cf 0x1c20e7c1e703d5 0x29c1244071829a 0x78e189849c83a7) (w 0x96a016c02d070d 0xf9416941e7832e 0x7ae203840b07b2 0x1202124c055105d)) (q (w 0xf841c2425b87ca 0x113c0cb878c8557 0x322161c44d081e 0x88c2c282c305ee) (w 0x10fc1cd433789de 0xf86292852104be 0x212c214c25f0a4d 0x13341e58397072a))) (q (q (w 0x149a1f0c4f907c2 0xf2c1cb825f0a0e 0x1ac221ec4f9099a 0x97c3ec86b30772) (w 0x13e43d0843d0a4a 0x14ac35f443d84a2 0xca419883f8887f 0x116e17f845a87f3)) (q (w 0x11440cb885f0b11 0x120c16e84970616 0x202c29086b50d76 0x854179875510f6) (w 0x13e413b87a1028e 0xf1c1e283dd0c4a 0x19bc2f386b10d7e 0xd841ad83670e96)))))) (q (q (q (q (q (w 0x101c1fe869101d2 0xe52179c793029a 0xd3c1a883c58e92 0x20ac3c486aa878f) (w 0x1aec36c86b100a6 0x1a4416f86b908ba 0x179c10a84f507fa 0x11761fe86910aaa)) (q (w 0x156c1cd874708ed 0x20ac0da84778612 0x1124358819700a6 0x1ad43e684f50d76) (w 0x1e8410a82c508ba 0x1a4432085e709f2 0x3a41fe82f30aaa 0x1a0a179c2df0d72))) (q (q (w 0x22041e687c5056a 0x1afc27c84f504ee 0x1206234828088bb 0x1174241c4f909ea) (w 0x135c0ca839888bb 0x141422e825d04be 0xdd435f84f909ea 0x199435f86ed05be)) (q (w 0x81c0ea41958d7e 0x13d421e848084bb 0x4bc21ec2f309f2 0x1e72097c6bf032a) (w 0x4be09786b7032a 0x6d20cac7cb1065 0xf2c257445d842a 0x7c412e4481899a)))) (q (q (q (w 0x97614684b9096e 0x64224ec0e30fb1 0x45c18d42298452 0x38c1ce44af8fce) (w 0x169c0228318873b 0x141e06a86ac8633 0x78a019c033108d 0xc5c1cc41e388b2)) (q (w 0x164e0528804862f 0xbaa2d3c2151055 0x19742f587d900ee 0x1186282846080ef) (w 0xdd401580770b3d 0x57e0af86bc8b3f 0x18720bdc17b0809 0x1dfa2f3c6a904fe))) (q (q (w 0x18ba0f4c28d03d2 0xbf22ffc60f0116 0x2ec23742fd8036 0xdec3db40bb8172) (w 0xec41e086fa86f7 0x187a1d8c7850e46 0x1f0c132446f8286 0x234307461f845a)) (q (w 0x23439146258c1a 0x294197463d8e2a 0xf9433f46418136 0x8cc24a464787b2) (w 0x541e0866c892b 0xf641f285dc8ccb 0xfc61f383f08ccf 0xec2273c38909cd))))) (q (q (q (q (w 0x138420b43b181d2 0x124e1fb8492882f 0x972161c4ef0585 0x88c018425d83d2) (w 0x92622882488063 0xca30fc6970c3d 0x142c43d403389de 0x14d40ff84448cdb)) (q (w 0x7243fb41ff8996 0x11161db86fc8393 0x14d606780d90b95 0x52a337c3af0df9) (w 0xf74436414b87d2 0xf641f286888ce3 0x1a061e384048cfb 0x2dc06981e70da9))) (q (q (w 0x142c1a0867281a7 0x22543c98525080e 0x1cea341c14d057a 0xd441a78547088e) (w 0x142c27c86730bce 0x1da2223c0e90996 0x14841a8867307b2 0x1e4c2038341088e)) (q (w 0x1ecc0c7838d029a 0x4ba1a8c4f10d06 0x1402f4447816a 0x190409b80f9022a) (w 0xd4c1ae889500e2 0x56c20383410ce6 0x13e413f868f029a 0x1c61ad867280bf)))) (q (q (q (w 0x1c9208ac34107b2 0x18e43ec85f70fb6 0x101c0a880f302aa 0x1e2436a8657022a) (w 0x9f435f80e90bce 0x944241411589f2 0x102a09bc0e9046e 0x13e40798115822a)) (q (w 0xd763ec888106a7 0x94c08181dd0321 0x90c08c854f0ae6 0x17440a082850e8e) (w 0x5cc16a856f0aee 0x1bd43a085e70a3a 0x195c272822304a2 0x64615e8639012a))) (q (q (w 0x5c0c8884b09f5 0xb7c19a82070e6e 0x2dc06785210a4a 0x1ab43f381170a16) (w 0xf1c33985070ce2 0x101c20583d10682 0x18741ae87170d1e 0x8541fe86a88323)) (q (w 0x14743bb858b05ba 0x195c2fb85d1058a 0x5440a681550c72 0xd7438b8191027a) (w 0x15da0c8c2230c3a 0x1f1415c4027804e 0x1434205824d0266 0x149c01683c7099e)))))))) (q (q (q (q (q (q (q (w 0x212c18f86730a42 0x17ac0b383e507b2 0xdd42cf865d0fb2 0x59e27a812f0d1e) (w 0x1c5c0eec3b90e11 0x59e1288167050b 0x45c285817b0a41 0x10141e386730fce)) (q (w 0x2cc202836102f7 0x4bc13d818b049a 0xb5409b8003051a 0x97c36a80e70f8a) (w 0xb7c30e82070266 0xdf43a480f30a4a 0xe5422184f9099a 0xa12059c65d0736))) (q (q (w 0x148427a884b0bd6 0x1e2436a418b8166 0x64630e84470322 0x4dc0b3418b8316) (w 0xf8436a8191026f 0x62c1e584f50636 0x642059c3290166 0x59e1f4871703ba)) (q (w 0x62e3ec86ad07f5 0x77629284810a4d 0x81e27a84f904be 0x62c10381370da9) (w 0x4de0bd819102ce 0x59e20383410815 0x1aa2059c1370166 0x1f540954137903e)))) (q (q (q (w 0x14f20bdc63902aa 0x34c1a8418b88aa 0x13c409b86e50cae 0x52c02f40d3888e) (w 0xe84384405f8f26 0x81e02f87170323 0xc0c1c384970e91 0xe8418587170872)) (q (w 0x13d438480f10892 0x5c018873709f2 0x81c06880cb0b42 0x4dc0cb844709e2) (w 0x34c2bf85bf0a66 0x2cc0c88724802f 0x14c2ac873681a7 0x1cec2fb8421042a))) (q (q (w 0x174400b836d0e12 0x32c0ad814b0b42 0x3cc224879301a2 0x13e427a83530daa) (w 0x4dc06987170f12 0x5e0598725088e 0x32e00b805f0229 0x195c065815102f5)) (q (w 0x4dc3c4805f0daa 0x5c0598725088e 0x5c0698716802f 0x17e2618854802f) (w 0xc2059c0b30e49 0x15f43bb84eb011e 0x9642bf85bf0a66 0x32e1f48406811f))))) (q (q (q (q (w 0x187438483af0165 0xedc3844017802e 0x3460a681008167 0x18a2069c50b0a49) (w 0xeb4384411584f2 0x8a08ac1150e86 0x8e284859309aa 0x4de06c80cf0b41)) (q (w 0x96c0ad80710f25 0xf643ae4071829a 0xcfc202417b86ee 0x81e1f280a70716) (w 0x5ec103833d0ce5 0x80410f42858e5e 0x12dc21181aa843f 0x1f141c3821f096a))) (q (q (w 0x12842aa85270e92 0x9e4038821f86b6 0x81c33980a704de 0x87a038c72f02f6) (w 0x81c33980a704a2 0x1fd210fc12902f6 0x187c11680d703da 0xb5c347821f0daa)) (q (w 0x1cbc14283e9014e 0x8c07d421f80e2 0x1cbc053814d01a2 0x87c32b402380e2) (w 0x1b9c1ca40238046 0x1c9434781c90b3a 0xdd41c9886f022a 0x8c08a87250fe6)))) (q (q (q (w 0x19cc14283e900e2 0x29c397817b040e 0x1c605a87428047 0x1d62011c0230a5e) (w 0x34611680a30132 0x8c059c0b30e2d 0x33c19d402380e2 0x45629586bc80e3)) (q (w 0x1ac20e4c3010715 0x81e1798603075e 0x81e103843d0d69 0x1f9a10fc00501cd) (w 0xa1619887cd0636 0xbce1ba80771065 0x4be09782070e89 0x1d2c2304115822a))) (q (q (w 0x57e097815e840f 0x128432f82070d7d 0x10fa08ac11502be 0x4bc35e81150f52) (w 0x1061ab8040822b 0xd6c29381e90969 0xf6c1f587210942 0x19d442984850efa)) (q (w 0x1840f2412f8a0a 0x11fc0f0816f0422 0x1d7c11e40618b6a 0x57e04a8223053e) (w 0x7861ed83eb0e41 0x20840f0867508c1 0x14bc38c852b0e4a 0x7961dc870a83c3)))))) (q (q (q (q (q (w 0x81e20884590309 0x722108c26f0c3d 0x36418b41c987ca 0xb5e16b8114847b) (w 0x23a114c22b0451 0x23e11184ef032e 0x452180c3470355 0x8c30e43178962)) (q (w 0xcee0b087188047 0xf1219fc0170e5d 0x1032189c4a50626 0xfbc28f434786c6) (w 0xa0611b828086a3 0x1bea1a9c0b50229 0x1ddc3d743578772 0x9408a435d82e6))) (q (q (w 0x15dc02f87b8804b 0x25426382390b6e 0x17e1ea8173054a 0x9320d5c1f10355) (w 0x94a1b1c231013a 0x94403c82570452 0xdb625285268453 0x16aa155c3770555)) (q (w 0x2414e437d8a66 0xe4e151862e853b 0x1d24267802d0499 0x54c1a3402d8a42) (w 0xed41de86f8868f 0x8a63a38228878b 0x45214ec00f0539 0x5441fd427b84f6)))) (q (q (q (w 0xcc419484050816 0xd1e1f6834687c3 0x7ae3e681eb0cb9 0x5e617d817903b5) (w 0x101a0edc8990729 0xfbe205835b0c8e 0xe6c205816705a5 0x36435687cd02a2)) (q (w 0x2b6056811485a7 0xc243a484490561 0x2dc1cd839709ea 0x1e1c3508257081e) (w 0x1a742b782df0e8e 0x137c111812d0222 0x1a8c05a84ef022a 0xb1429586a70f9a))) (q (q (w 0xa140b3867e8563 0xe8434e80d90fe2 0x3cc1f7869b0d32 0x13dc300428589f2) (w 0x97c099821e881b 0x1f6402182f303ba 0x13d432d82df07de 0x87e34d837509f2)) (q (w 0x58e3f881630cfd 0x87e10f837f0819 0x1a7430083af0d31 0xffc200832685e7) (w 0x154c0cd806d0866 0x1604143821300c6 0x4ac04980870afa 0x4b437282c5018e))))) (q (q (q (q (w 0x1a8431f85e50c46 0x1a640a6815502a2 0x1a5427a83ef08c6 0x137c3e686a30d4a) (w 0x13cc3b182230542 0x1b627c82770d26 0x1b434d83a10d31 0x1a740b086a905e6)) (q (w 0x188c04a82b080db 0xc6c3c982d30c7e 0xd54349869b0956 0x9dc3ec84f50e92) (w 0x13e414283970736 0x2d408a87cd0542 0x14ea096c06d043e 0x177c298419b820a))) (q (q (w 0x95c01980c30122 0x5e42b787470f0e 0x188c16280950a3a 0x5340a8840f0c7e) (w 0x1a5416f81630d42 0x112400584f30806 0x1f3435184ef09ea 0x1aa43c486930446)) (q (w 0x87c05a8115025a 0x56434d403380da 0x2c0b1803301ea 0x87c09686a909f2) (w 0xd843c8403380da 0x2c410867f00db 0xcc353852b0d52 0x148a05ac85d0067)))) (q (q (q (w 0xad2061c4a305ca 0x3d62828523091a 0x154434d83b30d31 0xcc34f87cd1042) (w 0x2d435381610d3a 0xce019869f0f8e 0x12ba04fc09f0229 0x8c408a40b58662)) (q (w 0x56605281c8825b 0x4520b1c2ad0229 0x9f408a417d82fa 0x84e12381148393) (w 0x45210fc24b0229 0x29c08a423184e2 0x91e1268114814f 0x2c2125c24f0229))) (q (q (w 0x2a408a40b1846e 0x26604c81148153 0x45204ec09d0229 0x91408a40a38146) (w 0x2be0578114848b 0x452126c2790229 0x9b408a41818302 0x95e1378114849f)) (q (w 0x452116c22d0229 0xa9c08a422f845e 0x60e0c1811484db 0x6320c4c2370311) (w 0x8dc15b418d846e 0x9c6287811484df 0x45213cc7f30229 0x7b408a427d8f86))))))) (q (q (q (q (q (q (w 0xa162e9811483db 0x452153c4d30229 0x10ec08a42198432 0xac63308114855b) (w 0x45215ac6ef0229 0x21ac08a42b788d6 0xb9619c811485a7 0x452179c31f0229)) (q (w 0x160c08a431b8d0e 0x61e0c38114863f 0x1962014c0290229 0x12f408a4327846e) (w 0x74e0e981148663 0x4520cac2370329 0x5ec08a4185830a 0x346068811482f7))) (q (q (w 0x452011c0230229 0xd8c08a42118422 0x81e10381148673 0x452016c02d0229) (w 0x8dc07a41158f5a 0x8de331871481eb 0x13bc0cb8837083d 0x143411784d686c7)) (q (w 0x8bc136824687df 0x44e1e4811284db 0xc3a1e4c52d0e85 0x2340c844038fca) (w 0x84606d82108323 0x1c92206c7890d91 0xa7c150862f06a2 0x6c22743518532)))) (q (q (q (w 0x32429985b70366 0x11ec1a887bf0aea 0x103422681970032 0x1f3438e869d09b2) (w 0xd4c39183fd0e36 0x6e39182df0e46 0x1c8a0d9c3791065 0x7c018435187fa)) (q (w 0x7e11184eb089e 0x15d2018c2df0e45 0x8fc18782db06fa 0xc438d840d032e) (w 0x1c8c3e6871d0a0a 0x1c643cc83510d3a 0x114437d40318036 0x1c8c3e6871d0062))) (q (q (w 0xc5a018c3510d3a 0x21840148505105a 0x7241a886750e4a 0x1c6429687230062) (w 0xb6e0f080298036 0x1bca187c09f0201 0xddc14e43178a5e 0xcec361435186f2)) (q (w 0xdf60b087228677 0x3040cb854901d9 0x10363e680b487fb 0x10e2002c0050775) (w 0xebc37c43bb88e2 0x17743e686768843 0x1c0c20b87328867 0x1ec0b4861a882f))))) (q (q (q (q (w 0x10e60f0872280f7 0xccc28d81b10fa5 0x207c39141b187ce 0x1d3a199c16103c2) (w 0x6c414082450ece 0x58439184f909ea 0xebc0f241b187ce 0xccc12881b10c4a)) (q (w 0x6c40b0801a8363 0x6e09784f30df6 0x13d437d866b03c9 0x183c33a801b0d92) (w 0x1c6200dc4f30052 0xa4307801b107e 0x207c019401b89e6 0x6c63148032825f))) (q (q (w 0xca0f2c01b0871 0x60c01941c5838a 0x264096821e8307 0x91641881228133) (w 0x33e06780d90de5 0x10ca02bc0570065 0xcdc31940d9877e 0xcdc2ca43338c4e)) (q (w 0xcdc39343bf8b5a 0x15c40c543378d96 0x122425a443382e6 0x7060e080328877) (w 0xdac21ec7cd0e39 0x17ea21fc25109de 0x17e2221c1450282 0x186a221c44308de)))) (q (q (q (w 0xb9a223c637028a 0xc1c18283750652 0xba2182c7cd05be 0x11ae16f86f30cca) (w 0xba4182811f0de5 0x5208fc46b060e 0x47c2d18599075e 0x5842d1411f85d2)) (q (w 0x1662027c04f05d3 0x166c00a83058772 0xe62027c5a1009e 0x1f7418b84f901e2) (w 0xbac08f85610b96 0xba42d0804f05da 0x5842d040f18b42 0xe0c1fa80b085d3))) (q (q (w 0x940194307870e 0x13d42318469060e 0xbb407885b1062e 0x47c2b085cb009e) (w 0x3c617485a30b42 0x168419a84a9051d 0x3c4027832f0656 0xa3e278843e81e3)) (q (w 0x13a14ec0130539 0xf143d2404f8022 0xc1e3e6855085d3 0x34214dc4df0535) (w 0x11b40e340d184ae 0x25e04b8178838f 0x18202fc4df00bd 0x9fc019406189b6)))))) (q (q (q (q (q (w 0xca13fc4fb02f3 0x86c019431788d2 0x5fe0bf80328437 0xca0bec17d0065) (w 0x117c019432b88ca 0x85e10b8032865f 0xca0dcc1b90065 0x16c019405d80ba)) (q (w 0x16602c803280b7 0xca0c0c1810065 0x93c019427384e6 0x67e0cf8032849f) (w 0xca0d0c1a10065 0x69c01941a38346 0x6960d28032834f 0xca126c24d0065))) (q (q (w 0x6f4019427b84f6 0x6ee0dd8032837b 0xca0e1c1c30065 0x6bc0d44033837e) (w 0x5960d781648353 0x6320c4c1af0311 0x6bc140418d835e 0x6fe29580f0835f)) (q (w 0x1bca140c1830855 0x7bc0c4433585be 0xcd20c4c4270856 0x80c0d441ef837e) (w 0x80e19582808353 0x1bcc0d8c1790361 0xafc2a34281837e 0x11fc3a3878700ea)))) (q (q (q (w 0x16543df80190ade 0x7242d681890542 0xbbc08f80f104ee 0x6fc37987cd0b5e) (w 0x6fc37984fb0502 0x6fc1a986f28033 0xc2c3c483be80eb 0xa842cc87cd0b5e)) (q (w 0x118c140807501e2 0x660df86f30032 0x1d400c83950061 0x6fc00a82ed05d6) (w 0xc142d8401581d2 0x72c0584019802a 0xdd400a811f0fba 0x166200cc0190b36))) (q (q (w 0x16c400c85cb077a 0xebc2cc4019802a 0x168c018c0150b62 0x4bc37940198032) (w 0x6419886f280eb 0x3c609980e68163 0xdd41cb81dd03d6 0x2c401285cb09ea)) (q (w 0x542d881ef00ea 0x6437980310b46 0xc41dc859a8063 0xc600a85b10b32) (w 0x58c0334075837e 0x2a4099863b026a 0x86c10b81d480cf 0x2c615081108153))))) (q (q (q (q (w 0x4c00780090061 0x13cc0b387f1081a 0x121c17f842e8063 0x3fc06b8074823f) (w 0x2fc30540d78a82 0x4d602b8074817f 0x58e1ec83e50c31 0x1b0a0c4c3c10df9)) (q (w 0x1c343088719079a 0x6241c486fd076e 0x14cc2df801e8313 0x15f42bf87770b6a) (w 0x13d418b8547003f 0x6fe3e68729058a 0x6fc0e5c7890d95 0x193c1a982df0e4e))) (q (q (w 0xc8420d41bf8eaa 0xc5c36581730586 0x1ca41a984f50f12 0x1c9c27082f50f9a) (w 0x6fc1ba870d0dfa 0x1cb416f81890e5a 0x2ac03b41bf8312 0x1421484f880ef)) (q (w 0x1c9a055c4151066 0xd5405581eb85be 0x2ae32e8375060e 0xc0c393808f025d) (w 0x37407184a90d96 0x10c03b87dd0156 0x1f3430887290cf2 0x1de3ec80b706ea)))) (q (q (q (w 0x20cc00280671115 0x2b43ec8679082a 0x1dc08a83f309ba 0x7ac3e680b506ea) (w 0xb4a033c72d04a2 0x1b2a047c0df1036 0xe5418a808f00ce 0x2b41f987dd09ba)) (q (w 0x1f3405a8077022a 0x1c3439687d906ea 0x6fc30886fd0772 0x19bc30840678312) (w 0x48a03bc0670e32 0x1d1c3c382590722 0xcda047c19709da 0x7241c582990846))) (q (q (w 0x1d843a9827702f2 0xcfc27c84f507ea 0x28605087cd0e52 0xd4c1508789066d) (w 0xe7c38680a10362 0x1ca403387190616 0x1cb403b86fd0f9a 0x62439682df0312)) (q (w 0x76c3f784dc80cf 0x1de1ba852b0e5e 0x139c38c80b50e5a 0xe12050c43109ea) (w 0x8f43d586c307e2 0xdd405087290212 0x13d439684e70e32 0x1efc047856e8143)))))))))) (q (q (q (q (w 0x23e226840f0446 0x8f41f887ab0709 0xb82055c3750212 0xac29a86ad0f16) (w 0x2ac41083f10706 0x13cc05083750d86 0x72c396402b8676 0x376231872c815b)) (q (w 0x22042db841d0dc1 0x1c642ba80c904aa 0x103c04787bf0ef6 0xa7c26f80dd0e4e) (w 0x88c27782510c62 0x19c05080ad032e 0xac39687cd0e52 0x1fbc0ae82a88143))) (q (q (w 0xac39680a1067e 0x28605586c28057 0x1fe1ba80b500fd 0x28403f882107e1) (w 0xd4c39680a7056e 0xac1a9872d0676 0x1114396402b80ce 0xac38687cd00ff)) (q (w 0xac222870c8143 0x17e17a805e8157 0xaf432782930ea9 0x15bc3a385470fae) (w 0x1b2c27781970b9a 0xe7c38c84f904ee 0xac38680670c62 0x2ac39680a10e52)))) (w 0x57 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,819742003801809029),(4,119860593524869),(5,16980386011),(7,119860593524871),(9,119860593524883),(10,84122438516868),(11,138555177050236),(12,80273342496821),(13,139104932773974),(14,419247151880939454853230208444748456411142),(15,11474338740137988890665),(16,828750302635278469),(17,138546787024920),(18,8412152194057900466201),(19,11400231966485950660616),(20,117658012811350),(21,1008890435613401129),(22,8781699634909529931828),(24,136904298913952),(25,8560081975006121230376),(26,16778715295),(27,128450951049373550557331463),(30,14429528199),(32,15436669071),(33,14430126215),(34,15504023687),(37,89464348038143194538647559),(39,89619191332988),(40,79167588868105),(43,84121834545192),(44,79723788017704),(45,84121834528808),(46,84122371432488),(47,37782658488106155097006109),(48,8458074321168365905515481684746257),(49,126035128835749417312296977),(51,15033671776),(53,389300641935207681905832873525591345864708),(54,16980385997),(55,1126030761008660642),(56,14429659283),(58,9798992004),(59,8265123247952441057376),(60,1491011),(61,16644243541),(62,117112082899092),(63,136354475016277),(70,16979255381),(71,31133566489225747199598633),(72,1751936540138848260),(75,31435797993682744155455493),(76,828752501658509364),(78,117107988783156),(79,86321931657268),(81,84122639835188),(83,117108257234996),(84,102266460979240),(85,1008890437291474985),(87,117107988668468),(88,1387177408398270484),(89,138552693194873),(90,15436832983),(93,262463237929012188375112933380),(94,1396146123605008409),(95,711652309847310359),(97,137454792868015),(98,126457864577158),(100,93393320049403090404974596),(101,123709353623709),(103,9150553418602596302968),(104,7342628389138921070644),(105,1794238),(107,6789226065828122787972),(108,567044548113797287115416862822),(112,548888),(120,57732923226604486394003590),(122,9335124472370241437749),(132,127008023134415),(133,842261101920100502),(134,1139531116677685405),(136,11363757332347545362452),(137,995397782834741403),(139,14698602631),(141,703177750449056501326776868884),(142,837758051981418645),(143,1044961021927202980),(144,123709018071185),(145,108202698242201285109932073),(146,1044962122311000230),(147,262463237744553761983627837444),(149,3209981195945246973981),(150,12013690932),(151,2039848),(152,136353669906457),(154,689131016531509288),(155,9298127371192272715900),(156,1017933926738911410),(165,123709353615517),(172,1013427027905290373),(173,123709756711072),(174,16980336853),(175,287227781075519026906328727581),(176,2072663),(177,8302030245798761136152),(178,1035923583015108649),(179,15101173920),(180,16643694617),(182,1139523417948831901),(189,1013430326977044532),(190,95118829191208),(191,95118829854760),(192,90718635196456),(193,125905154768936),(194,1044961022799355956),(195,74961850249135622187843636),(197,89464237222577361335427080),(198,1026911433608568873),(200,8322211925),(202,564565040962363040430453456949),(205,1022575346974888866813080494109),(206,262460819745340580137078677510),(207,100617059360808),(208,96218475716648),(209,127005338427432),(210,100616522227752),(211,127005875298344),(212,860287595594170409),(213,1135037413527748797),(214,1035927981732978822),(215,833265996822650921),(216,16711360552),(217,1026937822962147460),(220,128104984256552),(221,6789194543930004275240),(222,8560118009300832780328),(224,8560118003803140194344),(225,8560118009300832550952),(226,8560118009300698333224),(227,4021840609816753848364),(228,136901614051380),(231,1031448572636569773),(232,1607818055877165076),(233,7859159753297231028276),(234,102266259734690),(238,15638126782),(239,136354877857879),(240,14362288214),(241,127008962699471),(242,16980295766),(243,93696104915636158239940630),(244,105016045478050),(245,136904230862944),(246,76169374120717993496444980),(250,108202919607636519910301769),(251,13208364209366677250121),(252,11437841578103627202598),(255,75868876875959185482023074),(257,1031448572635545640),(259,127008962355252),(264,968374535467466804),(265,846777896962129972),(267,11879702568),(268,139099093852212),(269,11879686184),(271,828760198978109492),(276,8376927352196233098610075601387524),(278,12282388532),(279,12550823988),(280,136901614297140),(283,116556286443604),(284,1387141674136010772),(285,1062963875161890992),(287,626473221542612510257459929129),(289,3514653),(290,93997819861729392307134505),(291,846774597487591476),(292,89464311009554755215458329),(293,846777896022474804),(294,101715093651496),(295,101717106917416),(297,1396149973036613654),(299,101717107744820),(301,123709353992352),(302,1044949475578585250),(306,6789226075725002719382),(310,842263300809064500),(311,138551149953077),(312,846777897297674292),(313,101717107744808),(314,139102986404013),(316,968391031027605556),(317,136901613223976),(318,828760199582089268),(319,136904768167976),(321,1116994424628510761),(322,1139514621251829812),(323,255046176679795867854066466838),(324,1022574140041488761575365337126),(325,126035017979635242799349786),(327,14362271799),(330,124258908332187),(331,30528586948984429892411423),(333,1387177408666705956),(334,119860929085644),(339,1022418281489924148),(341,120410818715796),(342,125358620958772),(343,16912228424),(344,64382089098034530724585524),(345,1139514621855809693),(346,7859141735599247138868),(349,136353669718041),(356,138553766740065),(358,9150598490336890814584),(363,1130504672009945140),(364,31133566489232894025179177),(365,14362550358),(367,2040037),(368,1117020816129425449),(369,262474421489161483201370275844),(370,7932928701997742448692),(371,1035946125889749126),(372,14228324449),(377,7859209280796557885492),(382,11953868503918762827785),(384,1135037413527888044),(387,136903627808974),(391,6789122481387425824820),(393,15503909071),(395,16712015912),(396,127008962691278),(397,139100234694708),(399,55617007907890002828402740),(403,702608275946250261),(405,15638241320),(406,1135034664748851407),(407,15638257704),(408,16711606324),(409,37886689664686391772209301811915726876),(412,959370085729984564),(414,15101296847),(415,138555176222816),(418,1067474072261730452),(419,123708816728209),(422,13208332683068297371689),(424,117112150016204),(425,16711360564),(427,117653516230681),(430,1032508491542867359161358131241),(433,33249260523579137388331049),(437,136353804632183),(438,15503843518),(441,2150128559605231334346751075393563),(445,1139534965237276850),(446,139104865665144),(452,15033376855),(457,963856090553565245),(462,968389381894627487),(465,10920940906132227260433),(468,13208945173718608044105),(472,16644751385),(477,886430052245063617681895505943),(481,126035128804232467466305562),(483,14430118095),(484,138555109081185),(485,16846086279),(487,1044962122311327951),(496,9298172439627965259929),(503,124258908332084),(508,1135030266232430748),(510,17282053248811273806551123588829839368),(513,888917421988829625818294951977),(518,16711901399),(521,15436906723),(523,1603406818850963541),(526,107598678045244540498288645),(527,13208364209366676987945),(528,116554071703577),(530,2150190453584585897409895756611588),(534,1062975421309026341),(537,250085953045702788528489005064),(538,8377402724799867251619418779992086),(540,16644751446),(541,1071982619355644077),(542,136903559790678),(544,9150611947249232846885),(545,86871888822305),(547,1116978479696379937),(551,13134545706772720951337),(553,117112081784853),(555,14942159953224739758086),(557,1031448024021835924),(558,10920940888539839733768),(560,16980344994),(563,83572547723273),(569,1139534415078375572),(570,1819512527802261548),(571,10958334292740182302758),(572,4095654608808867905580),(584,262470492037476332793191841836),(585,9334975841486903722141),(586,860288146155643045),(588,201218077605934),(590,118211795673247),(591,9150598491985956544632),(605,1819512527466668073),(608,7933045807683017572498),(612,79169669439529),(628,14429905043),(639,107598678076772488547999780),(641,136353669521433),(652,2474746160557239841457292339200020),(665,3481897),(667,257513593355233567821487407121),(668,15504023718),(669,124826092160020613624643610),(671,120960977617050),(673,3547445),(674,255046176679795866753950859272),(675,11437445230550093045801),(677,3514649),(678,3416349),(681,3514655),(682,15100747921),(683,7859141725702904152197),(684,257522055762161382530610438152),(687,3449129),(688,1139534415213011140),(689,3547447),(690,14499618272979467206722),(691,968375087236694166),(692,2150190453584401461496005454520324),(693,107598198429891477224464425),(694,118210788843673),(700,126457663250599),(701,1076486769208868998),(706,11363649245956354228265),(707,11474329710398745780265),(715,3449161),(719,120960709206178),(723,31133566412661803815411720),(724,3514709),(730,3416421),(731,3481957),(733,11474370266437979136041),(735,3481959),(737,32702415023542671729326757736682564768141433520132),(740,108202919607636518030991401),(742,1387155418165714973),(743,11437512784544772055078),(744,138548934582325),(746,108202661339699891323461673),(747,126034354072493372836585513),(748,3416445),(749,107598235323386772274356229),(750,1117012568181407864),(753,15503646879),(766,11363649242107258052628),(767,7895909108658213396501),(771,123709823361169),(772,9150409303414520447096),(784,105015642783906),(798,1139547059529613432),(802,909375),(814,14430150854),(819,9150598491986426708088),(820,1071984270032773325),(821,9335101963719564255394),(822,1892571),(823,123151745474585),(825,1135026966690889852),(829,101167351980185),(830,1013431426489106504),(832,123709823836367),(838,9335169511115428651128),(854,14698602646),(855,8301863596116719902868),(864,118211795673241),(878,136899465904180),(880,100066161918015),(882,1396163716932083743),(883,16778911943),(884,124825944802264998271033414),(885,16980418748),(886,2072766),(889,1116972980930379896),(898,136347495620693),(917,16643711061),(927,1040449722295435396),(931,3383607),(932,1949907),(934,138003474981012),(936,136347495702615),(938,118211594150041),(941,108203214782563847118823494),(946,12282331298),(949,1949915),(950,1139514621788668061),(951,886400735277397602011667947561),(952,1117016412914647056),(953,9335079445721427624140),(954,13208332683068834390054),(955,3416373),(956,139101979771037),(960,9150598454596788953129),(962,16643711001),(963,3383655),(964,16711606425),(965,1031444175731146949),(969,123709018071193),(970,8264974595073636040744),(971,123709756276891),(973,138552693194849),(975,9187433413538822389784),(976,1121498015665127448),(977,116560447152182),(980,2072814),(984,11363716799950899028004),(986,1139547059462455416),(989,138548666441752),(990,130857454665901),(991,11363649245956488470569),(992,1396163716931960863),(994,105015575683230),(996,138550679707702),(998,2040039),(999,89464237222577360865640473),(1000,1126024165952250003),(1003,11437512780696078565407),(1004,14430150806),(1006,118211795779732),(1008,89464347903039054343880729),(1011,14698602694),(1015,16980287693),(1016,15101190304),(1020,130855843790957),(1021,127558852673712),(1023,136347495620633),(1028,138548934672445),(1031,9150553421901131186296),(1032,2072807),(1034,107598678076773038438522948),(1040,2072783),(1045,31133566412661804285370376),(1049,1026937827122905220),(1052,257510268735388608101024530440),(1053,16710942792),(1054,16979976351),(1057,2072639),(1061,131407277514886),(1067,137454591467654),(1068,1044961021591658672),(1069,118211594346649),(1072,16711983288),(1078,123709823361177),(1080,15101296845),(1082,539799589239986660098893299854),(1083,118210789040281),(1085,2048231),(1088,118211795476633),(1092,16980222140),(1093,1695934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752700,get4 s2752700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x125c26281f90a51 0x1d1c3c385c90246 0xd4a050c19709de 0xae055872d0056) (w 0x2ae015827f00fd 0xac055831700fd 0x1cb43ca84f880ff 0x1dc0ae872e8157)) (q (w 0x2ac1c487190a56 0x1fc386402b8056 0x1ea41fc402b8056 0x197418383550b3e) (w 0x1bf41e0872d0cf2 0x19e015861100ce 0x1844033866f0e31 0xee437e40678056))) (q (q (w 0x184403380778e1a 0xc0c3ee40678056 0x2ae122854680ff 0x35a056c30304f1) (w 0x7442b540d78aae 0x60412540dd82e6 0x16c08040e38146 0x7140d681c08203)) (q (w 0x99c24a81c2822b 0x67c0ea412384d2 0x994310823304d2 0x12ec23a85ce82bb) (w 0x48c0e04179841e 0x11fc0bb84188247 0xd3c11d417789be 0xa141a080c28313)))) (q (q (q (w 0x141424588890a2e 0x6b61f184608187 0x13e003800d009d 0xec0ea817d0389) (w 0xf1c25b403b8342 0x4dc1cb41a18942 0xcbc0d18124826f 0x68e2978066824b)) (q (w 0x24007801300e9 0x11841f583db0013 0x144402781a31042 0x13e06882108027) (w 0x2a2068c2750ec9 0x6fe25984b505c2 0x1dca0e0c1890729 0xdd4340878b0fde))) (q (q (w 0x70e005856107ce 0xcac244821b0971 0x4c29580b28397 0x76e1ad83e08167) (w 0x6220f7c04305cd 0x1f7410083030602 0x3bc0fcc7c505aa 0x4cc1ba86c1026e)) (q (w 0x4de1aa85210a1a 0x1c2409b83c10c39 0xcf43f887d91116 0x2cc1ba81ef0cba) (w 0x1d209bc0130346 0x1c436080ef03f2 0x4cc19e83750086 0x14343f887d91116))))) (q (q (q (q (w 0x1c632e83550a42 0x78209bc52b026d 0x1c2409b81e1875a 0x15ba09bc0130a56) (w 0x89414d81050a76 0x114c11c41f9854a 0x17042de85430bae 0xf94438420182e6)) (q (w 0x14ac059866d0ce6 0x2ce00981a3026e 0x1c24059831303c1 0x4e00981370a56) (w 0x7fa059c4590cd1 0x4de24d87fb0f7a 0x1974293835503dd 0x10ec17041a386ea))) (q (q (w 0x7861ad84a1096e 0x102201dc03b0379 0xd6c00441ff87b2 0xd8424784b48423) (w 0x56c12d8008844b 0x16c00c42338fe2 0x8ee11a801980ae 0x149c26683cb0af5)) (q (w 0x16c03a423d8a4a 0x9b410b803b038a 0x264195809f063e 0x7ca01dc183049a) (w 0x1b400441f384de 0x9561f68008842f 0x76c0a881670011 0x34c0044167816a)))) (q (q (q (w 0x3403a40d39116 0x342003c011000e 0x5b4159800907c6 0x13c43b400d9042) (w 0x5441874011800e 0x9840f481ba809f 0x36c139856681a3 0xf3c1b0800882db)) (q (w 0x19b443d84cb026e 0x30c3b5800883d3 0xc2405042599042 0x2dc1cb839b099a) (w 0x8140b240a183ce 0x142c084800882cb 0x8bc09c41e7899a 0xfe01f81648273))) (q (q (w 0x11629c80450351 0x596410800b042d 0x1bac12c84a30509 0x8161ee82548353) (w 0x2210bc1530815 0x2ce24d866d0166 0x208423083df0011 0x1f1418042558fde)) (q (w 0x2a40d081890656 0xcf409985210a1a 0xdd40f781a30942 0x8cc32e87d904aa) (w 0xcbc0f44189800e 0x16403941a1800e 0x72c0ab819500ca 0x188416886c10152)))))) (q (q (q (q (q (w 0x8cc3ec81890596 0x10c06280410346 0x7bc19e83e90cba 0x16600383750342) (w 0x52032c45d0bd9 0x29c03e4015814a 0xcac42c407d86ea 0x6260038460814b)) (q (w 0x744227419587a2 0x62438b41a382e6 0x14b41e880070b3e 0x6541bf879a8397) (w 0x220cac52d0396 0x72e340840d10e2 0xf440e5819500cd 0xd840f3887a83a3))) (q (q (w 0x79e19e840503de 0x1cb438a837507a2 0x74403d819503a2 0xf440ca872d10da) (w 0x1a04004425583a2 0x79a036c06d0016 0x1d0c1ea871506ea 0x1cb412a863700da)) (q (w 0x1b61e881d1032a 0xd84004866d0169 0x33a0cac405067a 0x29439a41d180b6) (w 0x79e41087b4814b 0xaec12ac52d0e86 0x44212cc72d0c36 0x9e152808b004e)))) (q (q (q (w 0xe7426a803f04d5 0x1c0ea403f8082 0x75600386208223 0x862132c00708e5) (w 0x1c1584219800e 0x9b6003873e84d7 0x124a137c00705e5 0x1c3354275800e)) (q (w 0x976003825c84f3 0x1ba13fc0070ec9 0x1c01d406f800e 0x30e00380c28077) (w 0x342006c0070019 0x1c05440d1800e 0x4de00381368153 0x6b20dfc007037d))) (q (q (w 0x1c0f441ad800e 0x576003815c83d3 0x962003c0070351 0x1c1c30d850300b2) (w 0xa061f481948353 0x70c12c428584b2 0x55c10e81e08387 0xc4c36982d103aa)) (q (w 0xf94333802701a6 0x1f640ca8233016e 0x111c09881c30e86 0x6a402a82590c6e) (w 0x4c2013c61b0e0e 0x9e30d8027050a 0x6201fc03f0275 0x21d401f41318136))))) (q (q (q (q (w 0x13a406d86ad029a 0x1c1a01fc8770082 0x95438a813b8766 0x82417a80a48353) (w 0xd841b4815f0702 0xfec0f782bd028e 0x6540ed823d0bea 0x16a40b28555016a)) (q (w 0x139404a85cd0aee 0x18dc03680590e2a 0x9c0d4872d0e0e 0x59403881ee80b3) (w 0x9c0d4872d06ea 0x15bc3a380a080db 0x114403687150b9a 0x1c1c31b84ef00b2))) (q (q (w 0x95439640598e72 0x1c5409d872c80db 0x1c60b2806d80da 0x15e2050c6c1004d) (w 0x28443b816d03b6 0x1b402c86d300e2 0x29603681a1004e 0x4fc1a1842d0a6d)) (q (w 0x17d41fd82bd0caa 0x1344244823d007e 0xe5c13f8555032a 0x25406e873500e2) (w 0x36c35680a10e2a 0x1ce402c84510da6 0x1b431b829f0e0e 0x1b4a01fc0a5004e)))) (q (q (q (w 0x14c10a87350ab2 0x17d4224845910b6 0x126c2aa81e90e92 0xa7c03680a5007e) (w 0xfe31b80270e0e 0x43441e82750bb9 0x35408583c91042 0x1db43bc40598292)) (q (w 0x208400681ad0bba 0x9a006c52d0e86 0xfc006803f00b2 0x1fc424f400d8e5a) (w 0xfc006815110da 0x20441e4400d804e 0x1e2436340278e5a 0x1663c486cc807f))) (q (q (w 0x1c641087ef0011 0x13e4445825f0fb1 0x13e418b81af03de 0x2563e6837509ea) (w 0xba2050c52d0e75 0x36e00680a5812a 0x6341f6834903e5 0x12842568003001e)) (q (w 0x13343a48857094e 0x9fc12f83970736 0x8f427c8165035e 0x1dc20681cb09ea) (w 0x25406d82df025e 0x1782001c00d0f9a 0x17c29b85f902a6 0xaf409e81730542))))))) (q (q (q (q (q (q (w 0x184c22483170c3a 0x13d40b281dd0062 0x1834052861105be 0x34001860b012a) (w 0x3e3dd86108007 0x8cc27c80f3072d 0x7c3eb407786ea 0x13bc0cb86570e6e)) (q (w 0x2843e4801f8a5a 0x1e2427a8071062e 0x1f3405a82df1102 0x1c041d98710812b) (w 0x1c3a050c0950f9a 0x107a052c6ff0766 0x3d424b80a50806 0x241a083f71112))) (q (q (w 0xb7c41085050312 0x2aa052c7cd016a 0x15b411e8309057a 0xb24207844d003e) (w 0xb7c04a87cd014a 0x2543d180a10362 0xa842c38546803f 0x1ca40f586cb058a)) (q (w 0x1c403b864f067e 0x6c43e680b51102 0x17c31a40718f12 0x1cc40b28167067e) (w 0x1c438087290e22 0x1de0d887cd05be 0x57a015c1650055 0x18cc0a38215057a)))) (q (q (q (w 0x15540b385f3047a 0x1c4387872700b2 0x137c3e682df0362 0x1be202cc02b067e) (w 0x3242db8097083a 0x103c11187bf0aea 0x59c3134095889a 0xfc36586c500be)) (q (w 0x137c1508059012a 0x1c403b802b067e 0x1f340d88789003e 0xdf4001c00d0006) (w 0x177200fc3c9001b 0xc1d8402b8a16 0x8ec09140598c36 0x9cc19781a704ce))) (q (q (w 0x5604d801480e3 0xf0a03bc68d0dd9 0xb3204ac3ff020e 0x1e4c04bc25b02b6) (w 0x7c39680a1829a 0x63c01b40a580b2 0xc340348049006f 0x1054195801d0066)) (q (w 0xdcc280828a8067 0xcc39a80630922 0x1ac10683ff0802 0x1bc407c81550bea) (w 0x7c39680590e7a 0x15fc06382c50446 0x20c2c085530412 0x5ac0588093010e))))) (q (q (q (q (w 0x15f43bb87b103b2 0x5843a184df0dca 0x1c8c369812b053e 0x1a401b40498006) (w 0xcac00e81bd061a 0x1fc4333401d882a 0x20cc00e838501ee 0x16c02e83790bea)) (q (w 0x88c37880470032 0x16400f872d0e0e 0x20c2bf8209018e 0x7640b580b1010e) (w 0x1b942be87770f62 0xa7c0b0874309be 0x1b4c05286550256 0x1ce200ec0030e46))) (q (q (w 0xcbc0c78735050e 0x17d40e281bb0066 0x164378815501e6 0x31c111801f0e5a) (w 0x1ddc3d8816b0afe 0xc39186e50afa 0x25c20540338da6 0x76400e80490066)) (q (w 0x137c05887b1010e 0x15f410487430eee 0x1954372812b02c2 0xc391829f014a) (w 0x7c39687070da6 0xce0a880ca803b 0x16400e80378c6e 0x1c5200ec01f0e5a)))) (q (q (q (w 0x1c1c00e80478742 0x35a00ec0030e46 0x9cc0a686af0262 0x674280819a8093) (w 0x1e1c0fa843703f6 0x5ac20782410ade 0x112419581bb0e6a 0x48c0eb821b0442)) (q (w 0x9a415e815d04ce 0x77c01781a50616 0x1c404180150e72 0xc391873d01fa) (w 0xa7c024865504a2 0x9cc06b81510c6e 0x16400f872d003a 0xac292401589be))) (q (q (w 0x5fc0dd82611116 0x18240ac827f0436 0x9cc0068743002a 0x7c396801d0e0e) (w 0x44c1c2400d80b2 0x3ec0a8815d039a 0xde406682350102 0x12400680190136)) (q (w 0x74139801f0e5a 0x1c8c383804700b2 0x1e04095400d8006 0x195400680030e46) (w 0x16400f872d0142 0x7c3968059006e 0xc39180470da6 0x1f4408740158e0e)))))) (q (q (q (q (q (w 0xddc285853f052a 0x62c1ae855c8033 0xe1408e8406803b 0x7342ee83510a7e) (w 0x284202827f06c2 0x1cb419e801500b2 0x1c8c023802b803e 0x18f201bc7070006)) (q (w 0xdcc145404987ce 0xd640c98569038e 0x157c28a8325036a 0x5c417885d90b2e) (w 0x73c2c5858d02e6 0x14dc26584fd05c2 0x1ef40eb81e105ba 0x128413f82bd0a42))) (q (q (w 0x19541a5835b1116 0x1cf437880a10cce 0xc2c14f801500b2 0x1c1c02984510e46) (w 0x18dc0a3800d042a 0x1243a184df07a2 0x7c3968739006e 0xc39180470006)) (q (w 0x1dc31e40498e0e 0x164024877080bb 0x14da024c01f0e5a 0x4dc22484590882) (w 0xd6c445887b057a 0x50414f8707001a 0x5402485e30caa 0x18e31b801f0e5a)))) (q (q (q (w 0x17c38a86670055 0x3403180b30e6a 0x18dc383801f0e5a 0xc00a805d0e86) (w 0x1cb402c87710092 0xfa4023400d803e 0xdc00187230e0e 0x3600f872d001a)) (q (w 0x1c9200ac0290c1d 0x14b4033401b8036 0xa601f860c803f 0x6a015c12f0019) (w 0xde001800d0a5a 0x8542f88367042d 0x6c15083e9003a 0x343e6871d08a2))) (q (q (w 0x12fc0fc401d8006 0x2e405d875b084a 0x48425a864d092e 0x13fc076836708f6) (w 0x16dc2a585f10f9e 0x83c10a87870a66 0x15bc2ba85770412 0x10cc0a2831d05ee)) (q (w 0x17fc31781a30472 0x1b7c2288055003a 0x137c3e6871d0e3e 0x13d4231871b02e6) (w 0x1c64074801b0542 0xc006870b006e 0xee400186fb0056 0x19a00dc0030df6))))) (q (q (q (q (w 0x13e4006401d8756 0xde01580e9035e 0x2201fc8610dfd 0xb7c37f404786ca) (w 0x12843de81d48093 0x19f437c40599116 0x222c0698361080a 0x144c28c405d85a2)) (q (w 0x16440488371044e 0x3b423e804d05fa 0x16dc2a5804b09fe 0x8e42ba85770a66) (w 0x138c0a184ed0346 0xa84207844d02e6 0x6dc1a384c88097 0xd7419e855d0012))) (q (q (w 0x3ac31583e90556 0xa8402580830116 0x5cc2268279067e 0x192405f86ff09ea) (w 0xac07486d70df2 0xeac02e82df1076 0x6c1d783a5003a 0x1d200dc00d006e)) (q (w 0x210c11f401d8366 0x8ca015c6c50a0a 0xa5c3294037829a 0x5400687cd0e62) (w 0x22025c0030036 0x2e3f788210016 0x133429382010751 0x6c00a803505a2)))) (q (q (q (w 0x3427a84490006 0x12843a48386806b 0x8e417881630106 0x11243bb85d706ba) (w 0xb7c309817309ea 0x49a026c01b001a 0x664043809300c2 0x10cc2ae82c70582)) (q (w 0x8541d185370a8a 0x55419985e900a6 0xa84070813d02a2 0x6c00a830b0da2) (w 0x1b3420781730006 0x17600687cd0d9e 0x8ca02fc7970a7d 0x1c3a02ec64300ba))) (q (q (w 0x1c4401482d905be 0x6c400180150f9a 0x18e006801b0c1a 0x5443f8820510d9) (w 0xfc13b86c480d3 0x824112806e807f 0xc8c1c1818b099a 0x3427a831705e2)) (q (w 0x6c00a83a700ce 0x75c2b4406b8006 0x150c3a6858500de 0x68c2dc80830126) (w 0x7dc24b806b089e 0x15742de80090eea 0x38419e835d0032 0xd422586170826)))))))) (q (q (q (q (q (q (q (w 0x6bc005833f0542 0x184c3e6861509f2 0x3427a831705be 0xe9c03383a10c1a) (w 0x6c2fc8003002a 0x7dc10584788033 0x8042c582dd03f2 0x13415e81d709fa)) (q (w 0x128413f85210e92 0x640b1834b1116 0x112c30b85f90886 0xa8401a85fb02e6) (w 0x13e40d7800b067e 0xb7c30987cd0c2a 0x183400684f5062e 0x541d380670742))) (q (q (w 0x178200cc01b0006 0xd742ae83a30c0e 0x5cc150801907d2 0x13d40058317067e) (w 0xe8422580670c1a 0x18540018015074e 0x3416f86130f9a 0x6600d860b0036)) (q (w 0xb7c37f802b0e11 0x20ec00c87890362 0xc00d8015074e 0x23c37f402b801a) (w 0x6c416f86c5006b 0xe9c41d80190f12 0x34001801b002a 0x17ca015c02b0542)))) (q (q (q (w 0x194409582150aaa 0x12c185808f0666 0x543c481b105be 0x1a400585d1006e) (w 0xc00d802b00ce 0xcfc02e800d0032 0xdc27a800b0892 0xac03381b105be)) (q (w 0x18c00680190f12 0xc00d80150742 0x1b14404808e8097 0x1243c4800b1076) (w 0x19c03481b1002a 0x64001801b0056 0x23a024c04b001a 0x20ec387862d053e))) (q (q (w 0x1a40d882df002a 0xc00d802b00ce 0x124025800d0032 0x34025883a809b) (w 0x13404685d1006a 0x1a40d882df002a 0xc00d802b00ce 0xd6025800d0032)) (q (w 0x40c08282e30b85 0x5dc0a08119020e 0x1e1c2db82430c92 0x15bc2ba85770cf6) (w 0x17f413b82fb05f2 0xc9c36283d50346 0x64407087030c56 0x124014808d0ba2))))) (q (q (q (q (w 0x13b4015806700d2 0x103c001801b002a 0xfc0d8883b089a 0x340258019006a) (w 0x67c13140038026 0x660f28724801b 0x70200dc3610421 0x112014c0090356)) (q (w 0x11641ad836d00b2 0xf5c08d402b8632 0xfe09b887a806b 0x22022c0b306b6) (w 0x1263f8825b03fe 0x4e2025c00306a5 0x80c3c581110006 0x104410381e3024a))) (q (q (w 0xb7c3a1404d8006 0x2bc03f40598026 0xc003805880bb 0x18e16d860e80b3) (w 0xcac01d81850571 0x4c30d403b8006 0xad4117803a80d7 0xa9c12580590a22)) (q (w 0xc12680a70306 0x2b406783968077 0x1be001801506ea 0x8540cb84511071) (w 0x4f439c82a300a6 0x1fc401586370bea 0x116c2ee80330aaa 0x164162801f02f6)))) (q (q (q (w 0xc1c68707014e 0xae2968058803f 0x1954050803380ce 0xec009806f003e) (w 0xdbc1e98094803f 0x7e00f806a8077 0x166096809d043d 0xce202ec00300b9)) (q (w 0x197437980c504ba 0x47c02680d30086 0x1741ba81830656 0x13600180130e46) (w 0x13202cc00300b1 0x162026c01f0f0a 0x14cc124816b0506 0x222c15e82530afe))) (q (q (w 0x39c0cb80e904a2 0x10c0f780b7101e 0x3a412884310fb2 0xdd4383804d003e) (w 0x136009872300ba 0xe1408b826f0fcd 0x1ce4084866701b2 0xdd4015872d009a)) (q (w 0x1ffc00180130e46 0x1d200fc013003e 0x1f6402e80df01ca 0x186c0538186809b) (w 0xc009801f0da6 0x1b4c026872280b3 0x16200fc013003e 0x7e16f801f0f0a)))))) (q (q (q (q (q (w 0x452026c7470869 0x8a02cc07500b6 0x2182003c003000e 0x16e001801f0f3e) (w 0x16c02ec0130e29 0xc109405b803e 0x1c6001821e80df 0x27203bc003048d)) (q (w 0xc051407f8006 0x21e00180ae8103 0x8ba045c0030459 0xc138408d8006) (w 0x24600187a0811f 0x7b2049c00304f9 0xc16b40958006 0x26e0018218812f))) (q (q (w 0x9204ec0030559 0xc13540258006 0x28e00182e48143 0xcc2052c0030635) (w 0xc0e940ab8006 0x2be00186dc815b 0x5ea011c0030045 0xc01640b18006)) (q (w 0x2ce0018256805b 0x72205cc0030461 0xc04f40bb8006 0x29e00180a6813f) (w 0x9ea05fc00307dd 0xc0c140c58006 0x32e001824c8193 0x93a066c0030301)))) (q (q (q (w 0xc0be40d78006 0x266001809881b3 0x38a061c0030185 0xc02740db8006) (w 0x1f6001807c809f 0x1cb2001c0030021 0xb7c03540118026 0xa34148852481bb)) (q (w 0x714054808d00de 0x32c04c805900ae 0x15e19580c90862 0x15c19584f500d5) (w 0x14c151883880af 0x18dc15e8215028e 0x15540b3823d0bea 0x12c009870708a2))) (q (q (w 0x65c2888431003e 0x1c1405d886080b3 0xcc02c8013002a 0x37402d800700ae) (w 0x1ca43e68010800f 0x112015c0070056 0xb7c003873908b2 0x5a2003c0130056)) (q (w 0x7c009871505be 0x1e16f80070057 0x1b4a019c4210e15 0x1e003801305be) (w 0x11630580af0e0d 0x15e3c383bb0099 0x3ea02cc43d0e45 0x27c0a8804f03a2))))) (q (q (q (q (w 0xed4033404f8196 0x7e00f805c80b7 0x11a037c0b910c1 0x186a023c07306be) (w 0x1c00980030056 0x1cac00f407385be 0x1c037807300c6 0x1d2003c2df0056)) (q (w 0x1c200fc07f010e 0x94a015c087019a 0xe5405b8309048a 0x20ca031c197072e) (w 0x4c39a406f89aa 0x3fc010813480e7 0x1fe23b882a8043 0x1c1ba809d0981))) (q (q (w 0x85403f87e0810f 0x65c02a814f0bde 0x1c5411b86f90062 0x1fe067826c8063) (w 0x8406780810201 0x32c30d40218146 0x1c0394099818a 0x27e009809880e7)) (q (w 0x32c05680db00dd 0x2941bd406f800e 0x28e41080c30012 0x1c8c3a184310826) (w 0x4c3a1809b000e 0x26e04d80a2814b 0x4c3a181610149 0x22052c52d0147)))) (q (q (q (w 0x1f432e80970dce 0xc24374407d814e 0x3bc1c0839b0b4a 0x1d2404a84970106) (w 0x8f40f784d506d2 0x17417a83d503b6 0x1c1c05a844b00fa 0x4402786370042)) (q (w 0x186c39184ef014a 0x10c404f80130da6 0x1cc05184db0a22 0xcb4014802c8043) (w 0x19741aa83290152 0x1c1ba8043003e 0xdd405f81ef016a 0x28c28884310826))) (q (q (w 0x4c39180a50022 0x4c3838503000e 0xc041a240218042 0xa600381ab03e2) (w 0x6c25086670809 0x6e40468070805b 0xb425984b5037e 0x2c400d806f0052)) (q (w 0x2642188511014e 0x4c05280110c36 0x172014c0070146 0x84014802d8e0a) (w 0x8601087850026 0xa603a80970fa1 0x35c04582cf0019 0xa600f8028801b))))))) (q (q (q (q (q (q (w 0x75406c80d1011d 0x69413382630072 0x22c01580a10052 0x186a006c00d01ae) (w 0xa600980210006 0x10e401483b90e0d 0x84009800d00ba 0xa600384310826)) (q (w 0x10c4209800d0059 0x840098029000e 0x1ce40d08026801b 0x1d440098723001a) (w 0x6c01f40218026 0x1cb439c832f0cda 0x4bc009800d0042 0x860098044801b))) (q (q (w 0x1c00681610049 0x9e37e8021055e 0x8cc0ee804301e1 0x27427a83750fb2) (w 0xd4402f4029800e 0x1fc412d801b0cfa 0x144032402b8092 0x115c01a402d801a)) (q (w 0x17142e388150aca 0x82c25a849908f6 0x202401d82dd0412 0xb41b381530c56) (w 0x107c1a68311092e 0x14cc2df85890ede 0x15fc3a3854d0b6a 0x1b840a187c10afa)))) (q (q (q (w 0x113436b87030c92 0x136c36284ef032e 0xd6003800d0dfe 0xa2412981fd024d) (w 0x13404480850622 0x20ac1c780610e8e 0x8542ae855b07fa 0x1442f6802d0c56)) (q (w 0xd409e814f0296 0xa437d80c10056 0x11340cb84ef09b6 0x2c41d8017081e) (w 0x8407480130e0e 0x9c36b87030dfe 0x2e003800d0d8a 0x2c05580130e0d))) (q (q (w 0x14b4011400b8df2 0x12c00881e7002f 0x5404d80168023 0x186c3e68413074e) (w 0x4c00380110c22 0xebc01240118016 0x34003800b002f 0x5c006402180ce)) (q (w 0x840084017800e 0x174025860c8023 0x4438680170043 0x12c17040118016) (w 0x4cc189832d000a 0x7c00e80d30012 0x8cc02183e507b2 0xdd43ec8165032a))))) (q (q (q (q (w 0x1c0068013002a 0x5bc0ba8228800b 0xa8c16e85370b12 0x85406382c50c6e) (w 0x195409e815108aa 0x1b4c1b587430bea 0x6c024873d0e6a 0x12c2aa803704ca)) (q (w 0x341c680a70162 0x119c2d34009800e 0x17ec119814f0bc2 0xc2c2e085630f82) (w 0x1f3430a81970baa 0x2430986050c36 0x2c01080050026 0x16003800d0022))) (q (q (w 0x29c059809304fd 0x84055806b0116 0x4cc0694005800a 0x654119808707ca) (w 0xd9c3fc40098fb2 0xc7424b85f1102a 0x1dbc20f8209042a 0x16d429985bf036a)) (q (w 0x15405e857d0afe 0x136c0cb844b051e 0x1c006871b0032 0x107c32282dc802f) (w 0x156c29987870b1e 0x53c2f882150fc2 0x52c1198393027a 0x112c0cb80170c9a)))) (q (q (q (w 0x1b2402c871b0032 0x1c00680e90012 0x16ea004c013075e 0x192c3a480bd092e) (w 0x8f415e803100c6 0x1f34225840f032e 0x8dc38786c70066 0x2c004805d0026)) (q (w 0x1c0068011000a 0x87418981e08013 0x65411981570cce 0x2ac140827f093a) (w 0x2ac00983b1001a 0x24008800501d2 0x14055805c800b 0x261bf80058012))) (q (q (w 0x1d0a005c01300d9 0x1da008c01302ca 0x143404087c50572 0x21ec03f8527099e) (w 0x6d40cb87390936 0x14dc2c6816b0abe 0x115409482c505ba 0x14c36985110e6a)) (q (w 0x17d40a382150e0e 0x1a431b82a30aaa 0x3400580110026 0xd8414e4017800e) (w 0x3543aa87930d5a 0x4c0ed80170caa 0x2400580110a22 0x1ea004c00500f6)))))) (q (q (q (w 0xe00280090006 0x10e2004c3a10009 0xe00280030e56 0x14025805b001d) (w 0xc3e684130136 0xaf4031400b800e 0x3e00685270e92 0x12c37f83b90c25)) (q (w 0x6d2008c007000a 0x4023817908ce 0x104425802f007a 0x176c12980b70736) (w 0x8ac1a48563082e 0xa742e0855b0b66 0x12b420f805706c6 0x3c03184970942))) (q (q (w 0x112420784ef032e 0x14006823d057a 0xee43804001800e 0x12c3e680010c2a) (w 0x72c008840d00f2 0x1427a84f90172 0x2441dc86c48003 0x2c27c80b90002)) (q (w 0x52000c0050006 0xc00084f306ae 0xe940224001800a 0xc000800909e6) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h64 h100 h111 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752700 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),Z2400,Z3922⟩,⟨Z455,(R Z1441 u96 96),(R Z2776 u56 56),Z4004⟩,⟨(R Z617 u108 108),Z1756,(R u57 Z3112 57),(R Z4107 u100 100)⟩,⟨Z923,Z2142,Z3578,Z923⟩⟩,⟨⟨(R u65 Z63 65),Z1235,Z2570,Z3941⟩,⟨Z498,(R u32 Z1513 32),(R u127 (R u120 Z2840 120) 127),Z4026⟩,⟨Z707,(R u44 Z1827 44),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),Z4128⟩,⟨Z968,(R u44 Z2225 44),Z3670,Z968⟩⟩,⟨⟨(R u65 Z127 65),Z1313,Z2630,Z3964⟩,⟨Z522,(R u32 Z1556 32),(R u57 Z2922 57),Z4051⟩,⟨(R u32 Z780 32),(R u101 Z1933 101),Z3337,Z4158⟩,⟨Z1039,(R u44 Z2243 44),Z3792,Z1039⟩⟩,⟨⟨Z261,Z1384,Z2682,Z3985⟩,⟨Z556,(R u37 (R u1 Z1666 1) 37),(R u57 Z2954 57),Z4084⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2051 120),Z3512,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1081 21),Z2362,Z3895,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R (R Z2485 u111 111) u128 128),Z3927⟩,⟨Z470,(R u21 Z1462 21),(R u120 Z2792 120),Z4011⟩,⟨Z645,Z1765,(R u121 Z3138 121),(R Z4112 u100 100)⟩,⟨Z930,(R Z2168 u122 122),Z3614,Z930⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),(R Z2589 u122 122),Z3947⟩,⟨Z502,Z1533,(R u120 Z2888 120),Z4032⟩,⟨Z724,(R u101 Z1889 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4134⟩,⟨Z983,(R u44 Z2229 44),Z3713,Z983⟩⟩,⟨⟨Z148,(R Z1337 u122 122),Z2647,(R Z3969 u100 100)⟩,⟨Z532,Z1570,(R u57 Z2929 57),Z4055⟩,⟨Z804,(R u101 Z1940 101),Z3436,Z804⟩,⟨(R u85 Z1060 85),(R u101 Z2311 101),Z3825,(R u85 Z1060 85)⟩⟩,⟨⟨Z305,(R Z1392 u123 123),(R u120 Z2691 120),Z3992⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),(R u57 Z3002 57),Z4088⟩,⟨(R u85 (R u65 Z875 65) 85),Z2064,Z3524,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1104 85),Z2368,Z3902,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1194,(R u121 Z2516 121),Z3931⟩,⟨Z475,(R u85 Z1482 85),Z2797,Z4017⟩,⟨(R Z666 u69 69),Z1785,Z3158,Z4117⟩,⟨Z941,(R u44 Z2179 44),Z3632,Z941⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2594,Z3952⟩,⟨Z506,Z1545,(R u120 Z2898 120),(R Z4038 u100 100)⟩,⟨Z753,(R u101 Z1895 101),(R u64 (R (R Z3285 u56 56) u63 63) 64),Z4141⟩,⟨(R Z1011 u28 28),(R u44 Z2233 44),Z3763,(R Z1011 u28 28)⟩⟩,⟨⟨Z158,Z1341,Z2657,Z3973⟩,⟨Z543,(R u127 Z1598 127),(R u121 Z2942 121),Z4059⟩,⟨Z816,(R u101 Z1987 101),Z3456,Z816⟩,⟨(R u85 Z1066 85),Z2329,Z3854,(R u85 Z1066 85)⟩⟩,⟨⟨Z344,Z1424,(R u37 (R u21 Z2719 21) 37),Z3996⟩,⟨Z594,Z1712,(R u57 Z3015 57),Z4097⟩,⟨Z897,(R u57 Z2080 57),Z3564,Z897⟩,⟨(R u85 Z1111 85),Z2372,Z3908,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1218 120),Z2563,Z3935⟩,⟨Z488,Z1500,(R (R Z2830 u56 56) u63 63),(R Z4022 u100 100)⟩,⟨Z694,(R Z1813 u100 100),(R (R Z3206 u122 122) u128 128),Z4124⟩,⟨Z946,(R (R Z2220 u108 108) u123 123),Z3661,Z946⟩⟩,⟨⟨(R u65 Z116 65),(R Z1309 u28 28),Z2619,Z3959⟩,⟨Z513,(R Z1550 u96 96),(R (R u120 Z2911 120) u128 128),Z4042⟩,⟨(R Z773 u111 111),(R u37 Z1911 37),Z3322,Z4151⟩,⟨Z1028,(R u44 Z2238 44),Z3783,Z1028⟩⟩,⟨⟨Z179,(R Z1365 u28 28),(R u120 Z2674 120),Z3981⟩,⟨Z547,(R u64 (R u32 Z1610 32) 64),(R u57 Z2950 57),(R Z4080 u100 100)⟩,⟨Z830,Z2024,Z3501,Z830⟩,⟨(R u21 Z1077 21),Z2356,Z3874,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z437 65),Z1434,(R u101 (R u85 Z2746 85) 101),Z4000⟩,⟨(R Z613 u108 108),Z1729,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R Z4103 u100 100)⟩,⟨Z903,(R u121 Z2100 121),Z3570,Z903⟩,⟨(R u21 Z1133 21),Z2379,Z3918,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),Z2435,Z3923⟩,⟨Z459,(R Z1445 u96 96),(R Z2777 u56 56),Z4006⟩,⟨Z619,Z1758,(R u57 Z3124 57),(R Z4108 u100 100)⟩,⟨Z924,(R (R Z2164 u108 108) u122 122),Z3579,Z924⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1239 57),Z2579,Z3943⟩,⟨Z499,(R u32 Z1516 32),(R u127 (R u120 Z2841 120) 127),Z4027⟩,⟨Z710,(R u44 Z1833 44),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z4130⟩,⟨Z969,(R u44 Z2226 44),Z3672,Z969⟩⟩,⟨⟨(R u65 Z129 65),(R Z1314 u28 28),(R Z2641 u123 123),Z3965⟩,⟨Z524,(R u32 Z1558 32),(R u57 Z2926 57),Z4052⟩,⟨(R u32 Z783 32),(R u101 Z1936 101),Z3339,Z4165⟩,⟨Z1040,Z2299,Z3810,Z1040⟩⟩,⟨⟨Z262,(R Z1389 u123 123),(R u120 Z2684 120),Z3986⟩,⟨Z557,(R u37 (R u1 Z1672 1) 37),(R u57 Z2955 57),Z4085⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3515,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1085 21),Z2365,Z3898,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3928 u100 100)⟩,⟨Z471,Z1470,(R u120 Z2793 120),Z4012⟩,⟨Z647,Z1773,(R u127 (R u121 Z3143 121) 127),Z4114⟩,⟨Z932,(R (R Z2169 u108 108) u122 122),Z3615,Z932⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),(R Z2591 u122 122),(R Z3949 u100 100)⟩,⟨Z503,Z1536,(R u120 Z2891 120),Z4034⟩,⟨Z747,(R u101 Z1890 101),(R u64 (R u32 Z3277 32) 64),Z4136⟩,⟨Z985,(R u44 Z2230 44),Z3722,Z985⟩⟩,⟨⟨Z149,(R Z1338 u122 122),Z2650,Z3970⟩,⟨Z539,(R u127 Z1592 127),(R u121 Z2939 121),Z4056⟩,⟨Z807,Z1958,Z3437,Z807⟩,⟨(R u85 Z1061 85),(R u101 Z2320 101),Z3830,(R u85 Z1061 85)⟩⟩,⟨⟨Z308,(R Z1393 u123 123),(R Z2697 u100 100),(R Z3993 u100 100)⟩,⟨(R u44 Z580 44),(R u101 (R u65 Z1698 65) 101),(R u57 Z3003 57),Z4089⟩,⟨Z883,(R u57 Z2070 57),Z3525,Z883⟩,⟨(R u85 Z1106 85),Z2369,Z3904,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1196 32),Z2537,Z3932⟩,⟨Z476,(R u85 Z1487 85),Z2799,Z4018⟩,⟨(R Z668 u69 69),Z1808,(R u64 Z3160 64),Z4119⟩,⟨Z943,Z2196,Z3635,Z943⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),Z2615,Z3953⟩,⟨Z507,Z1546,(R (R u120 Z2906 120) u128 128),Z4039⟩,⟨Z756,(R u101 Z1896 101),Z3317,Z4142⟩,⟨(R Z1013 u28 28),(R u44 Z2234 44),Z3775,(R Z1013 u28 28)⟩⟩,⟨⟨Z160,(R Z1362 u28 28),Z2661,Z3974⟩,⟨Z544,(R u127 Z1599 127),(R u121 Z2943 121),Z4062⟩,⟨Z818,(R u101 Z1988 101),Z3465,Z818⟩,⟨(R u85 Z1069 85),Z2339,Z3861,(R u85 Z1069 85)⟩⟩,⟨⟨Z402,Z1428,(R u101 (R u85 Z2736 85) 101),Z3997⟩,⟨Z597,Z1724,Z3052,Z4098⟩,⟨Z898,(R u57 Z2083 57),Z3566,Z898⟩,⟨Z1128,Z2373,Z3910,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1221 120),Z2564,Z3937⟩,⟨Z489,Z1507,(R u127 (R u120 Z2837 120) 127),Z4023⟩,⟨Z697,(R Z1814 u100 100),(R (R Z3207 u122 122) u128 128),Z4125⟩,⟨Z956,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3663,Z956⟩⟩,⟨⟨(R u65 Z117 65),(R Z1310 u28 28),Z2620,Z3961⟩,⟨Z517,(R Z1552 u96 96),(R u57 Z2914 57),Z4043⟩,⟨(R Z775 u111 111),(R u37 Z1912 37),Z3325,Z4152⟩,⟨Z1036,(R u44 Z2239 44),Z3784,Z1036⟩⟩,⟨⟨Z181,(R Z1366 u28 28),Z2675,Z3982⟩,⟨Z548,(R u64 (R u32 Z1615 32) 64),(R u57 Z2951 57),Z4081⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2045 120),Z3508,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1078 21),Z2358,Z3875,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1435,Z2753,Z4001⟩,⟨(R Z614 u108 108),Z1732,(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z4104 u100 100)⟩,⟨Z906,(R u121 Z2102 121),Z3572,Z906⟩,⟨(R u21 Z1142 21),Z2380,Z3919,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3924⟩,⟨Z460,Z1447,(R u120 Z2790 120),Z4007⟩,⟨Z621,(R Z1761 u100 100),(R u127 (R u121 Z3132 121) 127),(R Z4109 u100 100)⟩,⟨Z927,(R (R Z2166 u108 108) u122 122),Z3589,Z927⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2583,Z3944⟩,⟨Z500,Z1519,(R u127 Z2849 127),Z4028⟩,⟨Z718,Z1841,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z4131⟩,⟨Z970,(R u44 Z2227 44),Z3707,Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1326,(R Z2642 u123 123),Z3967⟩,⟨Z528,(R u32 Z1559 32),(R u57 Z2927 57),(R Z4053 u100 100)⟩,⟨(R u32 Z789 32),(R u101 Z1937 101),Z3341,(R u32 Z789 32)⟩,⟨Z1041,(R u101 Z2307 101),Z3820,Z1041⟩⟩,⟨⟨Z285,(R Z1390 u123 123),(R u120 Z2686 120),Z3990⟩,⟨Z558,(R u37 (R u1 Z1677 1) 37),(R u57 Z2956 57),Z4086⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2053 120),Z3517,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1102,Z2366,Z3900,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1190 32),(R (R Z2487 u108 108) u128 128),Z3929⟩,⟨Z472,(R u85 Z1475 85),(R u120 Z2794 120),Z4013⟩,⟨Z648,Z1774,(R u127 (R u121 Z3144 121) 127),Z4115⟩,⟨Z933,Z2170,Z3616,Z933⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R Z2592 u122 122),Z3950⟩,⟨Z504,Z1543,(R u120 Z2892 120),Z4036⟩,⟨Z749,(R u101 Z1891 101),(R u64 (R u32 Z3280 32) 64),Z4138⟩,⟨Z988,(R u44 Z2231 44),Z3735,Z988⟩⟩,⟨⟨Z155,(R Z1339 u122 122),Z2651,Z3971⟩,⟨Z541,(R u127 Z1595 127),(R u121 Z2940 121),Z4057⟩,⟨Z810,(R u37 Z1970 37),Z3452,Z810⟩,⟨(R u85 Z1062 85),(R u101 Z2322 101),Z3833,(R u85 Z1062 85)⟩⟩,⟨⟨Z309,Z1422,(R u37 (R u21 Z2710 21) 37),(R Z3994 u100 100)⟩,⟨(R Z586 u28 28),(R u101 (R u65 Z1703 65) 101),(R u57 Z3013 57),Z4090⟩,⟨Z894,(R u57 Z2074 57),Z3528,Z894⟩,⟨(R u85 Z1107 85),Z2370,(R Z3906 u100 100),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),Z2541,Z3933⟩,⟨Z478,(R u85 Z1490 85),Z2804,Z4020⟩,⟨(R Z669 u69 69),Z1809,Z3183,Z4121⟩,⟨Z944,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3639,Z944⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),Z2616,Z3954⟩,⟨Z510,(R Z1547 u96 96),(R (R u120 Z2909 120) u128 128),Z4040⟩,⟨Z762,(R u101 Z1898 101),Z3318,Z4145⟩,⟨(R Z1014 u28 28),(R u44 Z2236 44),Z3776,(R Z1014 u28 28)⟩⟩,⟨⟨Z161,(R Z1363 u28 28),Z2663,Z3978⟩,⟨Z545,(R Z1600 u96 96),(R u121 Z2944 121),Z4063⟩,⟨Z821,(R u101 Z1996 101),Z3491,Z821⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2348,Z3866,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1429,(R u101 (R u85 Z2742 85) 101),Z3998⟩,⟨Z603,Z1726,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4099⟩,⟨Z899,(R u121 Z2093 121),Z3568,Z899⟩,⟨(R u21 Z1130 21),Z2374,Z3915,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1224 120),Z2565,Z3938⟩,⟨Z495,(R u32 Z1511 32),(R u120 Z2838 120),Z4024⟩,⟨Z698,(R u44 Z1820 44),(R Z3209 u122 122),Z4126⟩,⟨Z957,(R (R Z2222 u111 111) u123 123),Z3665,Z957⟩⟩,⟨⟨(R u65 Z118 65),(R Z1311 u28 28),Z2623,Z3962⟩,⟨Z518,Z1553,(R u57 Z2918 57),Z4047⟩,⟨Z777,Z1931,Z3327,Z4156⟩,⟨Z1037,(R u44 Z2241 44),Z3786,Z1037⟩⟩,⟨⟨Z184,Z1368,(R u120 Z2678 120),Z3983⟩,⟨Z551,(R u32 (R Z1627 u28 28) 32),(R u57 Z2952 57),Z4082⟩,⟨(R u21 (R u1 Z842 1) 21),Z2046,Z3509,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1079 21),Z2359,Z3881,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z449 65),Z1436,Z2770,Z4002⟩,⟨(R Z615 u108 108),Z1734,Z3105,(R Z4105 u100 100)⟩,⟨Z920,(R u121 Z2106 121),Z3574,Z920⟩,⟨(R u21 Z1144 21),Z2389,Z3920,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1170 85),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3926⟩,⟨Z465,(R u21 Z1449 21),(R u120 Z2791 120),Z4008⟩,⟨Z622,(R Z1762 u100 100),(R u121 Z3137 121),(R Z4111 u100 100)⟩,⟨Z929,(R (R Z2167 u108 108) u122 122),Z3591,Z929⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),(R Z2588 u122 122),Z3945⟩,⟨Z501,Z1532,(R u120 Z2886 120),Z4031⟩,⟨Z720,(R u37 (R Z1888 u5 5) 37),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z4133⟩,⟨Z971,(R u44 Z2228 44),Z3712,Z971⟩⟩,⟨⟨Z141,(R Z1336 u122 122),(R Z2646 u123 123),Z3968⟩,⟨Z531,(R u32 Z1561 32),(R u57 Z2928 57),Z4054⟩,⟨(R u32 Z791 32),(R u101 Z1939 101),Z3345,(R u32 Z791 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2310 101),Z3824,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z290,(R Z1391 u123 123),Z2688,Z3991⟩,⟨Z559,(R u37 (R u1 Z1678 1) 37),(R u57 Z3001 57),Z4087⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2057 120),Z3521,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1103 85),Z2367,Z3901,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1193 32),(R u57 Z2490 57),Z3930⟩,⟨Z473,(R u85 Z1481 85),(R u120 Z2795 120),Z4014⟩,⟨(R Z665 u69 69),Z1782,(R u121 Z3150 121),Z4116⟩,⟨Z936,(R u44 Z2172 44),Z3617,Z936⟩⟩,⟨⟨Z88,(R u121 Z1268 121),(R Z2593 u122 122),Z3951⟩,⟨Z505,Z1544,(R u120 Z2897 120),Z4037⟩,⟨Z751,(R u101 Z1894 101),(R u64 (R u32 Z3283 32) 64),Z4139⟩,⟨Z989,(R u44 Z2232 44),Z3756,Z989⟩⟩,⟨⟨Z157,(R Z1340 u122 122),Z2655,Z3972⟩,⟨Z542,(R u127 Z1597 127),(R u121 Z2941 121),Z4058⟩,⟨Z812,(R u101 Z1985 101),Z3454,Z812⟩,⟨(R u85 Z1065 85),(R Z2325 u111 111),Z3841,(R u85 Z1065 85)⟩⟩,⟨⟨Z335,Z1423,(R u37 (R u21 Z2716 21) 37),Z3995⟩,⟨Z592,(R u101 (R u65 Z1704 65) 101),(R u57 Z3014 57),Z4092⟩,⟨Z896,(R u57 Z2076 57),Z3563,Z896⟩,⟨(R u85 Z1109 85),Z2371,Z3907,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1215 120),Z2562,Z3934⟩,⟨Z479,(R u85 Z1493 85),Z2806,Z4021⟩,⟨(R Z670 u69 69),Z1811,(R (R Z3205 u122 122) u128 128),Z4122⟩,⟨Z945,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3654,Z945⟩⟩,⟨⟨Z113,Z1288,Z2618,Z3958⟩,⟨Z512,(R Z1549 u96 96),(R (R u120 Z2910 120) u128 128),Z4041⟩,⟨(R Z772 u111 111),(R u101 (R Z1904 u69 69) 101),Z3321,Z4146⟩,⟨(R Z1015 u28 28),(R u44 Z2237 44),Z3780,(R Z1015 u28 28)⟩⟩,⟨⟨Z175,(R Z1364 u28 28),Z2667,Z3979⟩,⟨Z546,(R u32 Z1608 32),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4079 u100 100)⟩,⟨(R Z824 u96 96),(R u101 Z1997 101),Z3495,(R Z824 u96 96)⟩,⟨Z1076,Z2349,Z3868,Z1076⟩⟩,⟨⟨(R u65 Z434 65),Z1430,(R u101 (R u85 Z2745 85) 101),Z3999⟩,⟨Z608,Z1728,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4100⟩,⟨Z901,(R u121 Z2096 121),Z3569,Z901⟩,⟨(R u21 Z1131 21),Z2375,Z3916,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1229 u96 96),Z2567,Z3940⟩,⟨Z497,(R u32 Z1512 32),(R u120 Z2839 120),Z4025⟩,⟨Z700,Z1822,(R (R Z3210 u122 122) u128 128),Z4127⟩,⟨Z967,(R u44 Z2224 44),Z3668,Z967⟩⟩,⟨⟨(R u65 Z126 65),(R Z1312 u28 28),Z2626,Z3963⟩,⟨Z519,(R u32 Z1554 32),(R u57 Z2919 57),Z4048⟩,⟨Z779,(R u101 Z1932 101),Z3328,Z4157⟩,⟨Z1038,(R u44 Z2242 44),Z3789,Z1038⟩⟩,⟨⟨(R Z190 u100 100),Z1373,(R u120 Z2680 120),Z3984⟩,⟨Z554,Z1659,(R u57 Z2953 57),Z4083⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2047 120),Z3510,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1080 21),Z2361,Z3887,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z450 65),Z1440,Z2771,Z4003⟩,⟨(R Z616 u108 108),Z1755,(R u57 Z3111 57),(R Z4106 u100 100)⟩,⟨Z921,Z2117,Z3577,Z921⟩,⟨(R u85 Z1156 85),Z2395,Z3921,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
