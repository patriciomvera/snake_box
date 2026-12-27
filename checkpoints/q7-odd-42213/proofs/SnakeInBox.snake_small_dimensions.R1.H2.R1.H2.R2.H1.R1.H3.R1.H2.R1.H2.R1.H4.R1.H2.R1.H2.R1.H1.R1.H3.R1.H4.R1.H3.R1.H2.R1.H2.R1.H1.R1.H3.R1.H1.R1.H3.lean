import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 10920940888539839889416) (lf 14832853147) (lf 100065759117336)) (node (lf 1155085) (lf 170428463505430) (lf 136904835915945) (lf 139649252048936)) (node (lf 47832447049751) (lf 1441185969645944864) (lf 2089150) (lf 139654620758136)) (node (lf 105014032031887) (lf 14832738501) (lf 3342661) (lf 105014032031887))) (node (node (lf 4630814725) (lf 1053944579064430754) (lf 14832738461) (lf 125354795368476)) (node (lf 113810124972175) (lf 136901614297241) (lf 13429788191944845393964) (lf 136351656640566)) (node (lf 1253401) (lf 1630279) (lf 3416479) (lf 1253401)) (node (lf 10805829789) (lf 1712209) (lf 3359063) (lf 10805829789))) (node (node (lf 10134560903) (lf 7449485359) (lf 59930162274341) (lf 12080021539)) (node (lf 29139004465171) (lf 4094074925) (lf 16040927409) (lf 138551887888456)) (node (lf 7969822186296669536392) (lf 8486466157489704943750) (lf 3178789) (lf 7969822186296669536392)) (node (lf 55528894341157) (lf 712789) (lf 3482023) (lf 55528894341157))) (node (node (lf 40133852274697) (lf 11215841098488869093392) (lf 1908841) (lf 1925283)) (node (lf 99516071190661) (lf 4228309039) (lf 1745077) (lf 139652339056726)) (node (lf 85835946946058649289785356) (lf 1695949) (lf 3506485) (lf 85835946946058649289785356)) (node (lf 56628540153895) (lf 14564384969) (lf 86871082516496) (lf 56628540153895)))) (node (node (node (lf 1597573) (lf 101716705222793) (lf 51132995575837) (lf 126454038577176)) (node (lf 95117487743109) (lf 105015777091735) (lf 16712016073) (lf 116560312827956)) (node (lf 118208171548823) (lf 55530505183301) (lf 1040509) (lf 118208171548823)) (node (lf 855771900802154638) (lf 15906480269) (lf 3490121) (lf 855771900802154638))) (node (node (lf 13221568645) (lf 3288702989) (lf 52232909938719) (lf 139648446742556)) (node (lf 7674566190327676371080) (lf 833265998702641304) (lf 16980484269) (lf 14228676692)) (node (lf 1261021641035644936) (lf 56629748359175) (lf 3383707) (lf 1261021641035644936)) (node (lf 10805813401) (lf 14027448521) (lf 3391845) (lf 10805813401))) (node (node (lf 11208351879) (lf 12819243183) (lf 1062977070777794724) (lf 1597603)) (node (lf 46730922074117) (lf 68723570810909) (lf 130857723101360) (lf 126458065109076)) (node (lf 17044376608787) (lf 12101532530700077023300) (lf 3408169) (lf 17044376608787)) (node (lf 99517413531813) (lf 1744981) (lf 3424633) (lf 99517413531813))) (node (node (lf 110510650499207) (lf 11879686313) (lf 66527500755017) (lf 16912769148)) (node (lf 7822122132367603810436) (lf 8523341855) (lf 16711884985) (lf 139653278580836)) (node (lf 103914386186381) (lf 1794255) (lf 3473719) (lf 103914386186381)) (node (lf 100617059377319) (lf 119311441666201) (lf 116557896908816) (lf 100617059377319)))) (node (node (node (lf 1335443) (lf 8560118009301034123400) (lf 16980353243) (lf 86871887822876)) (node (lf 918828892453707908) (lf 104465954168982) (lf 9150634525732254580904) (lf 136351522422836)) (node (lf 100615985488019) (lf 55531042021381) (lf 3162371) (lf 100615985488019)) (node (lf 2214846493) (lf 7449747535) (lf 3293515) (lf 2214846493))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 14832771233) (lf 116558836432926)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 13503584176538449985582) (lf 16644595832)) (node (lf 88520954929289) (lf 127008023060679) (lf 3473689) (lf 88520954929289)) (node (lf 1335331) (lf 14027432137) (lf 3539301) (lf 1335331))) (node (node (lf 1122313) (lf 16040452263) (lf 1612345848116068390) (lf 14228414548)) (node (lf 46732801122309) (lf 139100905971869) (lf 2040037) (lf 138552693194836)) (node (lf 102815008792731) (lf 12101532530700077006856) (lf 3522857) (lf 102815008792731)) (node (lf 99517413499013) (lf 1540282755446259734) (lf 3539321) (lf 99517413499013))) (node (node (lf 110510650499205) (lf 169328817643556) (lf 66527500738601) (lf 13087604776)) (node (lf 30238247673875) (lf 140200551866527) (lf 8389500989) (lf 139653412798566)) (node (lf 8117414157133615890572) (lf 1679437) (lf 3375425) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 14564368537) (lf 136349106503696) (lf 127004935774343)))) (node (node (node (lf 1409359877) (lf 1532077) (lf 14832804045) (lf 100066027552796)) (node (lf 43433863667727) (lf 101717107974297) (lf 1958123) (lf 109963377180726)) (node (lf 118208171532423) (lf 7822338331541218279556) (lf 3252619) (lf 118208171532423)) (node (lf 2214830105) (lf 16040714439) (lf 3391829) (lf 2214830105))) (node (node (lf 2617434119) (lf 8707709976289488437388) (lf 14765654176) (lf 136350046027806)) (node (lf 84672462880915) (lf 1548349) (lf 17114718415) (lf 117661166649416)) (node (lf 119309428007061) (lf 118211393151111) (lf 3490077) (lf 119309428007061)) (node (lf 1368227) (lf 1712329) (lf 3539303) (lf 1368227))) (node (node (lf 40134925950983) (lf 1450033) (lf 131407143297191) (lf 15302156388)) (node (lf 99516339626131) (lf 1135011022429847708) (lf 2072789) (lf 14362173526)) (node (lf 837756402579759250) (lf 8560262138234951729288) (lf 3375413) (lf 837756402579759250)) (node (lf 1368103) (lf 118761685827734) (lf 3441021) (lf 1368103))) (node (node (lf 92919001391241) (lf 1387141674136010772) (lf 16712016103) (lf 125355600674856)) (node (lf 47830836387863) (lf 140200551768223) (lf 139104060407996) (lf 16913358972)) (node (lf 86441664369572614550765582) (lf 100344827939109294114897932) (lf 3547567) (lf 86441664369572614550765582)) (node (lf 8486322024707295297670) (lf 136903761928345) (lf 10200834072) (lf 8486322024707295297670))))) (node (node (node (node (lf 1106053) (lf 10920940892388331929608) (lf 14765744282) (lf 13087473688)) (node (lf 24740957921293) (lf 170427993604118) (lf 16712016101) (lf 100067638165556)) (node (lf 100615582834835) (lf 1614019) (lf 17114710206) (lf 139654889193596)) (node (lf 105014031999119) (lf 15906480325) (lf 3408201) (lf 105014031999119))) (node (node (lf 9463472261) (lf 1417261) (lf 16980353181) (lf 126454307012636)) (node (lf 783713206245908614) (lf 101716973658265) (lf 15906676941) (lf 138550679928886)) (node (lf 10330320810210796666888) (lf 56630151028807) (lf 3514795) (lf 10330320810210796666888)) (node (lf 10805829785) (lf 44535523123217) (lf 3318163) (lf 10805829785))) (node (node (lf 11208302727) (lf 7449468967) (lf 1603340847951945796) (lf 12080930868)) (node (lf 29139004497941) (lf 4094074909) (lf 15906709713) (lf 139651399532616)) (node (lf 7969822190145161576584) (lf 1646665) (lf 3227941) (lf 7969822190145161576584)) (node (lf 55528894275589) (lf 745557) (lf 3252619) (lf 55528894275589))) (node (node (lf 40134926016521) (lf 97318524493969) (lf 66527500755045) (lf 16643981347)) (node (lf 117108257235077) (lf 4228309023) (lf 2039929) (lf 126459138850916)) (node (lf 85837127663781805736280084) (lf 1679555) (lf 3522869) (lf 85837127663781805736280084)) (node (lf 56627600613383) (lf 16711885015) (lf 10939924496) (lf 56627600613383)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 68725718556701) (lf 136349643374616)) (node (lf 95118293082253) (lf 101717107859607) (lf 16712016041) (lf 117659824472116)) (node (lf 100615582834823) (lf 55531042054213) (lf 1040505) (lf 100615582834823)) (node (lf 1318945) (lf 1695823) (lf 3162443) (lf 1318945))) (node (node (lf 13221601413) (lf 7315267629) (lf 52232641437727) (lf 10940039198)) (node (lf 7674638247921714299016) (lf 1116994424628740248) (lf 15906480301) (lf 14362894422)) (node (lf 1261025489527685128) (lf 56630687948871) (lf 3457287) (lf 1261025489527685128)) (node (lf 10805813393) (lf 1712335) (lf 3424613) (lf 10805813393))) (node (node (lf 11208417415) (lf 16040468655) (lf 1892455) (lf 13422362659)) (node (lf 46732801155093) (lf 103916399665309) (lf 130857454665904) (lf 14227955796)) (node (lf 32437673631771) (lf 12101424440460528091144) (lf 3424553) (lf 32437673631771)) (node (lf 95119098552453) (lf 1531274456545656852) (lf 3449251) (lf 95119098552453))) (node (node (lf 92919001325703) (lf 11879686289) (lf 66527500754985) (lf 17046683683)) (node (lf 7822230220957683957892) (lf 69823216672799) (lf 136904768684216) (lf 15435915366)) (node (lf 6936696433977169445004) (lf 1925327) (lf 3506487) (lf 6936696433977169445004)) (node (lf 127005338443943) (lf 136903762043033) (lf 117657408552976) (lf 127005338443943)))) (node (node (node (lf 1597587) (lf 8560118009301034107016) (lf 14832853149) (lf 10469269532)) (node (lf 1171471) (lf 101167352037526) (lf 893035) (lf 138550545711156)) (node (lf 118208171532435) (lf 11953868503918762827780) (lf 3187075) (lf 118208171532435)) (node (lf 18144022437905) (lf 7449731143) (lf 3342667) (lf 18144022437905))) (node (node (lf 1543577607) (lf 15906250925) (lf 14564335777) (lf 117658348077086)) (node (lf 1543675923) (lf 1414164371881811994) (lf 17114718439) (lf 16913031292)) (node (lf 101715631349911) (lf 118210990497927) (lf 3490073) (lf 101715631349911)) (node (lf 303139) (lf 14027432137) (lf 3359079) (lf 303139))) (node (node (lf 40133315338247) (lf 12819226767) (lf 1612349146650951718) (lf 14362001443)) (node (lf 86321931657363) (lf 139100905906333) (lf 2040021) (lf 139652204838996)) (node (lf 120407194837147) (lf 128107132035271) (lf 3244331) (lf 120407194837147)) (node (lf 125905692565637) (lf 14497276102) (lf 3187075) (lf 125905692565637))) (node (node (lf 92919001325701) (lf 169328817643540) (lf 57731139051561) (lf 109962437656616)) (node (lf 47830433718291) (lf 105015642808479) (lf 8389369917) (lf 16643981419)) (node (lf 1302559) (lf 5436448837) (lf 3408193) (lf 1302559)) (node (lf 127005875364007) (lf 16711885001) (lf 138548129792016) (lf 127005875364007)))) (node (node (node (lf 4630585349) (lf 1433763) (lf 16980353237) (lf 13087506460)) (node (lf 87420906365063) (lf 136901614297269) (lf 1941613) (lf 116560447045686)) (node (lf 118209782210711) (lf 8412634141899923931268) (lf 3293443) (lf 118209782210711)) (node (lf 2214830097) (lf 13893165199) (lf 3473749) (lf 2214830097))) (node (node (lf 4764917767) (lf 3288719399) (lf 14497218720) (lf 138549069316126)) (node (lf 1220629) (lf 4094124085) (lf 17114718383) (lf 125357748158536)) (node (lf 6789122479188201341064) (lf 127008023044231) (lf 3522845) (lf 6789122479188201341064)) (node (lf 1351717) (lf 14027399313) (lf 3178861) (lf 1351717))) (node (node (lf 22541666164741) (lf 3288719401) (lf 130857454854342) (lf 15435874339)) (node (lf 86321931657349) (lf 1135011022027194524) (lf 2072757) (lf 15772336214)) (node (lf 981886983952629915) (lf 8560262142083443769480) (lf 3391797) (lf 981886983952629915)) (node (lf 30239724216359) (lf 118761685827734) (lf 3383707) (lf 30239724216359))) (node (node (lf 110512261177481) (lf 846777897163456660) (lf 15638257865) (lf 126455112319016)) (node (lf 30238247673863) (lf 860289795624386718) (lf 2089087) (lf 17046683755)) (node (lf 88521357615255) (lf 14027432133) (lf 3178821) (lf 88521357615255)) (node (lf 1384489) (lf 9150562459341049888920) (lf 10939990040) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 10920940892388331913224) (lf 1810525) (lf 116558433779736)) (node (lf 42333143965709) (lf 1396149973036613654) (lf 15638241481) (lf 13087703092)) (node (lf 118207768879251) (lf 1630403) (lf 17114710206) (lf 118207768879251)) (node (lf 855771900802187414) (lf 13758931085) (lf 3424585) (lf 855771900802187414))) (node (node (lf 10000343173) (lf 3288703013) (lf 139103053652125) (lf 136349911810076)) (node (lf 927837191354310790) (lf 136901614280857) (lf 15906676909) (lf 139650191573046)) (node (lf 10330320810210796666888) (lf 56630687899719) (lf 3547567) (lf 10330320810210796666888)) (node (lf 10805829777) (lf 44535388905489) (lf 3514795) (lf 10805829777))) (node (node (lf 13355786375) (lf 7449600047) (lf 1603340847951945764) (lf 12214255651)) (node (lf 46731190542357) (lf 8389107765) (lf 130857723298000) (lf 117661971955796)) (node (lf 7969822190145161560200) (lf 40136939708425) (lf 3309861) (lf 7969822190145161560200)) (node (lf 88253503491431971867082756) (lf 696339) (lf 3375481) (lf 88253503491431971867082756))) (node (node (lf 40134926082057) (lf 11879702697) (lf 57731273498697) (lf 16644333688)) (node (lf 117110136316053) (lf 8523341879) (lf 25233924200) (lf 136354743648356)) (node (lf 85837127663781805736230924) (lf 1794253) (lf 3359031) (lf 85837127663781805736230924)) (node (lf 56628540203047) (lf 14564384921) (lf 98965710602256) (lf 56628540203047)))) (node (node (node (lf 1335431) (lf 8560081976655523119240) (lf 68725718491165) (lf 138548666662936)) (node (lf 112710479126669) (lf 105015642742935) (lf 15638012073) (lf 125356405981236)) (node (lf 118207768879239) (lf 55530236715013) (lf 1024121) (lf 118207768879239)) (node (lf 18144022470681) (lf 5436465223) (lf 3195211) (lf 18144022470681))) (node (node (lf 13221666949) (lf 7315234853) (lf 69825364353055) (lf 98966650126366)) (node (lf 7674638256168252850316) (lf 1116994424628641944) (lf 9298226494919463764140) (lf 15302418532)) (node (lf 1261025489527668744) (lf 56630687883271) (lf 3375385) (lf 1261025489527668744)) (node (lf 10805780625) (lf 14027448465) (lf 3457381) (lf 10805780625))) (node (node (lf 13355901063) (lf 12819226791) (lf 1612349146718330950) (lf 13423108168)) (node (lf 29139004465157) (lf 139100906021021) (lf 129757943038128) (lf 15772319828)) (node (lf 50029859676187) (lf 12101532526851584983048) (lf 3457321) (lf 50029859676187)) (node (lf 125905692598437) (lf 990910679573102740) (lf 3473785) (lf 125905692598437))) (node (node (lf 110511187370119) (lf 11879653521) (lf 57731273269289) (lf 17046986878)) (node (lf 1237015) (lf 105015911309471) (lf 2072701) (lf 136354877866086)) (node (lf 8117288054694580748428) (lf 1794243) (lf 3522871) (lf 8117288054694580748428)) (node (lf 100616656707719) (lf 14564368585) (lf 125353990062096) (lf 100616656707719)))) (node (node (node (lf 873787397950718084) (lf 10994736881380318609442) (lf 121510733455517) (lf 10940022812)) (node (lf 17043571204103) (lf 104465886920854) (lf 909419) (lf 139650057355316)) (node (lf 118209782145171) (lf 125907571875973) (lf 3195139) (lf 118209782145171)) (node (lf 2214846489) (lf 14027448519) (lf 3391821) (lf 2214846489))) (node (node (lf 2617319431) (lf 15906218149) (lf 14765719760) (lf 125354929586206)) (node (lf 10134659219) (lf 12819341499) (lf 16040911055) (lf 17047249022)) (node (lf 119307817394325) (lf 127007083520135) (lf 3522841) (lf 119307817394325)) (node (lf 319523) (lf 1712333) (lf 3408231) (lf 319523))) (node (node (lf 22541666164743) (lf 16040583343) (lf 131407277777095) (lf 14362632278)) (node (lf 99516071190675) (lf 1135011022429913260) (lf 2039989) (lf 125358687682646)) (node (lf 120407060603027) (lf 114912455598217) (lf 3309867) (lf 120407060603027)) (node (lf 125906229436549) (lf 118761685827734) (lf 3219847) (lf 125906229436549))) (node (node (lf 110511187370117) (lf 169328347742228) (lf 66527500509225) (lf 116559507521576)) (node (lf 17044108140551) (lf 140200551833775) (lf 68726792364093) (lf 16644923512)) (node (lf 86441664369572614550798358) (lf 7315529805) (lf 3440961) (lf 86441664369572614550798358)) (node (lf 6715398561535624495238) (lf 14564270233) (lf 139647641436176) (lf 6715398561535624495238)))) (node (node (node (lf 2483200005) (lf 1532079) (lf 14832803997) (lf 116558702215196)) (node (lf 113809185431687) (lf 101717107875993) (lf 68726792429645) (lf 117659958689846)) (node (lf 118209782145159) (lf 8412670170696942895236) (lf 3326211) (lf 118209782145159)) (node (lf 2214797329) (lf 16040714383) (lf 3490133) (lf 2214797329))) (node (node (lf 79187223900077411688054791) (lf 4228259887) (lf 120960776274080) (lf 139648580960286)) (node (lf 29138736029715) (lf 8389107771) (lf 9372022478413690945710) (lf 126457259802696)) (node (lf 7969714099905612644488) (lf 7896134315035445444742) (lf 3408159) (lf 7969714099905612644488)) (node (lf 55528894308389) (lf 14027399313) (lf 3342701) (lf 55528894308389))) (node (node (lf 40133852209157) (lf 3288719377) (lf 130857454854310) (lf 15436374118)) (node (lf 99516339658901) (lf 1564735) (lf 1876181) (lf 136353804124246)) (node (lf 981886983952621714) (lf 8560262142083443753096) (lf 3424565) (lf 981886983952621714)) (node (lf 56628003282983) (lf 14430027926) (lf 3244417) (lf 56628003282983))) (node (node (lf 110512261243017) (lf 1499191) (lf 15638257833) (lf 136350717116456)) (node (lf 47830433718279) (lf 516157) (lf 2089198) (lf 17047576702)) (node (lf 105014166282391) (lf 14832771277) (lf 3227973) (lf 105014166282391)) (node (lf 10920688686960707141640) (lf 1794139) (lf 92369177608216) (lf 10920688686960707141640))))) (node (node (node (node (lf 1335429) (lf 101716705222823) (lf 51133398294557) (lf 117657945423896)) (node (lf 86321394720901) (lf 105015777091751) (lf 15638241449) (lf 109963242962996)) (node (lf 100615985504407) (lf 1613893) (lf 8523849849) (lf 100615985504407)) (node (lf 855771900802187406) (lf 15906611405) (lf 3457353) (lf 855771900802187406))) (node (node (lf 11074084997) (lf 4094042157) (lf 9298154428528259072156) (lf 138548935098396)) (node (lf 6493974569610265067656) (lf 136901614182553) (lf 16980484301) (lf 13423370312)) (node (lf 1261025489527685140) (lf 47833655336967) (lf 3358983) (lf 1261025489527685140)) (node (lf 88521223381137) (lf 14027448521) (lf 3375461) (lf 88521223381137))) (node (node (lf 10134610055) (lf 11879702695) (lf 1603338648727093284) (lf 12215148598)) (node (lf 29138736029701) (lf 8389107741) (lf 130857723297968) (lf 125358553464916)) (node (lf 1269787) (lf 57729259986953) (lf 3375401) (lf 1269787)) (node (lf 88255274378863047984037892) (lf 745491) (lf 3408249) (lf 88255274378863047984037892))) (node (node (lf 84122371432583) (lf 11879702673) (lf 57731273498665) (lf 16912449571)) (node (lf 99516339626117) (lf 4228243487) (lf 16712016057) (lf 138553766936676)) (node (lf 103914654638235) (lf 1695939) (lf 3408183) (lf 103914654638235)) (node (lf 56628540137479) (lf 136903762043081) (lf 13087408144) (lf 56628540137479)))) (node (node (node (lf 1597575) (lf 8560118005452542083208) (lf 14832853205) (lf 139648178307096)) (node (lf 918828892453732493) (lf 104465954168998) (lf 136904835670185) (lf 126455917625396)) (node (lf 118209782161559) (lf 55531042086981) (lf 211114689265784) (lf 118209782161559)) (node (lf 18144022470673) (lf 6376005711) (lf 3244363) (lf 18144022470673))) (node (node (lf 13221798021) (lf 11879686309) (lf 14832836817) (lf 13087522846)) (node (lf 7674638256168252850312) (lf 1531963) (lf 1957999) (lf 15436636262)) (node (lf 88520954929301) (lf 118211393167559) (lf 3408153) (lf 88520954929301)) (node (lf 725166411895472272) (lf 14027448465) (lf 3506533) (lf 725166411895472272))) (node (node (lf 13356032135) (lf 11745419407) (lf 1612349146718330918) (lf 14227767331)) (node (lf 46732801187861) (lf 103915996946589) (lf 2072825) (lf 136353669906516)) (node (lf 87421711769747) (lf 12101532530700077023240) (lf 3506473) (lf 87421711769747)) (node (lf 99517145063557) (lf 1761367) (lf 3506553) (lf 99517145063557))) (node (node (lf 84122371432581) (lf 1482805) (lf 66527500738633) (lf 98967321215016)) (node (lf 17044108140563) (lf 140200551866551) (lf 8389501021) (lf 138553901154406)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 3391803) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 16711885013) (lf 126453501706256) (lf 127005875314855)))) (node (node (node (lf 1089541) (lf 1433773) (lf 139103053766813) (lf 98966515908636)) (node (lf 25840603766799) (lf 101717107974313) (lf 1941739) (lf 13087719478)) (node (lf 100615985488007) (lf 8412670172896167502018) (lf 3227907) (lf 100615985488007)) (node (lf 2214846481) (lf 16040730831) (lf 3375445) (lf 2214846481))) (node (node (lf 4764803079) (lf 15906218125) (lf 14765719712) (lf 126454441230366)) (node (lf 10403111059) (lf 12685107355) (lf 16040911023) (lf 116561655005256)) (node (lf 119307280490633) (lf 127008023109831) (lf 3440925) (lf 119307280490633)) (node (lf 1351843) (lf 14027432081) (lf 3457383) (lf 1351843))) (node (node (lf 40133852209159) (lf 16040452239) (lf 128108608413863) (lf 15301640227)) (node (lf 117108257235091) (lf 1135011022429913244) (lf 2072805) (lf 126458199326806)) (node (lf 120409073885339) (lf 8560262142083443769540) (lf 3211569) (lf 120409073885339)) (node (lf 8412526040113556504708) (lf 14497276054) (lf 3416479) (lf 8412526040113556504708))) (node (node (lf 110512261111941) (lf 1387141674136010772) (lf 15638257893) (lf 117659019165736)) (node (lf 30238650343447) (lf 140200551833759) (lf 1711436585126035516) (lf 16912449643)) (node (lf 86441664369572614550798350) (lf 7315497029) (lf 3506497) (lf 86441664369572614550798350)) (node (lf 8486285992611741450374) (lf 16711884953) (lf 85772107743256) (lf 8486285992611741450374)))) (node (node (node (lf 4630683653) (lf 1532067) (lf 16980353229) (lf 117658213859356)) (node (lf 96217938927759) (lf 136901614297257) (lf 68726792429613) (lf 125356540198966)) (node (lf 6715326495144419672198) (lf 8412670172895966150788) (lf 3350935) (lf 6715326495144419672198)) (node (lf 88521357631633) (lf 1071971074416623758) (lf 3539285) (lf 88521357631633))) (node (node (lf 9597689991) (lf 3288719375) (lf 1876069) (lf 11275624488)) (node (lf 46730922074131) (lf 68723570860085) (lf 16040960209) (lf 136352864600136)) (node (lf 7969822190145161576596) (lf 8486430125394151096454) (lf 3490079) (lf 7969822190145161576596)) (node (lf 55528088969221) (lf 1712273) (lf 3211631) (lf 55528088969221))) (node (node (lf 22541666230281) (lf 3288670225) (lf 127558852591782) (lf 1925155)) (node (lf 117108525703317) (lf 4228341815) (lf 1876149) (lf 138552827412566)) (node (lf 1286173) (lf 1486246157188972620) (lf 3473717) (lf 1286173)) (node (lf 30239321546759) (lf 14564384981) (lf 85771570872336) (lf 30239321546759))) (node (node (lf 7379454317793297612932) (lf 170428463505446) (lf 136904835915977) (lf 138549740404776)) (node (lf 47832447000599) (lf 499745) (lf 17114710206) (lf 138555109113976)) (node (lf 87421577519247) (lf 15906513101) (lf 3293509) (lf 87421577519247)) (node (lf 10920940892388331929636) (lf 778331) (lf 98966247473176) (lf 10920940892388331929636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x39c0e882cf04f5 0x1c162eb85a883a3 0x14b429485a107a1 0x32c13947078256) (w 0x16862ed85a08e13 0x14b4385c5db0ac9 0x1c3e09382810e1b 0x40414047118196)) (q (w 0x1c5608483d68e27 0x9ca38bc32f07a9 0x1a4a38cc2c30186 0x136c37f471b899e) (w 0x172c29b471d89aa 0x175c2b945378aba 0x1c861dc84348e3f 0x19f2247c48f09d5))) (q (q (w 0x1ada391c2a3054a 0x1572392c3f507e2 0x1c2c2ac455d8b96 0xa42394c27f0e4f) (w 0x175c2cc472b85ee 0x59429b82768b33 0xc0438f855a8a6f 0x1cb619883d88e3f)) (q (w 0x1c8c33782a70d21 0xf6e19983da8e47 0x15c2397c3b906b5 0x157413c47318e16) (w 0x13aa399c3010aea 0x159413f47358912 0x1c6e26a871a8e6f 0x1ce634880e50d9d)))) (q (q (q (w 0x1b3a291c5230a71 0x1a2229cc4cf09b2 0x164239dc4db09b2 0x8541af85550b46) (w 0x136c26786908b23 0x1cfe19980148e7b 0x9d23a0c1c904f5 0x175c2e347298e52)) (q (w 0xdec1ad47438ab6 0x175c2ad474586b2 0x199435880148e8f 0x1d2625384f88d63) (w 0x16942b04425884a 0xbbe17782208e97 0x1cfa2cec5a50b39 0x126c27c473f860a))) (q (q (w 0x17262e585c88e9b 0x16ca3a7c5990b8d 0x148c0b047518bb6 0x107c21a41618ac2) (w 0x15562aa82148ea7 0x12f23aac1a30875 0xe0c26247578732 0x5560aa84028eb3)) (q (w 0x1d6e25482690999 0x18be315862f0029 0x1d760dc82930c8d 0x17622aec55d0bb1) (w 0x1441ae45d98b96 0x17fc14d86008ebf 0xa8415286828ec3 0x36c0a247618ec2))))) (q (q (q (q (w 0x152c2e585748ec7 0x16162e585848ecb 0x154c3b3c5c30a2d 0x172c2a547698002) (w 0x43b3858e8a97 0x105c20145cb86be 0xb4c110476782a6 0x6f4223476b859a)) (q (w 0x147628f851c8edb 0x147e29085a90885 0x14860de8473088d 0x9ca2d4c2c50e11) (w 0x8cc262476f858a 0x131425687718996 0x91c10381f48ee7 0x16262d28588840f))) (q (q (w 0x149429a454f8a9e 0x1dd606286168a6b 0x145e28c85170001 0x12b228cc5290e6d) (w 0xdfe26384cb06fe 0x612263c4730699 0x194263473782a2 0x1a1c185868c898f)) (q (w 0x1a7c18586988eef 0x154629285508ef3 0x9d22b6c5250ad9 0x14942b1477b8196) (w 0x158e3b482148a4b 0xd7a10ac5530429 0xb2c11045538b1e 0x133c38142cb859e)))) (q (q (q (w 0x1da60a984028b1f 0x1df62ad85d70a5d 0x1dfe07b82eb0e21 0x14c42c3c5c10b0d) (w 0x1dd606587748f03 0x23c1c5990a5d 0x1b9a288c5130a22 0x144e268871b037a)) (q (w 0x14c42a6c5c10a99 0x1e1e0d9877a8f0b 0x81a3c4c2e30509 0xc1c1a542078372) (w 0x141617b85048697 0x8023c5c0c70259 0xa0a3c6c1bd08e6 0x2b2294c5290aca))) (q (q (w 0x1d2c13945658116 0x1e04095474b8a66 0x1e3e13580ac8f03 0x1e323c8c0650f19) (w 0x131e03284c70a9e 0x13aa2a7c14f0171 0x176c2a343f987f2 0x7d410b837e8f1b)) (q (w 0x1e4e171827e86ff 0xb52053c24f014d 0x86416d4795856e 0x13441bf42d785ae) (w 0xa841538207099e 0x6e437e83f709d6 0x13f2103c04f09fa 0xf0436942db88b2)))))) (q (q (q (q (q (w 0x1b8407683d686ff 0x175c2b383c10506 0x1b4c16287090ab6 0x1e5e26784d30e06) (w 0xfbc1bfc37f0dc1 0x1a521f7c79707c6 0x183c35283ef09aa 0x116410382db03b2)) (q (w 0xc2c26343ef88ae 0xfcc37486d30d86 0x131e27584d109a6 0x9641c1875f03f9) (w 0xee426584c50ee6 0x7f43c886c283fb 0x9e42ad85d70a92 0x1b4c16281bd0196))) (q (q (w 0x134c27487030dd2 0x131c37e84cf09a2 0x7bc34084d50d2a 0x81c16d860f07de) (w 0x116422b832103b2 0x81e12780a483fb 0x164216dc0650405 0x4921f7c14b029a)) (q (w 0x17642d541258f06 0x13a608a83d8898f 0xa4a2adc1150d61 0x7da2d5c04d009e) (w 0x10c0a145d9849a 0xa442d585d88ebf 0x16ae08783d90526 0x9de06782c904ed)))) (q (q (q (w 0x176620f83b10879 0x16da0a6c14d02c5 0xeac21d45b78b82 0x1e5e087875c8f23) (w 0x104c21b45ab8b56 0x16ce3c685b28f33 0x1d8a3c6c4890d6d 0x25c2b1479b80ea)) (q (w 0x5e40a58149012a 0x9da04bc18f02ea 0x115c14941758abe 0x17042d6417987b2) (w 0x50c012813e84ef 0x16b623c84ea88af 0x9e012802704f5 0x1e7623a846b0d79))) (q (q (w 0x117a3cfc3e50285 0x147400047a1808a 0x59404183ee8a3b 0x622041c18f02c6) (w 0x12cc0fb47a3813e 0x1e9627f828f0976 0xb62177c2f505dd 0x142438042d9843a)) (q (w 0xa4412682928f4f 0x1eae17782908f53 0xd6a3d6c32508a1 0xf2a3d7c3b908f6) (w 0x9f43cb4125824a 0x1ec626a86648f2f 0x1cd23d9c30706ad 0xcd43d7473587e6))))) (q (q (q (q (w 0x143423a86c0866b 0xb7428047af89ca 0x1ede083872a8f6b 0x1ee611082f10a01) (w 0x1eee360830b0dcd 0x12f2103c049040d 0xc141a044bd8932 0xcfe182833e8683)) (q (w 0xc5a19ec3050679 0xc0c18f43178606 0xc661818318863f 0xc7218dc3030635) (w 0xf8438b431d8606 0x7d60dc81f48e2f 0x7da0fcc1b903f1 0x125c25641f78372))) (q (q (w 0x75e0db81d6892f 0x144a256c4990ead 0xa643db4513899e 0x128624984a08eaf) (w 0x12c20e2c1b30389 0x6cc0e344b1892a 0x1ede08c83da838f 0x1e223d6c4650f59)) (q (w 0x9f42d547898202 0x146e28d80008b57 0xf2000c5150001 0x14ac01e45158a4e) (w 0xace2b782b2807b 0xd7a293c58b06bd 0x164c1af452b8b1a 0xde62ca837886bf)))) (q (q (q (w 0xaca28ac5db0a29 0x175c1bc42b38bae 0xf62e0803c86f3 0x14fa299c5a50a65) (w 0x15e429d453f8b4a 0x149e2e985268a77 0x14aa000c5d50001 0x170c2a1452b8baa)) (q (w 0x15be2e1857c8a87 0x146a2bcc5a30afd 0xd9c00a451b8b46 0xc0e181801486cf) (w 0x52182c3050029 0xdb400a436386c6 0x15f6338801486db 0x522bfc6ad0029))) (q (q (w 0x1aa400a458b8d4e 0x164e35980148b1b 0x522cac6b50029 0x1a5c00a45a38d56) (w 0x170635780148b4b 0x522e1c6030029 0x179c00a45d38d0a 0x5630d80148bab)) (q (w 0xdba009c01306dd 0x241b745d78c92 0x3e007836e8013 0x15f21b7c6610bad) (w 0x19642bf457d8c7e 0x162e326858a8aff 0x164a2c6c6510b19 0x19b42ca45938cd2))))))) (q (q (q (q (q (q (w 0x168e32a85a28b2b 0x17022d2c6470b49 0x17ec2e145c18cba 0x174e32185d28b87) (w 0x522eac5e30ba9 0x1cc418040158c2a 0x9c22ebc2e30e26 0x1b419a45db837a)) (q (w 0xb0c162862680db 0x11d423886ba866b 0x179e3a385da8bc7 0x2400780130d61) (w 0x1c1422246038dea 0xee418a835c8c37 0x40c181463f890a 0x40c35846478216))) (q (q (w 0xb8c38946498216 0x19c63a182728cc3 0x124c11583770b21 0xde2115c445088e) (w 0x10341848085074a 0xc2c3614379893a 0x11bc374440d8dd2 0x11bc35b46858d86)) (q (w 0x142c38146978d8e 0x10d2354c50d0d4f 0xb0c2eb46ab8756 0x1ab62bd83128baf) (w 0x172e1e283c30b95 0xf2a357c0c50795 0x1ad609686b38f06 0x158a398c74704e5)))) (q (q (q (w 0x113a0eec1dd03c6 0x12bc27e41e383c2 0x53c08980b88e87 0x15342e6478381b2) (w 0x2fc07781268f7b 0x1f0638582808f7f 0x242387c0f70e1d 0x7842284091870a)) (q (w 0x1f1619783d28f87 0x1f1e032830b06a1 0x1bf4004800f0b29 0x156e08e855a8f93) (w 0x124c29385bb0941 0xc4c28e85808927 0x12cc27e4581803e 0x1f2e17b85008b77))) (q (q (w 0x1f3624e830f0a3d 0x113a01dc03b08a1 0x173211dc2410476 0x906272844504ee) (w 0xc3e1e5830f0b95 0x174201cc0390075 0xcc422d403b8a6a 0xc0a3e7c4b308f6)) (q (w 0x194096402f805e 0x1f4e00e82008fa3 0x1f560df805b0409 0x147a017c1b7005d) (w 0x13f20dbc37306ea 0x16dc2e643738972 0x2841d780ac86eb 0x17360098304875f))))) (q (q (q (q (w 0x11723ebc4b308b9 0x168a0f9c4b703e6 0x1b6c0098009001e 0xccc08e83d88db7) (w 0x1f6e17785008fb3 0x80a3eec1d90401 0x161c1a847df8b66 0x6ec3ee47e18a62)) (q (w 0x78c1c984508fbb 0xd6a1c9c1e108ce 0x15b42dc47e38662 0x4ac38682848fcb) (w 0x146628c85468e1b 0x1f223b2c7650601 0x1c323e4c6fd0026 0x1142386c2e301ee))) (q (q (w 0x1f7e23381e10fbe 0x4aa3f3c11b0e55 0x13f437e47858f0a 0xc841ee47e98932) (w 0xccc2e647eb81da 0x99c05645cd865e 0x1d1418f83588fdb 0x116c12881f48e8b)) (q (w 0xa41ab41f588be 0xc7c1ab402986b6 0x1fc625c87728fdf 0x1fce133809f0159) (w 0x1fd625d82f909fd 0xc26184849d0885 0x1fde07b82e30501 0x1fe617081e504fd)))) (q (q (q (w 0xe361c8838d0899 0x12c21c8c3210691 0x8c05644b18b7e 0x8b40e245bf815e) (w 0xc4406483ca8ff7 0x116c0fe845c8ffb 0xe6419f41fd89f6 0xe9c21d445588aa)) (q (w 0x2006267867e8fff 0x19f2401c4970991 0x5e42d548058a16 0xf9438a4179821e) (w 0x1e8602187a08b57 0x502251c4a30999 0x512403c2930086 0x43c1ec480980de))) (q (q (w 0xe461c883d29017 0x19ee33984690cf5 0x10609f80410289 0x203614781d90f59) (w 0x124a357c30b0d5d 0x1d44226480f845a 0x204e1dc84cc9023 0xf8440ac3b90875)) (q (w 0x20660da827e902f 0x10da40dc6b3024d 0x1cc3b1481d8352 0x207e06181268ec7) (w 0x20861dc83e10869 0xf5a411c3bf0871 0x12e4281482587ca 0x20a60678272904f)))))) (q (q (q (q (q (w 0x16c23f7c0290fdd 0xf8c1eb482b8a4a 0x20be19b83d2905b 0xf5a418c1a50875) (w 0x16a2026c3d3009a 0xcec22f48338a4a 0x12c1f383d88677 0x20d60d0843687b3)) (q (w 0x7f241bc2e50501 0x13fa0fec4790966 0x18409548398966 0xce619c83dc9077) (w 0x18fa41ec47109c9 0x4341ed463f80ea 0x20fe0cc812687b7 0x21060d48423086d))) (q (q (w 0x10d2421c3b50869 0xec421a4845874e 0x211e24584ea8763 0x9c2424c5850ae9) (w 0xf6422f484b858a 0x7d623f833103ea 0x12421d4c3a90995 0xcfc1e943d983f6)) (q (w 0x12461dc835c88ff 0x1392403c10b100d 0xfdc275484d8b8e 0x43c1fb83d6909f) (w 0x214e12f820490a3 0x2132412c10f1049 0x11440548558e0a 0x21660d4813a90af)))) (q (q (q (w 0xc7a42dc2f70529 0xe0e1ab80290706 0x1fc61b083ab0fe1 0x3c00480130b19) (w 0xbbc27f46cd8d9a 0x354070858c90bb 0x34c06d858c90bf 0xb7c059856290c3)) (q (w 0x218e13f87f90506 0xd741cc80450681 0xa7c247486586ae 0x219e2088402891f) (w 0xf520c6c18d103d 0xb5240fc10f07ca 0x212a10ec217043a 0xec27242d58366))) (q (q (w 0x1434331484b824e 0x21ae185844690d3 0x142c335486d8366 0x21c6285866290df) (w 0x2ba01dc03b0259 0x196a439c3bf035a 0x6d4190833108a2 0x21de02f812c90eb)) (q (w 0x198c28684db0ccd 0x7ec156487989aa 0x20663da8818855b 0x152243dc5090cd5) (w 0xe6419e461b8c36 0x1ac09d433d88ba 0x12e41d4487d8216 0x21e416a86408753))))) (q (q (q (q (w 0x1434269866290ff 0xee43aa48818c9e 0x221614186449107 0x2202441c3f51105) (w 0x136432748818782 0x220433383c1110f 0x22261f6843c9103 0xa2416e82850c89)) (q (w 0xf5c275850101da 0x220432981b507c6 0x190416a85590e16 0xb56267866710f2) (w 0x192c436882b10fd 0x134c32784610912 0x133c33384d10cae 0x133c333887b05aa))) (q (q (w 0x33c420861285ab 0x136432781b304ea 0x21b2420c8790c82 0x21b616a866308de) (w 0x1cb4076810f1109 0x21ee4408653036a 0x118c22388750f65 0x6cc1dc887b0cb6)) (q (w 0xb5433188810ca6 0x1d4413b886d0c96 0x21042ac855f0e16 0x136432784d70cae) (w 0x195e082872c8c9f 0x220432983e50c9d 0x19043c388868c9f 0x12a427c472d90f2)))) (q (q (q (w 0xbd4177876b0f0f 0x197c0d884230a02 0x1ece16a866310de 0x1cb2436c2d510e1) (w 0x21b433588190e4e 0x193c2fc87b30c8a 0x129c1da84cc8f67 0x113c1a3864a9033)) (q (w 0x12a432d881308a6 0x4b439982590966 0x191417782c30332 0x13f416e84af0e52) (w 0x197c0d881b50a02 0x158429985590ea2 0x1ecc30980c304ea 0x21e4320864f0bf2))) (q (q (w 0x6c6436866b0366 0x13942e885251081 0x6c423082d50cc6 0x6ce440865307ca) (w 0x6d60d683bf0875 0x6ce0d9872d0bf1 0x198c0d987471099 0x199c0d8846105aa)) (q (w 0x6c416a88688363 0x6ce072885e8363 0x1b216ac3e90cad 0x118c01c406d87ea) (w 0x113e1fa863e868f 0x175a229c29d10f9 0x118c12045d78322 0xf6e1f483da8483)))))))) (q (q (q (q (q (q (q (w 0x1f1a1b5c36b0fe1 0x119c0f145f988e6 0xd64016874483c7 0xd663ce867a805b) (w 0x184e23188550ed9 0x158a31fc67109c9 0x8f415880b30072 0xa0c0ff827504e2)) (q (w 0x15b42a8852504fe 0x9c211ec1b103c2 0x149411e81ff044e 0x7fa113c1e10aa2) (w 0x119c11d82450a32 0x146a11dc1e303c2 0xa0c00f80390166 0x1c143858275088e))) (q (q (w 0x6f42a485470e8e 0x7e0d881e108ce 0x1494113801904e9 0x146c1e283128073) (w 0x111400d834506ee 0xdc01c85b1088e 0x15542bc801f0402 0x8ec0f0846708a2)) (q (w 0x6c40f18495037a 0x15bc2e58312803f 0x2ce0d883770aa6 0xf1c28883c30d59) (w 0x11141a283770166 0xe4c01c85b1088e 0x80401b81e3092a 0x6c40f0846708a2)))) (q (q (q (w 0x9d441584468167 0x10e41dc83fa844f 0xc94226423b886e 0xee41f68434847b) (w 0xac61f281b4848b 0x3ae005800301d5 0xd163d687e50505 0x4fa1c9c0e11011)) (q (w 0x10e21e3c10501aa 0xf5228cc3b50842 0xf5a1eac04b009e 0xcc41e945638226) (w 0xedc1d680088adf 0x3e40ca812a8af3 0x25e0d880968c83 0x20a1f7c1b107dd))) (q (q (w 0x6c40ee40838362 0x8ae0d8822a83bb 0x2288c1b10a21 0x6c42e540018362) (w 0x14760d8851c8b97 0x146a28bc1b10a2d 0x6c42aa451b8362 0x8560d882148aab)) (q (w 0x1642187c1b1061d 0x6c42c045918362 0x6c60d888628b03 0x191606980db0d61) (w 0x192e36a81bd0ced 0x71e0e3851b0a89 0xf5a1bac37503c5 0x6f413a464f822a))))) (q (q (q (q (w 0x195e061861c8ca7 0xa643d4465b8196 0x9cc00e81c68cbf 0x74c224401d84e2) (w 0x7c60f8833a83a7 0x20a2047c237011d 0x3fc140433b8586 0x174429282748cc7)) (q (w 0x19ae0de82048ccf 0x19c627287bd0405 0x19ee0a180b50289 0x51213fc1e104fd) (w 0x36c09d46ad81c6 0x12e025875e8e53 0x10e2396c50b0fd1 0x133c37c4745883a))) (q (q (w 0x126427e46f98a12 0x1cc0e7820e8933 0x1cb437c86f48ebf 0x11fa24cc4990dfa) (w 0xb1413c46f5809a 0x1bf6185876c8df3 0x9c2396c0cb0e61 0x110a3cec1bd0e4e)) (q (w 0x7123d4c4470ff6 0xc4422345458a8a 0x32c31f47b3837e 0x1f1e03283508f7b) (w 0x77e10a81df0a2d 0xa0a3f4c2970521 0x1ca23f8c0ff006a 0xe4100472980e6)))) (q (q (q (w 0x93c0fb4039837a 0x216c17b81890092 0x216c308424f8342 0x14123fdc6190c52) (w 0x1f2c34a45058966 0x9e2404c6830c5a 0x18a2414c1bd0586 0x135c34948418a16)) (q (w 0x136c306484d8d1a 0xfd440e48558bfe 0x218e1dc835690bf 0xa64149486988f6) (w 0x6600c87d290db 0x9c23e9c1ab1045 0x1240fb42bf857e 0x21be1fa88148093))) (q (q (w 0xa3a42fc42310bd 0x126411048718372 0x1dae24c876a8443 0x1dca165c4990595) (w 0x126417747738932 0x1ee624c87b885df 0x223d5c4990f55 0x126400740098932)) (q (w 0x4e24c8012801f 0x1f6a2e6c4990b99 0x126442e47db8932 0x126624c857890bb) (w 0x15522bcc0090ba5 0x4c2c9487585c2 0x4c00785c090f3 0xbe43dc487b8012)))))) (q (q (q (q (q (w 0x3c2bc42f98a02 0x4c2be45798026 0x12fc27e487d8012 0x21e243fc43909f2) (w 0x155243cc009001e 0x177a15dc2bb0582 0x33c2ff4881833a 0x13e22fbc7750bee)) (q (w 0x123440948858ed6 0xbbc1658740910f 0x7b4436474185ea 0xa34280488b8216) (w 0x21fe3b5887e911b 0x223e13282690441 0xbb617982ed0441 0xd04448c39909f9))) (q (q (w 0x221625d88849127 0x11641a04895897e 0x7041384459809e 0x16ec37748978582) (w 0x21f6007887c9133 0x8601082c1038d 0x71e05f80c90a39 0x882160c3ab0871)) (q (w 0x4fa39bc2ed0e6e 0x190a44dc1070346 0x44435847b18f62 0xcf422f4111822e) (w 0x314305433d8902 0xfdc09f489d8c4a 0x8c4177489f8352 0x183a450c28f0416)))) (q (q (q (w 0x3a2451c629018a 0x3a605a80030216 0x180a25bc4b708b9 0x3642a748a58826) (w 0x22a61df843c914f 0x22ae039806b0b25 0x22b606e82cb04f5 0x8bc19e800303ad)) (q (w 0x4a0ebc20f0422 0x4aa117c4130842 0x108c41a47e18fc2 0x22be1fb8846906b) (w 0x2292458c5bb0dd9 0xbc444748a58842 0x104420f857885e3 0x53e0a786b0911f))) (q (q (w 0x49a19ec1ef0679 0x22d613c88b38efa 0x1bfa45bc24703f1 0xeac30148b98a12) (w 0x22f61da843c9177 0x22ba1d9c3b30999 0xfcc40a48af854e 0x23060ca8126917f)) (q (w 0x75a461c7470675 0xa7c0f7833d0f42 0x1c420ebc4d10902 0x22fa0f7c19505c6) (w 0x230c2b3433d8342 0x9cc010877a8903 0x107c30140218196 0xb7c43a477b8822))))) (q (q (q (q (w 0x21d626b86e48f43 0x2302462c3f70875 0x33c31448c181f2 0x15443a880b2918f) (w 0x6f422285b10b4e 0x232e208887c9193 0x2ca466c52504f1 0x1c142a685b70f66)) (q (w 0x1ece0de85670ad2 0x20e0b280850105 0x4c004800f0b15 0x233646685d0810b) (w 0x1f223bec77d04f1 0x100a467c4b3096a 0x12a411088d182ae 0x1ece3d9827e91a7))) (q (q (w 0x1dac16984bb10b9 0x1116233844485a7 0xa4246ac18b0475 0x41c0a148d785da) (w 0x6a421e48d98542 0xac04848db87ee 0x23e1c4808e8123 0x15ba430c0df10c1)) (q (w 0x119c3b6456f87c2 0x1d7e151875e8edb 0x1bf2411c1a51045 0xa5c3a046fd88e6) (w 0x7be07b81ee8e83 0x232243fc42310fd 0x6f405948c988ce 0x8f6232823c8167)))) (q (q (q (w 0x23760ce80610259 0x2ca46fc2a7109d 0x140a059c7510a9a 0xbc625c83a905e2) (w 0x1cde17687a30e6d 0x12823d1c7e508a1 0x14a429644a18b7a 0x16f60da85f08a53)) (q (w 0x31430a48e184be 0x231c34a46158bf6 0x238e2f18672918f 0x178c471846f0cf1) (w 0x1ba423186f08bc7 0x2396285869491c7 0x239e32c84630cb9 0x23a623784630d79))) (q (q (w 0x23a435d84690dc5 0x23a6009862e8d77 0x1f5e0dc87d70cd9 0x3aa475c2ef051d) (w 0x134c2c648ed8352 0x1c006866511df 0x22cc13a48f18022 0x6e414940f381e6)) (q (w 0x5fc24c80a89167 0x2840c4417f82a6 0x104420f86cc8933 0x926124822091e7) (w 0x23d620d84230c39 0x5fe04381a102fd 0xd7215dc2bb04e5 0x67441d43bb8776))))))) (q (q (q (q (q (q (w 0x23de16984249077 0x239a389c79d0e25 0x18435f479d89ae 0x86417d48f98be2) (w 0x6432948fb842e 0x11142d885510a4a 0x78423381bd1192 0x232629285da8033)) (q (w 0x149413f82fd0bb5 0x1df409642fd8ada 0xd3a3bec2c30186 0x1e8c14147818f02) (w 0x23f60fe865c8f47 0x190247fc82b04f1 0x7843d6490180ca 0x24604880aa9207))) (q (q (w 0x11cc0df830d088d 0x31c3f8851a861b 0xb8416f8555017a 0x198c44b884b0256) (w 0x149429a856d01fe 0x1e8a170c4e50ba2 0x15560f0832501fe 0x240a1d8c3ed0761)) (q (w 0x1df217ec2fd0b72 0x16e21f6c199037a 0x16ec36445b99192 0x1df43a1823c8efb) (w 0xf0427285c50ea2 0x1b4a3bec46f09b2 0x13643be87a38a16 0x1b1c35b86cf0782)))) (q (q (q (w 0x1df626783c109b2 0x1df22aac46d0aa9 0x78401c477d89ae 0xddc18940398aa2) (w 0x9dc2bd876d088a 0x9e4079855f0a22 0xfb4061805500b6 0x194415c82d30c3a)) (q (w 0x1df41a183c109b2 0xb8c3894055837a 0x1d5430e86310586 0x19d41a1872510be) (w 0x1df426c83c10772 0xbfc46485d080b7 0x16c30282e1107a 0xf0433a84710d96))) (q (q (w 0x136c344405b89b2 0xf0426c86c700b6 0x10d202dc3c10a72 0xc4e1dc83430e4a) (w 0x1d321bbc37311e6 0x18140ca824100aa 0x1f2c318877d06ee 0x1cec0de837311e6)) (q (w 0x16c34d850b0da6 0xf0426c86c70cea 0x12cc3b882ee80ab 0x154364847b1072) (w 0x194428586d30772 0xf0402d869b0efa 0x135c1e0853909b2 0x181446a82e080ab))))) (q (q (q (q (w 0x1b1c36583cf0626 0x175c318405b89c6 0xf0402d877c8483 0x964120405b89b2) (w 0x23cc47a83a905e2 0x154246865100b6 0x16e26c83c10efa 0x16c120c7db0d35)) (q (w 0x1d6c26c83c10ca2 0x1543be848d0772 0x16ec36484630e76 0x1e8c26c83c10d8e) (w 0xf0429c83c109b2 0x133c367405589ae 0xbc6031885280b7 0x194a133c2670441))) (q (q (w 0x8f437543138b02 0x90c2584377892a 0xddc11e87ad0a56 0x1a3c23486868487) (w 0xd74022835686ef 0x3f419683d0808b 0x1964237864c81fb 0x98c053820a865b)) (q (w 0x1c04381cf115a 0x29e1518079034e 0x14020d3c3e107a5 0x98e1f184eb0512) (w 0x6f4239830b044d 0x13439a84548513 0xf8c27584fd07a6 0xf461ef83d28753)))) (q (q (q (w 0x116a01dc03b09c9 0x76c0ef4495896a 0xb0c46684e483b7 0x12c62ae84f683bf) (w 0xb24067840b04e6 0xadc0b381588593 0xf5a15bc17b016e 0x1b74295c86702f6)) (q (w 0x104421b85390782 0x14ac362455d899e 0x104421b805509b2 0x184237803a8a57) (w 0x181c35c86d5018a 0xf5c2f583b90c3e 0x14ac26b840302f6 0x68c0d2855d00aa))) (q (q (w 0x10dc0c584350342 0x1044390417b8822 0x1a5434281de8a57 0x6ec2858629118e) (w 0x136c047836d0062 0x4c40ac84f9043e 0x13405b82b7025e 0x219c37a85bb07ae)) (q (w 0x135c18b81a902f6 0x10441b48437035a 0xc629583c906ca 0x23e06782c30c7d) (w 0x1a2a097c50b0dc1 0x11bc047815989b6 0xc435c861f0daa 0x104421b81a909ae)))))) (q (q (q (q (q (w 0xea018c52b0782 0x1a2c030846f0196 0x17ac30386b90daa 0x7cc0dc822083bf) (w 0x13408f833f08ba 0x130c25f83d707a6 0x55c0b384f90952 0x10d421b836910ce)) (q (w 0x556208815502f6 0x136c0aa83c103bd 0x5ec21b818b035e 0xefc26b80310a56) (w 0x6ba018c411086a 0x104421a8437077e 0x1b720aac15502f6 0xf040aa8157899e))) (q (q (w 0x104421a83b90062 0x1a84240883682ab 0x1cf4312870102f7 0x3b408781330b5a) (w 0x55c37a85bb07ae 0xc40aa81a90a56 0x104421b83690782 0x1b4c28585388063)) (q (w 0xda437a84d90b76 0x15436241558062 0xc40efc4d902af 0x104421a83b902aa) (w 0x4ac3f5834e8063 0x17442e785350b12 0x1adc03084e502ab 0xe8421983b90476)))) (q (q (q (w 0x64c20884e30062 0x14720f9c6050bd2 0x1e2c1af80ef01ea 0x5541d183a50256) (w 0x1b2c1fd86b700c2 0x174429a86050326 0xb8412086d28477 0x8ec1f086c50a16)) (q (w 0x194436584e309ca 0x13e425486050326 0x1b1c0f9843902ce 0x136c344803107fa) (w 0x219c26b85e90822 0x1d9c20886310fa6 0x118c26b86c682cf 0x7ce26b86968327))) (q (q (w 0x59c02a86c507c2 0x1b120b3c4d90062 0x30c31f423b89b2 0x9ca0f9c1f30e76) (w 0x9062e880c30a4a 0x18740f982c30e75 0x77c1f083df0c0a 0x55a0b3c03102ce)) (q (w 0xc40b383f107ca 0x59e16187bc82af 0x77e0ce81950bc1 0x7ce36e83c10a71) (w 0xade2f480610d6d 0x110a170c0550ca9 0xe6426443178616 0xd961f087c486bf))))) (q (q (q (q (w 0x1b321d2c3e10ffd 0x1da21fec6db0782 0x9ac0584415882a 0x4b4019830e8867) (w 0x1142019c7fd024e 0xd1c0958035006e 0xde18283d2806b 0x16b2187c50b0b29)) (q (w 0x1176150845187ee 0x1e9410282dd0ec9 0x1b4c26886c7037a 0x17a40cb825f0a12) (w 0x14403786b708da 0x1d8c0a2879b0cea 0x18c422e86c90ca2 0x2184081858d020e))) (q (q (w 0x1b44162810b0c3a 0x1a2415083f7099e 0x12fe30e81a909aa 0x97c03187650409) (w 0x1bc04484328987 0x130c2f483bf035a 0x6f43d282dd05de 0x13ac33a84610f1a)) (q (w 0x42c2c68651108e 0x135434482c30206 0x41c31884bf0322 0xfdc15084d10d8e) (w 0x12fe26786d08867 0x133c28ec5090da1 0x12a219c4330da6 0x9340fb880711da)))) (q (q (q (w 0xfdc45782910526 0x1174219824d8542 0x1f2c318443389aa 0x14ae26a868888bb) (w 0x8422aec7431021 0xa7c057836b040e 0x9b41df81ab0916 0x19415b861d0cea)) (q (w 0x18c4320818d00a2 0xd0c2ae852d0f96 0x133c19286c708ca 0x90a0c6c4330c0a) (w 0x1c143a8830907fe 0x1e04297852d071e 0x119422587070256 0x6342954211864a))) (q (q (w 0x63407c845c831b 0x132a0c6c4330c0a 0x11e425983bf04d6 0xb140ca84c30bd2) (w 0x181432882dd05de 0x18c40de84730866 0x15436888390a0a 0x13540eb42b78a56)) (q (w 0x75c15b867483af 0x1b1c1a1818d0d92 0xa7c423418d879e 0x1b4c02a851c83af) (w 0xf8c423418d831a 0x14bc3a38718856f 0x117a184c0c3107e 0x6e632a83310372))))))))) (q (q (q (q (q (q (q (q (w 0xdba1c7c0550d15 0x1e4421b83ff8826 0x12241fc445d8a32 0x133c284866887f3) (w 0x13fc38a82fa88bf 0x14161f5821f0436 0x1e5c282451d8542 0x117c33645058a3a)) (q (w 0x19a222fc4af0a0a 0x16e40f14505899e 0xb142e084d10afe 0x15f42e985a503ea) (w 0x4415382a50542 0x133c334800d000e 0x21aa0fac45f07f2 0x6f42ed86511056))) (q (q (w 0x15f42bf84d308ce 0x4442384d111fa 0x19a4162800d000e 0x162c26784d50ba6) (w 0x1c00883eb03ea 0xfac38a41f5801a 0x176c268865888bf 0x18bc3c985670e8e)) (q (w 0x133c33482c508be 0x174c2d288fd03c2 0xa9c15282a10afa 0x34003801103ea) (w 0x7d4284866c83eb 0xf0447741f58a0a 0x19541e088f08a0b 0x7d62fd866503ea)))) (q (q (q (w 0x19b228ec29d0f2d 0x1576259852b8a16 0x19a21ffc42107fd 0x160602a857b8a1a) (w 0x1c28584fd0b29 0x19742ae8011001a 0x16062c081f48abb 0xd261c683230691)) (q (w 0x16e628684d90cd1 0x3400380110b1a 0x190c26d857a8cbb 0xfa41eb466d83ea) (w 0x1c2d18697821e 0x19a2375c00d0022 0x1bf432c850d09ae 0x162c27285c70e0a))) (q (q (w 0x14742be846b0dd6 0x1c00885a30aba 0x165228ec65d001a 0x1c008850b0a02) (w 0x107c21b455d801a 0x143433483e50346 0x168c10f821b05f6 0x147400680070022)) (q (w 0x17ec0fa85810cda 0xdba10dc1f50aba 0x19a41f2803106e6 0x44285850d0b2a) (w 0x168c10d800d000e 0x1c00881f50b02 0x13920fac5fb001a 0xcfc1ee421b88d6))))) (q (q (q (q (w 0x14761ca833e843f 0x190a144c0cb0511 0x157a2aec0cb09b6 0xf32059c5590166) (w 0xdf421b457d883a 0x17ee20784368b03 0x21da32ec11b10b5 0x103c1b7466d833a)) (q (w 0x1d3422146eb8832 0x1c4e1f183d28e0f 0x1c5605f80c90a35 0x1bfa2bec3f10af9) (w 0x143436f471980aa 0x1cf634584db0e43 0x1d0e06a80e10b45 0x1d36081810b0b45))) (q (q (w 0x168a3adc0dd10b1 0x168a033c06f00ce 0x23b1c06b00e6 0x1ffc3664001817a) (w 0xfcc210841d0826 0x1d9e382886a8ecb 0x8123b4c4d30da5 0xcdc24a477d8f0a)) (q (w 0xa0e0f08282892b 0x15c0f385290255 0x1e16032803a8a53 0x5aa3c5c4191179) (w 0x57205ac0b5016e 0x1e540b840b78802 0x6f4113415d82da 0x1cb415c870682db)))) (q (q (q (w 0xcc443447078e0a 0x37e06f857c8f1b 0x21d22bec41d1111 0x139c1d44793899e) (w 0x1e5e13183d68f2b 0x1e6e1f187958f2a 0x1a4a255c4ab0765 0xcbc00447a38a1a)) (q (w 0x103c2bc45cd8b9a 0x1e2c46284370756 0x1a2a3f5c1a307ee 0x1fac34485ab0782) (w 0x1fc628486948fd7 0x1a1a403c71b03fa 0x80c48180510e5e 0x1e242b4854d0b6e))) (q (q (w 0x119c0f0868b1126 0x4cc40b472f8d1e 0xfdc38983d7067e 0x95e12b80a48f13) (w 0xefc03788730996 0x1cbc12c825f0bca 0x1fac1b5862d0f12 0x48427587230ec2)) (q (w 0x134434683f709c6 0x1fc427688070006 0xf4c34545e58e36 0x1a2427e83c108aa) (w 0x179400183f709a6 0x1a36284871a8c5b 0x1224346862d0d29 0x6b445445e58bca)))))) (q (q (q (q (q (w 0x1c8e09983d68c5b 0xf5c02681050ba5 0x1a222e9c5e507ee 0x1a2c2f2c3c109a6) (w 0xdac19f45d38ba6 0x139c1e985bb009a 0x464089803689cf 0xed42bc411387ae)) (q (w 0x6ac21e472f8756 0x13b426884e68ec3 0x1e2638d87f10e36 0xca41a647eb8686) (w 0x6fc30d87d4869b 0x1f561e086888c37 0xe7412b48078d16 0x17402b851684af))) (q (q (w 0xf941f88806873b 0xd5426e831a900f 0x239218dc3cd06f6 0x1e8c447839709fa) (w 0xd54346869086ab 0x1a4421888be86f7 0x103c3ea439786aa 0xe541e943cd8e5e)) (q (w 0xd0c0fe851c8f47 0x14741cb86868a3b 0xf34345804d07a6 0x1a44217837b0d2a) (w 0x142c348435586aa 0xf84447843486f7 0xdea1c7c38f0772 0xe3a1cbc4ed0e36)))) (q (q (q (w 0xe3e1cb869506e6 0x15e420b88d309f1 0xe5e321876b084a 0x10d21e6c4770929) (w 0x201c44780310e5e 0x10ec1aa8436885f 0x11de06485ca86ab 0x2921bdc68d06f5)) (q (w 0x134c348425384a6 0x1814120861c892b 0xf9415c876b09ca 0xed4253843509f2) (w 0x55c0c986cd0e76 0xdcc27e88f304aa 0x1b4c02a86c50a02 0x1944286850b0da2))) (q (q (w 0xac1c283188327 0x19fc153860c8057 0x606380008483 0xc6608581030b19) (w 0x92615a82310491 0x145a121c44b0485 0x1652077c0ef01ea 0x19da15ac6b10a0e)) (q (w 0x145e33a83858782 0x147636783c10db9 0x1b36207841910f9 0xffa397c47b0fad) (w 0xee41f084350f8a 0x18fc161801507ff 0x168c3ce84db0c86 0x143433483c10aba))))) (q (q (q (q (w 0x13ec39785b90ca2 0x7d400680070022 0x139438385c68e5f 0xc2c1e584050e77) (w 0x135c3218659065a 0x190e2ae864d09b6 0x139423087d70f39 0x194432185990b8e)) (q (w 0x15ec321c4fb09b2 0x14422bdc1f50e5e 0x15c02e8541078a 0x11de23b83ca8c9b) (w 0x19460d183f711b1 0x196620784190c05 0x1d320a8c151030d 0x69424c472f821e))) (q (q (w 0xec620c83b08933 0x21123a6c4230fa5 0xf843c6479d87c2 0x1cde0cf87368f1b) (w 0x3ca0b6c46702d9 0x119c01c40f3817a 0x14a607d85288073 0xd2041c18f0105)) (q (w 0x11a4377403588c6 0x142430644698d82 0x1bbc23186e68fab 0x183406586928faf) (w 0x20ae285860e900f 0x11c637384710cfd 0xe7a3acc7590ee5 0x11d433f439f8756)))) (q (q (q (w 0x85c16c44758d82 0xc1440585a485b3 0x2c08a821e9017 0x2116209881c8017) (w 0x93615084510499 0x1fb2228c5810875 0x15436b47ed877e 0x214e2118842908f)) (q (w 0xc442986ab10f5 0x1c1c29748538846 0x1b8c35d88dd0616 0x136c34784d70196) (w 0x1b241f286090d7a 0x214c42383e107be 0x1d342f784cf0dda 0xf0436f45ef8846))) (q (q (w 0xf94429c6d1108f 0x134c368485987e2 0x10d4117811e90b7 0xd9445f83b90342) (w 0xcd41f183d7009a 0x20dc2b387470e12 0x134c1eb86d101da 0x217e1f1812104fa)) (q (w 0x8bc3a383350e11 0x10d4140811f0ace 0x3b445f83b902fa 0x1341b286d105ba) (w 0x1c0c269850107ae 0xf8c090827d10be 0x62c16e8710823f 0xe541cc843b0a06))))))) (q (q (q (q (q (q (w 0x8bc0fe833e845f 0xf8c1eb80ed009a 0x76a117c85b0e26 0x1ccc14281490452) (w 0x1c2c29181630a6e 0x158419a8191055e 0xcec0de82fb0ab2 0x18ec13e86f70482)) (q (w 0x76e16e8627019e 0x76c275835308a9 0xdb412a86e7002e 0x41427e850109a2) (w 0xf5c1e9804d01da 0x1e8c43c845f108a 0x10dc462840506fa 0x134c36883e30cd2))) (q (q (w 0x22bc33f41db8c1a 0x1d1c2b9830104be 0xcd417182298676 0x6b4313863b0be6) (w 0x76c0c581a90346 0x76e30684d30da2 0x1c3a117c11f045d 0x1e8c21d425585ba)) (q (w 0x1a8c15083a8855f 0x76e306871b03b6 0x76c351822f0e35 0x1e5a0edc3e30f2a) (w 0x6942f9422f87c6 0x1dfc299863b11ba 0x47c360833b0ac2 0x76c38180c50e36)))) (q (q (q (w 0x1a8c1f1843b0316 0xcd411485f2834b 0x694306871b035a 0x189c0ed870305ca) (w 0x1a8c1f1843b0316 0x8a619886ee834b 0x154c2e5839d0699 0xbee1e183c50692)) (q (w 0x138c38e88df100d 0x19fc24584d30da2 0xd4e46f860c867f 0x214a1cec3f3091d) (w 0xe7435143a989a6 0xe7638d83a9023e 0x144043817f02dd 0xcd409485f3080a))) (q (q (w 0x67408983cb0572 0x166439685330316 0x159c2b587110c76 0x19a441b82e503de) (w 0x1c6c1f184d30da2 0x1a8a089c1db0e06 0x1eec1f1811303ae 0x134c36884d1073a)) (q (w 0xd4c26986d1108e 0x20b433f848b067e 0x20b436f41138752 0x90414f86a301fe) (w 0x44e08980ed0cfe 0x44c42383e309d5 0x19fc26986d10916 0x4a6239866a8227))))) (q (q (q (q (w 0xea20ebc1db0751 0x11e4377424188be 0x1b9c35182eb0f66 0x7ec38d84d102f2) (w 0x18ec0eb87030226 0x118426986d10482 0x5e61d483f709d6 0x5e415081a90349)) (q (w 0x231426986d10752 0xb961da8878834b 0x5e41fb8723086d 0x1204140433f8752) (w 0xf5c3cc80ed0c4e 0xd4c1d5887886a7 0x69419f837d0862 0xbac1d484d30da2))) (q (q (w 0xa8415286a30d26 0x1c0c120863b02f2 0x1fba0bcc3f703ae 0x211a0d2c3570702) (w 0x5e4306871b023e 0x1b9a08fc4d30da2 0x1b04268871b0512 0x183426986d1023e)) (q (w 0x1c6a08fc11302f2 0x183408986c10512 0x134442d86e702f2 0x1b4408d884683af) (w 0x90608f86a309a6 0x1b44120882d108d 0x22fc0eb424189a6 0xe0c222822885d7)))) (q (q (q (w 0xc0412c88130936 0x1b7c0ed870305d2 0x9dc29985731182 0x20a42af85610e8e) (w 0x1a4c1dc8627066a 0x134c36884d5100e 0x44c28984d10dce 0xfcc120863b032a)) (q (w 0x5e430681d70912 0x76c0d582ea83b7 0x15243a3865283b7 0xcc43778467040a) (w 0x13a401485928453 0x1a4c1dc87d90452 0x134c36884d5100e 0x17c28984d10dce))) (q (q (w 0x17cc12f81790c1a 0x1a8c1f9811303b6 0x211c0eb8489023e 0x100a08fc4d30da2) (w 0x1a9a0a9c1530826 0x82c12484c109fe 0x73c13d86690ebe 0x11f4109417981c2)) (q (w 0x1c2c2b8830104b2 0xae416c828503f2 0x73c0bc827b03b2 0x1a8c17180e10006) (w 0x137c23884e482f3 0xae418085750b92 0x7fa0ebc2e304f6 0x12bc0f081e30b66)))))) (q (q (q (q (q (w 0x1c0c2dd84fd0dde 0x75437384710a16 0x19fc12f81d70376 0x1b7c08786a302f2) (w 0x17cc0c580ed0782 0x6a40d1863b035a 0x5e642c80e1028a 0x1b7a0eac3110165)) (q (w 0x137436841d78ade 0x1bbc0eb84710782 0x75e33f847508d6 0x76e08681050b25) (w 0x1b441e083d70dbd 0x4c40bc41e389c2 0xf0436f81e303b6 0x4c615184e10da2))) (q (q (w 0x4c40a283c71155 0x138436883c10dbe 0xf0436f83e50546 0x1bfa098c4e10da2) (w 0x4c6098817989aa 0x164c1e0804d0dbd 0x4c409a80e101aa 0x22ac3cf84e10da2)) (q (w 0x4c407080d503b6 0x1b441e086df0546 0x4141eb413189c2 0x22620edc3e5026b) (w 0x19fc171828503c2 0x1a8c27285d10ada 0x3b4084810f0c76 0x1b7c353813103ae)))) (q (q (q (w 0xf5c27086d10782 0x1b441e086df07ca 0x1ad2084c17909c2 0x143436e41318332) (w 0x5e6144868b09aa 0x5e436f828902b1 0x8dc1c4849682b3 0x75e286869082f3)) (q (w 0x78e1f187eb0b59 0x99a0ffc209110d 0x1a3434a420984d6 0x1a341b986948453) (w 0xf8c21a84130af2 0x109a11bc5e50d16 0x13b42718369092a 0x1a2c1f184350e36))) (q (q (w 0x11fa120c2370bca 0xf8c026868703c6 0x1fc2026c5e50d16 0x1cd424482a904c6) (w 0x1a2c2e9871b009a 0x9b444341e38bca 0x5f447d81af092e 0x142434a850109ce)) (q (w 0x78c15b84d1053e 0xd5411b882d0482 0xf8c2e9871b09da 0x12420bec5e50d16) (w 0x10d41c0838703fe 0xadc245817d07c6 0xadc3c485e50d16 0x78e2f2868b07c6))))) (q (q (q (q (w 0x5f60be83610099 0x1cd4154879b0451 0x1a2c2e981e302fa 0xeac026417d8bca) (w 0x11fa026c17d0772 0x1e3a0bec36903fa 0xdec34a41e38116 0x17432687a883ff)) (q (w 0x1340eb4229825a 0x7fe2dd81fe83af 0x14d438280650451 0x3142e885c70076) (w 0x654344877709ca 0x17fc26c84d70c2e 0x12ec217884d072e 0x13f41b9868706ee))) (q (q (w 0x1a4c4048695071e 0x7fc13e850d0a16 0x8e211bc04d0d22 0xdcc217402b8056) (w 0x134348850d0d26 0x8e6026869111ca 0x12bc42683751079 0x7fc34781d709fa)) (q (w 0x1a44337837b0d2a 0x8de11b8683009a 0x1ddc114c1990451 0x1a1c34486170eea) (w 0x13641cb843f08c6 0x1a44349884d071e 0x7ec11c85ff009a 0x14d425c84bb046e)))) (q (q (q (w 0x75c2e387050ba2 0x143442641d78d1e 0x13434884e508c6 0x239427e868f03ae) (w 0x1360ff804d0d22 0x75e01887ff07f9 0x7fe23184d70da9 0x181c06281990065)) (q (w 0x75c36d83f50716 0x1044211841f0c3e 0x136436286d9080a 0x166426b86d50872) (w 0x13942e885c70a6a 0x124a019c1ff0772 0x10bc1a481c10786 0x136c185831710d6))) (q (q (w 0x136421e86c507f6 0x13b436d8371076a 0x70638286d50d72 0x13444a88c30c3d) (w 0x55c21c84db09fa 0x138c32a82c10382 0x17143a885c70066 0x7fc27285cf0b12)) (q (w 0x107c1b986da8067 0x1b5a019c0330822 0x1c8426b80330b76 0x1c7c1394033825e) (w 0x1b6a097c0cf0586 0x1320abc411083e 0x7fc31f41c189b6 0x143436f85bb0dae)))))))) (q (q (q (q (q (q (q (w 0x33c15c850b0dc2 0x13e43b5861f0e7a 0x55c32a87db0952 0x1b8426c86c506e6) (w 0x55e28686df0a16 0x16ec36b81ff011d 0x142c370850d0dbe 0x7bc319408f8e7a)) (q (w 0x187c0d481a10c0e 0x8ec39e8033011e 0x1b7c0ab80338d3a 0x2174019408f8a1a) (w 0x1b7c04782170976 0x1954285850d0dc2 0x23e0ac86c48067 0x67c0c381690fe5))) (q (q (w 0x12bc3b84157813e 0x194c0ea816c82b3 0x11ec198802882d3 0x1e741e884268053) (w 0x5b61b08369065e 0x61e02687750cad 0x18720cfc0cb0ccd 0x204a0eac61f0782)) (q (w 0x11ec0dc41d7890a 0x1b5c1e086c883ff 0x9bc0c388b4846f 0x6360c686b6830f) (w 0x13e211cc3b70879 0x9bc154423b8846 0x92626a804c8483 0x4c2131c4cf023d)))) (q (q (q (w 0x5aa133c40b018a 0x63436240b7816e 0x10842098008831b 0x5d413b852084e7) (w 0x14241314175837a 0x1b0c144860e856f 0xf0437042d98dd2 0xb6616c868085d7)) (q (w 0xcd61da842111b5 0x1f2219fc4d10dd1 0x6a44178799066a 0x5d431482eb07d6) (w 0x1b0c21f830b05b2 0xb662c7833f03f6 0x102c45481ab0c51 0x23741e585f5080a))) (q (q (w 0x1cb42b0852f0b3a 0x44c06582c50e12 0xf8c206860f099e 0xb6434084d1115e) (w 0x1d82089c6c305d6 0x44c12442d98846 0x14243b482eb0ade 0x2312089c26303fa)) (q (w 0x19d20fec3f70b02 0x1b52131c6730616 0x6ac11c408f811e 0x23e268808e8473) (w 0x1bd2175c74b024d 0x204a19ac3d31122 0x12b41258217092e 0x92e1dc87ef0ee6))))) (q (q (q (q (w 0x109a19fc3c10d6d 0xd8421a843b0352 0x664440435386d2 0x8e6210823886ab) (w 0x16fa0e9c23303a5 0xf8c19a42098412 0x70c11343618226 0x1b3421b41c38622)) (q (w 0x1fa113c43b0756 0x13203fc0af0b7e 0xcd428b40af89c2 0xfdc08983f909a6) (w 0x5f40fe887c8623 0xf0433b810d0f22 0xc4409982270cea 0xc44099881507ee))) (q (q (w 0x8bc1c2410d87ee 0x122426a86750552 0xe120bec73509a6 0x19d4340817d06c2) (w 0x134c33a417d8a12 0x133c0be867e83fb 0x145a0bec1fd0792 0x6a443741fd89a6)) (q (w 0x1a0408683d6844f 0x7f41f1817d0a12 0xed43a9410d9002 0xc41b9887d02fb) (w 0x1434285867f0d02 0x20120fec10d0cfa 0x98c38342a9821a 0x135c26d8679009a)))) (q (q (q (w 0x107c46542638cea 0xd6427285c704c6 0x1a0427e83730966 0xf942fe83e10552) (w 0x43433e81fd07be 0x143433f80550cee 0x132086c10d0cfa 0xda437a40dd81ba)) (q (w 0x98e167804c83fb 0x1320e4c1c90099 0x74402642a5854a 0xa6e14d804c83a3) (w 0x132072c0e50099 0x39c026427b84f6 0x36606c804c81cf 0x13206ac0d50099))) (q (q (w 0x137c02640e181c2 0xa8e151804c8553 0x1320e7c1cf0099 0xa640264297852e) (w 0xaae13782aa8533 0x132167c26f05ad 0x1c7402642d185a2 0xb2e165804c85af)) (q (w 0x132013c0270099 0x1e0c02643118eae 0x6ce0d9804c86b3 0x13210ec26f0439) (w 0x9bc07543758726 0xdde32f804c81d7 0x1321bdc7e90099 0x9bc2fb437d90da)))))) (q (q (q (q (q (w 0xe0e453804c8703 0x1321c2c7410099 0x29c0264389915a 0xe3e3ad804c814f) (w 0x1320aec26f02b9 0x9bc40343939116 0x936137824c872f 0x132084c1090099)) (q (w 0xf940fe404d8e86 0x60e0c1825284df 0x23a2075c0eb0081 0x1f8a129c00f0012) (w 0x524288439d87c2 0x10040ad43a98a82 0xede3e886be82b7 0x13da1e3c4130fa5))) (q (q (w 0x170a200c443098e 0x164a201c1f51016 0xd94009442789b2 0x10be1228419081e) (w 0x69a218c52b0cc9 0x1bac0048455860a 0x10642178365001e 0xf5a20cc245081e)) (q (w 0x107c2e6442f87c2 0x68428c445f8822 0x384151827a88c7 0x15428686d088e3) (w 0xe9e1d3835288eb 0x1fa05bc0b702e1 0xafc115407f877e 0xb1415280268457)))) (q (q (q (w 0xae40b884230dbe 0x8e0d48023004a 0x5d215fc4cf0dbd 0x134c36281758616) (w 0x1b7c39a82490d72 0x5140d4861f099e 0x11e6457867707ee 0xb1430f823b0dbd)) (q (w 0x176c11dc2b90586 0x1a7400c80b30936 0x1b5c23c82a1054a 0x22bc33b80170226) (w 0x11e426886d488f3 0x1bf439a86b888f3 0x157c34e82770542 0x134436a882902d2))) (q (q (w 0x38c026861f0d8a 0x19dc23c80bb01b6 0xc08986d7115e 0xba43d286e081b7) (w 0xb140cb84c305ba 0x92436f86330c96 0xfdc32a84cf1136 0x19c2f580250006)) (q (w 0x1ae423684d1000a 0x36c039867700ea 0x9d2012c1130dae 0x1b6432588970362) (w 0x92433b81e10daa 0x151c19487470e16 0x97c10187df0a92 0x19c2f58051002e))))) (q (q (q (q (w 0x11b426886d5000a 0x1a740f080750d72 0x36c0398677004a 0x187a002c1130dae) (w 0x2cc13880230586 0xa84152869d0c96 0x134433b86d5000a 0x1b5c00b80db00e6)) (q (w 0x6c3b640058226 0x2cc2a682770402 0x126c11d85db0abe 0x6e23381e10032) (w 0x1a7439784d30499 0x1b5c33b864b0036 0x22bc36a80050226 0x134436e82490dba))) (q (q (w 0x6e01980058dba 0x2372011c0ff05d5 0x39c0b840258196 0x8941384067810e) (w 0xda41f186f480eb 0x17341e940db8226 0x108c44284fc8363 0x32438a85448403)) (q (w 0x32641d88dd068e 0xf2a11dc2d109f1 0x314114424d89ea 0x9d620f87488453) (w 0xc41d285d90f91 0xcc36e42d187c2 0x17420482fa8653 0x16242ce812d0d5e)))) (q (q (q (w 0x169c2d785350ea2 0x31418584650b62 0xd1e002860685f7 0x118423981f10219) (w 0xc5e232831683e3 0x3c607880fb0a21 0x43207dc0cb05d5 0xfa41e942138426)) (q (w 0xe963f287c286d3 0x4d2035c06b0219 0x1294264413587d6 0x83e107810c88f3) (w 0x11fe08782990f55 0x6240c2809b029d 0x6543e58632829f 0xa3c0f482ca830b))) (q (q (w 0x18da240c29710e2 0x18e2247c6090622 0x92430544938492 0x125e42a850d092b) (w 0x98c04580b5016d 0x43c3cf40b58432 0x18741e0861f016f 0x2dc31944ad8532)) (q (w 0x12b40c886310782 0x85c0e480af0712 0x2de03c82990316 0x2bc256c3c10c61) (w 0x11fc0c884b38c66 0x125c0fa8311016e 0x29e05381d48983 0xd9c136820710e5))))))) (q (q (q (q (q (q (w 0x2bc05344c780f2 0xa3c08184c1098e 0x2dc177847f0f56 0xe4c14c831103ea) (w 0x12040ea40a7892e 0x4ec450810f051a 0x73c057807308e2 0x2de14c818b01c2)) (q (w 0xa362ea81970c5d 0xdec1c280af03a9 0x40c06a813f07ca 0xc440c580b7051a) (w 0x178205bc3930532 0x29c05b819b0322 0x29e24b831103ea 0xfc405bc4ad0c65))) (q (q (w 0x7dc027804b103e 0xa64188837706fa 0xe4e1f884ac851b 0x40c319862f06ea) (w 0x1784146810f0216 0xc440c5819b0322 0x11c605384970532 0x18e4028825f0ce1)) (q (w 0xdd412481450bc2 0x119c14781d90726 0xaa40e8863505de 0x42c08186330c5e) (w 0x184414680dd021e 0xa6418881f5091e 0x37c18c428d821a 0x40c08580150c8e)))) (q (q (q (w 0xdd405785e881bf 0x168a188c29901be 0xc441e085eb06ea 0x40c085810f0532) (w 0x125c087801a8623 0x1b1c177880c8633 0x171415481d10ea2 0xf0410d872501be)) (q (w 0xfc40ea8299046e 0xf04367421b821e 0xfdc18c821b046f 0x4340fa831107e2) (w 0x29c238828d032e 0x75210dc4970316 0x4ec06e80e5103e 0xdf40fb8043009e))) (q (q (w 0x29c238821b06ee 0x29e0c584970532 0x6241bd809f0091 0xd5430887fb05ee) (w 0x65427d818b04fa 0x140a024c0a70332 0x6260fb82f504a2 0x18cc0f1839b07b9)) (q (w 0x94c31883ad0782 0x1f4c2098421083a 0x62c0c4829505de 0x124127862b03be) (w 0x1e3a0c4c0a7032a 0x108400783ad013a 0xbbc3e9808b0826 0x624280824f0c56))))) (q (q (q (q (w 0x6540c5824f03be 0x18ba04ec049014e 0xe140f681d101b2 0x1cac45982930f56) (w 0x12404e829706f6 0x9ca024c0a7032a 0x2d417787d3104e 0x45408e862f01ce)) (q (w 0x1f2c0ef862b0966 0x62c05381950092 0x1243e586108093 0x16ec05381950332) (w 0x540c8862e8093 0x2da04ec0e101aa 0xfc41f281d50322 0x66c03785e0814f))) (q (q (w 0x177a05ac6110c5e 0x6440cb801500de 0x1040a28103016a 0xa4a020c18b027e) (w 0x39404e80e90096 0xa640c580a70082 0x17ac1e085e88083 0x10e02182928097)) (q (w 0x27614c8041020e 0x1ce200dc3c10035 0x39400d86c508ea 0x16ac04e813b0ca2) (w 0x10408382990316 0x1361e0804c8037 0x4ec0a181b307ca 0x13204ec1070532)))) (q (q (q (w 0x35409b81b30806 0x136090827d01c2 0xf941f8850b06fd 0xfdc1f283f10a3a) (w 0x6c04e804d1136 0xa64024818b0082 0xa4c3ee83888037 0x14414c85e306ee)) (q (w 0x17442a882a9021a 0x4840fa810d0f5e 0xe3c06e889b07ea 0x1060e08299020e) (w 0x1ca41e084530b19 0xe3c0c580410ec6 0xa6444d83e507e2 0x6c08380dd0a9e))) (q (q (w 0x1ac40e888d68083 0xe3c2a780410086 0x7d414c8107113e 0x10600d80dd0242) (w 0xfc43d3850706fd 0x62c44f813f07ca 0x42406e82990092 0x37a021c01b0382)) (q (w 0x2da026c72f0782 0x1bc057804b032e 0x7d4021810f009a 0x10400d815f0242) (w 0x70402486a88083 0x5141fb87a70087 0x70406e81090082 0xa64024818b0036)))))) (q (q (q (q (q (w 0x106024882a8037 0x5aa025c50b0c79 0x9e043802702fe 0x13604f80870fd9) (w 0x134088873500fd 0x27c08b81e9048e 0x9a026c2f3051e 0x924088402781ce)) (q (w 0x1343d882cb004e 0x10c0ca8492804f 0x62c0218027092a 0x65430540278036) (w 0x6c24a404d8c72 0x9242f8406f8086 0x9c03fc06f033a 0x10c03f40278086))) (q (q (w 0x26c0f1873680ff 0x1ac2043c3bf0cca 0xa4417681d10706 0x92431c8665010e) (w 0x9c03f806f032a 0x182a013c18b0086 0x2102021c6250332 0x9c03fc0490332)) (q (w 0x21e00d80491056 0x9c04382490085 0x1fc02140278036 0x10400d80270536) (w 0x6c013829b0086 0x1cdc13180668083 0x1fe24c88a5029e 0xebc0c088a502dd)))) (q (q (q (w 0xb2c045826b03c6 0x21e1df82f305da 0x21c033811100fd 0xefc0ab82ca80cf) (w 0x4440a8820880ff 0xefc45284990142 0x17c4043807f00ce 0x1fe25a839e80cf)) (q (w 0x1240c586a900cd 0x67402080270536 0x12421881c100de 0x12a020c0270536) (w 0x104026806f032a 0x12400d80270536 0x17640c5803a8037 0x13641b1858d0aba))) (q (q (w 0xc72013c4cf0d62 0x1652020c4d109a6 0x101440d40498a12 0x10d40c5861501da) (w 0xc1c40b83ff085e 0x7d409083b907c2 0x12e18184190b1a 0xc0a033c4d10569)) (q (w 0x1be26886b10af6 0x1bc26b80670b25 0x1042dc86b080cf 0x12c033831d0606) (w 0x143426986648083 0x1042d180550b26 0xf042c6404b8606 0x10602085a30096))))) (q (q (q (q (w 0x118419681b911cd 0x19e321830e8097 0x133c332406f83ea 0x702037c06f010f) (w 0xf8416c80151052 0x17541de84d70afe 0x14d429281f50cda 0x1ac423384e50ba2)) (q (w 0x1bc0ff84cf0b82 0x16341e0855d0b46 0x135c2bf810d09b2 0xdba037c1f50b26) (w 0xd5c028832f004e 0xf841dc84910062 0x123426786b10096 0x19c1e7804109ae))) (q (q (w 0x21c0fa859300de 0x9e2c982e10b26 0x212033c48d0219 0xd8c1b683fd08aa) (w 0x1be213802706ce 0x21623784d70afd 0x62c0cc887f0029 0xf942e180cb1096)) (q (w 0x13f401b80ed0976 0xdb41fe830507ba 0x1634013836706c6 0x164c0378085084e) (w 0x133c301406f861e 0xd8c2c9836d00de 0x60a037c02706ce 0x440134047808e)))) (q (q (q (w 0x216211823a804f 0x1eaa043c0d10385 0x43204dc27d0eba 0x27e275809d854e) (w 0x432050c48b0219 0x72c08640a784d2 0x2de0e4810c816b 0x432068c4870219)) (q (w 0xa7c08640dd88fa 0x396136810c81bf 0x432074c2650219 0x1ec086407980f2) (w 0x1f603e810c80f7 0x432039c0730219 0xa740864107839e 0x45614b810c8223))) (q (q (w 0x43208bc1e90219 0x734086413b83d6 0x1de03b810c828b 0x4320a7c1ed0219) (w 0x82c08641518546 0x436106810c82af 0x9020afc1fb03ed 0x1bc0e0416b83f6)) (q (w 0x5be286806f8b26 0xf84431417f8d62 0x5bc26886b08303 0x162c03381808307) (w 0x213a0c0c041060a 0x1ac404ec09d0142 0xfdc358418982de 0xb7c13f419182de)))))))))) (q (w 0x127c3858751003e 0x15fc2ed80190ab2 0xa942d284d1058a 0x44c2e0806f0542) (w 0x13ac0c4816f0d62 0x660c8816f0d62 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769943792292634630),(2,117658012811350),(4,119860593524869),(5,8486470661089399333011),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1044919235988471940),(13,12281348129),(14,762601289559132618884565319686),(16,6247229771624791122836547262627846),(17,26296350433634148407255060),(18,10330559527381406785553),(19,89619191332988),(20,8523368657784785150085),(21,584371778990724007074964283556),(22,574473094970082794893888102536),(23,108312969494662),(24,16980336856),(25,14362288214),(26,886449697400281292996817920007),(27,7969961802832651796612),(28,1072164276793168497290850508841),(29,4464580457792821952520),(30,128450951049373550557331463),(32,108311694327940),(33,1116978479696379937),(34,8560262142083443753095),(35,113262516691087),(36,1143994578694602877),(37,1026910333359169622),(38,1116979579208007713),(42,2072663),(45,139102448975956),(51,15638011944),(53,84121834545192),(54,127007083143303),(55,80273342496892),(57,84121834528808),(58,1387141674136117293),(59,110510113595432),(60,84122371432488),(61,110510650499112),(62,110511187370024),(63,127007486165134),(65,47189744013587044060959016371315965969),(66,139104059891764),(67,468429892288421893),(71,75263528432284618715373593),(72,515042602433362833698198765704),(75,47522051017480196892684665266186100740),(77,1148519072331563158),(78,16711360552),(79,1121523865060843560),(80,16712015912),(83,11879686184),(87,1744948),(89,93393320049403090404974596),(90,95118829854760),(91,95118829191208),(100,32704221404320528530961052081034044844719034540049),(104,15638241320),(106,84122639949876),(108,86321663205428),(109,136903896260808),(110,15638257704),(111,136901614297128),(112,84122639835188),(114,11879456808),(115,86321663090740),(116,11879702568),(117,534854176828846334940351094837),(119,1787946096174227460),(120,1751930493294796804),(121,3209972179399069605907),(125,3136216737647471829014),(126,12618036868861837647879),(131,90718635196456),(132,138548733771828),(134,8560081975006121230376),(136,101717107744808),(137,2040039),(138,101717106917416),(139,100617059360808),(143,16913473660),(146,227806659411078104409348145160),(148,89464237222577361335427080),(151,3136225744847800369181),(152,27808430103889720899698696),(154,136903627317395),(157,127005338427432),(162,125905692565544),(166,703177750965524787600768081940),(167,100616522227752),(168,101715093651496),(169,14698143901),(170,933471773221264109028178599944),(171,6789194543930004275240),(172,127557308883055),(173,995397782834741403),(174,623988277066311086771828523061),(175,1035923583015108649),(176,93391733318650081631698956),(179,4464580486931759210521),(180,31133566480215799031472148),(181,833265996822650921),(182,1135025317490532508),(183,80273342496889),(186,37782658488106155097006109),(188,138554371768461),(189,614073270296354555387726503958),(190,16980312269),(191,136349240836228),(192,64985740206965421769293864),(193,125903880372356),(194,9408803348523214184473),(195,524933726977814206513796030486),(196,689131016330182696),(198,75264044950195159594098772),(200,977365241577914500),(201,116556353560660),(207,1697903792319922201),(210,574473095154568256077478568134),(211,14430052550),(216,8043753311868068372642),(218,14496768145),(219,1878058225996800077),(224,2072628),(226,10773132750418941878276),(227,1842018978516606982),(232,828757449729155124),(233,8560320682279919001733),(235,129757741654192),(237,14429659283),(238,262474420308376188456381071364),(247,382836208453279769),(248,8523364110197779636297),(249,139104865665144),(250,1335320),(252,1035927981531652230),(254,1035948325315731656),(256,1148557009039409309),(259,113260906135695),(263,8560118003803140194344),(264,20937876489859058136833809813831073800),(265,8560118009300698333224),(266,1783483730447679532),(270,138551150108725),(271,8486470661089399062662),(272,102266259734690),(275,13490167961),(276,484608615584889532387473642854987707162649),(277,484613268308812813746280110157809817337892),(279,1148554809748152503),(283,136353669906519),(284,118761014403217),(286,13208364209366677250121),(289,7261414630130764430353781572075593),(290,14765695177),(292,2039860),(293,5152356031233508186203026036981961),(294,102763306844201000429395988),(298,7046903951730820718612),(299,131402243891334),(307,4612068861781056102408),(311,1035948325248499865),(314,16980222140),(315,3481957),(317,846777896022474804),(321,1396172513025007638),(324,3726625148993387438105),(340,1876020),(341,1116994424628510773),(342,1116994424628510761),(343,118761685901472),(344,14429659281),(345,1878035133500973082),(347,2039935),(349,14906356378520221237268),(351,136903559970902),(352,14765645984),(356,563009332753899549),(357,851275997957562420),(359,138551149953077),(360,9372085518361167134846),(361,9408978992213727133853),(362,1040449724912705683),(363,8322482228),(365,89464347903039054343880729),(370,1135026966892232828),(373,2213847997219260776468),(376,10920940906132227260433),(380,140199276593311),(381,7241082702925541322193140550180889),(382,31133566489232894025179177),(388,29139004497942),(390,1603336997580382213),(393,51177326569086128772667878758819184646),(395,13134568225872584286281),(397,66498890031626076663390340),(399,1026937276964839556),(404,16644751446),(410,1148544363313946824),(412,118211392749703),(413,169330495365149),(414,136902687842461),(415,116561655029832),(416,1035945575865442438),(418,31133566489232894025056278),(419,117655797940248),(420,108210962388052655999623236),(421,12101951365465422479368),(422,99135754595077822269685767),(425,9298131907231318925465),(428,968361341596360756),(431,1062963875161890992),(432,140204444410056),(434,14430101705),(436,118210990489753),(437,1148556459015700687),(441,2089167),(444,126035128835749417312296977),(448,702645110458195989),(454,1612345848116158543),(456,99139887170170534710812740),(459,9297843628468399939605),(462,8560329699926614810760),(466,11474343244838134538281),(467,9298131907231251767449),(468,10809931654726976323588),(472,14295867593),(473,1062977069167222960),(475,693321382779867144933582512148),(477,8560262138234817093768),(483,14698127505),(486,127008962699471),(488,14430150854),(490,118761685573767),(492,9150634525732254580777),(493,118210990121095),(502,3726481016211514793992),(503,262466865186095392525568417819),(508,136902688047257),(511,118210990203037),(512,37782916828106975731023932),(518,9371972920119111884869),(522,120410818732189),(524,14430150857),(530,139101979771037),(535,14430052502),(537,1121512867729973332),(546,13134568225872583925796),(551,125907571515525),(552,14497194144),(555,7969822190145161576581),(556,1076477972511776935),(558,118758195855517),(559,9335047915025672495266),(561,13758619805),(564,9298194951023394496617),(571,6896281736338326593711902633959430),(572,1071982619355644077),(584,1044953874296242312),(592,1837536825003573292),(593,1044961021591658672),(597,1044947826982125741),(600,1391681011582730300),(603,127558852403366),(606,1144045712428351662),(607,136903425753172),(609,257513593355233567821487407121),(642,1121476580557750359),(648,213856219611140),(650,124824173590529663033212935),(652,13758627997),(653,222652312633348),(655,1878060425221546052),(657,3514653),(658,3547445),(659,1751958535203831884),(660,3800358072195683131399),(665,3514649),(666,3547417),(668,16979525716),(669,3547421),(671,3514655),(673,3252517),(677,3449129),(678,3481897),(680,3547433),(681,1783483732595425356),(682,3800421132487614603289),(685,9150553435095270719608),(689,118761685508243),(690,62870636653085369849487502),(694,3547447),(695,15503909065),(702,959381083329396893),(703,1026900988382969956),(706,3449161),(707,3481929),(708,3514697),(709,900800198816596040),(710,954843394345042004),(712,32039854985043497118449708),(716,3416405),(720,3383639),(721,963850593599782998),(722,819735405523927094),(724,1387177410411536409),(725,14429708441),(731,3481959),(733,2089191),(734,1117011465112322064),(736,1035908187637710950),(737,684627416702812184),(741,3911092592480805240836),(742,8043748802220925706402),(747,3209981195945246973981),(749,1387164214594281513),(755,1878056573977665577),(759,139103657238630),(764,99135643833552435346219033),(765,120411020501152),(769,1117012568181407864),(777,4464575992129231691817),(781,32644834507252272698957829),(790,120960775823505),(799,544992733543440404),(800,1261055726500126728),(802,9150292209824074612856),(804,9150409303414520447096),(806,1319601424962887689),(807,118761685704851),(812,1117014217918627960),(813,954848886466486293),(814,1148536114761744543),(816,170430141227039),(817,1396163717401862169),(829,7969822190145161552008),(834,9371972920119112179817),(843,118210990366873),(852,17047715961),(853,14765719759),(854,65289853400915678338285701),(855,102762421323924269040902169),(856,1116972980930379896),(857,1265562078530797588),(858,27808430103891370167140360),(861,1035953272043544681),(890,1035946675981107400),(892,1387177408263913492),(894,13134536690777708732457),(898,3416421),(899,8458391268877382425687335111139353),(901,3383607),(902,2029313002488157380616),(907,118211393167510),(908,136347764326487),(913,972895729428471961),(915,2548021),(918,1878047777884643353),(920,229252201357332),(921,18740564052032768300023828),(922,16711753912),(925,5131994359915001605599770484056089),(927,7933005284632488460420),(930,117111948312733),(931,3416373),(933,154485410668564),(934,16979828881),(935,3088725),(936,3383655),(938,118761215746201),(940,9298230997419579539653),(946,9187473954736662880340),(947,15385052987366054633508),(948,139654687866964),(950,13134545706772720951337),(951,169333179719700),(956,8412616117598292582454),(957,1139547059999326328),(958,257506036793989633953746829320),(960,257515709381291294091886379016),(962,36573843294895179055702036),(963,139102986404013),(965,118761551667360),(966,127008023060676),(968,14497210528),(969,16979525732),(971,9408961001456932675767),(976,1819512527802261548),(979,139654620749944),(980,881501563393400291938766487556),(982,13208332683068834390054),(986,2089023),(987,972895730502197383),(988,1148513574035144863),(989,9298185943824139460677),(990,4464580486932229169177),(991,10330559504839942021139),(992,227053312335894),(994,118761685901513),(995,99135754491495030840434713),(996,1144034165945630846),(997,17114259615),(998,15385147564608570695757),(999,140203236450505),(1001,14765236369),(1002,138548666687512),(1003,9298194966416557285481),(1004,972895730502393991),(1005,140200014872738),(1007,31133566412661804285370376),(1008,257515709381282286892631638024),(1011,1148536114828992671),(1015,574473094970082798742581878982),(1018,17114194079),(1019,170427993546777),(1020,170431214968879),(1022,12544240884268098854917),(1025,76171108312835801694470316),(1029,534855082711522775972787028022),(1031,4575283472122610548773),(1032,1860047126223708230),(1033,129757942980784),(1035,14430052512),(1036,139103791849648),(1037,27808430103891370167156756),(1038,120960775856281),(1040,14765711561),(1041,14765252753),(1042,14429905049),(1044,11363649242107258052628),(1046,16711868566),(1048,118761215746193),(1049,1950127363832848409),(1050,139102717730973),(1052,17114652862),(1053,1261048029516054545),(1055,1261023840260243476),(1057,14765719757),(1058,120411020042393),(1060,2695489),(1061,4464580457792821968916),(1064,136903627563161),(1065,138552828133500),(1067,7969961814377993674887),(1074,591805464962424588981524570308),(1075,16980336794),(1077,13134550210373489336356),(1082,139104864895076),(1084,1135026966690889852),(1089,13490184345),(1094,140200014831767),(1096,17114456263),(1097,1148544363179597958),(1101,7969822202789947973780),(1102,9150287705672744869909),(1105,9371648634557662142485),(1106,1117014217448464504),(1112,140204376522854),(1115,1035927981732978822),(1116,138555109138552),(1117,1117012568382734456),(1121,229253879078941),(1127,1076487319165960318),(1128,120960977428637),(1134,1261048029516038161),(1136,9150557922200142618665),(1137,9371981942711529709673),(1141,9408668240540165521570),(1143,1121476580557750356),(1147,9408979001009820156061),(1148,9150485859658302169097),(1149,105015575683230),(1151,1607818055877165076),(1152,10330568534579856269337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7e0b782490d61 0x6ce0b785050d61 0x176c2c680870165 0x6cc002880b09a6) (w 0x120c2bf801f058a 0x6240c8801908c2 0x1ac408981f50b82 0x16037812102de)) (q (w 0x1bc244822f0091 0x139435840198b16 0x1be43a385c70032 0x6f414481690b4a) (w 0x170c065806f08ce 0x60c2bf4019800a 0x162a00cc019003f 0x170402082890f1a))) (q (q (w 0x7c00285c30032 0x11bc02581808033 0x139400fc57f079e 0x1cb2020c0190306) (w 0x32c1858317049a 0x1ef2024c7050b32 0x32c0cf8441049a 0x602025c5c70b32)) (q (w 0x54185858b07fe 0x1c1402582c90886 0x1bc00f80410b8e 0x15fc00c80050b86) (w 0x117400a40198306 0xdc07d883f0316 0x1584416853301da 0x1bc1f182c50b52)))) (q (q (q (w 0x1ac400285c30196 0x134c35840158032 0x5600a88ee8033 0x143400c401f82fe) (w 0xf042d1401980de 0x6600c858d003e 0x7e0b786b10492 0x189a01bc3b90739)) (q (w 0x149419d40419186 0x189444e814c8097 0x29c074822080df 0x1f4033835a829b) (w 0x102c185840082df 0x129c433860282ff 0x60628484cd0dfe 0x2b20c1c3e30d55))) (q (q (w 0x7a01fc0b1007e 0x2b633d81430216 0x4fc42b80d3003d 0x2c622b810f0286) (w 0x34e2ac870b0fed 0x7e204fc0a1013d 0x1ab4056410b87aa 0x84c45b820e815b)) (q (w 0x6260a782928287 0x9a0c8c39506bd 0x432013c007001a 0xd24407419f816a) (w 0x87a0d9c317088e 0x12da0dcc697021e 0xeca09dc0dd0276 0x4c00f41c380ce))))) (q (q (q (q (w 0x1044004c009001e 0x1de4383400f883e 0x1132009c69f0c02 0xa0407683dd0642) (w 0x17142b687510026 0x4e27285d10b8e 0x17bc30481670c45 0x1aec02a80330026)) (q (w 0x59e0c986c88027 0x13e41c082b90c7d 0x4c3ed84a90402 0x1aec257850105ba) (w 0xf9427e81c109ae 0x16ec27680270dea 0xcc1b9800f1042 0x4e2dd816700aa))) (q (q (w 0x1d442c483c30365 0x171c2e285cf0e0a 0x1f241b884e50327 0xcc27683e50062) (w 0x72628586f100aa 0xc5c314849b0109 0x14d438287070452 0x1bc427285d10b8e)) (q (w 0x1aac0e440858a16 0xcc042860f07ca 0xe42042c50b00aa 0x173c0c98589036e) (w 0x13b41f284e50b8e 0x154019850b0de2 0x13943a786ae8327 0x108c31481930c1e)))) (q (q (q (w 0x7020c9c50b080a 0x1bc40c980850c26 0x1b0c342840d0dd2 0x5f43e440858a16) (w 0x15401983e50062 0x183c1f286ab0a16 0xcc28581c10e76 0x37422d419380aa)) (q (w 0xf941e941c9866e 0x19409841cb866e 0x7240e5860f1146 0x10440078629119e) (w 0x64c202841f0846 0x1b0c2068685010a 0x142c37480550066 0x131407484bc810b))) (q (q (w 0x212074c0670386 0x15401986d31042 0x4c6009850b09ae 0xda430788a31095) (w 0x3c22f871701da 0x9c47181310846 0x214168818b09da 0xcc28586d309ae)) (q (w 0x1fba098c01300aa 0x4c423d833102fa 0x135c04283e10772 0xcc28580130da6) (w 0x1e1c3ed401380aa 0x4e26c8012810b 0x9bc21a86ab05c9 0xcec313413187ca)))))) (q (q (q (q (q (w 0xe5c46e85f30fa6 0x13942e885350a4a 0x64e28680130c1a 0x34425280a70999) (w 0x1840ce81548393 0x5561d083bf0be6 0x32431387d30be5 0x14d4009850d0452)) (q (w 0x8b42e287510ba2 0x171c382886b062e 0x6dc25040c989ca 0x3243c285f9038e) (w 0xc5c4358035045a 0x62c15486e70f76 0x4c28686c10872 0x171c38285d10a6a))) (q (q (w 0x173c2c485c50ea2 0x64c272815509ca 0x1b0423481310c1a 0x4c28681670dde) (w 0x10841578878806b 0x13942e380410352 0x11a41f2810904de 0x82020c0130a1a)) (q (w 0xc2c01d878500ae 0x18fc1e583c505fe 0x16642e88525072e 0x4c30684e50b8e) (w 0x19340e240218a1a 0x6cc0db87c706a2 0x147c3fe83c3045a 0x1b0437387bb0ece)))) (q (q (q (w 0x8415487050b32 0x17142e787510b12 0x10430684e50b8e 0x59c37786c108d2) (w 0xd420280130a1a 0xd61d583528043 0xee22783db003d 0x6e41eb81330285)) (q (w 0x1f41998491005e 0xee41f0806702de 0x1a5c351404183b6 0x189c06786e702d2) (w 0x14340b386ef0212 0x1040ed803b0352 0x8440b83e1074e 0x17340d340c98026))) (q (q (w 0x9c41084210826 0x4c6076842e8213 0x31440b818b1096 0x4c30681090c4e) (w 0x1a8c12a863a82ab 0x7243ed82f90a02 0x3140aa846b0fae 0x1bbc30681090c4e)) (q (w 0xee42868167004e 0x1aa401088170316 0x214a010c0c90026 0x8600980210a1a) (w 0xf7c37a889107a1 0x4c35480210832 0x31626e8020804f 0x8f425784fd0d51))))) (q (q (q (q (w 0x17143a880c50dce 0x9c019846909ca 0x4c28686ef0d82 0x103c1b98878804f) (w 0x143435482450762 0x16ec0108013004e 0xc5a009c0130d52 0x11e41ec402189de)) (q (w 0x9e1d584b90996 0x62019c3ab0011 0x84a00cc06b00e6 0xa4a035c233046a) (w 0x31608a814f023a 0x22064c17d0011 0x9bc01a81a908a2 0x12e4264410987ca))) (q (q (w 0x1c006801e823b 0x105c04240078022 0xdcc47b82d30012 0x3e1b9800e801b) (w 0xee421d83530081 0x3e410800f07c2 0x1c21084130361 0x50a008c82107c2)) (q (w 0x1c1a020c20f009e 0xc406440858616 0x76c01d40c986e6 0x50e25281d68077) (w 0xf1c28c80270011 0x9e13580110356 0xcd208cc1190671 0x53e1ef84190b76)))) (q (q (q (w 0x128a002c0e30009 0x1bf437440e381a2 0xac22441558d86 0xae05384a5028a) (w 0x59e0de88ff0ed9 0x1e4a0c9c4d10d8d 0x2c20d8c6bf0512 0x36a058c3eb0542)) (q (w 0x210c00440db9042 0x10141f1818301b6 0x60e1f5809e81b7 0x36c36784d91171) (w 0x1aac2dd86f4836f 0x10140db81b98e02 0x36c36783df0832 0xc043968572836f))) (q (q (w 0x8e415c85f104be 0x13430182e9084a 0x20d401886ab0c72 0xb0400441c58c16) (w 0x21d20e3c1a108c6 0xf840d841cd8512 0x920d8c60b038a 0x1b9435f80850a5e)) (q (w 0x206407181c308c2 0x8e416685f1029a 0x180c21284a7076a 0x21600380310d56) (w 0x182c012874d0be1 0x28c19b807e81c7 0x88446881c70012 0x12a409d81f10e9a))))))) (q (q (q (q (q (q (w 0x119413a84f90dda 0x14bc39687070572 0x135c372830b01c6 0x6c404283e10d7e) (w 0x6dc20280070c16 0x1fe06d88b901b6 0x1014042c153038d 0x4ee3da83008147)) (q (w 0x3437f82c50e59 0x9429781ef0d42 0x443e986bf0be2 0x28c31c80070c16) (w 0x10140db807f0e02 0xf9440e400d81b6 0x36202800d00ff 0x102c14488750dfd))) (q (q (w 0xf7c1f086cf0d7e 0x36c00686250c16 0xc435580088147 0x14240dc403182fa) (w 0x1bfc20586cf0832 0x1894051814d8062 0x28e20280db001a 0x536006814d0c49)) (q (w 0x5820bec40501b6 0x8fc05582bb0102 0x24e16181770126 0x37437682fb0365) (w 0x24c0a3818108c2 0x15cc174842d0602 0xc2c2da85830a7a 0x17c407283bf00a2)))) (q (q (q (w 0x15c3df851b004a 0x17407785530716 0x1cb4297883f025a 0x143c37980c30586) (w 0x208c31c80ef0bba 0x9409685f100ba 0x135c29786e5107e 0x102420586ff0e5a)) (q (w 0xf8436786bf080e 0xb0c051817d07be 0x189430580c30086 0x3620280db001a) (w 0x24e076810f02f5 0x7f2018c3e50061 0xee41da80090b76 0x532051c4350d56))) (q (q (w 0x101406d800d07ca 0x4b4024852e801b 0x3be03b819e81b7 0x4b626c81cd0d9d) (w 0x1ee20a3c0070595 0x1c17c414d800e 0x5de00387da82c3 0x1cfa0bdc00708bd)) (q (w 0x1c475417d800e 0x84c0178490800f 0xbe033801f00ee 0x53e284814f0e01) (w 0x58435081ef0c71 0xac284870102ee 0x1bfc167814f0d9e 0xae30580d109ae))))) (q (q (q (q (w 0x1afc357804b0b3d 0x53c37f404b8c16 0x12c3678539029f 0x34312802b0dca) (w 0x107405187a68057 0x12e4452404b87be 0xefc3e980e50996 0x14bc38080250be2)) (q (w 0x1b3c06587310a12 0x135c37f82c50096 0xac35f860b01a2 0xc2c35980e28303) (w 0x3426c86cf0196 0x126c08e40e38c16 0x3942328401114a 0x17c437683bf0fa6))) (q (q (w 0x14bc38080250b76 0x1b3c185872d0a12 0x38c37f82c50096 0x3401581810dca) (w 0xeda015c6bf0c16 0x30c16180e38e96 0x182c01586250086 0x1afc096860a823b)) (q (w 0xf34013412d8056 0x1fd40a685f10012 0x1340ce851902a6 0x38c37287010316) (w 0x1b3c06582890a12 0x4b437f82c50096 0x182c35f802b023a 0x20840bd81a48057)))) (q (q (q (w 0x10641dc806709ae 0x1dba025c02b07c2 0x584350863901a6 0x142438081c902ee) (w 0x32c02583b90dfe 0xac30584190d9e 0x38e02588b881a7 0x5342b180a7005d)) (q (w 0x1c2c3fb86390fea 0x1a84155876f0ab2 0x28c0d283330dfe 0xf8406980e30e02) (w 0x32c02583b900ce 0xac30584190d9e 0x10bc14580ee8097 0x193c053801f005e))) (q (q (w 0x694199804b02ee 0x34c07187010146 0x10641f083b900ce 0x1dec410402f8056) (w 0x22e4025c02b06ca 0x1c2c098828281a7 0x1b3c065876f0ab2 0x1bfc017860b0832)) (q (w 0xac2b786ed0096 0x7c18a81d281c7 0x5dc3ec864f0286 0xf8424280e30d42) (w 0x38e06987010056 0x14408ec26b0155 0x46c09181af014a 0x85c04083d701da)))))) (q (q (q (q (q (w 0x148c0bb87d902ca 0x5a42b086a10a66 0x1f3c37286ed1052 0x1c0440b816d01c6) (w 0xb0c1dc804b01a6 0xf8400686250086 0xac20c86cf0196 0xac008802f0c16)) (q (w 0xbe06b80188057 0x53c015841b0061 0x17c404186388097 0xe2c3c881b50346) (w 0x1bcc00680310ef6 0xac1f286250586 0x20401a86f48103 0x158438585230ff2))) (q (q (w 0x1b3c067833b0ab2 0x1bb41f286250096 0x209435040358056 0xc201ac02b006a) (w 0x72c3bd404b8ef6 0x22e401a802b0062 0xc42dd87008063 0x1c5c0254031806a)) (q (w 0x1b3c312802b0126 0x1c0445c80310832 0x5a434b86a0806b 0xd4007803b0dca) (w 0x1b3c067802b0dda 0x3e31280310832 0xb5403680290d61 0xc41f483b9001e)))) (q (q (q (w 0x1e44452400f8056 0x3c0d483e500fe 0x10cc34d400f8056 0xae03d83ba8053) (w 0xc637182890d91 0xd634d82890d3d 0x10341e588330b3d 0x47c28486d30196)) (q (w 0xee26884d3099e 0x3c01d82b70c1d 0x360078361001a 0x92c1c3836501d1) (w 0x134c1dc84d1086a 0xf9c24484cf0226 0x81412c88128077 0x124422280510936))) (q (q (w 0x157c183854d04ee 0x119c065827902ce 0x1bc437486d3037a 0xb1420c84d10a12) (w 0x133c089803b023e 0x3c00683e70912 0xec3ea860e8077 0x3ba01dc00f099e)) (q (w 0x42c0b58015014e 0x1edc3fa87970ac6 0x1224275811302c2 0x244015404b87ce) (w 0x11c47d807b01ca 0xf5c28081af02d6 0x441dc8817045e 0xf9c3e2848909d6))))) (q (q (q (q (w 0x3c006803b0096 0x3ac22b8014801b 0x6b408782a10162 0xbc401c85f50d4a) (w 0x169c0de85510ea2 0x13440aa86e90b62 0x1bec36186d308da 0x60c26982b70de2)) (q (w 0x5609a83eb0226 0x42408f81750c45 0x1af436486e30192 0x27c08984d109a6) (w 0xb74097403987d6 0x1404310819b04be 0x1b1c15881090bda 0xfac268809f09a6))) (q (q (w 0x1ada01dc4cf0226 0x2cc13b8087061a 0x11e23385db0abe 0x1a640ba81090c31) (w 0xb1401d80470052 0x134c01c84cf023e 0x44c00a809f10a2 0x1c8c40b401587d6)) (q (w 0x341f5801507f2 0x1c6436e400d801e 0xb14175400f801a 0x5600686dd01f2) (w 0x111407e849d0625 0x1d1c38285a10eda 0xe60de852f0a5a 0x1c0201dc00d03e5)))) (q (q (q (w 0x8c35085090f96 0x10c36e86250186 0x3c162860b001a 0x5600a86388047) (w 0x189402180c30046 0x71a011c00f0c16 0x3ec367841d082a 0x3436e86a101fe)) (q (w 0x11e00782c50c16 0x12e3808509001d 0x11e01180470f96 0x20c4036c74507f5) (w 0x6742f883bf0342 0x8c305800d008e 0x11241d0834a808f 0x3440e484a5028a))) (q (q (w 0x22c419282110dca 0x161c33086a102ee 0x190429685310e16 0x142438080f90d7e) (w 0x3c00686dd0c16 0x6ac036843a80ff 0x13403f88f9077e 0x3401180470c72)) (q (w 0x1374367406d8c16 0x1941f683c10dca 0x1b7430586bf00da 0x54305407f801a) (w 0x560078047009a 0x1f4c2f8825f0275 0x5406586cf083a 0x14cc2bb807f0c4a)))))))) (q (q (q (q (q (q (q (w 0x13428489010e02 0x1b7403680470c72 0xb14305800d0d7e 0xa1c280400f801e) (w 0x204c11a806b021a 0x560bb8067014e 0x8c11b841d0489 0x3e00686dd001e)) (q (w 0x12011c0670055 0x17ec45d400581ae 0xfc43aa802b8f16 0x13600780478346) (w 0x25402981d90079 0x34400e810d064e 0xfbc159403d887e 0xf437283790b22))) (q (q (w 0x25c12e84290856 0x1bcc09e81ad0be2 0x15a408082e3001e 0x2ec2b5853f04b2) (w 0x6ec3b780cd0182 0x159c3a38271044a 0xb0c02a86ff0cc2 0x3436e86a10bae)) (q (w 0xde412188b080a7 0x137438086bf0dca 0x17c404b84290856 0xb8c00786f300f2) (w 0x14fc2b485b70202 0x1dbc06685090ad6 0x159c3a38271044a 0xb0c02a86ff0cc2)))) (q (q (q (w 0x1a8402686390bae 0x1bb2036c00d0dba 0x3740ec86e5068a 0x17c41098157007a) (w 0x40400781ad0266 0x1d1c13881bb0ad2 0x3436e86610ace 0xac21d403d8d42)) (q (w 0x8940368053007a 0x1d1c3b782710182 0x1542b382590dfe 0x13431c86610bae) (w 0x1a8400686dd0586 0xae00783f10d7e 0x18940d4841d086d 0x3c1f8802b007b))) (q (q (w 0xae00686dd046e 0x1162026c00f1106 0x6ec3ac810d0732 0x175c138805504b2) (w 0x19842b387470586 0x18940d4857c80a7 0xd740b784dd00a6 0xfd4033807d0772)) (q (w 0x13431c800f0056 0x8dc00686dd0d42 0x2b2015c00d0dba 0x4440d1889b005e) (w 0x624002402f87e2 0xac1f881110282 0x22340ab4005801e 0x1c040bb80a7016a))))) (q (q (q (q (w 0x1bfc00286490a12 0x3c01581110076 0x56c18d8434800b 0x1424380809b0432) (w 0x2e409f86ff0352 0x1cc06b810309b2 0xfc401780050032 0x8dc007802b0222)) (q (w 0x175a002c00d0dba 0x1400686dd11c2 0x3c023863907e2 0x1a8400783f1007a) (w 0x6600686dd046e 0x22c2b2803f0149 0x5c40ae821d0462 0x4a42f385488057))) (q (q (w 0xbc26e86e4805f 0x1afc03186250586 0x1b7411b800504be 0xdcc32c402f801a) (w 0x8dc1f881b48077 0x3c36e802f0be2 0x2124180402f801a 0xc9423682dd069e)) (q (w 0xe842dd86ed0a02 0x18c12f81970872 0xb1435f80050dba 0x18e400681f30dfe) (w 0x6a402580190f96 0x1a01ec00f005e 0xfc054826b040e 0xac3228139026e)))) (q (q (q (w 0xf1c3168603011a 0xb0401e85f1077e 0x3400781a903e6 0x64017804b0f96) (w 0x22941b9804a800f 0x8da003c02f000e 0x6600686dd09ba 0xae1dc803b0869)) (q (w 0x12bc19584670899 0x20e428180830dda 0xb7417387510a46 0x20a439985590ac2) (w 0x6f401586cf019e 0x1b7437980190dca 0x1412f82c3031e 0x3431288830c72))) (q (q (w 0xee40258435080a 0x16f4007800707ea 0x89c007800707ea 0x133c002c00f000e) (w 0x3e2698004800f 0xafa00cc0290c09 0xa600680050a12 0x3400284d30d89)) (q (w 0x101424d84b08057 0x29c1df8823099a 0x943fa814d0bd6 0x7bc2b086330a66) (w 0xafc16280a10b52 0xa400686e10056 0x1ac2664025800a 0x3b41df80e50136)))))) (q (q (q (q (q (w 0x14403081270bd6 0x61402480db0a5e 0x1a7406f84d10daa 0x1b5c01486e1004a) (w 0xac05080cb0226 0x96002800d057e 0x69418f80030681 0x10d405384ab10ca)) (q (w 0xdac3fa814d09fa 0x1b843fb84d10c66 0x16a42ac85090e16 0xee439a80df0d3a) (w 0x28401286b907e6 0x1415f84cf0226 0xe01583c9001a 0x1401583c9011e))) (q (q (w 0x224c3704025801a 0xc1c2848357008a 0xee426886d502ce 0x9435c848907e6) (w 0xac0658003058a 0x44c00686d7057e 0x3c25f4003800a 0x7941304025800a)) (q (w 0xc0441d801d0f5a 0x15c429685590b6e 0x1e8433187c10ad2 0xc0200ec52901fe) (w 0x1f042b8855900ea 0x146c2ab801d0f6a 0xbac06380bd0002 0x1b2c16280ff0a52)))) (q (q (q (w 0x132c25c80088003 0x118c1df80e5078e 0x6540ce86310bd2 0x142430e86d30002) (w 0x47c00786c90612 0x1408980a1000e 0x224a000c00301fe 0x9641ad810d009e)) (q (w 0x190418081bb00a2 0x1d1c299857104e2 0xb8c2b3856b0e16 0x196c19e86310fee) (w 0x3428482eb0da6 0xc07f81130142 0xee400283f3058a 0x4012800f0d6e))) (q (q (w 0x10f43b2861c800f 0xee4003818b0332 0x400786b707e6 0x3c34d4001800a) (w 0xfcc0c640018002 0x37c27584d109a6 0x14050800d0002 0x41e080028003)) (q (w 0x1e15b80048003 0x44c26884d30061 0xd200ec001000a 0x742aa84d109a6) (w 0x760008003000a 0x5ac0078735067d 0xc0908005003a 0xe4095401d8002))))) (q (q (q (q (w 0x1b22012c1bd01e6 0x14014c11309a6 0x1c3e587688057 0x5da017c005003a) (w 0x14b41d0881102b2 0x3e40ca89010f02 0x634241802f0c62 0x740068769001e)) (q (w 0x1941a18007000a 0xac192800108da 0xae00183c10006 0x96c3a387050455) (w 0x1df4297842b0852 0x119c0de8641004a 0x10ea012c19501f2 0x9402f85e90356))) (q (q (w 0x18c407c8195030e 0x6f442987cb058a 0xfcc1dc8193099e 0xa400786d30d6e) (w 0x740008003001a 0xf040158007000a 0xdcc00440018006 0x1e39386608007)) (q (w 0x1b2400c82fd0325 0x27400683470226 0x2600280010c0a 0x220c2ed80070c61) (w 0xb1400486b70326 0x6404e805b023e 0xd1c002800f0c0a 0xd1c1e0800d0002)))) (q (q (q (w 0x6009800d0002 0xca002c117051d 0x1f401b4007876a 0x1641a6400981ba) (w 0x3e0008248801b 0x2ba00cc0010551 0x1c400f401d8002 0x4c367402580d2)) (q (w 0xae00081d08053 0x352017c00104f5 0x407040318002 0xd600081c08067) (w 0x51a01bc00105ad 0x41ac40398002 0xf600087a88077 0x39a01fc00101b1))) (q (q (w 0x40a840458002 0x1260008106808f 0x45200dc0010035 0x405b404b8002) (w 0x600080c4809b 0x7a027c0130e01 0x5f40164045808a 0x1f40a080310066)) (q (w 0xb600c83e900ce 0x112018c049003d 0xe941424033807e 0xf5c1e980ed0642) (w 0x4c372403f83c2 0x1040828030808b 0x19c03e802d0666 0xf9420c83b902de))))))) (q (q (q (q (q (q (w 0xda004c009008e 0x11da016c0130a12 0x1ad2018c5990f9a 0x1b3c44e840b0616) (w 0x492020c6250242 0x1b3c44e840b0616 0x112023c6250242 0x4c01b40458032)) (q (w 0xf940048334806f 0x4c380860b0dba 0x1b72004c02d0896 0x4436e40518832) (w 0x5e405540538026 0x3943ac84cd04ae 0x19c0d7807b0046 0x3ba011c0190772))) (q (q (w 0x1fd40be80a703f2 0xccc011856302c2 0xee405181a5102e 0x14c00c83e100ce) (w 0xdc276844b00a2 0x1b7438080090242 0xc2011c02d0026 0x79c1d187050042)) (q (w 0x20ec38687e10a5e 0x3dc185846500c2 0x23ec4014021832a 0x146445285010972) (w 0x6ac1df80e50fa6 0x1140b980210be2 0xdc35086f309da 0xa401186bf0012)))) (q (q (q (w 0x640098701003a 0x118c0014021805a 0x1c04010863902a6 0x1502001c02d0026) (w 0x17440d803d01e2 0x10444e82fb0816 0xc2c00186250086 0x1afc232801d0052)) (q (w 0x4c37986a10046 0x11401b80090242 0x741e080288007 0xbd400240038006) (w 0x209430540058096 0x26a004c0130006 0x12c02680490ab6 0xba010c02d0e02))) (q (q (w 0x2a011c0330072 0x126c1ee80a70322 0x10bc35f846502fe 0x1b942ad801f0136) (w 0x840118625058e 0xd437f804b0002 0x7401480050652 0x112c00180130e02)) (q (w 0x52005c019005a 0x4c380800b00ee 0x145200ac02d0006 0x26419180f500ae) (w 0x150c10a85270a22 0xf40a4814b0a82 0x14ec13b806f02c6 0x167c2cb859b093a))))) (q (q (q (q (w 0x119418586af02fe 0x76411180150d7e 0x1bcc00d82930136 0x22743f386390dca) (w 0x102c16380090242 0x401080230c4a 0xca401a86ff0096 0x1c0400e8029000a)) (q (w 0x2c00b80030026 0xf2017c019005a 0x14ec13b81630752 0x11c2cf859b00ae) (w 0x1afc232830b0d5e 0x5c01780ed002a 0x2274163840b0016 0x48401080230c4a))) (q (q (w 0x18e401a86ff0012 0x12c19487e70002 0x7401480050036 0x4c37280030e02) (w 0xa41e08019005a 0x4c38088b1003a 0xa2000c00f005a 0x13a001c01d001e)) (q (w 0x9408e4005805a 0x19740d780a50112 0x5b410b881702be 0xd42b7801102ee) (w 0x193c00f88250772 0x41f080050fb2 0x2114003843a8013 0xfa003c3e50352)))) (q (q (q (w 0x220c31c800b85c6 0x1f3c37686e508ce 0x64000801307c2 0x4233800a8023) (w 0x1f7c19081a68017 0x20c42f8805f04be 0x44305800b0c72 0x243e786a10dda)) (q (w 0x4c1f086e50772 0x2600c8001000a 0x80c005c1e11161 0xb8c18085750a96) (w 0x18c35086e508e6 0x66c12f80090d7e 0x189416382b10be2 0x1401b8013000e))) (q (q (w 0x18e2003c0190002 0x1e00980070b56 0x4c0ca800b0e19 0x7a005c00100ca) (w 0x21401588a50232 0x2c31c81610076 0xab403282670c4a 0xc2c35080070c16)) (q (w 0x4c37280090d7e 0x40018005006e 0x77416d40078032 0x147c30d80bf0a92) (w 0x13cc15e84f10d6a 0x403284730616 0xe342e5400b8006 0x1f342c285f9001a)))))) (q (q (w 0x15cc2ba81bf0ea2 0x2c18084c30ae2 0x1bb401385f104be 0x88c239830b0de6) (w 0x4c37280650082 0x740008003006e 0x140416e85bb0032 0x6c41281770c16)) (q (w 0x4c00486bf000e 0xf041944001800a 0x780010006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h32 h41 h44 h64 h111 h112 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u41 Z2917 41) 57)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z1013 u28 28),(R u101 Z2311 101),Z3924⟩,⟨Z247,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2682,Z4033⟩,⟨Z531,(R u32 (R Z1627 u28 28) 32),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4166⟩,⟨Z764,(R u101 Z1936 101),Z3641,Z764⟩⟩,⟨⟨(R u1 Z45 1),(R u85 (R Z1075 u69 69) 85),(R u112 Z2370 112),Z3953⟩,⟨Z335,Z1430,(R Z2777 u56 56),Z4062⟩,⟨Z565,Z1765,Z3331,Z565⟩,⟨(R u112 Z807 112),Z2011,Z3716,(R u112 Z807 112)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),Z2560,Z3983⟩,⟨Z465,(R u32 Z1511 32),(R u120 Z2892 120),Z4112⟩,⟨Z615,Z1817,Z3488,Z615⟩,⟨Z901,(R u57 (R u41 Z2067 41) 57),Z3830,Z901⟩⟩,⟨⟨Z159,(R Z1205 u56 56),Z2647,Z4008⟩,⟨Z499,(R u32 Z1558 32),(R u122 (R u121 Z2982 121) 122),Z4132⟩,⟨Z692,(R u101 Z1889 101),Z3569,Z692⟩,⟨Z945,(R u112 Z2254 112),Z3897,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1032,Z2347,Z3933⟩,⟨Z285,Z1373,(R u120 Z2690 120),Z4039⟩,⟨Z545,Z1724,(R u64 (R u32 Z3268 32) 64),Z545⟩,⟨(R Z775 u111 111),(R u101 Z1941 101),Z3658,(R Z775 u111 111)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1079 21),Z2395,Z3960⟩,⟨Z401,(R Z1441 u96 96),(R u120 Z2794 120),Z4082⟩,⟨(R (R Z589 u28 28) u44 44),Z1775,Z3341,(R (R Z589 u28 28) u44 44)⟩,⟨(R u112 Z816 112),(R u120 Z2043 120),Z3776,(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),(R Z2590 u113 113),Z3992⟩,⟨Z474,Z1519,(R (R u120 Z2909 120) u128 128),Z4117⟩,⟨Z619,(R Z1839 u44 44),Z3509,Z619⟩,⟨Z920,Z2117,Z3860,Z920⟩⟩,⟨⟨Z174,(R u120 Z1221 120),Z2655,Z4014⟩,⟨Z507,(R u32 Z1563 32),(R u122 Z3094 122),Z4147⟩,⟨Z705,(R u101 Z1895 101),Z3577,Z705⟩,⟨Z967,Z2258,Z3907,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1040,(R u112 Z2358 112),Z3940⟩,⟨(R Z298 u69 69),(R (R Z1390 u89 89) u123 123),Z2697,Z4047⟩,⟨Z550,Z1732,Z3317,Z550⟩,⟨(R u32 Z780 32),(R u37 Z1961 37),Z3668,(R u32 Z780 32)⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u112 Z2476 112),Z3970⟩,⟨Z405,(R u21 Z1449 21),(R Z2830 u56 56),Z4098⟩,⟨Z596,Z1799,Z3436,Z596⟩,⟨Z830,(R u112 Z2048 112),Z3783,Z830⟩⟩,⟨⟨Z141,(R u85 Z1168 85),(R (R Z2618 u49 49) u59 59),Z3996⟩,⟨Z479,Z1545,(R u122 (R u121 Z2974 121) 122),Z4122⟩,⟨Z647,(R Z1844 u44 44),Z3515,Z647⟩,⟨Z926,(R (R Z2195 u44 44) u59 59),Z3864,Z926⟩⟩,⟨⟨Z180,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2662,Z4021⟩,⟨Z515,Z1595,(R u64 Z3173 64),Z4153⟩,⟨Z723,Z1905,Z3614,Z723⟩,⟨Z972,(R u112 Z2262 112),Z3915,Z972⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1062 85),(R u112 Z2366 112),Z3945⟩,⟨Z320,Z1423,(R u101 (R u85 Z2742 85) 101),Z4053⟩,⟨Z556,Z1760,Z3322,Z556⟩,⟨(R u32 Z789 32),(R u101 Z1996 101),Z3708,(R u32 Z789 32)⟩⟩,⟨⟨(R u1 Z102 1),Z1128,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3978⟩,⟨(R (R Z455 u89 89) u105 105),Z1500,(R u120 Z2840 120),Z4104⟩,⟨Z607,Z1809,Z3456,Z607⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 (R u112 Z2054 112) 120),Z3792,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z151,Z1182,Z2639,Z4002⟩,⟨Z491,(R Z1550 u96 96),(R u122 (R u121 Z2978 121) 122),Z4127⟩,⟨(R Z665 u69 69),Z1868,Z3563,(R Z665 u69 69)⟩,⟨Z936,(R (R Z2220 u105 105) u123 123),Z3876,Z936⟩⟩,⟨⟨Z184,(R (R Z1314 u28 28) u58 58),(R u120 Z2678 120),Z4026⟩,⟨Z519,Z1599,(R (R Z3208 u125 125) u128 128),Z4159⟩,⟨Z749,Z1931,Z3620,Z749⟩,⟨Z988,Z2269,Z3920,Z988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1014 u28 28),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3927⟩,⟨Z261,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2684 120),Z4034⟩,⟨Z541,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3261 u111 111) u125 125) u128 128),Z4167⟩,⟨Z767,(R u101 Z1937 101),Z3653,Z767⟩⟩,⟨⟨(R u65 Z62 65),Z1076,(R u112 Z2371 112),Z3954⟩,⟨(R Z347 u69 69),Z1434,(R u120 Z2791 120),Z4063⟩,⟨(R Z586 u28 28),Z1771,Z3337,(R Z586 u28 28)⟩,⟨(R u112 Z810 112),Z2018,Z3756,(R u112 Z810 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),(R (R Z2562 u49 49) u58 58),Z3984⟩,⟨Z471,(R u32 Z1512 32),(R u120 Z2897 120),Z4113⟩,⟨Z616,Z1818,Z3491,Z616⟩,⟨Z903,(R u57 (R u41 Z2070 41) 57),Z3854,Z903⟩⟩,⟨⟨Z160,Z1214,Z2649,Z4011⟩,⟨Z500,(R u32 Z1559 32),Z3052,Z4141⟩,⟨Z694,(R u101 Z1890 101),Z3570,Z694⟩,⟨Z946,(R u112 Z2255 112),Z3899,Z946⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1036,Z2348,Z3937⟩,⟨Z287,Z1375,(R u120 Z2691 120),Z4040⟩,⟨Z546,Z1726,(R u64 (R u32 Z3271 32) 64),Z546⟩,⟨Z777,Z1958,Z3661,Z777⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1080 21),Z2400,Z3962⟩,⟨Z402,(R Z1443 u96 96),(R u120 Z2795 120),Z4084⟩,⟨(R (R Z590 u28 28) u44 44),Z1782,Z3345,(R (R Z590 u28 28) u44 44)⟩,⟨(R u112 Z818 112),(R u120 (R u112 Z2045 112) 120),Z3778,(R u112 Z818 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),Z2594,Z3993⟩,⟨Z475,Z1532,(R (R u120 Z2910 120) u128 128),Z4118⟩,⟨Z621,(R Z1840 u44 44),Z3510,Z621⟩,⟨Z921,(R (R Z2143 u44 44) u58 58),Z3861,Z921⟩⟩,⟨⟨Z175,(R u120 Z1224 120),Z2656,Z4015⟩,⟨Z510,Z1572,(R (R Z3103 u123 123) u128 128),Z4148⟩,⟨Z718,(R u101 Z1896 101),Z3578,Z718⟩,⟨Z969,Z2259,Z3908,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1041,(R u112 Z2359 112),Z3941⟩,⟨Z300,(R (R Z1391 u89 89) u123 123),(R u37 (R u21 Z2710 21) 37),Z4048⟩,⟨Z551,(R Z1734 u33 33),Z3318,Z551⟩,⟨Z782,(R u37 Z1970 37),Z3670,Z782⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1106 85),(R u112 Z2479 112),Z3971⟩,⟨(R u1 Z408 1),(R (R Z1470 u25 25) u61 61),(R u120 Z2837 120),Z4100⟩,⟨Z597,Z1800,Z3437,Z597⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2049 120),Z3784,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z148,(R u85 Z1169 85),(R (R Z2620 u49 49) u59 59),Z3997⟩,⟨Z486,Z1546,(R u122 (R u121 Z2975 121) 122),Z4123⟩,⟨Z648,Z1850,Z3521,Z648⟩,⟨Z928,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3866,Z928⟩⟩,⟨⟨Z181,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2663,Z4022⟩,⟨Z516,Z1596,(R u64 Z3174 64),Z4156⟩,⟨Z724,(R u37 Z1906 37),Z3615,Z724⟩,⟨Z980,(R u112 Z2266 112),Z3916,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1065 85),(R u112 Z2367 112),Z3948⟩,⟨Z331,Z1424,Z2753,Z4054⟩,⟨Z557,Z1761,Z3325,Z557⟩,⟨(R u32 Z791 32),(R u101 Z1997 101),Z3712,(R u32 Z791 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1130 21),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3979⟩,⟨Z459,(R u32 Z1501 32),(R u120 Z2841 120),Z4106⟩,⟨Z612,Z1811,Z3458,Z612⟩,⟨Z883,(R u112 Z2055 112),Z3810,Z883⟩⟩,⟨⟨Z155,(R u32 Z1187 32),(R (R Z2641 u113 113) u123 123),Z4003⟩,⟨Z496,(R Z1552 u96 96),(R u122 (R u121 Z2979 121) 122),Z4128⟩,⟨(R Z668 u69 69),Z1869,Z3564,(R Z668 u69 69)⟩,⟨Z941,(R (R Z2221 u111 111) u123 123),Z3881,Z941⟩⟩,⟨⟨Z186,(R Z1335 u89 89),(R u120 Z2679 120),Z4027⟩,⟨Z520,(R Z1600 u96 96),Z3211,Z4160⟩,⟨Z751,(R u101 Z1932 101),Z3632,Z751⟩,⟨Z989,Z2273,Z3921,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1015 u28 28),Z2329,Z3929⟩,⟨Z262,(R (R Z1366 u28 28) u59 59),(R u120 Z2685 120),Z4037⟩,⟨Z542,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3263 u111 111) u123 123) u125 125),Z542⟩,⟨(R Z773 u111 111),(R u101 Z1938 101),Z3654,(R Z773 u111 111)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1077 21),Z2375,Z3958⟩,⟨(R Z352 u69 69),Z1436,(R u120 Z2792 120),Z4064⟩,⟨(R Z587 u44 44),Z1773,Z3339,(R Z587 u44 44)⟩,⟨(R u112 Z812 112),Z2024,Z3763,(R u112 Z812 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),(R (R Z2563 u49 49) u58 58),Z3985⟩,⟨Z472,(R u32 Z1513 32),(R (R u120 Z2906 120) u128 128),Z4114⟩,⟨Z617,Z1822,Z3495,Z617⟩,⟨Z904,(R u57 (R u41 Z2074 41) 57),Z3858,Z904⟩⟩,⟨⟨Z161,(R u120 Z1215 120),Z2650,Z4012⟩,⟨Z501,(R u32 Z1560 32),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4145⟩,⟨Z697,(R u101 Z1891 101),Z3572,Z697⟩,⟨Z954,(R u112 Z2256 112),Z3901,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1038,Z2349,Z3938⟩,⟨Z288,Z1384,(R u120 Z2692 120),Z4042⟩,⟨Z547,Z1728,(R u64 (R u32 Z3277 32) 64),Z547⟩,⟨Z778,(R u37 Z1959 37),Z3663,Z778⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1083 21),Z2402,Z3964⟩,⟨Z403,(R Z1445 u96 96),Z2804,Z4088⟩,⟨(R (R Z591 u28 28) u44 44),Z1785,Z3432,(R (R Z591 u28 28) u44 44)⟩,⟨(R u112 Z821 112),(R u112 Z2046 112),Z3780,(R u112 Z821 112)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),(R (R Z2615 u49 49) u59 59),Z3994⟩,⟨Z476,Z1536,(R (R u120 Z2911 120) u128 128),Z4119⟩,⟨Z622,(R Z1842 u44 44),Z3512,Z622⟩,⟨Z922,(R Z2165 u105 105),Z3862,Z922⟩⟩,⟨⟨Z176,(R u120 Z1227 120),Z2657,Z4016⟩,⟨Z512,Z1591,Z3158,Z4151⟩,⟨Z719,(R u101 Z1898 101),Z3579,Z719⟩,⟨Z970,(R u112 Z2260 112),Z3910,Z970⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 (R Z1059 u5 5) 21),Z2362,Z3942⟩,⟨Z305,(R (R Z1393 u89 89) u123 123),(R u37 (R u21 Z2716 21) 37),Z4049⟩,⟨Z554,Z1754,Z3319,Z554⟩,⟨(R u32 Z783 32),(R u101 Z1985 101),Z3672,(R u32 Z783 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1109 85),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3973⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R u120 Z2838 120),Z4102⟩,⟨Z604,Z1801,Z3439,Z604⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 (R u112 Z2051 112) 120),Z3786,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z149,(R u85 Z1170 85),Z2626,Z3998⟩,⟨Z488,(R Z1548 u96 96),(R u122 (R u121 Z2976 121) 122),Z4125⟩,⟨Z651,Z1857,Z3524,Z651⟩,⟨Z929,(R (R Z2218 u105 105) u111 111),Z3868,Z929⟩⟩,⟨⟨Z182,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2667,Z4023⟩,⟨Z517,Z1597,Z3178,Z4157⟩,⟨Z747,(R u37 Z1908 37),Z3616,Z747⟩,⟨Z983,(R u112 Z2267 112),Z3917,Z983⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1066 85),(R u112 Z2368 112),Z3950⟩,⟨Z333,Z1428,Z2770,Z4055⟩,⟨Z558,Z1762,Z3327,Z558⟩,⟨(R u32 Z794 32),(R u101 Z2000 101),Z3713,(R u32 Z794 32)⟩⟩,⟨⟨Z113,(R u21 Z1131 21),(R (R u112 Z2487 112) u128 128),Z3980⟩,⟨Z462,(R u32 Z1504 32),Z2858,Z4107⟩,⟨Z613,Z1813,Z3462,Z613⟩,⟨Z898,(R u120 Z2056 120),Z3817,Z898⟩⟩,⟨⟨Z156,(R u32 Z1190 32),(R (R Z2642 u113 113) u123 123),Z4004⟩,⟨Z497,Z1553,(R u122 (R u121 Z2980 121) 122),Z4130⟩,⟨(R Z670 u69 69),Z1870,Z3566,(R Z670 u69 69)⟩,⟨Z943,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3889,Z943⟩⟩,⟨⟨Z187,Z1341,(R u120 Z2680 120),Z4031⟩,⟨Z521,(R u64 (R u32 Z1610 32) 64),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4161⟩,⟨Z756,(R u101 Z1933 101),Z3635,Z756⟩,⟨(R Z1010 u28 28),Z2276,Z3922,(R Z1010 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1020,Z2336,Z3930⟩,⟨Z284,Z1372,(R u120 Z2686 120),Z4038⟩,⟨Z544,Z1712,(R u64 Z3265 64),Z544⟩,⟨(R Z774 u111 111),(R u101 Z1939 101),Z3656,(R Z774 u111 111)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),Z2380,Z3959⟩,⟨Z400,Z1440,(R u120 Z2793 120),Z4080⟩,⟨(R (R Z588 u28 28) u44 44),Z1774,Z3340,(R (R Z588 u28 28) u44 44)⟩,⟨Z814,(R u112 Z2042 112),Z3775,Z814⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1156 85),(R (R Z2565 u49 49) u58 58),Z3986⟩,⟨Z473,(R u32 Z1516 32),(R (R u120 Z2907 120) u128 128),Z4116⟩,⟨Z618,Z1828,Z3508,Z618⟩,⟨Z906,(R u57 (R u41 Z2083 41) 57),Z3859,Z906⟩⟩,⟨⟨Z172,(R u120 Z1218 120),Z2651,Z4013⟩,⟨Z502,(R u32 Z1561 32),(R u122 Z3093 122),Z4146⟩,⟨Z700,(R u101 Z1894 101),Z3574,Z700⟩,⟨Z956,Z2257,Z3905,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1039,(R u112 Z2356 112),Z3939⟩,⟨(R Z297 u69 69),(R (R Z1389 u89 89) u123 123),Z2693,Z4043⟩,⟨Z548,Z1729,(R u64 (R (R Z3285 u48 48) u56 56) 64),Z548⟩,⟨Z779,(R u37 Z1960 37),Z3665,Z779⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u112 Z2472 112),Z3968⟩,⟨Z404,Z1447,Z2806,Z4090⟩,⟨Z592,Z1796,Z3433,Z592⟩,⟨(R Z824 u96 96),(R u120 Z2047 120),Z3782,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),(R (R Z2616 u49 49) u59 59),Z3995⟩,⟨Z478,Z1543,(R u122 (R u121 Z2973 121) 122),Z4121⟩,⟨Z645,(R Z1843 u44 44),Z3514,Z645⟩,⟨Z923,Z2170,Z3863,Z923⟩⟩,⟨⟨Z178,Z1288,Z2661,Z4017⟩,⟨Z513,Z1592,(R u64 Z3172 64),Z4152⟩,⟨Z721,(R u101 (R Z1904 u69 69) 101),Z3591,Z721⟩,⟨Z971,(R u112 Z2261 112),Z3911,Z971⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1060 85),Z2365,Z3944⟩,⟨Z308,Z1422,(R u101 (R u85 Z2736 85) 101),Z4052⟩,⟨Z555,Z1759,Z3321,Z555⟩,⟨(R u32 Z785 32),(R u101 Z1987 101),Z3707,(R u32 Z785 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1112 85),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3974⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),(R u120 Z2839 120),Z4103⟩,⟨Z606,Z1808,Z3454,Z606⟩,⟨(R u85 (R u65 Z862 65) 85),(R u112 Z2052 112),Z3789,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z150,(R u85 Z1171 85),Z2630,Z4001⟩,⟨Z489,(R Z1549 u96 96),(R u122 (R u121 Z2977 121) 122),Z4126⟩,⟨Z654,Z1865,Z3546,Z654⟩,⟨Z934,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3875,Z934⟩⟩,⟨⟨Z183,(R (R Z1313 u25 25) u58 58),(R u120 Z2674 120),Z4024⟩,⟨Z518,Z1598,(R (R Z3183 u58 58) u61 61),Z4158⟩,⟨Z748,(R u37 Z1911 37),Z3618,Z748⟩,⟨Z985,(R u112 Z2268 112),Z3918,Z985⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1069 85),(R u112 Z2369 112),Z3951⟩,⟨Z334,Z1429,Z2771,Z4057⟩,⟨Z559,Z1763,Z3328,Z559⟩,⟨Z805,(R Z2009 u111 111),Z3715,Z805⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1132 21),Z2541,Z3982⟩,⟨Z463,Z1507,(R u120 Z2888 120),Z4111⟩,⟨Z614,Z1814,Z3465,Z614⟩,⟨Z899,(R u120 (R u112 Z2057 112) 120),Z3820,Z899⟩⟩,⟨⟨Z158,(R u32 Z1199 32),(R (R Z2644 u113 113) u123 123),Z4006⟩,⟨Z498,(R u32 Z1554 32),(R u122 (R u121 Z2981 121) 122),Z4131⟩,⟨Z671,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3568,Z671⟩,⟨Z944,(R u112 Z2250 112),Z3896,Z944⟩⟩,⟨⟨Z191,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2681,Z4032⟩,⟨Z522,(R u64 (R u32 Z1622 32) 64),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4165⟩,⟨Z761,(R u101 Z1934 101),Z3639,Z761⟩,⟨(R Z1011 u28 28),(R u41 (R u37 Z2287 37) 41),Z3923,(R Z1011 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
