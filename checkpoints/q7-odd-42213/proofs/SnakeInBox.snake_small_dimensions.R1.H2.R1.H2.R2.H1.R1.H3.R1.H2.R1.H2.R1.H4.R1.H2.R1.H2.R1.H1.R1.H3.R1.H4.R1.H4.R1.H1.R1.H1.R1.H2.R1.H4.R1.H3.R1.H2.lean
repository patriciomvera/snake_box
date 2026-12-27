import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2611882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139647641436176) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 1728707) (lf 132507191861423)) (node (node (lf 17043571204103) (lf 15435874339) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446959) (lf 14966972615) (lf 2007221)) (node (node (lf 1499283) (lf 1597547) (lf 1499283) (lf 1499283)) (lf 16577454263) (lf 14698569883) (lf 141304359002305)) (node (lf 35736342749201) (lf 106115557073053) (lf 53332555800609) (lf 3547567))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 1892551) (lf 132507191877809)) (node (node (lf 10109185075051814354963) (lf 116559507521576) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 106114751766673) (lf 14027432081) (lf 64878971387960)) (node (node (lf 12416458905) (lf 15033262176) (lf 12416458905) (lf 12416458905)) (lf 3825639465) (lf 123709890978005) (lf 3326211)) (node (lf 123705863954589) (lf 69823216672815) (lf 13060772241828601151522) (lf 3244381))) (node (node (node (lf 1630343) (lf 138548935098396) (lf 1630343) (lf 1630343)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 46732801187861) (lf 15772057652) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 14698569875) (lf 14020088513050675347516)) (node (node (lf 981886983952621714) (lf 138554572243056) (lf 981886983952621714) (lf 981886983952621714)) (lf 864792845495894168) (lf 9298167940976811344076) (lf 3522845)) (node (lf 8264866511433774596240) (lf 140200551833775) (lf 925799) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 139648580960286) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 14027432133) (lf 2056371)) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (lf 9002839869819446395028) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (lf 1302559) (lf 68723839311917) (lf 140202833862875) (lf 3506485)) (node (lf 11611218085) (lf 141300197744801) (lf 16175177901) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 10939990040) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 14295867589) (lf 140203773255855)) (node (node (lf 96217938927759) (lf 1925283) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 8781650092566125265038) (lf 974951)) (node (node (lf 1499271) (lf 16912449603) (lf 1499271) (lf 1499271)) (lf 31339772813337) (lf 68725987057755) (lf 141304224686305)) (node (lf 35736342732825) (lf 139100905971885) (lf 12986944728738332016672) (lf 3244363))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 15503777927) (lf 141303419117745)) (node (node (lf 1466515) (lf 15771959336) (lf 1466515) (lf 1466515)) (lf 132503030800529) (lf 15101206673) (lf 8389615675)) (node (node (lf 32437673631771) (lf 139653010145376) (lf 32437673631771) (lf 32437673631771)) (lf 4362543129) (lf 121510733455517) (lf 3514795)) (node (lf 106113677910161) (lf 96114251522628260181950494) (lf 129757540286628) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 92369580261406) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 1695939) (lf 111830139851395718072385586)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 93091568025198314593337380) (lf 51133264076821) (lf 14020088509751603462204)) (node (lf 85837127537679366701088780) (lf 12685107379) (lf 9298154428528259072156) (lf 3309861)) (node (lf 319523) (lf 1581121) (lf 909419) (lf 3187075))) (node (node (node (lf 11342585993) (lf 12080930868) (lf 11342585993) (lf 11342585993)) (lf 7449468967) (lf 15906480325) (lf 9224480056518695862450)) (node (node (lf 7822230220957885309074) (lf 12885778496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437260579666835947558) (lf 6510288981) (lf 14093884496544902398014)) (node (lf 10551960982613844549658) (lf 68723570810909) (lf 140202833862863) (lf 3424567)) (node (lf 99517413499013) (lf 7121298999747529801888) (lf 16980484301) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 14295801989) (lf 9372022478413690945710)) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (lf 106114751783081) (lf 12396716465226540220432) (lf 7986798647)) (node (node (lf 10330428900450345582600) (lf 123159530176596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4362543159) (lf 68725987057749) (lf 1157564759124345056)) (node (lf 53330676293661) (lf 9298010295745849426076) (lf 141302345490641) (lf 3293521))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 14027366537) (lf 9445818464107209818288)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 1728595) (lf 16980599003)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 123709890928797) (lf 3490067)) (node (lf 106113677893777) (lf 106115691372719) (lf 1892455) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 10603749406) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 1679437) (lf 2007251)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 93091568025198314593222676) (lf 102762974708232082422267924) (lf 141304224653501)) (node (lf 103914386186389) (lf 1548349) (lf 53332690034719) (lf 3244331)) (node (lf 1368227) (lf 11806208975238779502624) (lf 1958123) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 12886237248) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 15906480269) (lf 958517)) (node (node (lf 1253523) (lf 139650862661696) (lf 1253523) (lf 1253523)) (lf 11437512784544570728486) (lf 1549291054346960920) (lf 9445881521099734106334)) (node (lf 14966595743) (lf 106115557187741) (lf 140202699612319) (lf 3211583)) (node (lf 6641602578041397330052) (lf 9445602264933327044768) (lf 69826572574767) (lf 98965710602256)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 3825606697) (lf 14295801989) (lf 7584211025)) (node (node (lf 7674566190327676371080) (lf 100066832859176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 132506252353743) (lf 2023655)) (node (node (lf 84628054252200188107194376) (lf 131955623329876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542185) (lf 68725718556701) (lf 1157563658807279808)) (node (lf 53330676293649) (lf 69823350956087) (lf 1013431976714698912) (lf 3490133))) (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (lf 1532077) (lf 13289160840) (lf 1007733)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 14698586323) (lf 16846119099)) (node (node (lf 837756402579759250) (lf 16912449643) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 139103053717709) (lf 3490073)) (node (lf 123705863905425) (lf 140200686117039) (lf 1108016365720846502) (lf 3342701))) (node (node (node (lf 11342520455) (lf 126454441230366) (lf 11342520455) (lf 11342520455)) (lf 12684992677) (lf 5436448781) (lf 2023635)) (node (node (lf 117108257235077) (lf 131953610063926) (lf 117108257235077) (lf 117108257235077)) (lf 103915996881045) (lf 1098999269653364932) (lf 9445872513900345131196)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 69825364451359) (lf 3211569)) (node (lf 29139809902597) (lf 106115691421857) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 14227767331) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 7449862223) (lf 2072821)) (node (node (lf 1253511) (lf 15033983072) (lf 1253511) (lf 1253511)) (lf 16577405111) (lf 14832853203) (lf 9445881518900173848766)) (node (lf 35736342749213) (lf 139100906021021) (lf 9371954918371161129118) (lf 3408193)) (node (lf 100617059377319) (lf 680003) (lf 132507192058063) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 1859779) (lf 140203773452495)) (node (node (lf 25840603766799) (lf 15436374118) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 16040714439) (lf 16443416757)) (node (node (lf 12282224775) (lf 1925315) (lf 12282224775) (lf 12282224775)) (lf 9076653869361651925158) (lf 16846119067) (lf 141304358904033)) (node (lf 53328528793617) (lf 139101174472877) (lf 12986944728738600517712) (lf 3293509))) (node (node (node (lf 9463472261) (lf 138548666662936) (lf 9463472261) (lf 9463472261)) (lf 101716705222793) (lf 1630343) (lf 141303419347153)) (node (node (lf 1220755) (lf 123156577386536) (lf 1220755) (lf 1220755)) (lf 132504104607917) (lf 132506252353741) (lf 2056315)) (node (node (lf 88520954912905) (lf 15772418144) (lf 88520954912905) (lf 88520954912905)) (lf 3825639449) (lf 139103322218715) (lf 3350935)) (node (lf 88521357598865) (lf 69823216672799) (lf 1892579) (lf 3211615))) (node (node (node (lf 13356032135) (lf 139648446742556) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 1695949) (lf 1007699)) (node (node (lf 46732801122309) (lf 131953475846196) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 1744981) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 8265136760400524181660) (lf 3359007)) (node (lf 8265006124671624773776) (lf 140200551833759) (lf 843817) (lf 3539315))) (node (node (node (lf 10268778629) (lf 11274616867) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488437388) (lf 14832771277) (lf 1859795)) (node (node (lf 117110136283269) (lf 116561118134336) (lf 117110136283269) (lf 117110136283269)) (lf 9002857884217955877012) (lf 1098999269653250196) (lf 2089087)) (node (lf 34636696870927) (lf 68723839311901) (lf 15101321423) (lf 3522869)) (node (lf 99517145063557) (lf 106115557105825) (lf 139104396091597) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1679557) (lf 9372026984762366017742)) (node (node (lf 113810124972175) (lf 16107044899) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 1712209) (lf 974903)) (node (node (lf 819742003801768070) (lf 16913031292) (lf 819742003801768070) (lf 819742003801768070)) (lf 3825655861) (lf 68725718605909) (lf 141304224686273)) (node (lf 53328528777241) (lf 139100905971869) (lf 12986944727638820388896) (lf 3293515))) (node (node (node (lf 10000375941) (lf 10940022812) (lf 10000375941) (lf 10000375941)) (lf 828755251310133384) (lf 14027382981) (lf 1153054011731837136)) (node (node (lf 12013756563) (lf 131952670539816) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 16174948497) (lf 8523833435)) (node (node (lf 50029859676187) (lf 15435915366) (lf 50029859676187) (lf 50029859676187)) (lf 3825541145) (lf 139103053766813) (lf 3547567)) (node (lf 123708011454623) (lf 106115691405495) (lf 134155586797732) (lf 3440993))) (node (node (node (lf 13745036271621) (lf 98966650126366) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 1794255) (lf 2023669)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 93091568025198314593337364) (lf 51132995510293) (lf 139105067180253)) (node (lf 85837127663781805736280084) (lf 12685107355) (lf 9298167940976408625308) (lf 3211559)) (node (lf 417827) (lf 96716463925156082222497824) (lf 876643) (lf 3219847))) (node (node (node (lf 11342651529) (lf 12214255651) (lf 11342651529) (lf 11342651529)) (lf 7449600047) (lf 13758931085) (lf 2007157)) (node (node (lf 7822230220957885309060) (lf 15772155968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 93696104730989123407855654) (lf 53332287332377) (lf 14093884496544365527102)) (node (lf 10551960982613844549646) (lf 68723570745373) (lf 123710025097375) (lf 3506487)) (node (lf 12148121765) (lf 9445602264933595545776) (lf 16980484269) (lf 9663963152)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 1613957) (lf 1974385)) (node (node (lf 44533509398541) (lf 17046683683) (lf 44533509398541) (lf 44533509398541)) (lf 132503030849705) (lf 15101206735) (lf 17114783975)) (node (node (lf 10330573015638421438472) (lf 126458065109076) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 31339772715033) (lf 53332555767837) (lf 1157564759124345024)) (node (lf 35736342700049) (lf 1564735) (lf 123710025113761) (lf 3227987))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (lf 876591) (lf 13960265924) (lf 1153054011731607728)) (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 5704933395) (lf 16980598971)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 139103322218701) (lf 3375385)) (node (lf 123705863938193) (lf 106115691372703) (lf 7449927719) (lf 3342691))) (node (node (node (lf 9731907719) (lf 13087522846) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 5436448837) (lf 2007219)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447589) (lf 102762974726246480931749908) (lf 141304224522429)) (node (lf 121506840682645) (lf 35738222026805) (lf 69825498701903) (lf 3260715)) (node (lf 1466531) (lf 11806208975238511067168) (lf 1925347) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 1597475) (lf 42333143965709) (lf 42333143965709)) (lf 12819226791) (lf 8707854109071898083468) (lf 8389566549)) (node (node (lf 10671562887) (lf 14227767363) (lf 10671562887) (lf 10671562887)) (lf 11437512784544503578662) (lf 6376104027) (lf 9445881521099734106302)) (node (lf 1318945) (lf 139101174472891) (lf 17114587343) (lf 3277119)) (node (lf 1368103) (lf 9445602263833815416992) (lf 69826438291535) (lf 100065222246416)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670217) (lf 1695943) (lf 7584194641)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 123709085573265) (lf 16577781943)) (node (node (lf 10805780629) (lf 138552693194836) (lf 10805780629) (lf 10805780629)) (lf 35737953542169) (lf 68725718491165) (lf 3227907)) (node (lf 88521357631641) (lf 35738356146207) (lf 1153045214564941984) (lf 3539285))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 13960265864) (lf 958515)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 14295916691) (lf 9372081034554964132026)) (node (node (lf 981871590655615122) (lf 16913358972) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 121510330736797) (lf 3522841)) (node (lf 123708011454617) (lf 140200686117023) (lf 1071983720075411622) (lf 3211631))) (node (node (node (lf 84122371432581) (lf 10604077086) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 7315497029) (lf 2023603)) (node (node (lf 117110136316053) (lf 138550679928886) (lf 117110136316053) (lf 117110136316053)) (lf 6936804533563976614036) (lf 990909030104334484) (lf 9445872513900345000124)) (node (lf 8117288054694580748428) (lf 35738221977645) (lf 69825364353055) (lf 3375413)) (node (lf 10773096719422698307588) (lf 106115691389089) (lf 13429734148749316948012) (lf 3383707))) (node (node (node (lf 112710479093893) (lf 14228414548) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 14027448519) (lf 16980549845)) (node (node (lf 1499289) (lf 15435874371) (lf 1499289) (lf 1499289)) (lf 12819292339) (lf 16846135515) (lf 9408965512754617893054)) (node (lf 53328528793629) (lf 106115557138605) (lf 1843297) (lf 3440961)) (node (lf 96218610196615) (lf 811075) (lf 132507192058031) (lf 126453501706256))))) (node (node (node (node (node (lf 286739) (lf 86871619387416) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 1613893) (lf 140203773452463)) (node (node (lf 43432789811215) (lf 1925155) (lf 43432789811215) (lf 43432789811215)) (lf 35737416605713) (lf 16040845519) (lf 2023543)) (node (node (lf 1302663) (lf 16107044931) (lf 1302663) (lf 1302663)) (lf 1515577) (lf 9224371956933029675162) (lf 141304358904001)) (node (lf 53330676293663) (lf 139101174472861) (lf 12986944728738600517664) (lf 3162443))) (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 15503777927) (lf 141303419347121)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 123709085556881) (lf 8523849851)) (node (node (lf 828750302635262088) (lf 131956428636256) (lf 828750302635262088) (lf 828750302635262088)) (lf 35737953443865) (lf 123709890977949) (lf 3416479)) (node (lf 106113677910169) (lf 69823216607263) (lf 134156258132164) (lf 3318163))) (node (node (node (lf 1122313) (lf 10603487262) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 1679555) (lf 1007667)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 31339638464533) (lf 51133264076883) (lf 14020088513050138345532)) (node (node (lf 33537051025429) (lf 139654889193596) (lf 33537051025429) (lf 33537051025429)) (lf 4228341787) (lf 9298167940976811344028) (lf 3490079)) (node (lf 1335331) (lf 140200551768223) (lf 925737) (lf 3252619))) (node (node (node (lf 11342520453) (lf 11275624488) (lf 11342520453) (lf 11342520453)) (lf 1433647) (lf 15906513101) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 123158187999296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9002857885867424645268) (lf 1827015) (lf 14093884496544902529118)) (node (lf 52231030431771) (lf 33538661785629) (lf 17114603743) (lf 3359031)) (node (lf 12148088997) (lf 141300197728433) (lf 139104396091565) (lf 83572547584016)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 8486322021408760414342) (lf 13758931077) (lf 8855513644349823500462)) (node (node (lf 113811198713999) (lf 16107462768) (lf 113811198713999) (lf 113811198713999)) (lf 91882494649641645491191848) (lf 53331750395921) (lf 8523800679)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 68725718605853) (lf 141304224555201)) (node (lf 35736342732817) (lf 139100905906333) (lf 123710025212113) (lf 3342667))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 828759099802173576) (lf 13356277897) (lf 1153054011731837104)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 132506252353681) (lf 8523833403)) (node (node (lf 10404369013426366930962) (lf 15772467302) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288719541) (lf 123709890928845) (lf 3383707)) (node (lf 106113677893785) (lf 106115691405471) (lf 1099008066618687652) (lf 3490145))) (node (node (node (lf 22541666164741) (lf 100066161770526) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 1794243) (lf 2056437)) (node (node (lf 117108525670547) (lf 13087719478) (lf 117108525670547) (lf 117108525670547)) (lf 93091568007182266614972436) (lf 102762974726248130400632900) (lf 139105067049149)) (node (lf 85837127663781805736230924) (lf 12550824091) (lf 1826911) (lf 3162411)) (node (lf 811043) (lf 11806208975238779568176) (lf 1007723) (lf 3375485))) (node (node (node (lf 6198790635083801870468) (lf 12215148598) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 15906611405) (lf 1024117)) (node (node (lf 10671562899) (lf 131954281152576) (lf 10671562899) (lf 10671562899)) (lf 11437512784544570728498) (lf 5973385241) (lf 14093884494345342271550)) (node (lf 10805829787) (lf 95507501207548606221221916) (lf 17114587355) (lf 3522871)) (node (lf 11611185285) (lf 9445602264933595545760) (lf 9298240007368015970476) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (lf 2751782949) (lf 14295867589) (lf 7584211053)) (node (node (lf 82209907429036952849072140) (lf 17046986878) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783057) (lf 16174948559) (lf 2089207)) (node (node (lf 10330573028833030774804) (lf 14227955796) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 3825655849) (lf 68725987057693) (lf 1157564759124213952)) (node (lf 53328528744465) (lf 35738356244511) (lf 123709890896033) (lf 3391829))) (node (node (node (lf 13221798021) (lf 10469531676) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 114362498449544) (lf 1153054011597390000)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 12470404363979179180050) (lf 17114816731)) (node (node (lf 120409073885339) (lf 16107044971) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 123709890863261) (lf 3408153)) (node (lf 123708011454621) (lf 140200686117047) (lf 131407143297191) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (lf 11879686285) (lf 6241787981) (lf 2056439)) (node (node (lf 117108525703317) (lf 12214689846) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 102762974726248130400518164) (lf 139104127525053)) (node (lf 121506840682637) (lf 68723839311931) (lf 53332689936415) (lf 3309867)) (node (lf 1859747) (lf 11806208974138999439392) (lf 2056427) (lf 3506557))) (node (node (node (lf 86321394720901) (lf 1335363) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 6376005711) (lf 8389566517)) (node (node (lf 1302681) (lf 14228676692) (lf 1302681) (lf 1302681)) (lf 12819308727) (lf 6241869907) (lf 9445881521099733975230)) (node (lf 18144022470681) (lf 103916399665309) (lf 14966972575) (lf 3350935)) (node (lf 56628540137479) (lf 1597507) (lf 110620845065368920025317422) (lf 13087408144)))) (node (node (node (node (lf 1089541) (lf 10201423896) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 15503843527) (lf 132507192107217)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 15101206733) (lf 2023607)) (node (node (lf 12416393365) (lf 139652204838996) (lf 12416393365) (lf 12416393365)) (lf 4362543157) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 88521357631633) (lf 69823350956063) (lf 1153045214564843680) (lf 3211609))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 13960249480) (lf 1007735)) (node (node (lf 46730922074117) (lf 126455917625396) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 1794259) (lf 2072701)) (node (node (lf 981886983952629915) (lf 17046683755) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716973658265) (lf 139103053717661) (lf 3326235)) (node (lf 123708011454609) (lf 140200551866551) (lf 1108012517094375590) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 131951999451166) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 7315628109) (lf 2056419)) (node (node (lf 99516339626117) (lf 139650191573046) (lf 99516339626117) (lf 99516339626117)) (lf 9002857885867424759972) (lf 1098999269653364884) (lf 9445872513899808129212)) (node (lf 8117414155484147122316) (lf 35738221977629) (lf 12913288357382577569822) (lf 3391797)) (node (lf 99517413531813) (lf 106115691323553) (lf 16980517101) (lf 3408255))) (node (node (node (lf 918828892453732493) (lf 15033172003) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622121) (lf 14966989007) (lf 16980549813)) (node (node (lf 12282224787) (lf 15436636262) (lf 12282224787) (lf 12282224787)) (lf 12282388647) (lf 14832853147) (lf 141304359002353)) (node (lf 35736342749209) (lf 106115557138589) (lf 53332690051161) (lf 3506497)) (node (lf 127005338443943) (lf 1614019) (lf 140203907735759) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200834072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 1459208065340948484) (lf 131407143362735)) (node (node (lf 87420906365063) (lf 1335403) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 16040714383) (lf 1040503)) (node (node (lf 1499295) (lf 16107724912) (lf 1499295) (lf 1499295)) (lf 35737953558581) (lf 1810525) (lf 141304358772929)) (node (lf 18143888220177) (lf 103915996946589) (lf 12986944728738600452128) (lf 3195211))) (node (node (node (lf 11074084997) (lf 86871887822876) (lf 11074084997) (lf 11074084997)) (lf 828759099802173604) (lf 15503843527) (lf 132507057660081)) (node (node (lf 1269907) (lf 11275165736) (lf 1269907) (lf 1269907)) (lf 132504104607913) (lf 16175079633) (lf 8389615707)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 139103053766869) (lf 3449251)) (node (lf 123705863954585) (lf 96111964126363120197550110) (lf 134156258132132) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 10940039198) (lf 13745036271623) (lf 13745036271623)) (lf 3288702989) (lf 1794253) (lf 679987)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 93089501971846011145191444) (lf 48933972369429) (lf 114852565098911132447113276)) (node (lf 51129237069845) (lf 12819341499) (lf 9298167940976811278492) (lf 3227941)) (node (lf 303139) (lf 7084410014100092207262) (lf 893035) (lf 3449251))) (node (node (node (lf 10268844169) (lf 12080021539) (lf 10268844169) (lf 10268844169)) (lf 4228259887) (lf 14832738501) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 126456722931776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 135254830104774) (lf 14093884496544902529086)) (node (lf 10551816850933027127310) (lf 68723570810925) (lf 15101321375) (lf 3408183)) (node (lf 11342749829) (lf 106115288670369) (lf 132507057627309) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 1745093) (lf 9372026984762365821102)) (node (node (lf 927837191354310790) (lf 16912449571) (lf 927837191354310790) (lf 927837191354310790)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 8523800631)) (node (node (lf 48930482233365) (lf 17047249022) (lf 48930482233365) (lf 48930482233365)) (lf 35737953558553) (lf 53332555767885) (lf 141303419248833)) (node (lf 53328528777233) (lf 9298023808194401632412) (lf 123710025212065) (lf 3178833))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 828759099802157192) (lf 14027382921) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 17114833147)) (node (node (lf 102815008792731) (lf 131956831289446) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 139103322218709) (lf 3522833)) (node (lf 123705863938201) (lf 140200686117051) (lf 134156257886372) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 105563719991326) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 93091568025196665124454420) (lf 102762974726248130400632852) (lf 141304224653533)) (node (lf 103914654638235) (lf 9224227824150620029082) (lf 69825498701915) (lf 3195179)) (node (lf 1351843) (lf 11806208975238779568160) (lf 1941739) (lf 3391869))) (node (node (node (lf 15944059559941) (lf 12885426211) (lf 15944059559941) (lf 15944059559941)) (lf 12819243183) (lf 14832738445) (lf 958549)) (node (node (lf 12282175635) (lf 138551351017536) (lf 12282175635) (lf 12282175635)) (lf 11437512781245968695334) (lf 6510288921) (lf 141304358887647)) (node (lf 12819112095) (lf 106115557187765) (lf 14967070879) (lf 3178813)) (node (lf 12148056197) (lf 9445602264933595480224) (lf 1957999) (lf 92368640737296)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 3288670245) (lf 13758931077) (lf 62129856946225)) (node (node (lf 114910844690577) (lf 98967321215016) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607919) (lf 14027448465) (lf 17114783927)) (node (node (lf 10330573028833030774792) (lf 15772319828) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 3825655833) (lf 68725718556749) (lf 1157564758318907584)) (node (lf 53330676293657) (lf 35738356211743) (lf 1153045214564942032) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 13087506460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 114362498449544) (lf 974965)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 1745107) (lf 17114816699)) (node (node (lf 120407194820755) (lf 16108052592) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 139103322218653) (lf 3424537)) (node (lf 106113677861009) (lf 106115691307167) (lf 1108016365720846534) (lf 3309933))) (node (node (node (lf 10268778631) (lf 123155906297886) (lf 10268778631) (lf 10268778631)) (lf 15906250925) (lf 7315529805) (lf 2023651)) (node (node (lf 99516071190661) (lf 15772074038) (lf 99516071190661) (lf 99516071190661)) (lf 101716973625493) (lf 121510330671253) (lf 9445872513900345131228)) (node (lf 121506572181645) (lf 68723570860085) (lf 69825498701855) (lf 3326251)) (node (lf 1351717) (lf 106115691421873) (lf 1941613) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 1597603) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 7449747535) (lf 7852433461)) (node (node (lf 12282175623) (lf 15033172035) (lf 12282175623) (lf 12282175623)) (lf 12416639143) (lf 14967087323) (lf 9445881521099197104318)) (node (lf 18144022470673) (lf 139100906021045) (lf 17114587295) (lf 3375425)) (node (lf 88859811084653856798556166) (lf 565315) (lf 140203907735783) (lf 116557896908816)))) (node (node (node (node (lf 2483200005) (lf 15771828248) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 13893165191) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 16174948557) (lf 974905)) (node (node (lf 10805780617) (lf 126458870415456) (lf 10805780617) (lf 10805780617)) (lf 31339638497305) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 106113677910173) (lf 69823216705591) (lf 1153045214430625952) (lf 3178845))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (lf 1925295) (lf 745549) (lf 974931)) (node (node (lf 46732801155093) (lf 12080472116) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 1728659) (lf 14020088513050675347548)) (node (node (lf 981886983818403986) (lf 17047576702) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 139103053652125) (lf 3490077)) (node (lf 7084274890716363292816) (lf 140200551866527) (lf 1108016365720617126) (lf 3359091))) (node (node (node (lf 9731907717) (lf 138549069316126) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 7315496973) (lf 2056403)) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (lf 9002857885867424759956) (lf 1098995421161226388) (lf 9335178535360133824700)) (node (lf 8117414157133615890572) (lf 68723839311925) (lf 15101321435) (lf 3424565)) (node (lf 95119098552453) (lf 141300197744817) (lf 16175177933) (lf 3441023))) (node (node (node (lf 918828892453707908) (lf 15033720928) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622097) (lf 16040730831) (lf 2007253)) (node (node (lf 1302675) (lf 1925187) (lf 1302675) (lf 1302675)) (lf 12819292327) (lf 14967070875) (lf 141304359002337)) (node (lf 53328528793625) (lf 139101174472885) (lf 53332690051105) (lf 3522881)) (node (lf 100616656707719) (lf 1630403) (lf 140203907735727) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251e0bc8397079d 0x252619383111131 0x252e46985c111b1 0x1eaa4a6c66f0d41) (w 0xb923d5c7370f8e 0x78c16dc2db0ca6 0x1a94374494f81ba 0x254e34783a312a3)) (q (w 0x255612c825b02b1 0x255e35f86430999 0x25661d783b90481 0x256e31f86430dd1) (w 0x257602b80630035 0x1b724afc7070b3d 0xb2a36ec6e10c9a 0x1b861598677017e))) (q (q (w 0x25861be833b05bd 0x258e34a857309cd 0x254a4b2c7db0ec9 0x1f443e749678aae) (w 0x1afc4b5c7a912d3 0x119c0ae496d8b0a 0x193c2d7415d88d6 0x19942dc446b8b52)) (q (w 0x197c37845a98cb6 0xd2c0a045af8cb2 0x136a0adc15b02be 0xbb226dc4e30ca2) (w 0x1abc36b44e38566 0x35c00d496f8cf6 0x1f6c3ec4971818e 0x192c17c82de92e7)))) (q (q (q (w 0x25d620884de85f3 0x2dc165497781c6 0x230c2ee88c492f3 0x24642ee891a92f7) (w 0xcf419d889a92fb 0xeb41db824092ff 0x103c0f2846a875b 0x260633686a0876f)) (q (w 0x260e35787010db5 0x1de24c2c0db09b9 0x1f2c3c349878fa2 0x6ec0d288569313) (w 0x263635786da9317 0x263e1bf867d1305 0x26463ec87db0f4d 0x1efe39687bf0c91))) (q (q (w 0x1d7a4c9c7070b35 0x25943ad49958f8e 0x266633886a0932f 0x1ea44cdc7d10f29) (w 0x267e2078438933b 0x103c4d0c5dd0b49 0x226c19b88c89347 0xcd419f8898934b)) (q (w 0xccc40849a5934a 0x26964d2880f1016 0x269e3b2830b05d5 0x1d6a4d4c30b0599) (w 0x8042de49ab8e5a 0x26be21089ad8d32 0x202a4d8c4210b79 0x26ce407881b135e))))) (q (q (q (q (w 0x1df43d6c7af0f59 0x26de4c3875c936b 0x269e16689ab134d 0x1e5a4d5c6a50dc9) (w 0x1ea42c549b98f8e 0x20424ddc7950e4a 0x26f64bf880b0672 0x1b9a4dfc40909b1)) (q (w 0x1abc36c49c18d4a 0x261634189849387 0x1a824e2c3990dd1 0xc4417589c78c76) (w 0x272e0fd82409393 0x26324e6c7db0eed 0x129c21d498d8dfe 0x134e33784d2939f))) (q (q (w 0x9024e8c9650eed 0xc2c35049d38536 0x275e20484da93ab 0x26a24ecc4a70b3d) (w 0x18ec16349a98566 0x177436e42c785a2 0x1cfe394873e85a3 0x276e46380db1239)) (q (w 0x1e2a4eec1e505b9 0x8d422087550f4a 0x27862ff824093bf 0x6a4f1c2bd05bd) (w 0x77416d49e58846 0x27a633784d493cf 0x27ae0d283bb07e1 0x1d5e11a87230ead)))) (q (q (q (w 0x13724d3c30b134d 0x1a2c4d349ed896e 0x1a2c4ea49a78566 0xe2c33e86da93df) (w 0x27ce33889ee93e3 0x14f44fac67b09b9 0x10e4230843a93ef 0x27ee128824093f3)) (q (w 0x1b724fec7d10eb9 0x280629f89ff8bc6 0x1e64501c7af0ec1 0x14ec06684da940b) (w 0x1a6c2df4a078812 0xc743504a098402 0xef41204a0b8ce2 0x1f664e687d8877b))) (q (q (w 0x1e6226ac9bb09a9 0x144441149bb8f5e 0x27961ff89e4939b 0x28360d781ad11c9) (w 0x66e0d7819b10ad 0x283e0e781d10455 0x1ba2508c2570481 0x177431546ab8d56)) (q (w 0x285638484a71427 0x165a50bc6b10a09 0x17743164a198a66 0x1d563aa82349437) (w 0x18424f8c53713e1 0x1c3c3194a1d8906 0x13dc233844e943f 0x12062ce859f0902)))))) (q (q (q (q (q (w 0x288626081330a09 0x288e14d81dd045d 0x289607c80f10035 0x1d7417687250ecd) (w 0x26a4513c30b0566 0x492514c68b0ce2 0x6a515c1ad01a6 0x3c4429c84710a6)) (q (w 0x532516c0f501f2 0x3ec4364a2f8a2a 0x3bc00d4a25944a 0xa9c1164a3181ee) (w 0x28d64e883ce9467 0xb2c51bc9950fa5 0x14541b486c31473 0x1b0a51dc675016e))) (q (q (w 0x14543614a3d946e 0x275e29d89d6947f 0x1b0c17589650f99 0x290635283990d1e) (w 0xfa2521c39905d5 0xbaa522c27304da 0x291e3478399146a 0xf3c4c3c9870f9d)) (q (w 0x292e06881249493 0x19a2526c40f0b55 0x14ec26d4a4f8d72 0x294e51e82c894a3) (w 0x6a52ac6470595 0x6144024a578146 0x11044c487ba94b3 0x1abc37845f58bea)))) (q (q (q (w 0x1f7c3e387688f77 0x1f7e37482eb0ed3 0x1c3a887c50e35 0x16ac12e85ec94b7) (w 0x9741174a5d8b4a 0x19a252fc5ed04ae 0xe2412046bb8d76 0x1f3c3614a6186ee)) (q (w 0x25ac3614a638e4a 0xb22532c58b12d7 0x1741174a678566 0x4c4295850494d3) (w 0x29b62f485a494d7 0x29be16086b30cd1 0xc1c175c2b305d5 0xde41c6824094e3))) (q (q (w 0x29ce4c886e886f3 0x160a390c7230e41 0x259c2ab87e10f5a 0x278e06589e28e47) (w 0x1f7a53ac6a50d7d 0x1ac43344a778732 0x144c06084ce94f3 0x1a943614a7b8cee)) (q (w 0x155c1d187de94fb 0xfb253fc6a50d1e 0x1f343614a818756 0x2a0e4ce85848f9b) (w 0xf3a542ca490d85 0x2a261658a87936e 0x18b423d85e7089d 0x1612545c3ff0c66))))) (q (q (q (q (w 0x2a361af896b92d6 0x2a3e31982570c55 0x1b02548c6b70481 0x1cac39d4a93930e) (w 0xfc41c083ac8e77 0x20ba54ac19f07e6 0x26e43e94a978172 0x101435f89e91533)) (q (w 0x19cc2d385ab0bae 0x2a7632184ce9537 0x1f4c3cc8a9f8d86 0x1d7c3b087270e52) (w 0x1c7438d80068e53 0x1c7633987288e37 0x191c3938797099d 0x1c7436182cb0fa6))) (q (q (w 0x9b41f547278ce6 0x12f4527472984e6 0x1e5e1af87268ebf 0xb723ccc45b0d7d) (w 0xc6c3cb4aa18572 0x1cac3b64797817e 0x2a8e15e801a8edb 0x290a552c1fd0481)) (q (w 0x1cac3b14aa7861e 0x1d8e52d82348e57 0x191438ec71d0595 0x19cc3cb831b06be) (w 0x19cc38e4797817e 0x1d463a8823494b7 0x18fc35f8a99099d 0x1102554c6730c7a)))) (q (q (q (w 0xdbc12047898f12 0xe1c1ba82409557 0x2abe32186c2955b 0x1c943ca87cf099a) (w 0x2ace25f8a6e9563 0x2ad63ae87d10e69 0x2ade33b80bf0599 0x2a5a553c68f154d)) (q (w 0x17ac2d34a97817e 0x2aee34782f09573 0x2af60cb818b1065 0x1cd255fc6450dd1) (w 0xe8c55d4ac19336 0x1c943ca84ce9577 0x2b0e28985848f2b 0x452548c5d51521))) (q (q (w 0x2ada562c4cf1582 0x1cda563c1c70396 0xafc1a747378f8e 0x2b2635786f28f8f) (w 0xba6178864105d1 0x16aa178c5131061 0x1d941774acb8832 0x28d4538472d8e5a)) (q (w 0xb2c32286c28ecb 0x1c943ae87cf159b 0x1ce450182ca8e4b 0x1f3e20c84da8ebb) (w 0x19d43ea87611599 0x26d64da858a9407 0x137253bc68f14ed 0x30438e4acd8a7a))))))) (q (q (q (q (q (q (w 0x29c238ec67506d2 0x5ec4b54acf872e 0x1b02568c67506d2 0x1e8a569c5d906ce) (w 0x15762ae84411312 0x1b023d1c37b1555 0x159c2cc49899472 0x2aae25b84de9473)) (q (w 0x18b238ec5190e39 0x20c256ac63308ca 0x17ac4ac4ad78172 0x1abc1bf86d907da) (w 0x198412882dc95b3 0xbe256dc2570db2 0x192c15c8aa10062 0x2b7e28c84ce95bb))) (q (q (w 0x2b86094812b13bd 0x139a571c5a30b79 0x157c2734ae58ac6 0x159437a4ae7897a) (w 0x1e8a574c69d076a 0x902575c37f1276 0x165a1b8c3710702 0x120c3074aed8a92)) (q (w 0x2bc62d185b895df 0x35c092802705c1 0x2bd614b83f095e7 0xfc41f983b106e1) (w 0x9041b88a8095ef 0x2a0657b82a3052e 0x2be6299849d0b3d 0x167257dc5670b39)))) (q (q (q (w 0x166a57ec4990ac6 0x82a57fc55f0a4a 0x18c5254b0181ee 0x20e0418ae09607) (w 0x902570c26d07e1 0xfcc1d583b10546 0x8141814b0587da 0x2c262e1881a960f)) (q (w 0x2c2e15c8303040a 0xc14585869b1611 0x207c3d18b0b8762 0x203418a880f1012) (w 0x2c2c4074b0d8642 0x2c2e190880d062a 0x7ac587c3ab0481 0x4be097834e9623))) (q (q (w 0x2c4e18a8109101d 0x2c5634b83b50605 0xc0c56e8a5705f1 0x1a0455042f98572) (w 0x904080801b03d2 0xc1458982f90756 0x203c40f88151012 0x2c2c190880d062a)) (q (w 0x9401382da83d3 0x2b763838ae885f3 0x2032574c06d0875 0x2c22585c3210d02) (w 0xb7c0188a57040e 0x2c340f48b0b1542 0xc54406880f0572 0x202440a88110642))))) (q (q (q (q (w 0x241a0f4c32b060a 0x2c0410389710b8a 0x295e10882b905be 0xc54580c5c511b1) (w 0xfb43878a571617 0x29160dd8305148a 0x1aea52bc5c31259 0x1aee2008403089a)) (q (w 0x2c36336866f1235 0x9b41f8870f1601 0xc5407d88d70f46 0x291652281bb060a) (w 0x9cc17f803f0411 0x2c5e2ee86d89627 0x17542e786d91275 0x2a841f982510482))) (q (q (w 0x170449845d595d6 0x2c4c5224aeb9282 0xc5446b4a458422 0x2c6e05782da9633) (w 0x16f24fdc26f13f5 0xaec4fd4b1d807a 0xb961f982df05ca 0xeac35e870d0ba9)) (q (w 0x240c35d45d58762 0xeac2ea8a310602 0x6ec15c8af3162a 0x36c26f4301860a) (w 0x1a6c2e188fc8bab 0x2bcc18083031462 0xc060dd83050572 0x1aee16f82f91545)))) (q (q (q (w 0x1afa551c0290b55 0x2c2a58fc4cd1532 0x199416e4b0b8e1e 0x1a4c2de4b218c9e) (w 0x2c9659085a69647 0x2c9e327866505c1 0x2ca634184b70ba9 0x18ca595c4650b3d)) (q (w 0xfc413b8b2d894e 0x1c840034b2f852e 0x2cc634985b88e43 0x168c599c6990b79) (w 0x49406b8a24966b 0x2c02512c8cd0376 0xe435d87a3165e 0x1a0451288cd0376))) (q (q (w 0x1aec063895c8d77 0x2c2c18a88cd144a 0xc0a35dcb19060a 0xc024aec3b115c2) (w 0xc0634086bb148a 0xef2043c0870139 0x1a0416f43bd8782 0x1a040f782e08d77)) (q (w 0x291613a8302944b 0x2892570c69b160d 0xc1407b8a3112e2 0xc5446482b911c2) (w 0x239a180c301064e 0x109421d49718b86 0x2322585c4a71463 0x1dfa58cc327062a)))))) (q (q (q (q (q (w 0xe741e8477f8f02 0x7a618081e887a3 0x1bca180c08b0911 0x103c26f4b2f9522) (w 0x7a619381e8966f 0x7a407d831510d9 0x2ce419588089673 0x14bc26e41e983d2)) (q (w 0x177c20585a49673 0xe0c1b982409677 0x8dc11e8390967b 0x2cf41388ac8847b) (w 0x2d0633086f2967f 0x22c25a1c5a30b6d 0x3ec5a2c321062a 0xcac4064b4783d2))) (q (q (w 0x7a45a38b498642 0x1bd42ff8a9083d3 0xd8c41e4b478df2 0xe4c37a4b4b9262) (w 0xdec15183f2969b 0x1b5c32e85ac969f 0x9041df86f496a3 0x173c36c43bf9522)) (q (w 0xfb416f82e50cc2 0x195437c42e586fe 0x74458946f78dee 0x8360e8820c8df3) (w 0x182a308c5d10c21 0x1744306460b8ba2 0x8260e882088c1b 0x82a107c1d1041d)))) (q (q (q (w 0x1744307420b83a2 0x17b62e785ec8c1f 0x28720f8c1cf03e1 0x73c4fd4a1d8ba2) (w 0x2bbe2e88aee93f7 0x176a4b0c0d312c1 0x7240fb45db8b8e 0x12d61fc84b483ef)) (q (w 0x1682203c3f7080d 0x71c0ed45a18b96 0x172e18486e083b7 0x28aa370c6711351) (w 0xce451149a98676 0x28ae33f8a4c9447 0x2b2a526c6791571 0x1a0c2ea4ab98cfe))) (q (q (w 0x2b2e34386e88bab 0x269a4e2c68f1389 0x1a3c52149a78ce2 0x2c4e33c8b509487) (w 0x2b6a56fc67315bd 0xff42404adb8712 0x8ee11d8a8a8903 0x272252fc5cf14bd)) (q (w 0x1a3c3ef49c98d16 0x2a2e28a8ad08fbf 0x1a821f2c3e5167d 0x19e456c4ad18d0e) (w 0x1e38f800695b3 0x8d2050c7310141 0x1d3c11a471f8e9a 0x8d63a982348e63))))) (q (q (q (q (w 0x11023a6c7850881 0x1e2c220474f8f0e 0x11063c684408ea7 0x168225ac7930969) (w 0x1f0432445a18f66 0x19263e186488f0b 0x1e123a1c7db0e85 0x1ebc39c47858fa2)) (q (w 0x1d163d787448e73 0x1d02050c7af0141 0x1e0439747418f02 0x1c7e3e4871e8e5f) (w 0x1cc23a6c7c90e99 0x1f2c3a747318f96 0x1d1e3e287468e9f 0x8d225ac7c50969))) (q (q (w 0x1e943c142358f7a 0x1e0e3d287908f03 0x1d4a003c7a5000d 0x1dd439e47538f4a) (w 0x1dd6481801a8e7b 0x6a224c4490035 0xff400d44018802 0x1e1e439801a87fb)) (q (w 0x6a3c5c9010035 0xffc00d43f587ea 0x100e201801a87ff 0x6a222c4450035) (w 0x227c00d444d889a 0x1e4647a801a8f1b 0x6a3c9c8e10035 0x243c00d47a59216)))) (q (q (q (w 0x1ece483801a8f5f 0x6a3dec8cd0035 0x205400d47c191fa 0x1f1647c801a8f87) (w 0x6a3e4c8b70035 0x20dc00d47cb8fea 0x6600c844e8037 0x113a3e8c877089d)) (q (w 0x54227400f801e 0x113e44487d0802b 0x1e1a3bac8890ee9 0x221c3c54787838a) (w 0xfd643a83f48f17 0x1682201c1d50805 0x21943c645a1839a 0x1e4643d87908f1b))) (q (q (w 0x1e923c9c8710f25 0x22543d747a59122 0x1ece44687b28f5f 0x1f023dec86d0f79) (w 0x20243e147c19106 0x1f1643f87c48f87 0x1f2a3e4c8690f91 0x20ac00d47cb8fda)) (q (w 0x1f4633e8ada8037 0x2b621f2c3d707c9 0x15c58547db8e02 0x1fd6207843c8fdb) (w 0x104c21e4815894e 0x16f2439c4a7106f 0x17841c748778d36 0xb6c17085a70576)))))))) (q (q (q (q (q (q (q (w 0x227e0f28681164e 0x22de2b085690029 0x23360f282bd05c1 0x238606480d90f19) (w 0x23d6188831d1161 0xf1a47cc5f70c59 0x1abc3dd86f504ee 0xe741cb88dc878f)) (q (w 0x24060f182e091fb 0x5aa481c4990b2d 0x5ac04281690106 0x3dc077878c8107) (w 0x5ae10085b8810b 0x2cf41f283b907e1 0xa541508b0e87cb 0xfc2483c3f307da))) (q (q (w 0x2cf414a890b8762 0xf941f6490f920e 0x2b662f786e687cb 0x135256dc03105b9) (w 0x27a226ac5130172 0x2c3e08c8b0b9582 0x1c9e393864514b5 0x90252dc6af0de9)) (q (w 0x1aaa14ac2a1052a 0x32c3c842a18a9e 0x15462a885848d57 0x29aa59fc28907a9) (w 0x29ae358856f097a 0x4525a8c69514b5 0xcb455040b38166 0x25cc4ad84ce96a7)))) (q (q (q (w 0x16143d487a71336 0x191c31f82ec92b7 0x1ccc4cd8965099e 0x1b6a5aac1150e6a) (w 0xeec5a84b578d66 0x13725acc7010aee 0x155c3764b5b81c2 0x38c1fa4b5d8746)) (q (w 0x11b436d4b5f819e 0x2d8e20d896296c3 0x1e4a5b2c539137d 0x2d9e00780150032) (w 0x24fc00780150f5d 0x1d402f809e96d3 0x2dae3808a5a813f 0xfa2043c053010d))) (q (q (w 0x45a5b6c3b3065a 0x41c42740498092 0x7240e582ee96df 0x2dce288858a96e3) (w 0x171c2e686c11271 0x2dde3b7836c96eb 0x1b0a5bcc5cd0d7d 0x1a5437d4b7b8d52)) (q (w 0x25de341897696fb 0x2dfe1fc83f70999 0x1e3a5c0c7011385 0x139a3c7c4910e9a) (w 0xb7a5c1c6990842 0x1eea5c2c2b9065a 0x1bf45a84b878dfa 0xfac1bd8b469713))))) (q (q (q (q (w 0x2e2e382832d076a 0x1b225bcc5c716f1 0xd545bd4245848a 0x13405e8118971b) (w 0x19f41bf8b84809b 0x1a542bb86f4817b 0x2cca5c7c6af0786 0x17dc3194b338842)) (q (w 0x19f41bf89c29723 0x19f41bf8aa09727 0x1c2c46c4b95865a 0x237a5cbc8db1192) (w 0x2e6648489050e16 0xdfc17186610db5 0x1c044764b9b8cfa 0x1c2c4a14b9d8dfa))) (q (q (w 0x25125cfcb9d11e2 0x2e7c4a088ef0e0a 0x2e8621085b6973f 0x12dc5ad4ba38bee) (w 0xd41fe4b5b8d06 0xd541ca83ce974b 0x916124824486ab 0x1bd437d85f70e31)) (q (w 0x1a542fb85be8493 0x2e960e78ba4974f 0xf4a5b3c8eb16cd 0x1ab43734ba98736) (w 0x137c23385469757 0x2ebe00c83fe975b 0x114e229845712ad 0x67c5a382a307dd)))) (q (q (q (w 0x176a4abc7050776 0x1bea5d8c7530f6e 0x17dc2dc4bb38df2 0x17ec10285b8976b) (w 0x2e2c1518b46976f 0x2e2e3828697076a 0x1bea1d4c7730751 0x16dc37c87738cba)) (q (w 0x108434c85f7174e 0x1a0c0678b369773 0x1bb431e86ea9777 0x2712376c9730dd7) (w 0x25944b982ed0c8a 0x1c144ac8b46977b 0xa5c4ac8b2e977f 0x2e12597c7050546))) (q (q (w 0x2f06341837d01c2 0x2e0a5e1c9730dd1 0x108421d4bc5896e 0x29265248a7c978f) (w 0x1c6a5e4c6b30db1 0x12602480b3009a 0x2ce2ab86a512d5 0x2d1a5e5c0151749)) (q (w 0xd8c54243c5878a 0x2a4c1e74a858a2a 0x154c2a787529527 0x24fc00c8b688a9f) (w 0x2da634786e68aa7 0x2d52376c6ed0f4d 0x14442c24b558172 0xa8c14b8240979b)))))) (q (q (q (q (q (w 0x74c0e782dc979f 0x2f4e28888da97a3 0x2f5607080e30035 0x2f5e415837d17a1) (w 0x2ebe20d8423175d 0x24dc00c80150f65 0x1ddc4b282ec97b3 0x2ef63478bbc97b7)) (q (w 0x10845e286ef0b7d 0x2f7625b89768ddf 0x2f7e20d857509cd 0x2ef25eac0cf17a9) (w 0x9d41044bbd8732 0x10ca5f0c5bd0b6e 0x137a5f1c43b0052 0x26742674be5819e))) (q (q (w 0x2b6c16f499d8b0a 0x2f9e13b860c95b7 0x16125f4cb510f76 0xe421a4beb8f5a) (w 0x16144c886e497db 0x2ea613f8ba89323 0x1eda5f7c39705d9 0x2fc62ed84070f02)) (q (w 0x2fce04e80230135 0x1b225fac1f90605 0x15b42734bf78bae 0x2e8e34a8ba297f3) (w 0x23ec5fdc6890d41 0x2ffe1af86c097fb 0x1484051800f07fd 0x10426c84df0a5a)))) (q (q (q (w 0x300e05381409803 0x152e2a584470a89 0x26c04e802300fd 0x2b0e2748ac28137) (w 0x1f72602c4930b39 0x55c03f4c078f0a 0x27412a802b08de 0x3ec44c402b8132)) (q (w 0x49204cc30b00ff 0x1e3212ac06301ae 0x954237c0c701f2 0x3c43c64c09912e) (w 0x302409280571817 0xc1404c889704aa 0xb9633e82e49813 0x1e32606c6971591))) (q (q (w 0x10f2607c0ed01e6 0x1dfc1e84c11894e 0xae4512808487a3 0x1b5a609c11b010b) (w 0x225a60ac5dd0e12 0x226c4a4831d1826 0x30261828c090376 0x1b5a609c52f09b5)) (q (w 0x1a5c1f24c178bba 0x2f3c48543e5876a 0x30665828373167a 0x2cba363c6430d8d) (w 0x2c72597c6930bee 0x177c31a4b1d8076 0x30760138ab89837 0x2cf41f5861f1701))))) (q (q (q (q (w 0x1e3260fcac90bfe 0x1a945454c218822 0x298c3ee4a8b8aae 0x14541b489510d4a) (w 0x30962f586dc9847 0x82a613c70107c9 0x16d602182750b6a 0x2292614c7011591)) (q (w 0x3062615c5c10842 0x15c2004c198e16 0xaf43408960985b 0xdf401c82f90f1a) (w 0xbe43c649619352 0x2144a449a98072 0x225c4b0889b01a6 0x1e32042c3050132))) (q (q (w 0x49407680f300b6 0x31c3c640ed8346 0x3b607980ed01ae 0xaba079c0fb1291) (w 0x6dc1f586f704e2 0x17ac2ee87db12b2 0xdfc5c088651152 0x150c27b87010cfa)) (q (w 0xdfc5c0898f08da 0x25641f641a38cfa 0x3b43f74949969e 0x3b60bd818f1092) (w 0xb6c2d3835117ed 0x1a0451281ef0cca 0x19bc416851312c3 0x228c0d188ad1142)))) (q (q (q (w 0x26444b80f31136 0x25a46048085060a 0x3e460541a38f52 0x35c23741a38346) (w 0x68e04c88970346 0x1e34245811f106d 0x144c2c580f901e2 0x20b407681a309d2)) (q (w 0x228404c8897010a 0x9541828c091146 0x225c07c80f10f1a 0x25820d1c3050132) (w 0x29f4456446f81ae 0x229241bc35106fe 0x2b6c0f985b30b52 0x17bc322867d05e6))) (q (q (w 0x259c5ae86e9115a 0x1db44b48973106e 0x2b0c3d887a90f4e 0x1e3442485570746) (w 0x226407c80f101ea 0x68c457868701f6 0x226c45085130cde 0x21441680ed01e6)) (q (w 0x30244518099112e 0x103c2ea4085860a 0x21404c889701db 0xb6a04cc085096e) (w 0x170445240f383de 0xbce1c2882c8347 0x16a632586570b55 0x1ba23d3c69b0345))))))) (q (q (q (q (q (q (w 0x7ac2d348378c72 0x1a6457849618bc2 0x30262d185a697ef 0x29125e6c4eb1799) (w 0x32c3c64a4584ee 0x30c620784da985f 0x30ce07180cf0f19 0x30d604c83291015)) (q (w 0xaba61bc323112d 0xfac1388257052a 0x30e643288a91852 0x226261dc3171131) (w 0xc8c18b88971782 0x228441680991016 0x82a61ec5110a2a 0x4043c64c3f807e))) (q (q (w 0xc146198a251883 0x225c18b88990572 0xfc04c880b0646 0x1e341a88ada9887) (w 0x133c321810112d6 0x2b0c05c87a91336 0xae433683050316 0xc8c44b83171132)) (q (w 0x226c61e80991016 0x2b6c6174ac3986a 0x2b0c416837d170a 0x2c5401f8c431142) (w 0x225c44c86810572 0x202c1828323062e 0x2b0e61a889b0132 0x310e04c84ef1015)))) (q (q (q (w 0x31161c2853d1305 0x28c0a984f70275 0x307c61c8171069e 0xf9405e8b8114b6) (w 0x263c1da86970572 0x225c44c867d06fe 0x1c043578323062e 0x22a46218ac3115a)) (q (w 0x264405830510ca 0x1e320a9cc351136 0xf9618180a3007e 0x226c05e8ac38f4e) (w 0xae433e8adb186a 0x225c18283171132 0x307e04c880b0646 0x1a8c539ca730b09))) (q (q (w 0x97436e86d90a0e 0xeac424824102fe 0x22a41c983b30762 0x2c5c4554c3990ca) (w 0x30e41f28c1f0caa 0x54c457868709de 0x30d444d8b95017a 0x226415c867d15b6)) (q (w 0xc8c44b8305062e 0x2b0a60fc0991016 0x7ac1204ac38572 0x2c461d88b109873) (w 0x307c38588ab1586 0x19f405e8b9515b6 0x226c18288651152 0xc5c44c82b9186a))))) (q (q (q (q (w 0x2644058323112e 0x1f840bf8bea817b 0xe4c1d989511092 0x1fbc15588aa9587) (w 0x5cc0ca861b07d2 0x1eb435f85850b06 0xc143ee87e112d2 0x30f4561866d0d4a)) (q (w 0xc5c44c80bd115a 0x54c45784ef0d0e 0x2644058c351136 0x1fbc15587108b07) (w 0x5cc0ca83ed07d2 0x30f4561857b060a 0xc5c44c80bd115a 0x54c45784ef0d0e))) (q (q (w 0x2644058c351136 0x185424685da97d7 0x2bc0b18148891b 0x1a0422f8b85012a) (w 0xaac3f7848d0bb6 0xc5c44c8323112e 0x185445580991016 0x18bc25581c0812b)) (q (w 0xa3404a814987d2 0x18540b081431156 0x1dbc3da83a706da 0x1d0439787590ee2) (w 0xd0c3d887310e3e 0x25ac2c285d7049e 0x9ac2f78beb12da 0x2b0c2c189510dca)))) (q (q (q (w 0x22b4352866d187a 0xc144538863017a 0xc8c61a889b0af6 0x54c457868709de) (w 0x26440583171132 0x30f40c5896a812b 0x22b441686a50cda 0x2541a8837f06fa)) (q (w 0x202c19184ef112e 0x22bc61a889b0132 0xca444d409582a6 0x1bd45228a90817b) (w 0x202a0a9c3bd0dee 0x21220b1c099017a 0xed41d988af0aae 0xdb60838848851b))) (q (q (w 0x225a22fc8af0aae 0x26440583230d02 0x1e8c10281a2891b 0x21945c588ab1152) (w 0x25422f8b150a9a 0x226415c8163060a 0x202c1918897062e 0xf945c241a38132)) (q (w 0x12341f2c2b915b6 0xa3422f86970346 0xc8c18b88971132 0x202c182809502c6) (w 0x15940a940958132 0x228c18287070d2e 0x226415c837b012a 0x22a404c880b062e)))))) (q (q (q (q (q (w 0x4a43b1416390ca 0x1fbc025804700e2 0x6f4089814d0296 0x1a74424895d02ea) (w 0x2e456f84b3020e 0xc14453889d10c6 0xdf441680951146 0xc5c44c82b904ca)) (q (w 0x22a43d180991016 0x1f5c3a0873b10ca 0x1a9436187d31372 0x22b43368163115e) (w 0x22aa023c35106fe 0x9b445285c1165a 0xc145228303040a 0xc5c44c80951146))) (q (q (w 0x28aa025c0991016 0x195c32c8b3705b2 0x1a0402388a10096 0xc5c44c83b10572) (w 0x22a43d180991016 0x103c26c404790ca 0x141c340865900e3 0x22b402385191142)) (q (w 0x12c1be882d06fe 0xc5c44c83b10572 0x22a43d180991016 0x2c1c452404790ca) (w 0x1c3c45585c10d3a 0x2544518305008e 0xc5c44c83b10572 0x22a43d180991016)))) (q (q (q (w 0x4243c6404790ca 0x13b4450810117ba 0x202c18b8899008e 0xeac4fd40478132) (w 0x4a61d88c388097 0xeac0b1c7a707c9 0xc5c44c870f1156 0x26440580951146)) (q (w 0x68e1828681008e 0x1c3c455830502c5 0x25445183171132 0x11c34080991016) (w 0x226455081a30252 0x21944548129862e 0x1a0404c880b060a 0x22a45884163808e))) (q (q (w 0x1a041828aa110ca 0x9b410541a3808e 0xa3605180e684cb 0x2b6c0d183ed036a) (w 0x26418282b9170a 0x11c34080951146 0x2644058c3b02c6 0x30ec0258aa082c7)) (q (w 0xc1445483ed07e6 0x11c34080991016 0x26461d880a8097 0x123629786dc8347) (w 0x2a822c1c4a70c69 0x219445481a31622 0x68e0238681060a 0x5420f89a90869))))) (q (q (q (q (w 0x103c290852d0b2a 0x30cc067865900e2 0xc5c44c8b8507ca 0x1a0404c880b1152) (w 0x254451804b02c6 0x4a402383050346 0x21944548681008e 0x11e04c880b060a)) (q (w 0x30da025c1bd121d 0x11e04c880b008e 0x2f204ac0dd1449 0x11e04c880b008e) (w 0xf5205ec0dd185d 0x2b42094c361048a 0x124c5f641638cda 0x148426b852d002a))) (q (q (w 0x129c2ce41a38846 0xf9618b86a0848b 0x1a82397c4ed1299 0x13b433787638646) (w 0x1e9e2d186688edf 0x4523e9c41109b1 0x19cc5bf47ef9616 0xaf45d2490f8a22)) (q (w 0x4524aec2db05be 0x26e618789a9832e 0xfd24fdcb5f09b9 0x17fc37b4ac3814a) (w 0x2c2e34586a0960f 0x1374561c0d91585 0x2dfe27486a09623 0x19c45888b8591e6)))) (q (q (q (w 0x1a2c27e85010616 0xaf40f783f497d7 0xfd260fc2df05b6 0x307c0638c2f81ae) (w 0x2fac45a833b06fe 0xc2c5bf4beb9212 0x19ec33e88f3116a 0x1a2c4848beb0cd6)) (q (w 0x307e3368b7e97d7 0x104461ac0a707e9 0x23cc5618c3789b6 0x30e6345830b183e) (w 0x30e461dc6811169 0x307c58888f29873 0x2fac61c868b0616 0x233261ec50109fa))) (q (q (w 0x1f5423783f5014a 0x307c4dd83150132 0x19b4345890f0a22 0x1f564c288f288df) (w 0x13f45f58c3908de 0x30f445a833b0a02 0x11bc27487d488df 0x13f42808c3d116a)) (q (w 0xcec12a8c3488df 0x17045c188fa8fab 0x2fae33f84dc930b 0x166c38789851209) (w 0x13f423788f70376 0x11be465850109fe 0x1cba61ac4ed0d41 0x30f618b8c398d16))))))))) (q (q (q (q (q (q (q (q (w 0x23cc5af868309b9 0x310e27e8501187a 0x165a623c0a70215 0x19e436d4c49894e) (w 0x1cac2e583511897 0x13b405f84d10f36 0x313633883f707f2 0x1364052803301c9)) (q (w 0x13f428084dd189f 0x314e34583e498a3 0x19fc6284c558ce2 0x1a2c45a876f11e6) (w 0x37c3e74c579026 0x315c09983f50f9f 0x310c45a876f11e6 0x204c465868b09fa))) (q (q (w 0x4cc085446f88de 0x2602098cc510262 0x310e18b81338d16 0x171444e4c5189de) (w 0x31664a688f298af 0x22d462dc4e91415 0x1a2c33d867d11e6 0x19bc5bf4c5d9212)) (q (w 0xc4434588f318bf 0x318e27786a098c3 0x22d44098c658ce2 0x318426e8b5f1586) (w 0xc4434584fd0a02 0xc445854c5d98ba 0x13f42818c1498c3 0x13fc2808984982b)))) (q (q (q (w 0x317447b8c15120a 0x1c447949859212 0x13f42808b1098bb 0x242433c89849623) (w 0x261623788df1196 0x18c2e088731209 0x108405388fb07ea 0x1dbc4098c6789ce)) (q (w 0x19fc325868b11e6 0x30ec46584ff0a02 0x13fc2808c669877 0x10446004c47988e) (w 0x21d427684e711e6 0x204c3508c6791fe 0x1a2c27f85010896 0x261433688cb0622))) (q (q (w 0xfd461d846f11be 0x311c07a8c47026e 0xd8c28c8a48826f 0x311e0b981af106a) (w 0x166c2cc84a70e25 0x1a544868399188e 0x13f427f8b1111e6 0x19b435e88df0622)) (q (w 0xc442768bfc9623 0x27ec0984bfd8cda 0x204c34c8bfd11e6 0x232c61d81371622) (w 0x237c4c284fd0a02 0x1a2c631413188de 0x30da09bc66d0622 0x4dc4098ac309fa))))) (q (q (q (q (w 0x4c447b8c1f11e6 0x11bc46f8311130a 0x16da098c8cb0d16 0x1a4c3018137883a) (w 0xcf40f282da88df 0x1a4c2fb86f0930b 0x1f8441b86a093f7 0x2c464c08908906f)) (q (w 0x2ca261dc3110d41 0x23cc45a8c47881e 0x237c630866f0ce2 0x1044528800e98d3) (w 0x294647f83f50276 0x64204867f09bd 0x23fc07a8b6314a2 0x1f32528cac3096e))) (q (q (w 0xfe4159835f0f7e 0x3b445a47cd87f6 0x1a2c33686a50f9a 0x237c528890d096e) (w 0x19ec59b40ed8a0e 0x2b0c25b80ed1212 0x13a44798ac3186e 0x4c446588f718d2)) (q (w 0x1ee03d815a81db 0x23fc1fa813b001e 0x6bc0d3813a82b7 0x294650588b48f9b) (w 0x30de2b184930b31 0x3d409d80d102b5 0x2e820adcc3707ea 0x31ae2d18c698d32)))) (q (q (q (w 0x23ea636c0a702b5 0x1a644828c6f8b82 0x31b405387cc98e3 0x1bda3e6c0ed0262) (w 0xfd2636c5fd0ad2 0x1264639c019001e 0xb2c50284d298eb 0xacc060835d09a7)) (q (w 0x19bc18883f707f2 0x106c2098434940b 0x4ec29a800f0926 0xfd447f806301ea) (w 0x3b43e68c77814e 0x14bc47940ed8262 0x1f36336866f1212 0xb7a63cc0c10595))) (q (q (w 0x151409e867d06e6 0xcec3ea81ad034a 0x4f605580a518ee 0x23cc274866f13a9) (w 0x22d22a2c8f70d16 0x13a4345813d13aa 0x23cc3378c7711ee 0xd2c1be813e827b)) (q (w 0xcec079c0f30fab 0xfd42a288b501ae 0xfd209ecc77027a 0x29c19d8ac301e6) (w 0x15164f988b481e7 0x4ea4eac0630249 0x275463bc1ad034a 0x4f456180a707ea)))))) (q (q (q (q (q (w 0x4f6465813101da 0x1a6421085a317c1 0x275644e85c311f6 0x4f6076813d067e) (w 0x18c63dc25d03e1 0x103c40a8a2b0b4a 0x241447d85a30cfe 0x31f644e85c50b86)) (q (w 0x31da63fc3850db9 0xcfc0358125014e 0x294640c9d518ef 0x4c427488f702b6) (w 0x1a2c350813d01da 0x4c4640413d9196 0x23ca0adcac301da 0x2e1209ec15b027a))) (q (q (w 0x23dc465868b02b6 0x4f6076813d0376 0x30ba0adc4a318e9 0xc2c45a8c77014a) (w 0x232c09e83150132 0x22d204cc0ed0262 0x19bc33888f301e6 0x26609880ed0132)) (q (w 0x3b60f2833905b5 0x19bc479866b166d 0x2d7c0f783f5015a 0x1382056c66f11e6) (w 0x4fc1fa853d0832 0xb8c33382bb057a 0x23cc1bf8b5f015a 0x19ac336866f1212)))) (q (q (q (w 0x3ce62988ca815b 0x23ca09ec8f709de 0x2752561c4ed166e 0x318c47b4b8583ca) (w 0x13b45ee88f2985f 0x2b0c25b88f298eb 0x3b44ea4c7789da 0x27523eac1310faa)) (q (w 0x1f5405582e10672 0x1a82055cb850d02 0x2941fa87d598ea 0x1a2c09880ad0156) (w 0x232c04c8813062e 0x1abc1c186d88157 0x3152056c5eb0cf2 0xd2c09f80a518ee))) (q (q (w 0x1dbc479867f0db6 0x31dc3504b858d16 0x1acc09f80a518ab 0x2e142978c2e98eb) (w 0x1dbc479867f18ea 0x2e1634583170ce2 0xc5c5c2870d185d 0xfd25c2c6710d16)) (q (w 0x3154617c0a501be 0x19fc18b8b8518eb 0x19c4345876f11e6 0xc5c3458c74970b) (w 0x2d8c6334c758cfe 0x23dc05280e50aca 0x24342778ac30d2a 0x1d6c3df86a50d42))))) (q (q (q (q (w 0x20d405b83690596 0x12dc5c2890918ea 0x19c43b788f30cfe 0xfe405588b50566) (w 0xc5c345813107f6 0x2ae46580991026 0x282c2838c4f1585 0x12dc3b0873f0296)) (q (w 0x2dc47982cb0cfe 0x49c16182b30ede 0x62433683170d16 0x2b0e41a83631026) (w 0x2945af87d501cd 0x1a0462a866d1026 0xc5c3458ac3116a 0x31523eac8130cda))) (q (q (w 0x204c33683170d16 0x3741fa4ac38d02 0x237c3ea8ac3014a 0x30bc63b8a0a9587) (w 0x22d43b788f30cfe 0x237c34587d51586 0x232c04c80ab1026 0x1a6463747d59212)) (q (w 0x2e162d18a2a9587 0x2ce2627c4ef1415 0x14bc3e94c558cf6 0x23cc633c4b70cf6) (w 0x319c1fa4c6f89da 0xb8c0f1834098eb 0x314c4094c8185be 0x204c637866f1196)))) (q (q (q (w 0x1f5404c8c7511e6 0x2532637c0a707ea 0x320e18b8c758d16 0x321e4098c8589de) (w 0xd2c5288b5f1901 0x4c40a1813f069a 0x204c27788df0d16 0x23dc64388f30cf6)) (q (w 0x2ac05383f518de 0x2ae3ea88cb0132 0x14f4098c4b713e9 0x23cc0558835185e) (w 0x1f5463788f7190e 0x167204cc8cb0132 0x9bc50840ab8936 0x23fc43a83ed07e6))) (q (q (w 0xacc18482ec869b 0x19dc06084d28fab 0x137a269c3f707f2 0x13724fac4dd08ce) (w 0x2f6c1e74a11975a 0x2eb60c2858494a3 0x27120adc8ff02b5 0x1a8c5a64c2f8d4a)) (q (w 0x31be1d187d4969b 0x19243b6856710a2 0xfec1fc82b30cea 0x139a640c6a50d1e) (w 0x41409d4c878082 0x322e00885371913 0x5a4646c7450ed5 0x323e1878bef072e))))))) (q (q (q (q (q (q (w 0x166a648c5dd0b4d 0x1a8c3c24c938342 0x1bc45f386f4992b 0x325e20785a497cf) (w 0x2aaa64cc35d0595 0x19ac33788f3081e 0x2cde33f8b368cd7 0xbb264dc55710a1)) (q (w 0x2bc33549c7938e 0xbb43b587391372 0x18ec27783170d16 0x327608288509373) (w 0x26435089b9072e 0x13bc46583170d16 0xe8c64e49b99026 0x19b44848701121a))) (q (q (w 0x19ec5b24c9f91be 0x1a82650c4b716cb 0x13bc18b868b193e 0x5a43a28836993f) (w 0x20de277817f0aae 0x1a2c651c6390d41 0x243441b8c9c994b 0x327c62889090e02)) (q (w 0x26409389b911be 0x204c46583170d16 0x1acc281813e906f 0x19ec06a8acc827f) (w 0x20da628c4b71373 0x10f241bc09901f2 0x7941174c9d892a 0x227445a8055054e)))) (q (q (q (w 0x1a8418283150616 0x3e404c4c9f8d16 0x267e211899e994f 0x27be33884ef13dd) (w 0x19f4479876f1169 0x1a2c5888ca98cf6 0x2c42655c4ef062e 0x204c27783170d16)) (q (w 0x502656c8cb194e 0x140c00886b3020a 0x1b6c27e8c888a07 0x41409c4caf8022) (w 0x140c0088caf0696 0x329c4098cab195a 0x32be04c88cb106e 0x14f436d815109b9))) (q (q (w 0x140c6578c59096e 0x32ac27783170d16 0x20dc65388130132 0x305a0a8ccad1196) (w 0x80c59148378cf2 0x1b6a591c4250b46 0x31344794c178cbe 0x316636d88b50cf6)) (q (w 0x14dc1c2850313e2 0x4ea281c70d1026 0x22d2653c4ff0ace 0x3136479867d189a) (w 0x32ae38681ab0b35 0xd2c36d867b1899 0x4fc3868cab0272 0x322a09fc011194e))))) (q (q (q (q (w 0x204c281813f09fa 0x140e0088c88827f 0x32a46438c1518e1 0x140c2808011194e) (w 0x321a281c68b1026 0x30f447984b71586 0x2b0e47b8709120a 0x305632a865f190d)) (q (w 0x166c4f8814f18b1 0x204c60a8ac30a6e 0x2640a888f70a06 0x1f844e245039196) (w 0x5a464787450c8a 0x2144486817d072e 0x140c2a685670aca 0x49c409813f11be))) (q (q (w 0x23dc465868b0132 0x3234176413f82a2 0x2cac36e450382d2 0x1c340dd859a8fc3) (w 0x26407c813e93e3 0x2b0e0c483ce827f 0x192c34c8bfd18b9 0x13f407c8813190e)) (q (w 0x2cae484850109fe 0xd7c51aca350fa9 0x5f42988b5b116a 0x414428813b072e) (w 0x1a2c00884ed11e6 0x80c59a4bfd8622 0x2ff435044298852 0x2ff6188866d0d16)))) (q (q (q (w 0x24245fe80f91025 0x54447b813f1656 0xb2a595c8cb0132 0x127445b4bfd8566) (w 0x257e383895f0b36 0x1fbc082817510a1 0xfdc27685190172 0x192c0384c4d862e)) (q (w 0x12dc65384fd190e 0x313447980110276 0x23dc07c8813106a 0x26409f890902a2) (w 0x313604c81051196 0x320462cc49d0b31 0x257c45a8015121a 0x23fc2988b5b186e))) (q (q (w 0x13b45884c71836a 0x32262b282449903 0x1a2c6388c8111e5 0x58a638c909062e) (w 0x243403888f309da 0x13f4643895f0c96 0x23fc638850109fe 0x6d407c8813062e)) (q (w 0x242459588df189a 0x232c0a888f7027e 0x5f41e740998132 0x8ac02189ce827f) (w 0x31c06b812307ea 0x7942d385dd113e 0x6ec0d78681067a 0x54607c89d48247)))))) (q (q (q (q (q (w 0x13fe47980db1861 0x1002091c12302a1 0x9c21984bb007a 0x205420780711456) (w 0x23ca0a8c875094e 0xc5c34581510e5e 0x1a0446581231026 0x54625b80708247)) (q (w 0x227e276850191e6 0x1a2c2cf87091621 0x1ac400a815a92bf 0x242438485dd0dae) (w 0x257c25184991302 0x1a2c47f8317113e 0xf403589d482b7 0xfd24afc433087a))) (q (q (w 0x102c2098019002a 0x16642af8c3712be 0x48c0ad8813094e 0x48e34088cb11fe) (w 0xfd402b84230875 0x129c209815b81e2 0x10f4031815a9303 0x2606253815b9302)) (q (w 0x2604409889f1905 0x198c62e88cb0d02 0x165a091c6810246 0x30ec46f49818aca) (w 0x2c4625d84dc93ab 0xc5c46f81bb1025 0x1f345854b2b8622 0x232c5958c4d8246)))) (q (q (q (w 0x227418a8c4c9657 0x31ca626c8cb054e 0x11b42428c5d802a 0x13dc47f86350c66) (w 0x1c3c091858d189a 0x1636595870f048a 0x2752595c5dd1791 0x1f34465868b0b1a)) (q (w 0x23fc62e41238246 0x1f3613786308b1b 0x10024eac3991491 0x2cdc40984bb00c6) (w 0x10cc01e8b5f18ee 0x1a0443a8815081e 0x18c4394bc9894e 0x13b40ad8812989b))) (q (q (w 0x48c2538bc911e6 0x56e13085ec8247 0x124c21e4bc988d6 0x1974291850498bb) (w 0x7bc01b85ab1792 0x12f42af83f501ae 0x1634340809901e2 0x2f2609180f918ba)) (q (w 0x10f262ec1e518ad 0x2f265e48c71893a 0x3174170833d18ad 0x104c1fa80c7057a) (w 0x241407c86811792 0x12ec59b4bc98246 0x2f240358c5698bb 0x3ca5e4c123120a))))) (q (q (q (q (w 0x16aa079c4ed0cde 0x13b46294c738b46 0x232c3378bc91026 0x12dc0d184d89793) (w 0x29720d1c8ff16be 0x2cdc609852d0cc6 0x23cc20781a309b6 0x48c47f86811792)) (q (w 0x68e2af8a168247 0x151258bc679162d 0x16325e4c8cb0246 0xf32609c55f0ac6) (w 0x19ec6224c538732 0x31de4f988ca988b 0x32062b086b50a09 0x10ca641cc8707fd))) (q (q (w 0x163420d8c8b881e 0x237a646c52d0a42 0x6bc0dd8835140a 0x134e1b484d2991f) (w 0x14cc29a8909106a 0x2f8c1fa4ca78a0e 0x163420d80f901e2 0x242426988350a4a)) (q (w 0x329c28384ed1026 0xacc1858c8d11e6 0x237c386859c9953 0x20d42c68a050ac6) (w 0x329c65485370a46 0x23cc2768813191e 0x141c18582b3191a 0x3236249858c940b)))) (q (q (q (w 0x1632647c4630a46 0x134c41a84930a4a 0x323c48484630a0e 0x23cc2908c8c89a7) (w 0xacc502846309a6 0x1ac21d44d38616 0x31f663e841b140b 0x106c273864b113d)) (q (w 0x124c63e8813096e 0x31f62b188b509a6 0x254a646c0570879 0xfec1fc86a5180e) (w 0x32844844c078d16 0x2144486858d180e 0x15342b385650abe 0x31f445a86710566))) (q (q (w 0x301e46581231792 0x285a647c65f0dad 0x113250bc58d0972 0xda441a80cd182a) (w 0x1efc057875b0596 0x193435184dd0fa6 0xfe443a84b90a0a 0x323241ac67107f6)) (q (w 0x204c06c8401093a 0x26fc44f84db0976 0x20d42c6867f082a 0x134c63e8c0710ea) (w 0x22d4159830b1792 0x264465868b0246 0x227e33185a4906b 0x20d44848ca1142d)))))))) (q (q (q (q (q (q (q (w 0x134c04c8c7d180e 0x232c09188b51792 0x1d9c1d182ec906b 0x1a8c07a878510a2) (w 0x12f46408505121a 0x1a2c04c83fb07f2 0x134c338830b0566 0x204c4658123116a)) (q (w 0x2f2441a88f309da 0x30dc08f843a8133 0x2642c684930836 0x232c09188b509a6) (w 0x20d447984ed1026 0x257a04ccc131792 0x127427688130816 0x2f2441a88f30132))) (q (q (w 0x14d40d085988133 0x48e1cc82ec823f 0x1e5a269c35f0591 0xe2c58b458d89d6) (w 0x125431948358d5e 0x4f604c813c90a3 0x257e31a847f0c59 0x103c50bc5a30b49)) (q (w 0xedc44e85c311f6 0x1a8433689090bba 0x13bc46583170d16 0x23cc341809911ee) (w 0x13bc465854501e6 0x1362079c09911ee 0xc5c63145458a7a 0x22d44cf8b5e9793)))) (q (q (q (w 0x4f433788f30ce2 0x267c02c8c56933f 0x22d4079890516be 0x4f433788f30ce2) (w 0x322a079c13d0cd6 0x11aa09ec41b092a 0x6441e7466b83ae 0x2d7e23e8434933f)) (q (w 0x301e07c80f107e9 0x304e02b84230871 0x36406484d707ea 0x204a60ac0f31026) (w 0x2cda62bc0f3180e 0x25d260ac4b7182a 0x1841fa4c7d81b2 0x25645a84c8180aa))) (q (q (w 0x150c03584f71446 0x21d43808b8108da 0x2274079881311fe 0x237c1bf867d062a) (w 0x1a8418588b50622 0x305447984e90cde 0x232c345809911ee 0x69464d85849447)) (q (w 0x1ea4079881302e6 0x266c350831111be 0xfdc1fc8507099a 0x305447984e90cde) (w 0x232c345809911ee 0xb9406b8c0687ef 0xc4446f830510ea 0x19bc350830b116a))))) (q (q (q (q (w 0x23dc60a88f309d2 0x204c465868b0132 0x288c48683f701e6 0x23ec0f28c0885cb) (w 0x1af45cc86cf0b82 0xc144ee43f78cfa 0xdfc33e8315113a 0xc2c45a831111be)) (q (w 0x23cc274866f0d42 0x1a2c04c88f7182a 0x6b41a643f99196 0x198415d82e50db2) (w 0x19f41bf83f707f2 0x227418280f31026 0x22d418888df062a 0x13a433786a10616))) (q (q (w 0x26447b8c1511e6 0x3b2172c8cb0d16 0xb942a5837d01a6 0xc2c44e88df116a) (w 0x13a435083150622 0x23dc60a88f30cde 0x204c465868b0132 0x80c11542e581e6)) (q (w 0x24142e081e511f6 0x32041fa84e9193e 0x36c06380d711e6 0x23dc484866d1196) (w 0x3cc409833d0132 0x3202076c0ed069b 0x794340822f119a 0xa441a683f7867a)))) (q (q (q (w 0x23fc43a80ed0f46 0xfd2076c0f31026 0x2ae415d822b1396 0x2c9c17082531902) (w 0x7944c283f7119a 0x307c47980db0d06 0xcf407688df0622 0x26447b88ff10ea)) (q (w 0x3cc40988cb0d16 0x307c27f40ed9212 0x23dc076889d062a 0x204c465868b0132) (w 0x3b648482e501e6 0xb9426d841118ad 0xd3406c8c06869b 0x307c47980f31026))) (q (q (w 0x1a2c07688b50616 0x26447b89091196 0x2645bf88f681db 0x27b21a6c8cb0d16) (w 0x13a428043f581b6 0x19e4172809911ee 0xfd445a409981da 0x204c337867111e6)) (q (w 0x3b433c82e501e6 0x26604c8c7687eb 0x2140f28b210b55 0xcec1bf834d062a) (w 0x3cc409815111e6 0x3b433c83f51196 0xc441a6408585ca 0x26445a808511be)))))) (q (q (q (q (q (w 0xfd4465815111e6 0x21617280ed0cf2 0x204c0428413180d 0x26607d808581e6) (w 0x1692076c6af15b9 0x194433185ab18f6 0xb960648c5c81e7 0x1b5a1a6c6791341)) (q (w 0x19e435785dd0dfa 0xfde035843c87eb 0x19ec26c43f9894e 0x1a0c17044ff8a5e) (w 0x111c2bc450181b6 0xae434082e08a97 0x227619781e510eb 0x1a82465c3231331))) (q (q (w 0x108457148f78656 0x24162d18ba291ff 0x5400780190f21 0x35c3c84909922e) (w 0x15fc3ef4985818e 0xe643528a471482 0x2686138860e8aff 0x272e0f282bb05b9)) (q (w 0xc0a4e9c29113a5 0x5ec54149dd8d36 0x16da4f6c51314f6 0x13cc2204a238d26) (w 0xd40f84a4788ba 0x8bc136822a9507 0x26b216cca6105b2 0x125c1804ae38b46)))) (q (q (q (w 0x6640c287e88603 0x29660cb8a589733 0x18ee31d863705d9 0x1c8605a80c30e41) (w 0x1f0a558c5111561 0x207c00780150032 0x148c25e81a2980f 0x124c24e80148347)) (q (w 0x30361de8c0c982b 0x1b5c12f83470481 0x3c5ec4c578db6 0x14ec2948bd9926e) (w 0xb4011822498bb 0x54633f81508047 0x2fe634a84bd17f1 0x28fe3528369147d))) (q (q (w 0x1a8263bc06b0249 0x23fc4974c7b8652 0xe1436c48ff8b86 0x26fa640c64f0cba) (w 0x9343644c8b8a5a 0x25a44fe83670592 0x327e15e87869937 0x134e0e381cb09a5)) (q (w 0x219c33a835f150e 0x1844668786950f 0x19d42694ca780aa 0x14541b1896a89a7) (w 0x1e1c06b8a249953 0x32ae15c80f701de 0x2fd2656c1071089 0x38c4804caf8762))))) (q (q (q (q (w 0xcbc6554cb18d06 0x31c06b87869967 0x32de3408ada996b 0x32e60f180250455) (w 0xbfc65c81090f0d 0x31ea65cc0a3065e 0x17044454cbb8d12 0x13b465d886f054e)) (q (w 0x9443c822f0cde 0x1e1c4408cb103c6 0x32e4181803f0402 0x201c19782b90146) (w 0x32c644e869d1966 0x18ba659c179079d 0x8145784cb9894e 0x32f6067878695e3))) (q (q (w 0x2cd265fc5c310c5 0x12dc59b4b358842 0x223c4d188789983 0x224a4d1c66d0cde) (w 0x1a82661c6871746 0x168c66186811346 0x171444585c31102 0x1e1a661ccb110c6)) (q (w 0x1084103810117c6 0x171444584a7166a 0x32c443185c31102 0x331e07d8806998b) (w 0x3316662887d09de 0xc141958cab100d 0x32c44318cc51986 0x19b42ee888e9957)))) (q (q (q (w 0x13e02781189963 0x22dc00c800f0f0d 0x330e2e08880916f 0x33165308cb512b9) (w 0x2c9c590806b05b1 0x22140e285dd0b4e 0x331216cc1e50cfa 0x8ac2d581fd0406)) (q (w 0x22040358cc58b46 0x79416c888b0b82 0x332633e8885038a 0x16942fd8a6112b9) (w 0x1fb42ee862b196a 0x220444584a70b46 0x332443185c30b8a 0x332633e8885038a))) (q (q (w 0x7f412086d11395 0x7941158a4d0b4e 0x1704440806b0b46 0x218c33e8885038a) (w 0x3324384888b0b8a 0x33262e2888a8da3 0x643c34ccb8e12 0x902666c00f002a)) (q (w 0xb4c0f585fb1656 0x168c2ee85a70c56 0x170c4458881094e 0xcf44318ccb0b8a) (w 0x19f444281c50da2 0xb4c61e880685a7 0x542169ccab10d6 0xb4c368c8790a5e))))))) (q (q (q (q (q (q (w 0x274c0fe822685a7 0xce40f289cb0482 0x17142e088631102 0x7142ee85eb1116) (w 0x332e1bf867d110a 0x2f7459b81051979 0x1a843378879096e 0xc14655886b0d16)) (q (w 0xb4c43e880709de 0xe8c65287de999f 0x72466788450aae 0xc14655886b0396) (w 0xb4c43e880709de 0x19bc66088788fbf 0x32ac435868b0d42 0x2d8c00a8402994b))) (q (q (w 0x32845ee8527019e 0x21e451586db096e 0x329433782d705aa 0x1f7c44986af0d42) (w 0x21ac345867d110a 0x201c27783051956 0x268a16ac2d310fa 0x1a842e188810b46)) (q (w 0x32ac435868b0cfa 0x1f7e623887885af 0x171444582d709d2 0x33224d1c2d310fa) (w 0x1a4c56442d785ae 0x268c4314c478bee 0xb5618282d5067a 0x32c443183b710f1)))) (q (q (q (w 0x1a2c35082d70cde 0x1e1a16bccab10d6 0x201a1dbc0f901e2 0x1f7e27784e90fbe) (w 0x72c0e483111485 0x201c16a82d89347 0x21ac18a8863062e 0x1f7c16b42d99956)) (q (w 0xb66169887d05b2 0x1a84515866f10f1 0x7943ef85a3194b 0x17142e088631102) (w 0x222c655886b0d16 0x32c6169887d05b2 0x220403581e51989 0x7142e285c110c6))) (q (q (w 0x222c16a867d110a 0x32c418b880705b2 0x2c9216accab10d6 0x168c5d042d983ca) (w 0xb4c16b8716964b 0x21ac18883c905aa 0x332c16c42d79956 0x222c2e288630672)) (q (w 0xb5433e837f0e16 0x168c0f28ca485b3 0x170418888631102 0xb5c37e888b0b8a) (w 0x32ac43582d910de 0x1f7c43e42d585aa 0x21ac34582d505a6 0x1a9453b42d39956))))) (q (q (q (q (w 0x7242a685651126 0xc44169888f0396 0x32f216accab10d6 0x222c40a8b3700b2) (w 0x22042e185c110c6 0x12dc5ee82d5178a 0x13bc276887d10f2 0x19b434588070d42)) (q (w 0x21ac18882d3111e 0x3e410742d79956 0x8ac117829305b3 0x222c19e81e500d6) (w 0x32ac2e185c110c6 0x1a8253bc88105ae 0x19b4345887d0fbe 0x21ac18882d3111e))) (q (q (w 0xcf448047df9956 0x198c65a8be10f0e 0x3e407886510cce 0xb5c53b869909ce) (w 0x108465587df05aa 0x1843c342d594ee 0x32d465342d781e2 0x1e8c4e582408fbf)) (q (w 0xa9c2f0822703fa 0x21bc19c8885038a 0x1a040f285a705aa 0xbe464f49018b46) (w 0x80c0fe87a305ba 0x22140e28227045e 0x29de16a886f0672 0x29dc205829b0bd9)))) (q (q (q (w 0x168c0f285a70b56 0x21bc16989010d02 0xfc5f0490185aa 0x32ac34c8a778b7a) (w 0x24062d189010842 0x2eea5d0cb0b10d5 0xdbc4e54bbb8976 0x1f7a64fc3390d02)) (q (w 0x21bc19c868100aa 0x2a8c3c347df85aa 0xec34088cd164e 0x327c4e98227045e) (w 0x21bc19c8885038a 0x1b1a466c1e505aa 0x25a42358adf0bae 0x2c3c39a84051336))) (q (q (w 0x1a43f581870232 0x13b441483510a32 0x33c43c80cb05ba 0x2bc0128787057a) (w 0x1f7c4038317119a 0x8bc11380450076 0xce40f28c9f13a6 0x32ac4358885038a)) (q (w 0x21bc169888f0cda 0x220465f868105aa 0x256457a41879202 0xb4e4a48b4f0f46) (w 0x35416783691051 0x19d40e381cb015e 0x2972167c18710ce 0x103c5f585a30a76)))))) (q (q (q (q (w 0x222c2e088810cfe 0xc7426942d5910a 0x2142269c18710ce 0x10942de46c78bfa) (w 0x77c11747df8406 0x2114545882890a3 0x6ec0d281ad10fa 0x1692466c18710ce)) (q (w 0xafc181490188ca 0x20a429b86da9293 0xb3416480c106a2 0x219c33b81c70396) (w 0x14f436d4aa3830e 0x2c3e2ff8b3c95eb 0x19ec2978c171671 0x2d3e23e859e9673))) (q (q (w 0x21bc00a81bb13e2 0x20a427f835d08d2 0x32432f86b10f0e 0x123436d80d901aa) (w 0x219c44283511672 0x27c6297867b030e 0x22da59cc39d079d 0x12142f48561110a)) (q (w 0x97c1de8c0d14b6 0x71434b898d12de 0x22de297867b110a 0x2bc228fc4550a3d) (w 0x61c543496f8d36 0x2bc5668828931b 0x2b362888726950f 0x26ba5f5c8851999)))) (q (q (q (w 0x32964408c178b46 0x18c21c4ca78b82 0x10841db8cab8826 0xbba658ccc3076f) (w 0x72407d886b0d16 0x22dc43c4cb58396 0x32c6658888a916f 0x18b431a847f0c21)) (q (w 0x32fe07d886a997b 0x33160c388670616 0x267a664c0f51089 0x12dc4dc882906ba) (w 0x61c43384e910f2 0x21142568afa933f 0x5cc0c681790fd6 0x61c433835d079e))) (q (q (w 0x14dc0d789d88fd7 0x131c64a8aa29373 0xb340e689f110f2 0x19c40e389fd0592) (w 0x131e0e5818710ce 0x21e44ecc4b712e9 0x2bc263887d09d2 0x72c33889fd059a)) (q (w 0x1a840e3818710ce 0x21ac3c387670d16 0x3ec07c80f1196a 0x219c3388679198a) (w 0x4c7830e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(17,6789194545579405975685),(21,66800826099900788803485832),(35,11274756136),(36,65968618583418611683686311700044447769),(37,5192923326925168382534466739126417),(38,693273021504043192437245681669),(39,693273020434064477219409002513),(56,134155184283858),(61,4462669916623847844076646281920645),(63,92369244831784),(65,3189150858733424164177580376735061221398781969),(66,1491011),(67,7674638256169192398983),(74,828761849185149061),(76,1253443),(77,515044718053547161499015979150),(79,7674638256169058181253),(80,15827675737901775355923),(85,9445746397715132317841),(86,1153061709319512237),(89,2576175539736011340464119670374431),(94,6678478045741919027240),(118,1148557008301465783),(121,950367285595668612),(143,8302034746649542385821),(145,93696437024588977182007346),(148,7708107968795989326425056858185760),(151,75564874335441879278280861),(152,139102986608788),(153,68725382774839),(155,1108016365720846543),(158,16174981327),(159,96716463925156082222358553),(164,2687563784453018435280793486710686878081974424),(168,1802453),(169,42540468488703468788917615210876207266),(173,1135039063399170189),(174,7564052382712138514580),(177,69827377692728),(181,9076870067985174683817),(195,1482787),(205,725165861937872926),(209,139103322202266),(237,1315075283132653572),(244,15099961385),(248,810742502202318980),(251,10847144907794660253702),(260,819750800968704134),(261,1035923583082487942),(262,1035927981128999046),(263,1035927981531652230),(282,14794766160564486242338),(285,77380144857956366622785709),(286,1135011022027219100),(290,1153054010859307168),(292,5172638446277916354218360879710398),(298,828761847977156741),(306,1035925232349929606),(326,954848893111279748),(330,8633945523490613641361),(336,14093884494344469831742),(355,11363464596172608667668),(359,11364153700248353480739),(360,1153060609002799292),(361,5192928280801277749774494029070496),(362,76171182032259198479400995),(363,761192458860150819),(364,1035927981531652249),(365,846777897163456660),(370,14295441555),(372,1396149973103861798),(373,93696104730989123407880230),(376,6715317457704702353462),(377,9334921799940239065116),(380,846777897163235461),(384,8781650092015765151889),(422,139104396001476),(426,96718677547955176494858271),(438,100616588558366),(440,8633945525139679756445),(444,9335106447525364908189),(468,120897230824728158263427102),(470,8633945526239057166495),(475,15503400995),(478,9408893424920318804130),(479,5192928282312435154891671529078943),(482,5192928282312693409309253218615455),(483,5192928284428498061084938158391454),(488,130870905739045294737457183),(498,531488533610160153),(506,140204713058524),(507,114362364010649),(508,1085491218409136281),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(515,178125984538628),(532,15503532167),(544,15053020595190753755202),(546,923326993851793540),(548,932334193106534532),(550,986377388634980484),(551,119860593524899),(553,7708157486397560741648699153326157),(559,9371770240541748092968),(565,15839297700),(567,140203236540623),(576,77379886544987041975279776),(582,9445872506202488479932),(602,1787978535727161362),(611,140754468151331),(617,169333179818019),(618,2352999700990719471290939779293209),(621,120960574849172),(625,11437512784544570728501),(639,1139534415078768836),(640,7859141737249454194841),(641,2393557084698699248605933808640026),(655,105181121517887267174752284),(674,9335151496718194344093),(677,9371954918370355814558),(679,122408425186410819356295234),(680,106389051208818866430148639),(681,1144034165945630846),(686,311992929939422357805041467422),(703,21104030021517403904831785372345581606),(705,1153054011597529264),(710,37782510945685360687357977),(720,224307217981506),(724,16577495204),(727,1153061708313116883),(730,131404995559591),(741,11363577188362450542617),(746,959382182505652377),(749,1639371844329504812),(758,1135039063399170220),(762,2271904730338006202848682145497134),(773,1144046262788341966),(774,1080995317645164718),(775,1144046262788145326),(776,1144045712428351662),(797,1396180210076287031),(804,130568490055422470280331314),(821,15839297573),(853,64079746868077093224218708),(861,846777897163571348),(867,1153061708514320560),(872,139103321096227),(878,1153060608667254972),(880,1387138925356941332),(885,1720444884026638398),(886,1589840494832894014),(887,9482775007047123116198),(891,1153061708313116862),(892,12819169447),(909,14647012050793696116740),(910,37782178872750892799901725),(911,14352044302795457003554),(912,123615801299355078483943430),(913,314474552489432276835339001887),(914,1032479775975929095683020595220),(915,309512818362206001126114238484),(916,9445602263833815408807),(917,3547445),(918,15237542060430136328230),(919,64876890751001),(920,14499618255385133416482),(923,3449113),(924,3514649),(925,3547417),(926,3350811),(927,3514653),(928,3547421),(929,3383583),(930,3514655),(931,3252517),(934,14352044320389790793794),(935,14499618272979467206722),(936,14610298719827390726178),(937,14942340130748496445506),(938,14905446625006743552034),(939,15089914065743839068194),(942,84931318742799567664070676),(943,9076897086833690108082),(945,531488533610143769),(946,2393485284176568275008929151631392),(948,3137847),(950,3547447),(951,64876890726425),(953,9408947493957323702462),(954,129202415255684),(959,3547457),(960,3318085),(961,3318097),(962,126035018231867610875183154),(963,80273342496803),(964,14610298737421724516418),(965,80273342496875),(966,756685010740740136),(967,277330608654923736974124138512),(968,954843394345042004),(969,864771401797632064),(970,126034796753829742013726740),(971,37782326460230225082359833),(972,114852565098911131373248581),(977,8633945525140149616802),(978,1134987379439861884),(979,9224480056519031406770),(981,2892057),(982,3514721),(983,1143994578694602878),(985,1080944183911415920),(989,9445881522749001547998),(990,819735405523927094),(991,124826092412252981700476978),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,9224227824150620070042),(996,810728206269186100),(997,657604719426961424),(998,77380144857966262831538351),(999,120960574529669),(1000,9445872477612233072813),(1001,1098999269653364869),(1002,11437512784544503603225),(1004,3137857),(1005,631425893227580087885223968928),(1007,1108012517094137991),(1008,77380587521268440410587296),(1013,6491004971314730609746510235328541),(1014,1085494518890045575),(1015,227807566732794260517040627732),(1018,14295892104),(1034,132506252386440),(1050,9445881522748665536669),(1051,1153060609606951132),(1064,6789194547778630516869),(1065,711649014467035166),(1081,132506251755653),(1082,828762948898160788),(1083,1040455772025577638),(1102,100617462030484),(1103,134156258009284),(1115,77380661434348272116989987),(1125,64877092053017),(1126,58336611337118162520571939),(1136,7859069664260307075112),(1146,100067638255673),(1147,531488533610045465),(1148,9445881516151260635312),(1150,1144014365272825887),(1151,1108017460869464105),(1152,1099002567919771844),(1153,9445818456959444811983),(1154,17114734823),(1155,5192876272810820787439669213397137),(1156,981901280825409620),(1157,77378373727311667630825632),(1159,12544348973408136634435),(1187,96716463916146683877253149),(1188,9076653871010986516646),(1189,131956831862838),(1190,64877092315192),(1191,6936804533563372576901),(1192,14093884498194169839678),(1193,14093884498192558907423),(1194,6383316631413488566420),(1195,5172623588276476220650027312472221),(1196,9408893426020367302818),(1197,21103847432788343848839105142306635796),(1198,73751743860435318383739014),(1199,1153054011597381808),(1200,1099010815397634221),(1201,140201827098822),(1202,3383607),(1203,14093884498192760234015),(1204,3416445),(1205,2535603292888472296343975930331168),(1206,2535603292888878138225496202870816),(1207,130857387352239),(1208,126456722620457),(1209,3383679),(1210,1098995421160833157),(1211,117112082702469),(1212,762606125262424593148619759641),(1213,1067452076055724084),(1214,1067469668241768532),(1215,833265447134036008),(1216,1153061707440685264),(1217,9408979022452780179644),(1218,7822234722908043788372),(1219,3121473),(1220,2535603292888877971571416651677716),(1221,869283249036984350),(1222,4611978786491785830432),(1223,1148557007965921461),(1224,2576168112700718175857000131002400),(1225,9408852909568585900192),(1226,3449141),(1227,2548021),(1228,64877092077621),(1229,3416405),(1230,2352999702804366491168061698342932),(1231,6490997517073404607548190078992419),(1232,1144046262788145329),(1233,1396185707835744291),(1234,833201119059836952),(1235,2287643992259098345492),(1236,84628386437726846977253396),(1237,14093884498194169970782),(1238,1040455772025577641),(1239,127008761110697),(1240,135255434215590),(1241,8338612924538794868760),(1242,11843246595068828188704),(1243,2629941),(1244,9445872508951267090585),(1245,3514709),(1246,833265441161150488),(1247,1098999269653364941),(1248,14093884498194169970750),(1249,9445881522748867313852),(1250,14093884496543291547703),(1251,11437512798838624550967),(1252,11437377678205419708454),(1253,9002857887516893552809),(1254,9297843613625530097688),(1255,132506252263560),(1256,2629943),(1257,8633945523490613698722),(1258,2576175539735826751410799204818976),(1259,117111746961556),(1260,134154713989253),(1261,9371635122109512581172),(1262,8523251547150365376678),(1263,2150158270771006118241827568320546),(1264,77077913407565104177053858),(1265,9002857885867424587923),(1266,109412279795844),(1267,6936804533563641110676),(1268,12544200349672429617172),(1269,77380661164109754017243289),(1270,240188780625134525140777033757),(1271,53330005368857),(1273,5906030645),(1274,1098995421161300116),(1275,1139527817807241364),(1276,13758939272),(1277,9445881521099398504670),(1278,3416373),(1279,9445872508950931939516),(1280,9445872508949925167261),(1281,129359674799147903906914324),(1282,114362498228377),(1283,117111746961555),(1284,1071983718196240553),(1285,64877092151349),(1286,725165861937872960),(1287,101166412488840),(1288,623995532539951397781544075412),(1289,1153060609002946768),(1290,139104396099809),(1291,134156258173124),(1292,9445872500154973159629),(1293,1153060609002946736),(1294,1144045712428294318),(1295,8892402623948336406704),(1296,9224371956933029240979),(1297,1148548762367180998),(1298,828761849185075333),(1299,1391677160204722229),(1300,279253417023799316),(1301,15168348324),(1302,10268737566),(1303,703187724824897537175839735820),(1304,127007552766087),(1305,8892199939422498898056),(1306,2393485284176568275008929151582233),(1307,3121461),(1308,1013430876397371551),(1309,309521885637763895933809172505),(1310,11400650854583918886972),(1311,114852638899398225428914205),(1312,21104030021515892747557267085877198886),(1313,93696436785893249061896230),(1314,9076874545743393079471),(1315,123314455468334038047637570),(1316,2576175539735826751411898984890400),(1317,6789122481387425824901),(1318,139103388934308),(1319,74357940935341590908985522),(1320,292173496603584994507925897248),(1321,2535603292888287675761057946026020),(1322,93091568128783305247465492),(1323,15772467241),(1324,711652310518341665),(1325,9445881522749001416894),(1326,76171329727822176865321156),(1327,76171182140342292813521032),(1328,9335106447525834768546),(1329,15385147574505182036028),(1330,2535603292888472287334577115463712),(1331,93091568025198314727579684),(1332,6789194545579271790725),(1333,139102919057565),(1334,1139544861311606980),(1335,76473634987712128386293907),(1336,93696104744503220824875046),(1337,2576168112700238546999185020272672),(1338,14020097521899197530204),(1339,9076838540037124964520),(1340,76473634987712128990462130),(1341,102762273731957281459183645),(1342,14020097521899197399100),(1343,314474552489270129104798400543),(1344,5192893616363044901254203937390749),(1345,887308094182588581),(1346,2535603292888472165723091914457117),(1347,76473561061115437261226005),(1348,2352920464969264934159934936055828),(1349,38388006895680449608409117),(1350,20771662175342365051649850821608644640),(1351,1153054011731607725),(1352,1148555905367113890),(1353,2535603292888877994092713793224736),(1354,633896029395834128106291191965),(1355,810733700538114069),(1356,3121493),(1357,4949467541759335415035345249148948),(1358,102763233088753752615854100),(1359,7708157486397560741648699153154068),(1360,9002857885867559002276),(1362,70730683680981960566825122),(1363,93696436785892698970439705),(1364,37783322674486047780020244),(1365,134154714382484),(1366,8633927506343123763357),(1367,14020088509750529646652),(1368,1032479775975951629076266516540),(1369,9335160520960952983699),(1370,2531609),(1371,93090424309049696622772249),(1372,124259109470341),(1373,11437553313642614931487),(1374,864776896871931929),(1375,14093884494344268267571),(1376,2793753),(1377,96716463925156082222342169),(1378,2352987321590326626488792972992532),(1379,11363577186163292921881),(1380,9445881522749001547966),(1381,1720444884831944766),(1382,309514329519480519412582621204),(1383,93696104744499372399837215),(1384,69826773712952),(1385,114852565098911132782338093),(1386,1153054011731583152),(1387,6715317451105014849557),(1388,14094388902452215595070),(1389,9002857885867424759941),(1390,1148555359034024119),(1391,102763306749625409193877524),(1392,8523251547150365376687),(1393,127006882062505),(1394,1108009217485824198),(1395,135255031505094),(1396,62871448287302216013889668),(1397,138554573111420),(1398,5192920848324896149781944565596316),(1399,1144046262788087982),(1400,1108016365720494255),(1401,73751264213560904599675013),(1402,77380587633871625771253917),(1403,5192876272810673208979631618916509),(1404,1153060607928934560),(1405,1153045213624926367),(1406,1153054010859184288),(1407,1153045214363123869),(1408,131953609588777),(1409,828750302903738501),(1410,5192893616363044919269153611989152),(1411,9445881516150320775343),(1412,126454038077464),(1413,63777580449847),(1414,16913170549),(1415,631425893486041697988612956322),(1416,1098999269652856979),(1417,9445872506202152796324),(1418,9408708773487305965734),(1419,1153060609606951100),(1420,105565330546729),(1421,846777897163456533),(1422,1108012517093875847),(1423,2535603292888878115704199061323844),(1424,1022420481855627428),(1425,140203236073607),(1426,16510730471),(1427,1022418282630906004),(1428,117111143178393),(1429,9445872510601608528059),(1430,1153054011731746992),(1431,77077913385045457242562722),(1432,1148548762367180966),(1433,15503999142),(1434,1892518),(1435,14295908500),(1436,96718751334932021088878623),(1437,134156593676493),(1438,9335106449725394895010),(1439,96718234826097957221507104),(1440,9445881518900173586611),(1441,135255904018630),(1442,100067638190121),(1443,633902378211998707192077582498),(1444,98966247514153),(1445,9298194926832661831741),(1446,9445881518899099295807),(1447,9445746398265760932000),(1448,1153061709319749822),(1449,9002880406064719110308),(1450,19275672138467954986326441731226312729),(1451,9445872510600199241915),(1452,140204712665247),(1453,120960574726301),(1454,115457101777677044089806879),(1455,1004416529646256264),(1456,77380587633871627382005948),(1457,17114480847),(1458,139102516822221),(1459,981897982156210240),(1460,14093884496544365264951),(1461,9408979023552426025150),(1462,58337607596435821894566047),(1463,105565397712926),(1464,1396180759429439523),(1465,106390084249003342833516576),(1466,1711506404651393084),(1467,117268165960611931365933084),(1468,1711436585663029340),(1469,14020088509750529458235),(1470,1148555359906676926),(1471,531488534214385720),(1472,9408979022453853921468),(1473,15503966418),(1474,15503892644),(1475,9408979023553701462238),(1476,1148557009375445182),(1477,77077913330981370322133154),(1478,14020088509750529499195),(1479,1153061709319430303),(1480,9445881516150924902576),(1481,9445881522748330090677),(1482,1139516820879220900),(1483,9482446177196128600118),(1484,711647912471830561),(1485,77380587498735597255950484),(1486,1157565308946219072),(1487,1157494381789184064),(1488,819718909761880099),(1489,140203907670242),(1490,108312969494662),(1491,1148550411634393254),(1492,96716463898127336021942289),(1493,14093884494345342009403),(1494,106389051217826615440973855),(1495,8634058123378378948740),(1496,277331515939624790701357154348),(1497,77078245480485829779718311),(1498,9408947495606859612326),(1499,9076883578784056795311),(1500,1148550411634589864),(1501,14295670931),(1502,15237582613718174728247),(1503,631423777865834847792350462114),(1504,959372835784401053),(1505,15237582629114894598206),(1506,15503966421),(1507,15503851656),(1508,531488534214139929),(1509,70730204155725630730969234),(1510,106390084249006641368006681),(1511,8892384591956164354210),(1512,1098981675520925859),(1513,9297978721614351212598),(1514,959366236432547868),(1515,9002880403865561489436),(1516,1080983771162443888),(1517,11843341154166180864050),(1518,14295670917),(1519,135254024773791),(1520,74357461319984127709347974),(1521,13960265861),(1522,9002970490152766840979),(1523,633902378359595187678180262094),(1524,633902378470275652120437571790),(1525,119860593524771),(1526,114362498449543),(1527,93696104744499922289967135),(1528,4132561606656395673604),(1529,7674638256168252850309),(1530,74355948497810652570968233),(1531,15973802150),(1532,17114554566),(1533,63778587344952),(1534,93091568025198314727579668),(1535,114852565098911132446892085),(1536,4949487367239329753579258251870370),(1537,119859250970779),(1538,1153045214564835488),(1539,981897982155882520),(1540,134156258173092),(1541,756688859031437352),(1542,633902378470239620021729198242),(1543,756692158841389096),(1544,132506252247176),(1545,13154590855),(1546,1053966022494265479),(1547,15503646889),(1548,626470506292979722898237571232),(1549,1153054009718317232),(1550,124259109249157),(1551,563014831117606968),(1552,7859200276895636701224),(1553,2576175540341175249067532026814493),(1554,1153060607593250989),(1555,631425893227580087885358186656),(1556,9408979023553499766974),(1557,109412682178600),(1558,7785255666367503343748),(1559,14093884498192558989367),(1560,14765695124),(1561,7859128219301800099880),(1562,531488533408841753),(1563,123709823770784),(1564,46733002727449),(1565,531488533610242103),(1566,5704704025),(1567,126455515512999),(1568,824251099779203112),(1569,68725382766617),(1570,1148557007496159389),(1571,9445881522748665946302),(1572,1153054010859307228),(1573,1153060609606779068),(1574,132506251894917),(1575,531478086706176025),(1576,139102516387993),(1577,96718751334932021089067056),(1578,1139534415078768788),(1579,5192923331761572821935160869372066),(1580,1013431976714674336),(1581,531478088048451637),(1582,8855432568010047725680),(1583,64877696294968),(1584,63777580523575),(1585,531488534214148121),(1586,531478086102196249),(1587,139103322153093),(1588,15973802210),(1589,1949927),(1590,9445881516150522241214),(1591,93696437024583479422345241),(1592,123708817047688),(1593,134155922342052),(1594,48384216334391),(1595,828755250907390100),(1596,762606126184779812882075762717),(1597,531488533610242073),(1598,1098995421160874117),(1599,9445872506202152771741),(1600,9445872506202622533789),(1601,74357129206533755312947332),(1602,53332018651161),(1603,135254830104711),(1604,1153061708514468000),(1605,1099002018432434381),(1606,114362363879559),(1607,9445872510601273245907),(1608,1139544862318411940),(1609,9445746397716004724893),(1611,134156258132181),(1612,762606125446892033885715275796),(1613,1032479775975929093483795988525),(1614,132505044287624),(1615,106115422920873),(1616,16980287693),(1617,67627884675128),(1618,100616656175139),(1619,100616656265251),(1620,2535603292888472296341775363342365),(1621,13288808581),(1622,12281208862),(1623,74356059178275094828277929),(1624,16107380771),(1625,96716463925156082222358557),(1626,170434570420259),(1627,846777897163571333),(1628,1085498367919530160),(1629,522474187529920537),(1630,77380624486822979638263982),(1631,10268098595),(1632,1745044),(1633,15435964451),(1635,12281208856),(1636,10267942942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611882,get4 s2611882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f443c84eb0d41 0xc8c33885370a7a 0x2faa4f8c18710ce 0x18b431a860108c2) (w 0x169401a81f10526 0x1ac41c683790b4e 0x177441b82d10cba 0x19e40c38885038a)) (q (w 0x2dc460b886a9547 0x1d6c2e2896510c6 0x71c0e583510592 0x61c43383230ce2) (w 0x201c4f88aa31116 0x181c2db4b71898e 0x17a41208beb084e 0x22045b886dd0bd6))) (q (q (w 0x197435986b10b82 0x222c44281c50caa 0x131c40389f11546 0x1b6c5b88cc28c0f) (w 0x19e4551888b0c0e 0x181e263880713e2 0xd4443c867b15e9 0x71c0e582c9158e)) (q (w 0x61c43383230ce2 0x13b445b887c93e3 0x181457848b789de 0x14f4551c6db06f2) (w 0x1a1444281c50cf6 0x1a24440868b10d6 0x2bc634388930d5e 0x1a1444281c51545)))) (q (q (q (w 0x133c28386891102 0x61c4338671017e 0x26ec31f8af110f2 0x1abc4f888b70ec2) (w 0x1a2c43586871126 0x181c33c84c7100e 0x17962f286dc8c0f 0x219c342c32318c9)) (q (w 0x1b4245bc687030e 0x201c45b887d09da 0xc8c34386a1098e 0x219c33884c7100e) (w 0xd7456146d1830e 0x269c4358add10de 0x7242b28a5b0726 0x2dc16689fd0ef2))) (q (q (w 0x201c19186071052 0x219c0e58671098e 0x1abc34a81c7030e 0x452368c6d11126) (w 0x1b4443e84ef0316 0x2dc16687610e72 0x201c19186071052 0x19c40e381cb098e)) (q (w 0x1f82263c18710ce 0x12b42ce46078a66 0x12dc62a44ad8372 0xb3456380af10f2) (w 0xc8c33881c70396 0x223a368c18710ce 0x9ec31644c7898e 0x175c37283d50bde))))) (q (q (q (q (w 0x1a84360857d0b02 0x19c434386a514fa 0x61c433835f063a 0x27f43bc875b12e6) (w 0x131c269872b0fae 0x160606a8b368afb 0x1f862778cb5100d 0x282c34489051101)) (q (w 0x1f844f8c18710ce 0x219c18e857d1126 0x134c3ad8965030e 0x2d34361457d898e) (w 0x165c0b98507131a 0x19c434a8565048a 0x61c433835f063a 0x131c269872b0fae))) (q (q (w 0x2a8e2be887d094e 0x14743f5839d1959 0x131427a84b50f42 0x1b043df886b08ba) (w 0x1a1c35289a314fa 0x19c40e680050396 0x61c433835f063a 0x27f43bc875b12ca)) (q (w 0x131c269872b0fae 0x224a002c57d10fa 0x224a002c0051546 0x1450589f10d0e) (w 0x21f2002c18710ce 0xe44545825f0b06 0x20a41d98347108a 0x23345828af707e2)))) (q (q (q (w 0x218c4358807054e 0xc14190830b0646 0x19c444281c50d42 0x21bc35e818710ce) (w 0x71634384c7000a 0x32fc0c389f310cd 0x13165fd8880839b 0x1a5433886f30bee)) (q (w 0x201c19181c51126 0x13d60c38867039a 0xc8c33883b51741 0x22022bec18710ce) (w 0x197435086891746 0x201c191857d09ea 0x19c40e28893039a 0x14437818710ce))) (q (q (w 0x27f41678b36838b 0x32d2167c879096e 0x13bc40382cf0ece 0x13d60e284e9098e) (w 0x15f6296852117d5 0x167c2af84a317d5 0x294a3d0cafd0b36 0x2fac29a882906d2)) (q (w 0x1e8428382450abe 0x322457e88930d4a 0x219c33881c70396 0x13d443e84c7030e) (w 0x17bc2eb862a8f43 0x1a1c35286e50d82 0x129c2a685651126 0x1cac3eb875b12e6)))))) (q (q (q (q (q (w 0x6d441483690592 0x21bc27a887d0f42 0x19c40e384c7000a 0x1b960e5818710ce) (w 0xbbc273869d10d5 0x22042be86890836 0x25943728bc50b2e 0xb2425384b70eb6)) (q (w 0x20a4276836910f2 0x1e840dd81b5100e 0x72c0e484f510fa 0x61c4338671038e) (w 0x714002886f098e 0xc8c663886a800b 0x219c00281c58616 0x7144334005830e))) (q (q (w 0x3ec5d041c5830e 0x13d60c388670ce2 0x732372c3b71101 0x26ec26747a189d2) (w 0x2b1c35087610c7e 0x14443d08807017e 0x61c433867109d2 0x218a3d0c1c5098e)) (q (w 0x1444585c5182e 0x1a24440868b10d6 0x219c33884ef0d42 0x201a3dfc1c5030e) (w 0x1f820e6c7bf039a 0x201c0e682cf0ece 0x131c0e287a10f7e 0x124c20d8432838b)))) (q (q (q (w 0x21f420781510afa 0x1465841c5838a 0x21e42768807039b 0x329443541c5838a) (w 0x1a84431868b0d12 0x73440383230b8a 0x222c0c388670ce2 0x282a002c1c5000a)) (q (w 0x19c456841c58d0e 0x61c3b78866839b 0x1c3c653888a859f 0x201c00288b710fa) (w 0x1c3c16a44c781f6 0x14277887d0e1a 0x20a41678879096e 0xb343508369015e))) (q (q (w 0x72c3b389fd0592 0x61c4338671038e 0x724386888f05de 0x219c18580050396) (w 0x19ec54347a1830e 0x1e8445b887c8f7f 0x3e416b47a18d0e 0xe8c66442d7824a)) (q (w 0x6ec16b80af134e 0x7243d08807067e 0x219c263886b038e 0x259465a47a1830e) (w 0x1b8440387e18eb6 0x21ac18581c7116e 0x21f40c38867098e 0x318c40347eb8f42))))) (q (q (q (q (w 0x72c0e4872c910b 0x21ac18586870e5b 0x23360c38867098e 0x5142ab83a30a05) (w 0x6b40d28829108a 0x201c19f82d702e6 0x1d6c16486a109de 0x21f43f580af119a)) (q (w 0x131c435830b0f42 0x219c33881c70396 0x32c216bc687030e 0x223c4cf887d0e12) (w 0xe744fe877709a6 0x13d4422876712ca 0xc7400280f5196a 0x21bc263c18710ce))) (q (q (w 0x1b4443e44f585ae 0x134c350888f09de 0x219c18e86710eb6 0x27dc44746d1830e) (w 0x21141ce817d131a 0x2594553886b020e 0x21e441484b70da2 0x13d440382cf016e)) (q (w 0x1a1c0e581c9015e 0x219c16b886f063a 0x13fc44744f5830e 0xe740be8411131a) (w 0x41c08088450f0e 0x4240c38867063a 0x1a1c1678879096e 0x21ac45b887d0da3)))) (q (q (q (w 0xb343ad89651486 0x7240e581c70ce2 0x7260c38867063a 0x13d40e484c7100d) (w 0x22020e4c2d710de 0x201c1678689135e 0x198c25b887901f6 0xb3c3448ca485af)) (q (w 0x1a543778004898f 0x21e410081c91126 0xc8c33884c5098e 0x542262c18710ce) (w 0x13bc43e8b630afa 0x224c2638879098a 0xb5e66382d70392 0x223c43787e109a5))) (q (q (w 0x13a443e86ff0e0e 0xc2c0e48893000a 0xb3c403818710ce 0x27cc16b886b0d16) (w 0xb5c435818710ce 0xb341ae87be859f 0x19c40e381cb0592 0x219c16b886b0616)) (q (w 0xb3c43c84b7030e 0x224c002870110de 0x1cb43ad44c58392 0x219c18584c5098f) (w 0xb5c435868b030e 0x219c18584c6898b 0xb5c435868b030e 0x21e425b82d4898f))))))) (q (q (q (q (q (q (w 0x20a416680af059e 0x21ac18582c906d2 0x72c33881c705ae 0x21bc382818710ce) (w 0x131444784c709a6 0x71e0e48893000a 0xec2fd86d10411 0x16dc403886f1126)) (q (w 0x1c0c2d18b35139e 0x1a6421083b70e1e 0x170c2e288811116 0x160e38863000a) (w 0x71c43185c30dc9 0x1714482888a8393 0x1a1c44981c710c6 0x22120e5c6891102))) (q (q (w 0x1443e81cb0392 0x19c40e388630642 0x204a002c18710ce 0xfec2d040998132) (w 0x56e238815a830f 0x311a056c7010159 0x36c4c241c78dfa 0x7263b7809881b7)) (q (w 0x2caa038c67f00e1 0x1bf441a41cb8cf2 0xb562e38a46859f 0x2d7216bc6811395) (w 0x6045d443b78d1e 0x13162e288fe87f7 0x2a12263c675147d 0x1a545f444d38322)))) (q (q (q (w 0xb4e38282d289eb 0x1352025c70d0095 0x19cc22944d58316 0x15f634a8bb288a7) (w 0x9220a9c69702a5 0x2c07542498d26 0x195c2df40e981d2 0xc9c02340eb8b76)) (q (w 0x135627584d48b43 0x308a229c51708a5 0x7745ca45bb8cea 0x1b4600c8bca8b7f) (w 0x1eea372cb6f1191 0x1e0c3db46ef8dfe 0x1e0e23486dc8e5b 0x191c3618a9915bd))) (q (q (w 0x12b23c3c6730c8a 0x3c43d744ad8aca 0x1e6426647a181f2 0x145e4b4899b0a2e) (w 0x1e66343868b11b9 0x1efe3f4818f104d 0x1efc0bd81830fcd 0xd7c33a857e8f7f)) (q (w 0x2d3c2cd457f8566 0x1f9e1b086c28fc3 0x1a3c1598bdb0799 0x108457347eb8732) (w 0x126c00748078d32 0x11542c24813894a 0x1438d44558b12 0x1e00280068e37))))) (q (q (q (q (w 0x20a3aac0050ea9 0x143ab4083800a 0x1d4600287508eaf 0x1cc238fc0050e3d) (w 0x1411a4731800a 0x20a600289de846b 0x1c82024c0050091 0xe7409f4005800a)) (q (w 0x1c863208abe827f 0x20f241ac5dd0c5d 0xc74544484598a2 0x1ba431c8721030a) (w 0x2ef2431c39d0aae 0x4c446748678aae 0xcdc098881690d7 0x106c603486f90d6))) (q (q (w 0x12dc5b285270876 0x33044674879902e 0x122c43c833710fb 0x13a443785070b0e) (w 0x208c19b88da90f3 0x18bc36786329103 0x122c30c806b1042 0x21e428382230b0e)) (q (w 0x13a42f7888110de 0x1b3e66088168447 0x31dc41a82a90385 0x3ec46788d918a2) (w 0x17bc2bd848b0c32 0x3ec435461989d2 0x1b3c30c85870a0e 0x3ec46d461989d2)))) (q (q (q (w 0x219c11186191046 0x1bac0b083c91416 0x1ddc057855712a2 0xb141e7877d0f5a) (w 0x313c0c2839d10c6 0x51e0a381688447 0x147c05a812d02d1 0x1d3439e879f028e)) (q (w 0x162422a84770882 0x1ddc3a185c90b0a 0xb22096c77d0f5a 0x18e41118995063a) (w 0xe742ab87210dd2 0x5a618e83ce828f 0xe740c281470ef6 0x88e18c8046828f))) (q (q (w 0x1fa162c4f70af1 0x1106111880b10ce 0x13a4489869b1649 0x854538887d1982) (w 0x4b422084e90b86 0x1bac2f781850132 0x1ba435682a112a2 0x2594057839d0aae)) (q (w 0x27f41648c4f0eee 0x51c11183cf0ef2 0x1ba431c8721030a 0x4b6431839d0aae) (w 0x51e3c782851051 0x4b210ac5a302d5 0x1dfc0b4412d8d0e 0x6141ce812d0fc6)))))) (q (q (q (q (q (w 0x76c0038748825b 0x3c00a87c482d3 0x18aa111c9230032 0x301a142c5e3093e) (w 0xfba150c53f0a56 0x170440d43ef8362 0x11562ee86348883 0x119c3c14477894e)) (q (w 0x16265878c288a3f 0x9430cc4630869 0x1ab620489f50fa6 0x1b3e1168027044d) (w 0x24ca375cb49008d 0x20e239ec6870d12 0x1e0e05f8743816e 0x147241ac1d11549))) (q (q (w 0x5a228ec74d0f3e 0x7e16482cb003e 0x9520b4c1ed08d5 0xcbc550474d8676) (w 0x1f7e34c87de8f3f 0xcc606b83311449 0x251a431c26100f9 0xe5c176886793a2)) (q (w 0x19dc1ae8c7890d7 0x21e62888bac90df 0x22a243ec0250869 0x31a2440c937054e) (w 0x852442c5d30ba2 0x19fc64b488b8d36 0x245c447c5d30b9e 0x5ae34d816a9127)))) (q (q (q (w 0x220245bc0a30249 0xc0a440c5c10b86 0x23fe15c88cd987e 0x24b24c2c6930de5) (w 0x1692440c881110a 0x30a24c6c5a71506 0x7a402349958d26 0xcc05283fe933f)) (q (w 0x235e63088d69347 0x174c2e781e50b4d 0x174c2e8816a935f 0x272e25b84fe82d7) (w 0x1a244408a0b11d5 0x314a440c885125a 0x1a044d749df8622 0x22044f8c8c1135f))) (q (q (w 0x108c07883fe9103 0x170449b89cf10e6 0x13a440f892300d6 0x2204447891709da) (w 0x2206442892d1112 0xb52444c9b70799 0x29f40fa85f3000a 0x1b9c4e282cb0d82)) (q (w 0x25cc4fe896914e2 0xf343bb877912ca 0x1a341cc83070566 0x161af86a50cee) (w 0xb5603081e30455 0x224a346c3611051 0x221452b488f8cde 0x22044dbc8a9122f))))) (q (q (q (q (w 0x27160cb83d29103 0x1a9e353850b0d7d 0x28fe325865b05b9 0x1a842d0831d13e1) (w 0x1636288858c93e3 0x10e2521c6a50d81 0x1c143164a4780d6 0x295e44085cf0ba2)) (q (w 0x173c49b85d10c59 0x1a1c1f24a719102 0x170c4d788a887cb 0x26bc3b188c0935f) (w 0x13bc3438885125a 0xcb447f47638cda 0x295c3b1893e910b 0x1c2c49d870f1246))) (q (q (w 0x207c538893711d6 0x23063368cba8ec7 0x23023dac71f0f69 0x2e8c49648ff89de) (w 0x174c2bd871511fe 0x1c5649b86bd0792 0x174438a8cb91245 0x207c49b88810b9e)) (q (w 0x173c2e8862d0ec6 0x1a8238ac9371102 0x24fc3438329111e 0x248c27787630dfa) (w 0x24dc38a893b0e12 0x173c2e8862d103e 0x166238ac9371102 0xd5c36047638952)))) (q (q (q (w 0x31a449646a98d52 0x174c2e885c1103f 0xccc1f847158e2a 0x7dc398874a911f) (w 0x1d2e1d9888e83ef 0x223e386853718fd 0x24da47fc42d08d5 0x173c2e885c11972)) (q (w 0x174440f89231102 0x84c16445cf8ba6 0x1db439583cd05d6 0x1a244f842138efe) (w 0x13a4337816b125a 0x1c6a0b5c9b70b9e 0x5ac46b40c38186 0x5ae2e784e90cde))) (q (q (w 0xcfc3678c69041d 0x22a43ba816b11d6 0x245c07d80f901e2 0x22042e9823f0ba2) (w 0x296a0b5c8930e2a 0x14d45b3423f8dfe 0xe045a345cf8a4a 0x129c21945d192ae)) (q (w 0x81e10385bc8ba7 0x1c562e38a751271 0x1c6e2fb85a31445 0x1d423bac5dd08d5) (w 0xb6a40fc3950736 0xd1c4f048818676 0x96432b8b470f76 0x19e43ba85a5039e)))))))) (q (q (q (q (q (q (q (w 0x5ac3578b170bba 0x22a60d388269127 0x235e384870b11c9 0x23ae34b83b516d5) (w 0x245e0e981d10605 0x248e34985a31769 0x24b634b83b50de9 0x24de45d87091185)) (q (w 0x101e20387810e91 0x23623a4c65d0b49 0x7c23c0c8d10e12 0x19e450b493b8bd6) (w 0x256249fc8bd12f6 0x5ac120495782d6 0x12060b584808483 0x2a521d6c16b0759))) (q (q (w 0x5ac1bc495982d6 0x25ee0b58aac86f3 0x1e8a4d7c16b14b9 0x5ac1b847a382d6) (w 0x1f6e0b587da86e3 0xef24dbc16b15ed 0x5ac59e43bd82d6 0x27c60b58a6093c3)) (q (w 0x3a1dfc16b077d 0x5ac483400f82d6 0xa560b58294920f 0x6200ac16b0029) (w 0x5ac5df401982d6 0x295e0b58bce9447 0xb4a52ec16b1801 0x5ac59742d382d6)))) (q (q (q (w 0x29c60b58c1894c3 0x2a02541c16b184d 0x5ac5d74a8182d6 0x54e0b58152950b) (w 0x315a025c16b0095 0x5ac6064a8782d6 0x274e0b589d2952b 0x204a54cc16b1829)) (q (w 0x5ac368481382d6 0x20d60b588348da3 0x24e20b5c16b0b11 0x248c441458996f2) (w 0x2a8e0e88895111a 0x262c40c81ab1009 0x2a9600787c89317 0x1ef238fc71f16ed))) (q (q (w 0x1e92553c00f0032 0x124c2a94aad8032 0x543e04abf893a 0x10d2561c00f0032) (w 0x1c144924ac780d2 0x7e43d14adf8e0e 0x6400a8aa495cf 0xfcc14d8956954b)) (q (w 0x326c00f4af187da 0x23e402a820e803f 0x7842f0822f044e 0x1c1419f886912ae) (w 0x23e61dc83b5054e 0x78457ac5e108d5 0x2c161b989d295ef 0x2c3e00780190f19))))) (q (q (q (q (w 0xfcc1f683ab13a5 0x27844e9890a964b 0x203a485cb2506e6 0x1d401b4b2b817e) (w 0x2cf61af86c8965f 0x2ab2164c6450591 0x1d52556c00f002a 0x1b0a5a4c35306b6)) (q (w 0x1ac4e742c98592 0x224e37e8892969b 0x2a5c40180c11019 0x66c454883a969f) (w 0xca4188880e8337 0x2d76154822c9153 0x279a5b2c3bd17e9 0xf061e083bd12f6))) (q (q (w 0x31606280d10f89 0x279e149829f0481 0x1e7e34081e50f3d 0xccc0da83851649) (w 0x1d2e582874a96d7 0x27c2582c52b16cd 0xa1436c863504e2 0xa1633e85e3093e)) (q (w 0x203a5b7c2590db9 0x3743e14ad795ae 0x2c3a5b8c8030196 0x545534b0f802a) (w 0x2dde1d58240954f 0x1f224d6c9ad0f81 0x2e544484b798146 0x1d2c5924ba1839e)))) (q (q (q (w 0x2dae3868b6a8e97 0x1d2e38681ab0e95 0x79464f89d3045d 0x2dde1d88b769753) (w 0x3f607e81030f89 0x1b9a081c4031359 0x2bbc10a45f18be2 0x204210ac69b15c6)) (q (w 0x2a024d6c8230e96 0x20244d64ae38e1e 0x20245b58802935b 0xa441b84aef9046) (w 0xda4dbcb25136e 0x20120adc46b02b6 0x1c7a592c8270172 0x32bc3d1424f849e))) (q (q (w 0x784526471f8572 0x2d760348b5c96d7 0x18c25d6c5fb0b71 0x1c2441b4baf8c02) (w 0x2ed62f582409767 0xb5c5908a4d0481 0x8ac117826d13e2 0xfa216bc1e500d6)) (q (w 0x25ec16d4bbf8362 0x14445624bcb81a6 0x22dc3e44bcf8ce6 0x9a43734bdb9606) (w 0x2fa629b8c9284d3 0x26da1dfc3c5077d 0x2e8443843c5836a 0x180c34986ee936f)))))) (q (q (q (q (q (w 0x177c205846a97d7 0x303627b85429803 0x2a9251fc1e5147d 0x11aa60ac5230a66) (w 0x7a60cc1e70826 0x2ad408a401f93fa 0x9b41074ab5858e 0x309e117822b1847)) (q (w 0x162a3dac7b50bb5 0xfe261fc195091e 0xfe62538b4d0902 0x18d2623c4a30b3d) (w 0xccc1e24c4f893e 0x314629a8c06878b 0x200a578c37115e1 0x6b45784c538a32))) (q (q (w 0xee414883f095e3 0x7441134af195e2 0x6b45784c57839e 0x66414583d295e3) (w 0x276045809c98cb 0xb2c166835b03b5 0xacc183812298d3 0x2ecc32e8c908247)) (q (w 0x1d2436b4c778cf2 0x1d2633c85e90816 0x2c12644c069045d 0x2b44ab4b058a7e) (w 0x296a649c6f5015b 0x296e35786f3090a 0xa520cac195009d 0x6a448383f106e6)))) (q (q (q (w 0x1ca446642958766 0x1ac436d4c958606 0x169449d85aa992f 0x7bc2d5493b8cf2) (w 0x257c3684c9b8826 0x16943588a570816 0xc8402346d18b4e 0x324633c8c9092bf)) (q (w 0x20fa652c1cf03aa 0xafc4ee4ca78b8a 0x283c4e9822c995b 0x72c32e86d0995f) (w 0x1b462ee8679162e 0x22bc658c5c51285 0x27843028994996b 0x1ac5074995815a))) (q (q (w 0x32e630285b8941f 0x32fe40585c51041 0x330e46185c5112d 0x283a662c0470d41) (w 0x33264048cc7867e 0x24ba665c95f0d41 0x31ca666c8a50b8a 0x269a667c41303ce)) (q (w 0x334606081f303ae 0x1d2a3e3c6b30f8d 0x16fc5bb474b8666 0x3296652888c8b7f) (w 0x19bc6624cd38b8a 0x18b42fd89e099ab 0x33660e58a5699af 0x32e266dc30b17f9))))) (q (q (q (q (w 0x32e63498241106a 0x1a82536c40b14d9 0x4d42824cdd862a 0x4da66fc6510c9a) (w 0x9b431641378bf2 0xe342ff8a9499c3 0x18043154a9586f2 0x338613a8ce099c7)) (q (w 0x20ea672c7d90e41 0x9442d34ce78312 0x14ac36f4251931a 0x9840ac4ce98d62) (w 0x33ae3068ac884c3 0x15ae249856b0b2d 0x2ed2676c7790799 0x14fc36b4bb58d66))) (q (q (w 0x23f44264cef8bd2 0x1b6c5da86dc91fb 0x296c6754bb586f2 0x17ac5b78a4c99d7) (w 0x33c6159886e96df 0x25ba679c5371769 0x1e423946058c0a 0x17a4205853f0942)) (q (w 0x25be6728a8880f3 0x25cc4fe87210595 0x1c861e687770ef2 0xacc1cc88890595) (w 0x11c623888629113 0x12b2198c2b90661 0xcf416a44ad8e06 0x218e34389aa85ab)))) (q (q (q (w 0x26e24d5c66d14e9 0x1a3c09149b98e12 0x29d63408c9a8247 0x336a23bc70908ed) (w 0x1a6c5db4c9b8ce2 0x336e33c8cee976f 0x24fa2bfc3070afd 0x19d4569493f8d7a)) (q (w 0x1c7e19c871e95a7 0x2b8a5d4c3391751 0x19d45ff4ae3836a 0x2cf633a8b3c97ff) (w 0x2bc216bc33d05ad 0xccc4854af1867e 0x2a5637e8a949217 0x33ca5dac6791769))) (q (q (w 0x19cc5584ce58cf2 0x1e1e28c87869563 0x1faa28bc6730a2d 0xcbc1e047eb860e) (w 0x17461dd85d08783 0x22225e7c4eb179d 0x5dc0414889860e 0x5de38285d08107)) (q (w 0x174624a86010c65 0x3a300c7770795 0x270a677c49d0926 0x76416649c396c2) (w 0x25be4b783ce83b3 0x2d860c881971005 0x33ce40480b91055 0x66424789b518c9))))))) (q (q (q (q (q (q (w 0x9bc27b86f6936b 0x1774142862d0a86 0x27c42ff82cf106e 0xa1637e86af162e) (w 0xb3e40580b91059 0x20f2632c0c11061 0x2e441e4cf58182 0x170c48f4cf79036)) (q (w 0x202a67dc8a319f3 0x170c4554cfd9612 0x17144924cff8b82 0x22bc2e189329a03) (w 0x334e66988649a07 0x129c4f885ff0c55 0x1abc37e8285162e 0x171449a42858bba))) (q (q (w 0x2c0444c4d05914e 0x302412c898c9603 0x23d43504d078b46 0x342e194880c9a13) (w 0x19f44f88b570481 0x22542fb8b3096af 0x852598c1d103aa 0xc746854d0d84ee)) (q (w 0x22f2687c6a11a17 0x2f62688c8c30b82 0x1ac4104d138ac2 0x149c29c8b0e9a2b) (w 0x33425d89f69a2f 0x34661da8a5a93ef 0x200a3d5c7ab0229 0xfb43f28385031e)))) (q (q (q (w 0x5cc40483b3052a 0x1f941c28906852b 0x20140bd81831006 0xa564048173052a) (w 0x260a483c53d18fd 0xc426d4c7f932a 0x242268dc4191572 0xea268ec5230a66)) (q (w 0x9bc1204235846a 0xea650588e284df 0x25ba686cd0d1115 0x25944e3496f873a) (w 0x1db43f186e8938f 0x347e57c8c068dd3 0x113c00a801907f9 0x280220ac419082a))) (q (q (w 0x14e45524419952a 0x11fc00a4d218a4e 0x19e4604446188c2 0x346634b8d189a47) (w 0x1774207889f166d 0x12e426c489f8cf6 0x1eca692c67b0a4e 0x332443240c98192)) (q (w 0xcfc0358a329a4f 0x341e2ee8d069a53 0x34ae153833907d5 0x5ae1c1895702d5) (w 0x5420080e509c1 0x10542278019001e 0x2c5a270c67b0bd2 0x1ac441b4d2d8cba))))) (q (q (q (q (w 0x278452b8bae9a5f 0x15844fd437386e6 0x34c624a843a975f 0x34ce29385390445) (w 0x22ca69ac0b71935 0x28fa69bc3230652 0x223251fc37f0672 0x124c2cb4d398b82)) (q (w 0x34f605180e49a77 0x180269fc49d0b2d 0x13fa300c96506a2 0x19ec20a84e1191e) (w 0x113c20044e18a5e 0x197c66d8015191f 0x138427f89f70f9e 0x2faa270c52f082a))) (q (q (w 0x2a3c1de44ff8ad2 0x2fae3388cca93ef 0x26e11b82990135 0x19741c1837f1319) (w 0xa662ee883705a2 0x3c00c84030b49 0x177433d8415002a 0x200c0c787e485a3)) (q (w 0x332e2eb85a4906f 0x24ba5e8cbd110d1 0x22404d4d418b86 0x128424b8b0e8113) (w 0x32606c80c88137 0x2726a1c40f07ed 0x103c21b409d892e 0xe245b289f09a8b)))) (q (q (q (w 0x2d9634b82b9065e 0x351e02c80650f65 0x20826a4c1e51729 0x353640d8d4b8b82) (w 0x353e41e85c1107d 0x354647685c111cd 0x32b665783ab1959 0x10ca016c02d03e1)) (q (w 0x217201ec43d007a 0x2fd22b5cbd90ad6 0x199c32c89e107b2 0x2fd61ae8cb287b3) (w 0x32be24a849f001d 0x1e7a659c1b30ec5 0x15a46894b6596ca 0x354e24b84349a27))) (q (q (w 0x9026aac56509cd 0x1adc5db85b70476 0x29844c2865d0d6a 0x8ee1da87050bee) (w 0x355235bcc171a09 0x261634e8add0cbe 0x1444682c1511229 0x162649c85890a0e)) (q (w 0x2a4a6abc9050d6d 0x355c4954d5986be 0x20726abc8d5127a 0x356e46a84ef01f6) (w 0x29726aec0fb11a9 0x29763c584110cfe 0x12dc6aa81090836 0x357440e84ed122a)))))) (q (q (q (q (q (w 0x221c6ad89210202 0x356e49e88d50d3a 0x22fc0f7841315e9 0x1c0c37a83bd1416) (w 0x24d257ac689110e 0x2b744748af50b82 0x40434e8c870f16 0x230449c4af58aca)) (q (w 0x19442848c18d5e 0x1bdc0a985b50536 0x54e1da8b150e0e 0x19840a988c111d1) (w 0x1e2c273888715ea 0x1594080869d190e 0x16d63378bfa82a7 0x2454474866f18f5))) (q (q (w 0x54c32f84b715ba 0x232a0a9c68911aa 0x2d942c448518d12 0x170c39a88a712d2) (w 0x216c0bf8887022a 0x245433780af020e 0x1e2c15c8a2501c6 0x23a2071c1010212)) (q (w 0xcac19488a70e3e 0xae43408adb01c6 0x1a744438851117e 0x248408081090f16) (w 0x355c49e88d502a6 0x643c540e39ab6 0x355a0a9c015001e 0x38c1828d5b17f6)))) (q (q (q (w 0x170c4534589903a 0x162433888bf065e 0x207446a8d5701c6 0x162625b84e681c7) (w 0x38a42dc6891415 0x267a071c8d501f6 0x2f8c3c548c18f3e 0x2bd6084841b0202)) (q (w 0x184c2e086b71255 0x2bd624c8af48d6f 0x24d25a1c5f91685 0x139a35bc6b715ea) (w 0x1adc46a4af58ca2 0x2d963438c348d6f 0x245425b810914b9 0x40444386a109da))) (q (q (w 0x297649c866d0d0e 0x29742c48c351229 0x24e433686870d3a 0x355e38f879e94bb) (w 0x267c45f8d5b91d2 0x221c52e83230652 0x38c6ae881d0d3a 0xfaa35bc6b711aa)) (q (w 0xdfc3868303043a 0x23a415c85bf172a 0x267c1918329117e 0x87634e8887060a) (w 0x1e2c633872f1229 0x424343821d0202 0x23540718d5d103a 0x10544e545bf8d6e))))) (q (q (q (q (w 0x245235bc66f122a 0x1adc35084ed1942 0x87610e81530d0e 0x1ade0be839d1ab1) (w 0x26fa52ecbe307f9 0x13b448a84b70d06 0x3412460c8c10d42 0x22fc19186a109da)) (q (w 0x1c541a885071182 0x218c3ee89690d82 0x87449c86870cda 0x20742e485cd0b8e) (w 0x15342b1855f02a6 0x23540718d5d0b7e 0xca46ad88a682a7 0x87634e88870656))) (q (q (w 0x2f7408081090f15 0x1a822dfc66f122a 0x1a1c27785bf043a 0x1a1210ec921103a) (w 0x22fc490881d0d0e 0x38c6ae8153043a 0x295426740e391aa 0x13ac05f811482a7)) (q (w 0x16fe23e887c843b 0x1f5c373861717fd 0x22243ad872b12e6 0x1a9433a82b30596) (w 0x205448d45cd8d1e 0x196c0974617924e 0x1a3c637412f8caa 0x192c32b89ae8e2b)))) (q (q (q (w 0x13d637f84f490c7 0x29c1a5814f0271 0x244a09ccc4b02da 0xca461a414f8b82) (w 0x1ac409c81a282db 0x203a09cc5230b36 0x22c21a5c3230616 0x21f61a5880d062e)) (q (w 0x221e19483171191 0x1fa60c9817d0fd1 0x1c34453c55f0271 0x244c2e188a09183) (w 0x24e62e2891891ab 0xc0a4dfc9d307d5 0x336415787290d3a 0x1c340f58b7707d6))) (q (q (w 0x12c5ca82b906fe 0x12e35e8ba1065a 0x3152157c41b09cd 0x1ca625b8c6701ca) (w 0x6d428f87e1089d 0x272c394852f070a 0x1ca6386801710f6 0x1b7458983830059)) (q (w 0x127420585e908e6 0x158c69d402d8e1a 0x1c34016890908e7 0x4045f18790805b) (w 0x3474249841b0212 0xb602588c1005a 0x158c2c481011905 0x1a7425b8c6709c2))))))))) (q (q (q (q (q (q (q (q (w 0x1ca4016870d1182 0x1c2016c8c10096 0x14bc485833307b2 0x2ddc4df404b8e1a) (w 0x123436d85eb0d66 0x1c346a487290096 0x14bc01683331182 0x194224404b8cf6)) (q (w 0x124c20d84350212 0x17a436e448d8202 0x1b6e4848d1d09c3 0x104c08481010f21) (w 0x21ec46086db091a 0x1b3c3c8448d8e1a 0x27840fc81090202 0x21ec485848d07c6))) (q (q (w 0xb402583330e1a 0xafc17d89be805b 0xd3c4e9404b8666 0x97411342fb87d6) (w 0xbec5bb83dd05fe 0x4ec48583330db2 0x12c460874b078a 0x8c131404b8e1a)) (q (w 0x1b2c27383ff03be 0xbfc612865f0b1e 0x1acc4e983eb16ee 0x242c199869d0096) (w 0x40433c81090e1a 0x139c2c984328047 0x7e436783fd07fe 0x8c1f189e107b2)))) (q (q (q (w 0x1c3448581010212 0x732011c3330d3a 0x2254025c32309da 0x1af401189b710d2) (w 0x8e076802d0792 0xf744e983e30f8d 0xbfc19986ce805b 0x242c09d802d07d6)) (q (w 0x202408487c30e1a 0x50c1e489ad0202 0xccc35e802315de 0x7e436740ed9182) (w 0x4ec01680ed13c2 0x4243e1870d1216 0xf244d681011012 0x1af40118aef0286))) (q (q (w 0xaba011c8c10666 0x2f8c200402d8ac6 0x106c01681090202 0x17c2076c69d0926) (w 0x158c602413b874a 0xff454285d2839b 0x5400c800f17b2 0xbee2998748855f)) (q (w 0xbfe38685c5055e 0x3b417f82fb161d 0x8c460870d19a6 0x198c273402381f6) (w 0xf6634a86ee874b 0x272a246c5c31225 0x5400c844f07fa 0x164e25288131212))))) (q (q (q (q (w 0x2bd2055c5630155 0xbfc58746cb8c96 0x229c0e68af9089e 0x2a1452381bb0e1a) (w 0x5400c844f07fa 0x7344538af9001e 0x355217fc70d0376 0x159c08546cf8d2a)) (q (w 0x1bbe34c84e70db7 0x170421984a717b1 0x1bbc3e0870d114e 0xff4224802305fe) (w 0x1bbe38688a7150a 0x1ca633786711171 0x1d2654c80390875 0x1c344538a850dde))) (q (q (w 0x7340d5810a8ddf 0x10023a5c013089e 0x1d2c54286ef0e92 0x1c3445382ff0046) (w 0x108c01c89f88ddf 0x172c12580828e93 0x1dac4fe8745156e 0xc2415987150ece)) (q (w 0x73c1d18b9b0f92 0x1e4442987cb0036 0x1f0c3de878b0f5e 0x15340738749088a) (w 0x165c0d581bd036a 0x14cc6508af9093a 0x21438686ef08a2 0x3c00dc2ff0046)))) (q (q (q (w 0x24085424b8032 0x1b22377c01b0b97 0xff2362c6c50c72 0x34d2364c1090202) (w 0x159411f474986d2 0x13e42a3423f8d2a 0x13e634184db09be 0x248a033c0670fe1)) (q (w 0x2d0a021c71b0086 0x136220ec699083a 0x1e3a3a5c4150a5a 0x1a8213fc27f0502) (w 0x266c26682818c7e 0x1004273478b8f52 0x2f0c3bb47c787fe 0x23061af812c8fc3))) (q (q (w 0xfc44d6c2bf14ad 0x7542de49b7919a 0x1a6421089bf83a2 0x10cc01f8a5c9397) (w 0x113a52ac42101e2 0xa9c62b4a5d8a4a 0x15942d786ce95df 0x2c4e2ee8d2295eb)) (q (w 0x29725a1c0fb0f79 0xc445a14a5d8a6a 0x2e56009800d002e 0xf6228ec45d0a39) (w 0x272c44143d98aca 0x7540e78a2a9737 0x3400b87911743 0xcf45074bc38026)))))) (q (q (q (q (q (w 0x2e6c43485c310ca 0x170c5cd4a0f9012 0x1abc37e8b16984b 0x19e42ee85ac962f) (w 0x3162625c1d5039e 0x2dfc43f4c558a6a 0x3166274899898af 0x5c2e08c010f65)) (q (w 0x2e6c0e78013001a 0xf341cb8a2c98cf 0x8a2637c00d172a 0x73c2e1886500d6) (w 0x1ef4637827b03a2 0x5c3c98b9b01f6 0x31be4048013001a 0x1ddc4b28bef1459))) (q (q (w 0x2e545cd868918de 0x3ec3de82b30f26 0x5c009800d1012 0x1c2469c4bef941e) (w 0x30dc5cd844f114e 0x30a637c537035e 0x31bc62b40c3816a 0xd7c1ae88911056)) (q (w 0x19bc5078c6717de 0x2e6c3448b951786 0x4c00680170f26 0x170c693482b9012) (w 0x19f45e84a0f9056 0x16725cac86906fe 0x2eaa5e1c7070aca 0xc2c271439f873e)))) (q (q (q (w 0x2f462e087c09757 0x2fbe434833b1729 0x2aa63368aa90d41 0x166a62bc1ab15f5) (w 0xcec280459b88c6 0x13a0e7c1cf03a6 0x2ccc441404f8326 0x74e0ea81d10b82)) (q (w 0x113a280c53116b5 0x10ca599c52d0a42 0x1a645e84b5b8952 0x319e34c87c097a3) (w 0x10041ff8bd109cd 0x2d6c3e54c6f83a6 0x31bc2b388530302 0x2d6e0e983ff07fa))) (q (q (w 0x65c0c28a2d180d 0x11242268b5b0446 0x1b3a5adc1d3088a 0x320e0e9840107fe) (w 0x1a2c3c681030f79 0x19bc35085c50b82 0x88c682c3ff09d2 0x113422284491906)) (q (w 0x87c21c4c8383a6 0x1e343e08a2b1362 0xff420185c50b82 0x1a54691c1d307fe) (w 0x320e64187911a4f 0xca41888b43180d 0x1114224844d1906 0xd7c5284c8383a6))))) (q (q (q (q (w 0x1b6c1114d358566 0x1b6e08684ef09ce 0x2b44691866f0f21 0x11241ff844d0db6) (w 0x1ebc0e98401088a 0xb9c5e883291906 0x2b1e2548ac68db7 0x40e3c685c10205)) (q (w 0x40a5e8c66f15a1 0xffc36d87bd0b8a 0x2b1c3c6410383a6 0xf4c14582890f96) (w 0xff41888bbd0eee 0x1ebc5ad81d307fe 0x3ec2bc87bd1906 0x40c6038c8301ea))) (q (q (w 0x74c2268449088a 0x28b2144cc6f0a9a 0x40c6038289073a 0x11242268c830f5e) (w 0x183a081c1d3088a 0xa262de85b704ea 0x1f0236dc68309b1 0x100c30985c10512)) (q (w 0x319c0e9844907fe 0x1e32144c6e30b82 0xffc1fe85c5148e 0x355c3e447cb83a6) (w 0xcac19187bd0f1a 0x11240818b67062e 0x1a540e98445089a 0x1f2c3e182890f5e)))) (q (q (q (w 0x1ebc2b282231a0a 0x113422284490512 0x349c3d7410383a6 0x139c08187910512) (w 0x1a540e9840107fe 0x321a081c2890f5e 0x157c64342898ac6 0x264e0dd89928f97)) (q (w 0xd1c11b83b9071d 0xcbc0ff8224871f 0x291e37f8138844b 0x24062198901135d) (w 0x11940f88027086d 0x10de4d785a504ba 0x100a4d7c4ef187d 0x195c64380f118fa))) (q (q (w 0x2c52327c6630c9e 0x2b1e15c832d007e 0xb264fe89690591 0x3ca5adc5111289) (w 0x1eba633cb37081e 0x1eba637c0ff020a 0x320e20782e51826 0x28c34e80390215)) (q (w 0x2afc016843518de 0x322c2908a850aa6 0x1eba55fc4b7112a 0x1a843cc81090146) (w 0x209455f892909de 0x103c0a880311906 0x32d255fc67f1982 0x14e40f28553027a))))))) (q (q (q (q (q (q (w 0x19c44a288c71a4a 0x103c0a88abf0cda 0x42446e4abf923a 0xb944ed87af0616) (w 0x22ba4edc91d1982 0xc8c19588c703ca 0xc455f89db104a 0x3a4edc91d1982)) (q (w 0x2b9255fc53b0a52 0x2f92572c699084e 0x168c43b4be58d06 0x28c053815890ef) (w 0x320e27e814098df 0x30c25f2c4bb17c9 0x13ac0244c318a62 0x174e21085d2996b))) (q (q (w 0x13dc32784ef1049 0x1364600813d0aa6 0x103c4ed8a2b0cc6 0x154e274891d0cfe) (w 0x297a682c52909b9 0x104c60c843d093a 0x2e463818b9094bf 0x1d4440f827d1389)) (q (w 0x25a41aa8129196a 0x1ec43d4877f0e76 0x15342bb8bcd1096 0x14440cb88bf116a) (w 0x1a8431e86be8253 0x114c2c5878b08b6 0x313a229c5110ce6 0x13ac5b945e78bce)))) (q (q (q (w 0x22d623e84ae8eff 0x22fe542841b001d 0x26c43e48ab31069 0x333c3ef869916d6) (w 0x330c68886790b46 0x344241ac6130fbf 0x2a924d8c613178a 0x2a1627b847d08c6)) (q (w 0x1ea559c5211549 0x23a03dc4470a6a 0xe74524408f84f2 0x3e407887c884f3) (w 0x313e13b824096e7 0x1dda0b7c16f0b39 0x3fc3e34bbd977a 0x240724cb5820a))) (q (q (w 0x30546238aa4999f 0x1f22623c8a715fa 0x313a691c1090202 0xd1c31a863304be) (w 0x18ac14b8610989f 0x29a61528a688c57 0xfaa0bbc57702ed 0x18ac31a49ad935a)) (q (w 0x306e24f8c1a8c57 0x336614b89e119b1 0x298e3bc863d14c5 0x54409e8c8b1565) (w 0x2a92559c4b70cfe 0x285a3a5c67f0e96 0x349e20a85df8bbe 0x2f142108a850865))))) (q (q (q (q (w 0x19402c8b789a73 0x2f244584b798872 0x2f261728101101a 0x8bc2c583050f55) (w 0x3064406862709de 0x2f2422681e701b2 0x2a94294882f031e 0x12ac24f842f0fe2)) (q (w 0x141c05788690916 0x19b469c88bd0d12 0x108c09e8d21118a 0x103c660815116f2) (w 0x40462188b0831f 0x19440687c909de 0x23140c7843d1a86 0x2de4211813d1a42))) (q (q (w 0x225c2078cc102a2 0x34e445e8d110b86 0x23120c7c40f02a2 0x157c3a5442f8266) (w 0x230c68889b115ca 0x12dc0c788bb1566 0x23e243808e831f 0x136a243c4a71a21)) (q (w 0x12543ef44318862 0x8bc0f38b728e97 0x2d1444b82a700d6 0x22c434586a1060a) (w 0x342445947f18fbe 0x3ec45887f10d16 0x348445c84e90e52 0x1fc63a58c151176)))) (q (q (q (w 0x29c4461c1070381 0xc1418b8d371162 0x1f7c31f84ab0d42 0x162c3d4899b099e) (w 0x1fc44068b4f0316 0x1ca445d882f09d2 0x348460a852b1172 0x122c434874b154a)) (q (w 0x8ba3a5c4630a0e 0x29a425782a700ca 0x404084844d03ce 0x118c2a0844b10d2) (w 0x34dc37583050e96 0x1a8440683171162 0x22ec27488c50cda 0xd3a3f8c74b1172))) (q (q (w 0x5a43298241077a 0x168c1a885d70b4a 0x101436186bf0c0a 0x162c3d4878b12d2) (w 0x404425844d02fe 0x22f44588109020e 0x1a24345869f118e 0x20343f8863d0d0e)) (q (w 0x19b4283848b10d2 0x22e445d84e9118a 0x118c2a084fd09f6 0x3d442544fd8e96) (w 0x2314283848b0e46 0x3ec45888bb09d2 0x181645c874b09fa 0x3064311861d0de1)))))) (q (q (q (q (q (w 0x22f468885c3112e 0x1a545fc8b730842 0x150427d84fd150a 0x1814463874b08c6) (w 0x124c4038aa489fb 0x118c27e84870a83 0x1c144fd4487831e 0x16be2d7896289fb)) (q (w 0x2da2302c47f08f6 0x178450b46538732 0x1b0e31186de8d3f 0x231a1f2c4ef07c9) (w 0x1b423a5c6fd15a2 0x2b423c5c70b13c2 0x2dcc406878b1a6e 0x24fc2fd8035118e))) (q (q (w 0x17746358c09120a 0x20d42d888690cf2 0x22e427487290fbe 0x1fc640388bb031e) (w 0x121c4d8cd2f1549 0x1e2c60d86350ba2 0x1774434870b19b2 0x12544d84a698fbe)) (q (w 0x177460d8635090e 0x3ec47a44878fbe 0x22cc394874b1a16 0x11dc45d84e914d2) (w 0x121c0c788b90fbe 0x1a845b98d0a890f 0x225c2e1893e8e97 0x177441a8c190826)))) (q (q (q (w 0x168c45e48f58fbe 0x94644b82510b86 0x10743f8840b1549 0x1f7c41a88bd127e) (w 0x22ec49b88a68fe3 0xe407f87c8927f 0x22fc21d8b4d037e 0x311c29984a710d2)) (q (w 0x24dc49f8ce51766 0x23d453488351176 0x279c35982930552 0x21a433c85dd04a2) (w 0x1d2a128c4870fbe 0x1fc4128868909d2 0x1ca453488b311ea 0x3362128c18f1172))) (q (q (w 0x2b452d44878e16 0x1a5464946b38d2a 0x1c04359474b8e02 0x168c13a85bc8fbf) (w 0x182c30786990842 0x13d62b284f48c17 0x152a307c0631859 0x1a545c3454b8886)) (q (w 0xfbe15583ee8fe3 0x1fc62fe85730fe1 0x13a441ac18f1171 0xcfc5198d1091eb) (w 0x10a6214803f00aa 0x18bc31a87050c21 0x24fe34a8a22926f 0x26c602c841f1a89))))) (q (q (q (q (w 0x14124f3c011199d 0x290a4d1c4d91346 0x1ad45f34a438cda 0xeec1da810a94b7) (w 0xf541cd868c94d3 0xe6e0cb8355138a 0x1bd454382770f75 0x104436442778d5e)) (q (w 0x2c068807a8823 0x168c5b5468d835e 0x8bc30f846a94e3 0xcbc44e80250066) (w 0x1f641e7461f83c6 0xd1c129826e950b 0x139c25f810a84df 0x32a21a3c6950aca))) (q (q (w 0x185c4a04a878322 0x1a6c21282068c2f 0x25042e288ac840f 0x13062608a4e954b) (w 0x293e47183631071 0x7ac2d3825f05c5 0x81c1fe4ab38d02 0x7ac55985ab0066)) (q (w 0x40434082b90b46 0x258634089609567 0x17b25a6c1030f65 0x169c00783770bf2) (w 0xcc5d2841705c6 0x17e634085a307fa 0x40c3d9861d0865 0x17e42d585a503de)))) (q (q (q (w 0x81455982410ebe 0x1a6c2de85b7137e 0x81c08086810572 0x22322fcc4210b46) (w 0x2b444a147b383a6 0x29e625e8a78937f 0x1a040f784170b59 0x1e8c0f58b52882f)) (q (w 0x2042559c68116ee 0x5f441345a18b42 0x32c06e8b4c96a7 0x1fe40c0885696d3) (w 0x1c74060878696f3 0x136429489e68e3b 0x2c3a3c3c4b909be 0x1a7a5c3c5210a5a))) (q (q (w 0x10e234fc67f081e 0x10f25d9c3ff07fa 0x30262048bc9893e 0x2aa127c343049d) (w 0xaf408140ab837a 0xb6c34081ef05be 0x283c5d188828687 0x7560e9888d03aa)) (q (w 0x5c0ea810d14d1 0x2cc444641d58026 0x7544ab4a6983a6 0x165c5b18b3283ab) (w 0x15942538703096e 0x13bc276887f10f6 0x16ba598c1d3111a 0x165c52e85fd0836)))))))) (q (q (q (q (q (q (q (w 0x223438184a70aca 0x31ec438488d83a6 0x1b8c53488830d12 0x21ec337882b1662) (w 0x74c6524a5d9742 0x1e9e33f87a69663 0x29f2599c5f910b1 0xe641b183cd130e)) (q (w 0x74e0e98aa2930f 0x3332551cc4b0f65 0x1c0468c4c1599fe 0x30b62978d1c9833) (w 0x1eca623c52f1a65 0x15845234aef95de 0xb5e59882d68ac3 0x2f0a523c67914d9))) (q (q (w 0x19d43544a6d8376 0x1f2e25e87ca8d53 0x18121cfc68f073d 0xec455946058ae6) (w 0x1a9e33986a69567 0x341a368c70b0da1 0x1a5c11d4bc38cf2 0x164e24d85928477)) (q (w 0x32d203dc00b00f5 0x9bc6274c4b8d32 0x13e192804e989f 0x16ba192c49d0a81) (w 0xda438e45418ae6 0x93e2e3824e8b5f 0xa621b9c70b06e5 0x113c15742998e16)))) (q (q (q (w 0x1c760e88a54855f 0x9fa164c6750591 0x19d435b42338466 0x1ade0328a5e84ff) (w 0x160a0a3c233028d 0x129c5c842338bc2 0x21642e0885c94ab 0xb242eb866a94bf)) (q (w 0x25a420284cb167a 0x58c46242c986be 0x1c3c0dd82448997 0x177e20585de8cd7) (w 0x2cf62bd819b0b31 0x2ebe38186b5175d 0x252263dc3bd168d 0x1b1c6034949877a))) (q (q (w 0x1a5c63d4c93904a 0x178414f858298f7 0x75452e83bc994b 0x32a65308b9094bb) (w 0x1974548826d0b71 0x3c5a6426d8d26 0x201c20582ae996b 0x333630985d3083a)) (q (w 0x315c2b38cef1895 0x1b2c13b4ccf900e 0x2ce266cc5650dfe 0x19d41654bbd977a) (w 0xc0a165c2b30612 0x25e267fc32d16ee 0x16aa4bcc67506d2 0x3e43e24d078826))))) (q (q (q (q (w 0x15946434d0981e2 0x2b643174d198d2a 0x2a4c3bb85d712e6 0x18be33686a5079e) (w 0x6241cc8a850ca5 0x2b660668b10950b 0x166e2b3859b15f5 0x1d8a252c4a51585)) (q (w 0x1d8e0d985370abe 0x2b0a24dc49b0949 0x126c2cc856300f2 0x1e60d985370ec6) (w 0x2b2a24dc53709c1 0x6041ce8b390fb2 0xe2c47388bd063a 0x216424d8351070a))) (q (q (w 0x24cc69f854d0ace 0x1fec29b86a30d5e 0x2b0a24dccdb00f2 0x14dc453849b08e6) (w 0x25945d588bc8937 0xf4c60a877705ae 0x1cf407d88d30622 0xe74384892f0516)) (q (w 0x239c0c086ff1266 0x1e603c87fb0e1a 0x19c448985011179 0x544489428b8cde) (w 0xb5e1948ad109da 0x14dc16b80791035 0x239c37f89330516 0x2b0a03cc49b0e1a)))) (q (q (q (w 0x68453585990926 0x1e629b807910b2 0x1e42b1855f1585 0x305420583f680f3) (w 0x14dc2c882d71036 0x1c2437f89330516 0x1e424d870d11ce 0x206c0d78c5487ef)) (q (w 0x24cc145853705ae 0x126c38688e70dfe 0x16ba03cc3f700f2 0xc1c544428b863a) (w 0x120460842d78566 0x120662a88be87ef 0x126e25c852100e1 0x79464f89d3044d))) (q (q (w 0x219c17444a58672 0xb5416d81f306a2 0xc4442080d703c6 0xba647788db072e) (w 0x259417682b11449 0xb6c1a883cb0eee 0x7bc1cb83110d16 0x236c17488ad050e)) (q (w 0x6e43ff817301f6 0x6ec47781a710be 0x6e606b8125035e 0xac646d831515a1) (w 0x1e9a174c1e7045d 0x2ab415f86b90972 0x1a6c5db81370482 0x177c34f85a31122)))))) (q (q (q (q (q (w 0x10842d18a770cfe 0xac44a241378d32 0x13a433785a31746 0x333449381371236) (w 0x2a9445685c31262 0x17e45f588c48563 0x4dc48d84e90562 0x33344a289270d0e)) (q (w 0x170c49885a31746 0x10da09bc8ad154a 0x19fc2d18b85081e 0x3e407887a48563) (w 0xf2e3378c3a857f 0x70a21bc0d7057d 0x28141f18bcb012e 0x8bc16d842103fa))) (q (q (w 0x6e40f18c2705aa 0x3d407d80f9057e 0x22440358437024a 0x15543c44097867a) (w 0x25e04b81368373 0x10ea15fc1e51911 0x80465642d5883e 0x19c07c8bda886f)) (q (w 0x5fc0bd880d105e 0x31345b9406782e6 0x22dc0208b4c89c3 0x291446640419606) (w 0x19cc28c89868b23 0x104c032843c8d3f 0x1d8e232846a8d73 0x1e263318c1d01e5)))) (q (q (q (w 0x22e427682510995 0x231c08686eb031e 0x3ec40644cb982e 0x4a440644cb8996) (w 0x22ec45980fb064e 0x21a45dc85650476 0x22e460b88970996 0x330c12888c50e52)) (q (w 0x30d2094c18f182e 0x22f4344880d1a16 0x8ee270866f0252 0x343a265c2511189) (w 0x4a445e868901f6 0x8ec45d88f50cde 0x8ee41a81291a22 0x21e15584ab010d))) (q (q (w 0x348c174c06505d1 0x8ec45982a70666 0x4a445e85c3112e 0x10ba094c1291a22) (w 0x22c444b8b4504a2 0x8ee45d88f50252 0x155c539818300cd 0x21f407a884b0746)) (q (w 0x4a4458868b060a 0x22e428886a511ea 0x94446288bb031e 0x944462866d15a2) (w 0x2bc2033c8bb11ea 0x8f4107442f8e0a 0x1c142178a3307d6 0x21a468888f9054e))))) (q (q (q (q (w 0x10a41828067118e 0x23d409983111166 0x4a445888c51176 0x104c3e440678476) (w 0x19c21080f10872 0x4cc18888b30852 0x22c4128806b118a 0x8ec45d88f50252)) (q (w 0x4a463a88b080cf 0x19c43e883511ea 0x1384033c8bb0252 0x10a627285988477) (w 0x22e4217c4ed0265 0x944462818f831e 0x94609488b1062e 0x11b423385d30c55))) (q (q (w 0x94411d880c89c3 0xc942108a048477 0x19c4cf823b1a22 0x2032128c12910fa) (w 0xc94033418f831e 0x296a033c23b1a22 0x1ae466143258896 0x3c411d80f90f92)) (q (w 0x94409488b1031e 0x2082033c4cb00ce 0x284a05cc83f0172 0x328c53941298e12) (w 0x8ee1b986d8831f 0x326a128c48708ed 0x306060837386d2 0x1b1c37b83af14ad)))) (q (q (q (w 0x19a1d7c5690bfa 0x14645aa44878f46 0x132e18b866d09da 0x19a2b4c4a71951) (w 0xa2400a472986fe 0x168c4b042898f96 0x1f263848a188f4f 0x27f4165810f0d41)) (q (w 0xe640918a510ece 0xacc188868b0cda 0x1a2c61a47ff86be 0x20a42f88bb0901b) (w 0x17c64a886e708f2 0x20a634589c70e65 0x19a417c4110871 0x30145ec48358bf2))) (q (q (w 0x15b4192484b9a26 0x21a628884ce90cf 0x2b3206fc0df12e9 0x9cc107487d817e) (w 0x32842398bd8912f 0x14be38688a70a5e 0x322c5ec88630059 0x14bc33f840f0936)) (q (w 0x13b44928919096e 0x2f7c55f452f89de 0x2d3406f87cf0c96 0x37e25b810501fe) (w 0x229c0e6860717b1 0x14be29789f28c0f 0x2792325c46d17b1 0x218e35a856d1442))))))) (q (q (q (q (q (q (w 0x254a458c56d17b1 0x3302459c7150ed2 0x2fc245cc0f90192 0x1a2c60f445b88b6) (w 0x246245ec30b1177 0x208445e88b99172 0x316245ec9410a5e 0x231e18588c58d16)) (q (w 0x3c406489d91699 0x246433d88f581f2 0x14bc45e8821118e 0x12744338bd8917b) (w 0x2494536869515be 0xda428c8a3c91f3 0x3052060c6710182 0x1060208951867e))) (q (q (w 0x22e635280c11171 0x20fc020806b1829 0x250447c89431172 0x6ec17f84210836) (w 0x1b2c47a4041924a 0x20fc4a88b0291eb 0x3c44a188b9169a 0x201c5fc894101f2)) (q (w 0x22e641081bb05fe 0x1a34007849317c5 0x3d407c80f1169a 0x250c35280c1107e) (w 0x1274425468d9282 0xbfc3468adf14da 0x208402088b90376 0x158c47a468d924a)))) (q (q (q (w 0x136c02b80c89097 0x12742968409086a 0x1a3448c884b17b2 0x22f449280411172) (w 0x2d32020c52f1042 0x95407880c981f2 0x19c19d81bb0a5f 0x246461e88208d1b)) (q (w 0x181a45ccbbb1097 0x212a303c37f0e1a 0x19c45c8b4d17ba 0x2462425c0410d1a) (w 0xc5c3458501186a 0x208430389410cda 0x12c468c89429173 0x14642658ac50746))) (q (q (w 0x19b418b84ed0172 0x2e6410883f02ea 0x30540bacd471751 0x12c600880670f66) (w 0x12c464586990511 0x2e448c8683096e 0x4144a0885d1172 0x212c34680670c0e)) (q (w 0x107c21940b98082 0x33c26b8b4d083f 0x16542908bd9166e 0x1c43418c8b12ee) (w 0x2462258c067096e 0x1a2c05c84b10e5e 0x1043468821062e 0x12c668a8ba88173))))) (q (q (q (q (w 0x14ba2cac5a31201 0x2d32303c33b034a 0x19c5ee8bbb020a 0x1a344a689188d1b) (w 0x208427783170d16 0x249402080670c0e 0xcec29746078172 0x321466089188a5f)) (q (w 0x1a36492852f1042 0xe8c4a087db1285 0x1f6e3d988290266 0x1f6c08a80af0d19) (w 0x14bc41084ef062e 0x29da297c9250306 0x305434c84210b46 0x14bc19c868d85ce))) (q (q (w 0x1acc27b864a8a5f 0x260c357874b1702 0x192e3d983c9173a 0x155c31c86e90c75) (w 0xc5c34583e50746 0xce415282be87cb 0x217429787fd0d1a 0x10403380b90c0e)) (q (w 0x1ecc0348ba8857f 0x5d2297c04100ce 0x7041be868113c6 0x12c419c87b3021a) (w 0xafc30380b90f66 0x1a34297804100ce 0x2e62fc8c148083 0x5d63cf8ae70949)))) (q (q (q (w 0x236403387b30172 0x19e432540b98082 0x8144f089bf057f 0x81627787b3166a) (w 0x266c434863f1195 0x6c43fe81950e6a 0x19c405f85af107e 0x6c6277895f1156)) (q (w 0x6c448c84210561 0x208460a82051282 0xb0c492804111b2 0x6c605c895f0ce2) (w 0x27b4102c63f1331 0x3ec0d842b189d2 0x24ba0d8c04111b2 0xccc4658689086e))) (q (q (w 0x20840808d4709de 0x236405c81b101f6 0x1f3a0d8c9250082 0x4245b18b4d18ba) (w 0x2f3a21bc4b70202 0x20fc21b8919017e 0x18f431f89431476 0x250446581630c82)) (q (w 0x13bc191804111b2 0xafa21bc92502fe 0xc8c33889bf070a 0x155c15844a589de) (w 0x12c2297cb9f0963 0x278415f44b18646 0x9d426242bf8f66 0x1ecc48588ab057e)))))) (q (q (w 0x23641da869d1852 0x20fc29784b11286 0xc8c02083c9094a 0x22c447542bf8d7a) (w 0x246465089bf1832 0xc8c2778437057e 0x6c4492804111b2 0x3ec41041b18ce2)) (w 0x2e402088d90362 0x217408388d88173 0x5cc0410172 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2576175535806559587752570792615984),(3,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,9372085523858188288132),(15,4649875534352767478232966197173575029786558470),(17,139103321989303),(21,66800826099900788803485832),(22,135255031431375),(30,13960249479),(32,131954348261431),(33,140203907670151),(35,11274756136),(36,8052809885671217246543739221180441),(37,69824693051417),(38,693273021504043192437245681669),(39,84628054292737532555853841),(51,1474612),(56,14765695186),(60,1139537164662710374),(61,68009641239055924328562821),(63,92369244831784),(65,47522051017484428944849675546907615249),(66,1491011),(67,8892199926227688104071),(68,596749970605233053198351302801),(71,131402243891334),(74,828761849185149061),(75,138550613057660),(76,548888),(77,981899629007347752),(78,7637744768021773295752),(79,7674638256169058181253),(80,15827675737901775355923),(85,1153045213558087825),(86,1148557006153965730),(89,2576175539736011340464119670374431),(92,131956429299824),(94,6678478045741919027240),(96,4612235504314862706717),(97,14647097636781151133702),(98,8264848494286016135264),(100,131951664185476),(109,815235655193903188),(111,131955690823837),(113,876598),(116,954862087519273109),(117,130857387475110),(118,123708951158946),(121,950367285595668612),(126,1008906932516323424),(129,80273342496881),(143,8302034746649542385821),(145,1396185707835744309),(148,1139543212849635536),(150,4685909879624235917343),(151,9113547359708362563741),(152,139102986608788),(153,68725382774839),(155,16912810108),(156,1153060607929073883),(157,115457101795695841719476255),(158,16174981327),(159,96718751334932021088870425),(163,18611342099260499994968268333807779889),(164,2687563784453018435280793486710686878081974424),(167,126458065199188),(168,1802453),(169,56498437090246746967971531993240739860),(173,76171181955672715442585733),(174,7564052382712138514580),(177,69827377692728),(180,129755526832261),(181,77078356160951919358484642),(182,531488533408915481),(183,9445746397715199680671),(186,869295345544536226),(187,77078097883990498928222365),(195,27381252195),(199,2576158202832953021506340379885600),(202,693275741697817789794676277265),(205,725163659088871452),(209,139103322202266),(220,980480551227337207140613373983),(226,69824894476341),(227,1148557009375518910),(228,64876890841141),(229,1153060609002537147),(230,140752589545632),(231,959372835650035865),(233,10939777126),(234,140200686117036),(236,762606125114837128110189740037),(237,1315075283132653572),(244,15099961385),(248,810742502202318980),(251,262474118076930293647676858374),(258,48384082116661),(259,127008761110663),(260,819750800968704134),(261,1035923583082487942),(262,1035927981128999046),(263,1035927981531652230),(265,589388667972923711196955085386996326481961),(266,9372026980360896495785),(270,84628386424211100091547673),(273,1008926177124515936),(274,55315034761450421757214855),(281,1153054010858930349),(282,311992928758686608703401328670),(285,42540427933790804815619321815931297954),(286,1135011022027219100),(287,140204712927422),(288,102266259734690),(290,1153054010859307168),(292,631425591586592153365460287678),(293,76776124611460026378846401),(295,32945590051500394952376348),(296,1139543211976958114),(298,828761847977156741),(304,71635791567149200395419796),(306,1035925232349929606),(308,115457101795695838296924199),(310,77078282337941328869294242),(311,105016045478050),(315,633902378470275654318923940002),(316,2576175539735826751410799204630559),(319,2576175541549805776640902447751193),(320,63777580671032),(322,9408979020802975768738),(324,1108009217485799559),(325,4612082381928203198493),(326,954848893111279748),(330,5192923314532166053416879282987032),(332,9335151512112028197032),(336,9335047910074916995096),(343,1013429776751886448),(344,29319919496377373091422237),(354,9371954918371362455710),(355,11363464596172608667668),(356,1032479774832127383070377943061),(357,93091900066591091609247764),(359,6198808653876867432469),(360,9335137988668292710604),(361,77077913200372033191690400),(362,114363101937799),(363,287221736446443472858439221268),(364,1035927981531652249),(365,846777897163456660),(370,14295441555),(372,101166882300037),(373,93696104730989123407880230),(376,6715317457704702353462),(377,9334921799940239065116),(380,846777897163235461),(381,140754468741325),(383,139103321989273),(384,8781650092015765151889),(402,77380661402831324217852123),(408,100617461899397),(417,6936804533561963102321),(419,77077322927078571567677574),(421,100065759141941),(422,139104396001476),(426,96718677547955176494858271),(438,100616588558366),(440,869298643609600157),(441,11363757329598631878676),(444,1139514621251829917),(455,9408974489714014150812),(461,29231426687488808817556849196952186265974580961305),(463,1720444884026351671),(466,135255165747398),(468,7822284243258397327413),(470,869299742987010207),(471,77380661380305078200049826),(475,14093884489946423025695),(478,1148522920622260386),(479,633902378211998707190869541023),(480,631407152995754114171500994708),(482,77379554359464781218594973),(483,5192928284428498061084938158391454),(485,531473140246126647),(488,130870905739045294737457183),(492,140204713033953),(498,572010482681241625),(503,77380144655278989489971345),(506,140204713058524),(507,77380144799404073908699272),(508,9445818456955887550617),(509,11806208971939372064785),(510,887298196832829572),(511,896305396087570564),(512,950348591616016516),(513,124804368744580),(515,161083554308100),(520,117111210303650),(522,119861063303365),(523,1062973770632175749),(524,633902378470253114877692625053),(526,16175128783),(527,114363102429319),(532,1013430876397691040),(535,562996686424039449),(536,990909030036832393),(544,126454038667288),(546,923326993851793540),(548,932334193106534532),(550,986377388634980484),(551,119860593524899),(553,7708157486396859747357849876365344),(554,1153060609002700976),(557,504463086280081412),(559,9371770240541748092968),(560,1076480171736342663),(565,15839297700),(567,140203236540623),(568,130302598054029),(569,140752589652175),(571,139104395993264),(576,68010268689585749164818589),(579,869298643609600052),(582,126458064961577),(589,15101288661),(598,1148550411231371409),(602,1787978535727161362),(608,74357940935341589365407891),(610,135256037703721),(611,14020097521897922011165),(613,37782068088703107947798553),(617,309521886338924824917369618461),(618,35062427820024499074736153),(621,120960574849172),(624,5192925804920867263734602842874049),(625,11437512784544570728501),(634,9408979020254428274894),(636,623989487504961895271482228884),(638,9408965510005369061569),(639,1148557008704381135),(640,123709353795741),(641,2393557084698699248605933808640026),(651,126035128930331057606770765),(654,2211045119104011747347490360803356),(655,1153060606586691772),(672,1153061708312993990),(674,9335151496718194344093),(677,1144037465621373086),(679,122408425186410819356295234),(680,106389051208818866430148639),(681,1144046804959764569),(686,311992929939422357805041467422),(688,140204712927451),(692,9408924972110761697442),(693,633897843965317323446612262942),(702,9408965508355497197735),(703,38388006895667805359087654),(704,117112082505881),(705,1153054011597529264),(708,135254830129350),(710,4612122914324849532953),(712,609138741132487128346504085672),(713,9335065931073985847380),(714,9298258023415591518404),(717,1153045213423599775),(720,864783497632882712),(724,16577495204),(727,4612082381927599218717),(730,56630755106872),(733,314474553264218049226603929629),(735,8228180210862131421317),(741,819742003801768069),(742,21104030014080092151882122247295901716),(743,8302030241949530955840),(744,1153054009650970799),(745,132506655137988),(746,959382182505652377),(749,1639371844329504812),(751,134156593717453),(754,9445872508950931800237),(755,1153054009516753069),(758,1135039063399170220),(760,34894767858756870447681650797276955995298635137068),(762,2271904730338006202848682145497134),(764,15503646901),(768,94000955637065344941948960),(770,140754602827983),(773,139654084813006),(774,1080995317645164718),(775,950348592085876873),(776,1144045712428351662),(779,9297771570876174303316),(780,995408230879887496),(783,8892407104456407457925),(789,633902075796053849198806286529),(791,328066765209693651387346689078954278977568),(804,130568490055422470280331314),(807,124809469665433),(809,14093884496544365289527),(821,1085491220154163353),(834,64877696032793),(847,314474552046588804282506936349),(851,1711436585126027349),(852,1711436585125765173),(853,64079746868077093224218708),(854,9002970490153370960005),(859,9298240000767590473861),(860,13960028293),(861,846777897163571348),(865,636377653975247134263221035196),(866,1711436585126035516),(867,1153061708514320560),(868,108314177585284),(869,16443490502),(871,140202833756358),(872,1139543209829433506),(877,990909030104334517),(878,1153060608667254972),(880,1387138925356941332),(882,105557411676190),(885,98967322034233),(886,1589840494832894014),(887,628950012816967932907598577810),(891,1153061708313116862),(892,12819169447),(906,11437553313092724842521),(909,140203907670214),(910,127007553020057),(911,74356059200793093166407842),(912,21103847425351937794003856275733348372),(913,314474552489432276835339001887),(914,1032479775975929095683020595220),(915,309512818362206001126114238484),(916,139101174472756),(917,3547445),(918,2990417),(919,64876890751001),(920,1769972931565568044),(923,3449113),(924,3514649),(925,3547417),(926,17047535735),(927,3514653),(928,3547421),(929,7822122094977765023765),(930,3514655),(931,3252517),(932,11363757329598631878681),(933,9408979025751449280674),(934,869294244623491205),(935,14499618272979467206722),(936,1783483730447679532),(937,14942340130748496445506),(938,1819512527466643500),(939,1842030525603495980),(942,84931318742799567664070676),(943,9076897086833690108082),(945,114912724025508),(946,2393485284176568275008929151631392),(948,3137847),(950,3547447),(951,64876890726425),(953,9408947493957323702462),(954,139104395755684),(959,106390084249001693230137369),(960,9482765964655509372982),(961,954848886466486293),(962,126035018231867610875183154),(963,73752555629771149290963079),(964,7859263342685864657033),(965,1139543209829318818),(966,756685010740740136),(967,277330608654923736974124138512),(968,954843394345042004),(969,864771401797632064),(970,126034796753829742013726740),(971,37782326460230225082359833),(972,17047142519),(975,103366375415977),(976,139648245465214),(977,869298644079460514),(978,1134987379439861884),(979,132506654777517),(981,13023797663594625310740),(982,3514721),(983,1143994578694602878),(985,1966243),(986,33853944816841031409844268),(989,9445881522749001547998),(990,819735405523927094),(991,711654512695975969),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,9076797972452616487044),(996,9335137992517187403981),(997,135255031505031),(998,77380144857966262831538351),(999,120960574529669),(1000,9445872477612233072813),(1001,1098999269653364869),(1002,11437512784544503603225),(1004,3137857),(1007,1148557007093506210),(1008,11843381719552337100862),(1011,114852565098911131373150253),(1012,711647910324084761),(1013,4685765761687045447728),(1014,1085494518890045575),(1015,227807566732794260517040627732),(1016,140204713058511),(1018,14295892104),(1023,4686035980413466746905),(1027,15503991003),(1030,522464289777704985),(1033,1013429776952729733),(1034,132506252386440),(1039,14610298723676822274079),(1044,1265559877963939895),(1045,12886237208),(1047,959375584563314824),(1050,15503646772),(1051,5756068777312087449624),(1058,9335088446319585181724),(1064,56630754844697),(1065,711649014467035166),(1069,56630754943029),(1073,77077138554222772764254340),(1075,9445881518900308132059),(1076,841837009926003066741801500692),(1077,292173496529780003264486694941),(1079,93090424349583742737989661),(1081,132506251755653),(1082,828762948898160788),(1083,127006882062502),(1084,871547570167862407739535269919),(1086,309514329519480519412582621209),(1088,7121289988698641997972),(1090,609136019684333933426464112808),(1091,105565330546713),(1092,314471831225602389870454898708),(1093,130857387352233),(1094,140202833371293),(1095,1139540463197888669),(1097,1148557009375445188),(1099,1035932929870848134),(1102,100617462030484),(1103,139104395894932),(1107,140754468741339),(1108,100065759207481),(1113,38388006882151508784439321),(1114,8855446084306689687696),(1115,828750302635253896),(1117,563003285439971383),(1119,119860459266210),(1120,4686035998006323879967),(1121,8264965592274844188816),(1122,436895896857665589),(1123,53332018651189),(1125,64877092053017),(1126,609136019573626447386241253544),(1130,126458065649748),(1131,1157564208629153856),(1136,7859069664260307075112),(1141,1148557008100139191),(1147,531488533610045465),(1150,9371765731442414837814),(1151,129755728085129),(1152,9298258023415255974084),(1153,9445818456959444811983),(1154,17114734823),(1155,9445872506201683009693),(1156,981901280825409620),(1157,77380587377132908953485472),(1159,12544348973408136634435),(1163,1107989974287311011),(1169,140203907670182),(1174,9445881521098123124919),(1179,596758434045349691514223460526),(1180,131955623100457),(1181,9335070422577039343748),(1183,9408924967160811716770),(1187,96716463916146683877253149),(1188,631423775873361286408464285858),(1189,131956831862838),(1190,64877092315192),(1191,6936804533563372576901),(1194,6383316631413488566420),(1195,1148524020670759074),(1196,77378373727307818400473245),(1197,21103847432788343848839105142306635796),(1198,73751743860435318383739014),(1199,11274756149),(1201,140201827098822),(1202,3383607),(1203,14093884498192760234015),(1204,3416445),(1205,2535603292888472296343975930331168),(1206,2535603292888878138225496202870816),(1207,21103847425351937720198863931708792852),(1208,126456722620457),(1209,3383679),(1212,93091900048575593386844185),(1213,851279847053607069),(1214,1067469668241768532),(1215,833265447134036008),(1216,1153061707440685264),(1218,1148541613326737591),(1219,2576175539735826751408600114397213),(1220,2535603292888877971571416651677716),(1221,869283245211238424),(1222,9003074081739215569064),(1223,1148557007965921461),(1224,2576168112700718175857000131002400),(1225,9408852909568585900185),(1226,9408979015304142626978),(1227,2548021),(1228,64877092077621),(1229,3416405),(1230,2352999702804366491168061698342932),(1231,15100870713),(1232,1144046262788145329),(1233,340322912878049595222002457726033773895814),(1234,833201119059836952),(1235,2287643992259098345492),(1236,84628386437726846977253396),(1237,1711437685778645084),(1238,5192893603971444587754762314080418),(1239,12987016787981905371153),(1240,959381083732123783),(1241,8338612924538794868760),(1242,279803768724218858952743911441),(1243,2854830263308628770696336384751953213998252192),(1244,1139543211976663193),(1245,3514709),(1246,833265441161150488),(1247,9372026917134212464696),(1248,14093884498194169970750),(1249,77380661434362020106969276),(1250,96717644530288698027540505),(1252,11437377678205419708454),(1253,1892515),(1254,9297843613625530097688),(1255,132506252263560),(1256,2629943),(1258,2576175539735826751410799204818976),(1259,117111746961556),(1261,139649050722388),(1262,8523251547150365376678),(1263,11806488200064943972400),(1264,1139516821281816738),(1265,9002857885867424587923),(1266,109412279795844),(1267,810733705035423879),(1268,12544200349672429617172),(1269,77380661164109754017243289),(1271,53330005368857),(1272,1139514621721690274),(1273,5906030645),(1274,1098995421161300116),(1275,633902378027517747959585759394),(1276,13758939272),(1277,9445881521099398504670),(1278,3416373),(1279,9445872508950931939516),(1280,9445872508949925167261),(1281,129359674799147903906914324),(1283,117111746961555),(1284,1071983718196240553),(1285,64877092151349),(1286,725165861937872960),(1287,10939588632),(1288,623995532539951397781544075412),(1290,139104396099809),(1291,134156258173124),(1293,1153060609002946736),(1294,1144045712428294318),(1295,8892402623948336406704),(1297,77078097884006443927306402),(1298,828761849185075333),(1299,1391677160204722229),(1300,279253417023799316),(1301,15168348324),(1302,10268737566),(1303,703187724824897537175839735820),(1304,127007552766087),(1305,8892199939422498898056),(1306,2393485284176568275008929151582233),(1307,3121461),(1308,1013430876397371551),(1309,309521885637763895933809172505),(1310,11400650854583918886972),(1311,1139546508364259497),(1312,21104030021515892747557267085877198886),(1313,1711437685778645052),(1314,9076874545743393079471),(1315,16980394189),(1316,2576175539735826751411898984890400),(1317,6789122481387425824901),(1318,139103388934308),(1319,7822284264151601283133),(1320,292173496603584994507925897248),(1321,2535603292888287675761057946026020),(1322,1148550411634614448),(1323,1085473625552068770),(1324,711652310518341665),(1326,140200551833772),(1327,131956831666206),(1328,9408924972108614082722),(1329,11843372710703680684092),(1330,2535603292888472287334577115463712),(1331,93091568025198314727579684),(1332,15503483006),(1333,139102919057565),(1334,1148541613997826201),(1335,76473634987712128386293907),(1336,139103724478633),(1337,2576168112700238546999185020272672),(1338,15168086149),(1339,9076838540037124964520),(1340,9335160520960953245874),(1341,102762273731957281459183645),(1342,14020097521899197399100),(1343,314474552489270129104798400543),(1344,633898145016018457555637633181),(1345,77078355922229802355146912),(1346,2576168110281206163007028504797209),(1347,309521886338924840862033125405),(1348,2352920464969264934159934936055828),(1349,38388006895680449608409117),(1350,20771662175342365051649850821608644640),(1351,1153054011731607725),(1352,1148555905367113890),(1353,2535603292888877994092713793224736),(1354,77078356138405333248000157),(1355,810733700538114069),(1356,123709689569415),(1357,4949467541759335415035345249148948),(1358,102763233088753752615854100),(1359,7708157486397560741648699153154068),(1360,9002857885867559002276),(1361,16980148387),(1363,981897982156128310),(1364,37782916774056632907137044),(1365,134154714382484),(1366,1135026966690889852),(1367,14020088509750529646652),(1368,126035128817741066922393660),(1369,869299743725363362),(1370,217895582867795194648943861780),(1371,93090424309049696622772249),(1372,124259109470341),(1373,11437553313642614931487),(1374,864776896871931929),(1375,995412629462950021),(1376,2793753),(1378,2352987321590326626488792972992532),(1379,1148524020133961863),(1380,9445881522749001547966),(1383,93696104744499372399837215),(1384,69826773712952),(1385,14020088513050473570349),(1386,1153054011731583152),(1387,6715317487940734992405),(1388,1098999269652930707),(1389,9002857885867424759941),(1390,1148555359034024119),(1391,1157565304919687264),(1392,8523251547150365376687),(1393,72846082535910472508784797),(1394,127008694223055),(1396,62871448287302216013889668),(1397,138554573111420),(1398,5192920848324896149781944565596316),(1399,106115221495971),(1401,73751264213560904599675013),(1402,1153061708313141446),(1403,132504305901737),(1404,1153060607928934560),(1406,1153054010859184288),(1407,1153045214363123869),(1408,131953610522678),(1409,828750302903738501),(1410,9335047910077265846336),(1411,9445881516150320775343),(1412,126454038077464),(1413,63777580449847),(1414,16913170549),(1415,981897982156013608),(1417,139104396042404),(1418,9408708773487305965734),(1419,140204713058492),(1420,105565330546729),(1421,846777897163456533),(1422,1108012517093875847),(1423,2535603292888878115704199061323844),(1424,1022420481855627428),(1425,140203236073607),(1426,5829873772402676318229),(1427,1022418282630906004),(1428,117111143178393),(1429,6715299436706505596949),(1430,1153054011731746992),(1431,59243416400319521383055493),(1432,2072739),(1433,824258248215150622),(1434,1892518),(1435,14295908500),(1436,96718751334932021088878623),(1437,134156593676493),(1438,68010268698597895616839708),(1439,96718234826097957221507104),(1440,9445881518900173586611),(1441,689131016330182710),(1443,633902378211998707192077582498),(1444,14905446628856040955950),(1445,9298194926832661831741),(1446,131951194325124),(1447,810733705034899477),(1448,1153061709319749822),(1449,5829873724570430832665),(1451,77380587498728999716487330),(1452,140204712665247),(1453,9372080965826292457557),(1454,1085468676608802961),(1455,1004416529646256264),(1456,702645111263600673),(1457,17114480847),(1458,572020930055176217),(1459,981897982156210240),(1460,1080963426908545158),(1461,139103388934313),(1462,58337607596435821894566047),(1463,1153060607996166317),(1464,6678405983748827086872),(1466,1711506404651393084),(1467,869299743725289634),(1468,8264852992934283845665),(1469,14020088509750529458235),(1470,1148555359906676926),(1471,531488534214385720),(1473,15503966418),(1475,8302030245798761267240),(1476,1148557009375445182),(1477,77077913330981370322133154),(1478,14020088509750529499195),(1479,1153061709319430303),(1480,9408924972110761820336),(1481,9445881522748330090677),(1482,1139516820946182196),(1483,9482446177196128600118),(1484,711647912471830561),(1485,1335398),(1487,1157494381789184064),(1488,1745059),(1489,140203907670242),(1490,108312969494662),(1491,1148550411634393254),(1492,869294245227544712),(1493,1396180759832092725),(1494,9076883578784056729766),(1495,1148550411634614491),(1496,277331515939624790701357154348),(1497,729663413110751364),(1498,9445872497402972487837),(1502,314465182133594509959883915295),(1503,58337681405931764137042065),(1504,959372835784401053),(1505,9335137995813507465384),(1506,15503966421),(1507,15503851656),(1508,132504910069896),(1509,55617266207344130883035289),(1510,106390084249006641368006681),(1511,309514329408786541970809102356),(1512,69824894640184),(1513,9297978721614351212598),(1514,959366236432547868),(1515,9002880403865561489436),(1516,1080983771162443888),(1518,14295670917),(1520,74357461319984127709347974),(1521,13960265861),(1522,117111143178387),(1523,633902378359595187678180262094),(1524,9445872500154972758173),(1526,114362498449543),(1527,1139516819536814132),(1528,4132561606656395673604),(1529,7674638256168252850309),(1530,96716463925153882997776413),(1531,15973802150),(1532,17114554566),(1533,63778587344952),(1534,93091568025198314727579668),(1535,14020088513050138124341),(1536,16174915748),(1537,119859250970779),(1539,981897982155882520),(1540,132505447014536),(1541,756688859031437352),(1542,8265145769249046364316),(1543,756692158841389096),(1544,132506252247176),(1545,13154590855),(1546,16108011688),(1547,15503646889),(1548,1148557007093506231),(1549,140753663271088),(1551,563014831117606968),(1552,7859200276895636701224),(1553,1035927981732978822),(1554,1335337),(1557,109412682178600),(1558,1139534415615606868),(1559,14093884498192558989367),(1560,123709353599124),(1561,7859128219301800099880),(1562,531488533408841753),(1563,123709823770784),(1564,46733002727449),(1565,531488533610242103),(1567,106389641527147773028409361),(1568,824251099779203112),(1569,68725382766617),(1570,1148557007496159389),(1571,1139532216055480416),(1572,1153054010859307228),(1573,1040453570586206340),(1574,132506251894917),(1575,9445818447611515347106),(1576,68010231796101449700802584),(1577,5756068766866458976280),(1579,1153045213625196703),(1580,531478088048377909),(1581,531478088048451637),(1583,64877696294968),(1584,63777580523575),(1585,531488534214148121),(1586,6715317451105015078933),(1587,959365687951917188),(1588,51181200588545263619611380445050208260),(1589,1949927),(1590,9445881516150522241214),(1591,846764701413171340),(1592,123708817047688),(1593,134155922342052),(1594,48384216334391),(1595,1139543211977179300),(1596,762606126184779812882075762717),(1597,77380661380303427321823394),(1598,1098995421160874117),(1599,77078356151939224357576866),(1600,9445872506202622533789),(1601,995397782834733202),(1602,53332018651161),(1603,135254830104711),(1605,1099002018432434381),(1606,114362363879559),(1607,65894242622850078675615876),(1608,139104396001444),(1609,633898145938445729384700559384),(1610,42540285907390561996526975170991505576),(1611,9445872510600199495868),(1612,762606125446892033885715275796),(1613,1387141674270367764),(1614,132505044287624),(1616,16980287693),(1618,1153054010858905769),(1619,131951864651804),(1621,13288808581),(1623,132505782591621),(1624,139654083887145),(1625,1013431976714281105),(1626,8855419053362740609158),(1627,846777897163571333),(1628,77077544414110445611589794),(1629,522474187529920537),(1630,77380624486822979638263982),(1631,131952670867480),(1632,1745044),(1634,756669616369631272),(1635,106114214813849),(1636,106114214813720),(1637,134155586797677),(1638,16175128801),(1639,9445773420961224474783),(1640,50478740777295149074391069),(1641,16979919011),(1642,756669614490558504),(1643,5192923329041194566371423450169506),(1644,77078356160943125077475490),(1645,1153060609606656157),(1646,531488533610160169),(1647,9039904516195933970589),(1648,1153054011597119655),(1649,9445818463005819134127),(1650,9445872500151751557277),(1651,8264843959344669401113),(1652,9335151509363181977757),(1653,633902378470275652120437309614),(1654,15347983837391013478448),(1655,123709689569413),(1656,93090424349583742872231965),(1657,734172511369601045),(1658,8486204891529061244949),(1659,8486204919017993052181),(1660,126458870366249),(1661,126458870956128),(1662,126455112728600),(1663,609124836751527081486377599138),(1664,131956428505129),(1665,139653413142654),(1666,9002997513400737833108),(1667,134155586535557),(1668,123155571048544),(1670,9372026980361433440425),(1675,9335047913926496157736),(1677,124259579633797),(1679,633901772974222057192153088024),(1682,139102919499972),(1683,73753367367587282646843597),(1684,1085473624411127961),(1685,77380144655278989490167977),(1686,1153060609002856636),(1688,132505044304008),(1690,309520675531379683834590568480),(1694,810733705035423876),(1696,131956831289385),(1701,131951596724248),(1702,131956831617048),(1703,131956831649820),(1704,131956831944768),(1705,932353987671367816),(1707,9076667379610643931298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c33f8c8b17b1 0x6c634e84b7005a 0x35042108985137d 0x13b401189410cda) (w 0x2d320d8c1b11232 0x236215fc1090202 0xccc35b41b18362 0x6c445582bf0046)) (q (w 0x1ecc0ba41b191b2 0x6c44cf832300ce 0x236405c80fb1042 0xa9c17440418082) (w 0x10de182899f0363 0x31ea0d8c3330361 0xd24466449b8aca 0x32521a4c23d0722))) (q (q (w 0x13945f14391935a 0x1c3c1f18582894b 0x14be2108be28963 0x129c07686110c65) (w 0x11cc2c485488c0f 0x110c22585898ac6 0x122231dc611143a 0x2472244c41b0ac6)) (q (w 0x18c2325c82509da 0xec41eb825f0c76 0x129c387802316ee 0xf8c4db43d78d3a) (w 0x12c41f843e3852e 0x1c3c1eb83e30e1e 0x16421ebcae30d3a 0x159456e86f70cc2)))) (q (q (q (w 0x21d21f1c69d076a 0xd240f78873004a 0x8c1c883d704be 0xf8c0068ae30d3a) (w 0x1c3c0d884a70a5e 0xec452b86068693 0x1c3c1f183490756 0x129c29781b1001a)) (q (w 0x200c27688388693 0x208c276891a8723 0x167c29a800e87af 0x1c3c0da8aff15fa) (w 0x12c62eb8aa887c7 0x4dc46a8583169e 0x33f2303c70f0046 0x148430388d509da))) (q (q (w 0x1c3c2838c1b001e 0x14bc1f181b1086e 0x306c00741b1894e 0xcd40d88c490abe) (w 0x6c61a4870f065a 0x110c225841b0b11 0xf9c252859c886f 0xf8c21b83490362)) (q (w 0x8c387869d094e 0x19c54b87428363 0xf8e15185e68693 0xf9e2ce84f70b3d) (w 0x1f020d8c1b10081 0xffc21944a58b86 0xfac11e86108a5f 0x305c6528b770936))))) (q (q (q (q (w 0xf1459680ed1aae 0x8c19982a715de 0x14ba1e2c69d0e1e 0x14be08481010d92) (w 0xf142978c2510c9 0x6c60d88041094e 0xb1a1e2c33315dd 0x9361b38a43049a)) (q (w 0x28ea163c4ef02c5 0xc8c34286410c7a 0x58415381488b13 0x1dc419583a7008e) (w 0xe4c135873102c6 0xd441b583590bae 0x25b453985ef0b92 0x1a1c1e4899112d6))) (q (q (w 0x1a9433684ef021a 0x5d20a4c18b0286 0x1cb42ed4359878a 0x117a1b5c4570922) (w 0x5241ac83a791ee 0xcb40d882e70082 0x13bc34386e300ce 0x1b8c1d341498cda)) (q (w 0xe9e33684ef0d0e 0xdf44a7810110a5 0x41c19688270212 0x2db21d3c557074e) (w 0x93a22bc37d033e 0x26444b68a7304d6 0x93e352817f0166 0x2cca135c35900cd)))) (q (q (q (w 0xd6603388490b86 0xa5c52b812f1109 0x4be1d9837d08ae 0x4bc41e85c31059) (w 0xcb42fc868117ae 0x93c135835900ce 0x1041e48149074e 0x19b4277868700ce)) (q (w 0x17e43cf88d4825f 0x13720a4cbc106fa 0x1a0c25b810917aa 0x52441c85070a2a) (w 0x19c09785110a2a 0x22440ba8136825f 0x208a097c067025e 0x5d467e4149812e))) (q (q (w 0x3ec03388090bf2 0x2b8467d412f825e 0xae4196871f0f46 0x4043e28cb710fe) (w 0xcb45bb8cff007e 0x1aea127c87f0572 0x9ae15c832d0146 0x1f1401f8ab30605)) (q (w 0x32dc43f82b9065a 0xcb4127837b04d6 0x5d467d424f8572 0x93c34d806710fe) (w 0x4be0d8812f00ce 0xfac6958a6104c9 0x7042558632849f 0xb4c5c5817101f6)))))) (q (q (q (q (q (w 0x295c1be832d0e0a 0x7443d1827506de 0x2ddc57081f91a06 0xae419681d10f46) (w 0x1a7467f417186f6 0xdec0b88b15112a 0x340a0b8c2b9065a 0x5d62fc889502ea)) (q (w 0x2b1c58a8917049d 0x5d434b83b50e0a 0x6c4020812f02e2 0x4be03382b9065a) (w 0x2e540b8c37f0da1 0x104033832d025e 0x5d61d8878a825f 0x93e27784e9102d))) (q (q (w 0x334a0bac1750081 0x5d60ba8265878a 0x232a135c0250891 0x1b44020436f8d0e) (w 0xb0c1a48ab486ff 0xd243df8cfa8693 0x13b4488434992be 0x33f41a484ef074f)) (q (w 0x3c3ba852703ae 0x42408084030826 0x12ac2c88335020e 0x18d431686570cca) (w 0x306c2e88299131a 0x6c433c85dd1786 0x5d4385812f0586 0xa5c1c2838306a2)))) (q (q (q (w 0x5d6020837f13c2 0x7e46948b5d1185 0x27840ba83331216 0x1c2c0d8837f070a) (w 0x9820bac2650082 0x97e4aa85a704be 0x2402130c4c10031 0x9962d184210826)) (q (w 0x20844a0858d1231 0xd262b38be88533 0x3a1bfcc8302b1 0xfda1c1c5350a4a) (w 0x5f44b74385894e 0xf9c628859e878b 0x20e406e86aa87ef 0xaf406782e288af))) (q (q (w 0x17c02987ae88bf 0x3ac230843a80a7 0xe642e644918872 0xacc18682128983) (w 0x1edc11885da8427 0x117423c87530bea 0x2ffc61786e709e6 0x1f5c3f18a7d16ea)) (q (w 0x21434786a50426 0x84e33a835f05ce 0x84a118c4b91a09 0x2c7451842138732) (w 0x84e35e821288f3 0x10e2279ccef17c5 0x323a2c8c425163a 0xfc24845c9801e))))) (q (q (q (q (w 0x5465a44918072 0xe9453b45cd8032 0x17463b48652874b 0x179e30185730f75) (w 0x16122e4c0150b91 0x14fc2e645f58dda 0xd4c54445f98a56 0x149c29c85cc8c0f)) (q (w 0x164c616859e8c63 0x166a0dec1bd0156 0x2fe42e645938356 0x98616082608c77) (w 0xff2160c8b310ad 0x13643e98505014a 0x1a942e88122814b 0x1a3624e85cc8ba3))) (q (q (w 0x1aae27587ab0efd 0x34d2260c35f0981 0x28dc16546b3872e 0x2dc1b486750d82) (w 0x13d4302816e8d77 0x11fc576416f8aca 0xc945f386f10886 0x1b9e1878a848d93)) (q (w 0x1a94549839911f9 0xacc1cc8a888dd3 0x173454c82d48ddb 0x330460988e085ab) (w 0x4cc27488a1081e 0x14f43e7471f808e 0x5a612b81688e5b 0x1372192c6950649)))) (q (q (q (w 0x1ac4293867b1346 0x1d4e2748ad08e87 0x2f9a3b8c37d00cd 0x19443268b630aca) (w 0x144c17986dc8ca3 0x190c4c842f38a0e 0x258c24187ba8c87 0x10523c5c6950ae6)) (q (w 0x345c13b84d90ada 0x19ec34a84b70f16 0x323220ac8650e02 0x284426c88e108c6) (w 0x202c33f8409096e 0x15b4587813309de 0x22b40a1857b008e 0x238466047a3915e))) (q (q (w 0x1eae25b8695190e 0x1a0c61989f509f1 0x16243d5880a89f3 0x50c2bd84f900ce) (w 0x1a5425b8c87115a 0x202c0788c2089f3 0x1a5425b8c870b12 0x7ac22f47b7915a)) (q (w 0xdec4ae897f0216 0x13ec37a89570776 0x19c6198a1109ba 0x219427c867f0f6e) (w 0x50c173857b0792 0x12dc34a8c87082a 0x12dc61584e68777 0xeec38288ab0d2a))))))) (q (q (q (q (q (q (w 0x2d8c45784150f46 0x4ca1ddc8af096e 0x1d2a20ac4e9008e 0x2e4c4c7846d181a) (w 0x1abc380857b10ca 0x117c462806688bf 0xeec4508415115a 0xeee0a188af008e)) (q (w 0x2284274868b19a9 0x5444504415988a 0x11c35084e908bf 0x22b43368cc489bb) (w 0x202c3d588a089f3 0x1a2c27c84ef09d2 0x275a27cc82d082a 0x35627488a101aa))) (q (q (w 0x19b434580470d42 0x13ee5878415115a 0x15b427d8c631015 0x1a2c02384f90ae6) (w 0x20b420a88ad0cda 0xbca1ddc8af0776 0x2c3c65088a10bd2 0x306447587010ada)) (q (w 0x4243e78c4085e7 0x144441688a1082b 0x141c17988ad0a2a 0x42462042f39132) (w 0x2fc1408ac489f3 0xa060bf84e90cda 0xdf405e832d0685 0xa0205ec067025e)))) (q (q (q (w 0x3ec4054281808e 0xdb21bec899065b 0x2405e837d0502 0x226420a88a109f2) (w 0x2b1c05e436d85e6 0x2c3a05ec28100ce 0x12dc29d852916c6 0x21241be80bd1142)) (q (w 0xbcc44c836d020e 0x15b466d8b0e817b 0x1c043578c1911d6 0x2f644c80bd115a) (w 0x22845c982b100cd 0x1c04023853908da 0x2282140cb591092 0x263c03382b11942))) (q (q (w 0x15b44248b0f0502 0x30644758b590a9a 0x186c3554281808e 0x13bc02382cf1552) (w 0x62c196436d9016 0x2b1c5ee878c8317 0x20b42c480670202 0x22841b6812e86fb)) (q (w 0x22b4086858906fa 0xcb4416818b0502 0x2f61798899017a 0x137a0c5cadb00cd) (w 0x2f2140c64d0cbe 0xe9205ec8af0776 0x1a5460a8421130a 0x228c30988af0aca))))) (q (q (q (q (w 0x178449b42f3817a 0x24fc11b82a3075e 0x129c43285690aca 0x22bc38382f31156) (w 0x19a05ec0bd1146 0x138458742379636 0x129c37183e70b3e 0x1c2179c0bd0e1e)) (q (w 0x22b2196c4b7170e 0xcb445084cb04a2 0x315c42483a310ca 0x226405e870f094e) (w 0x202c0b986130362 0xbcc0da882d0376 0x10ec01c806c85e7 0x2ac20d81bb17c6))) (q (q (w 0x1c3c25382f315fa 0xcb6167811485e7 0xcb21b6cbd11141 0xdb2196c80b008e) (w 0x13bc05e8047027a 0xdb617988a31016 0x106c07c8be31815 0x5421b6c49506da)) (q (w 0xebe450837d8a0e 0x103c3278ccb1355 0x259c3ee89690cfe 0x202c16280fb1132) (w 0x117c68b88ad058e 0xdb43718047075e 0x2f417988a302c2 0x19bc3a942c79142)))) (q (q (q (w 0x228c02382c7075f 0x19a163c0bd05e6 0x1d3460743bb937a 0xeba0d2c1a500ce) (w 0xbcc451845f808e 0x11c0b144cb817a 0x41405244df817a 0x4c458786b10ade)) (q (w 0x345c33d84b71942 0x2964508865115a 0x19b405e868709b9 0xdb41638849014a) (w 0x4c626582f31146 0x23841b980f71131 0x1f5c3958cc1015e 0x202c0d280bd098e))) (q (q (w 0x212405284df09de 0xbcc451836d058e 0x2c3a0d2c4cb1142 0x69441680d50a52) (w 0x137c277880b0262 0x212426588a1014a 0xbcc451836d058e 0x1f544cb8748814b)) (q (w 0x1a6421083a481ab 0x3054635860b090a 0x4c605e86e3014a 0x11fc0988be3057d) (w 0x30542108c6b0c16 0x29605e80a50dc6 0x1e32098c80709e5 0x12dc4fa86ad0146)))))) (q (q (q (q (q (w 0x136401c8618834b 0x2d8c5878409034a 0x2a6445142c7896e 0x2264405843507ca) (w 0x42407c80391092 0x2d7c58742f3820a 0xbcc3c681a5004a 0x12dc2738aab0146)) (q (w 0x69426b8cc0834b 0x12dc273867f09ee 0x30520d2c8af02a2 0x69630981a50d32) (w 0x19fc0d28bf9058d 0x13bc38f880a834b 0x345c45188ad0266 0x22aa163c047170e))) (q (q (w 0x69620d813d034a 0x302a163c151058e 0x202c45180f9189a 0x1a8460a84ed09d2) (w 0x11c16388a10cde 0x140403342c78d1e 0x386070806685e7 0x1bca1b6c67517f9)) (q (w 0xefa1b9c5ff0f9a 0x19d439243a58aee 0x34e0698066877f 0x19a242c35f0e4d) (w 0x191454442bd857a 0x19d41ae84d30322 0x134e33f8d268997 0x137605e86871989)))) (q (q (q (w 0x19a0b8c17100cd 0x1c1c302433b8676 0x1cec08a44df94da 0x1f5c54f44e18312) (w 0x53227cc6730f36 0x53628c84f90e82 0x19a1c3c38700cd 0xb7403341dd83ba)) (q (w 0xb86170806685bb 0x19a16fc2df00cd 0xb8c033437b86f6 0xb6e16d806685c7) (w 0x39227dc94f00cd 0x37403340e58586 0x32e065806681bb 0x19a063c0c700cd))) (q (q (w 0x35c03340cf819e 0x140633e806681af 0x19a29cc68300cd 0xce403346198d02) (w 0xcf619e80668673 0x19a0f1c1e300cd 0xae4033432f865e 0xaee15d80668573)) (q (w 0x19a1bac37500cd 0x794033437786ee 0x7ae0f5806683cb 0x7c20f7c1ef00cd) (w 0xe2c03341f18586 0xe261c480668717 0x19a322caa100cd 0xbe4033464f92f6))))) (q (q (q (q (w 0x17562ea806685f3 0x19a33ecb2900cd 0x27c403346818fa2 0x1aae57980668d07) (w 0x19a356ca2500cd 0x2c9c033471f9642 0x8f6161823c8e4b 0x19a12ac25500cd)) (q (w 0x25403342d385a6 0x36e06d8066812b 0x19a079c2c301e5 0x2274033472797ba) (w 0x1e8e43a80668ea7 0x19a074c2c301d1 0xb0c375474d8e9a 0xcc619880668dd7))) (q (q (w 0x2d3a3d5cba900cd 0x2dc403347b78586 0x1e7e3cf80668f77 0x19a1e0c3c100cd) (w 0x278c03347bf9796 0x1f46161893a8f9b 0x19a3e9ca7500cd 0xa1403347d5947e)) (q (w 0x1f6e5ab8066850b 0x34f20e7c1cf00cd 0x220403347dd8586 0x1b6e36d80669097) (w 0x19a112c22500cd 0x187c033487597ca 0x220655980668c3f 0x1e1a20bc41700cd)))) (q (q (q (w 0x2da403347878586 0x224616189e6910b 0x19a1a1c34300cd 0x25c033489d99fe) (w 0x1e261618788812f 0x19a0a4c14900cd 0xb0c633445788ae 0x19e3d380668587)) (q (w 0x1e9e2688647156d 0x1a84320863d1311 0xacc63c48ab8bae 0x22e62d18d069163) (w 0x173245ec0d1165d 0x762461c5290a76 0x15f407540bb8176 0x11bc3018a090cba))) (q (q (w 0xb520ecc4270ae6 0x5bc45383470072 0x1bfc27a84830886 0x1de20b7c23f07b2) (w 0x1a3211fcb3f077e 0xfc5a642d58926 0xcbc18184fb014e 0x1ecc34b83c10572)) (q (w 0x120e522860c868f 0xdd615d837505c5 0x91416a88070649 0x10e2192c5650b3a) (w 0x198c237457d80ca 0x1a36210869909ce 0x12fc01f8be30f8d 0x2316210869909ce)))))))) (q (q (q (q (q (q (q (w 0x23362d1869314ed 0x1112470c4b716c5 0x1732475c7cf019a 0x42a157c2af0c26) (w 0xa2408548f58146 0x1c544cb89788217 0x3302144c3090566 0xe413548f78146)) (q (w 0x12dc2078b37086a 0x23e602088ec84d7 0x173416a88bf04d5 0x54429685210f66) (w 0x14b4157813d11ee 0x27a2135c1510a42 0x148642a8b2509da 0x14b62918533117d))) (q (q (w 0x23f6253870f18ad 0x41435c80ff0f21 0x170446a8919094e 0x2be448449018b62) (w 0x12fc377490b839a 0x13fe17f84ff15ca 0x1bbe210849d17c5 0x1d1464d83650105)) (q (w 0x1c543b3876b13fa 0x20e447989150f06 0x1b421a40838746 0x1ca416f851f0672) (w 0x28c05480830a02 0x1534377801b0022 0x114424e891d0b2e 0x13fc616890919b2)))) (q (q (q (w 0x6f43fb890b036a 0x333c210880710aa 0x1a6438682e710f6 0x20e17f88171226) (w 0x2a6394887b0da1 0xdec238841700f9 0xdc39281ad036e 0x1d3403184131096)) (q (w 0x1a8201bc33b03de 0x15b4378407d849e 0xbba0dec6950d6a 0x139a0f7c2b30616) (w 0x141c4ea42ef91fe 0x29c171850506a2 0x42c484855f0146 0x19743328663005a))) (q (q (w 0x7942d38c010cae 0x19b42eb82e70c32 0xaf4085433b9202 0x273a085c65b0cce) (w 0xb8c22b842300b2 0x18640f28c010216 0x5f4374835106c6 0x13bc488890110aa)) (q (w 0xc5c173810d1886 0x43419d866d0dc6 0xf94488817d062e 0xd9666689128677) (w 0x21541f289110676 0xcec66688d48677 0xcee42a83e51222 0x15d436582651895))))) (q (q (q (q (w 0x21ec2108c6b0c16 0x333442a86bd0dc6 0x13bc3b689111576 0x17bc32981630fc6) (w 0x244c59a8c6b03e6 0x4ca20bc6a5062e 0x11464808911049e 0xcea22bc5c11231)) (q (w 0x1a2c42a817d0d66 0x114418b841708ae 0xcee18b810d082e 0x73457c81390b99) (w 0x105e3058c6a8273 0x11462b28563199a 0x2d9a09dc6870275 0x11c643888bf1a62))) (q (q (w 0xe041bfc37f02bd 0x1d7408a43818472 0x27f44cd81528a0b 0x118c4c941538cee) (w 0x1bb228fc56514da 0xd745284653860e 0x2fc4353465b8566 0xa5c1f5443f887e)) (q (w 0x32bc21e42978e0a 0x251c4e88ace8ccf 0x1ace1af87648d4f 0x18b6564826f0c59) (w 0x12141af82c91561 0x183c3fa42c98a22 0x151a242c2e51742 0x11942f646e988c6)))) (q (q (q (w 0xda428a83be8ddb 0x119423d85c8877f 0x103c33f85a50872 0x2e8430784b90cc6) (w 0x322232c48505ca 0x119433f8c7d05ca 0x10cc02b83fe8193 0x103c609447b887a)) (q (w 0x151c03587d0890b 0xffc22684030872 0x11ec23184a7090a 0x16040388c7d0192) (w 0x2e8417284650baa 0x151a038c40f0cfe 0x943ee40c985a2 0x32425c8b3705a3))) (q (q (w 0x10cc23184a7092a 0xb96038840f0872 0x119641189ef11b5 0x2cdc23dc0310fb9) (w 0x1c420786590b52 0x14563448684890b 0x1606038883d1006 0xa9c174c2e90fb9)) (q (w 0xc1418e86eb1022 0xccc17445d580e2 0x324a174c2a700e2 0x1c145118c1b09ee) (w 0x1cac3eb84c70aa6 0xa9c174880f06da 0xda405780711742 0x1b82174c40f15ee)))))) (q (q (q (q (q (w 0x59411a86c5146e 0x161c2a785db03b6 0xa3c049807300de 0x1cc43dc87470eb2) (w 0xd143aa87570ea2 0x28bc0a58267048e 0x20445b083d50996 0x1cfc2e18cfd05d2)) (q (w 0x280c4cc87790f52 0x206c34485d5077e 0x16241b48099103a 0x2bc283861300e2) (w 0x328469280c880df 0x208a039c13d081e 0x1bc03989310a2a 0x1c466084210b02))) (q (q (w 0x1be17284850af6 0x1940128789166d 0x33043ee8093881e 0xbdc114413d80e2) (w 0x1aec67d88d1045e 0x188c0de89290d4a 0x11ac2eb86270c3a 0x1ba447b844d0062)) (q (w 0x20ec40c813d087a 0x9ac2108073124e 0x103c5d0806f1982 0x151a018c2e500e2) (w 0x198c02c8b3b102a 0x1e1c59b889f0586 0x19fc01880091122 0x392004c071081e)))) (q (q (q (w 0x136c33184bb1a36 0x103c33f800909b2 0x327400a400980e2 0x3cc2008b3b00b2) (w 0x1f3c56c86630972 0x103c33f8ba109b2 0x12544d840318012 0x12ec2e480f30802)) (q (w 0x107a037c40f1742 0x1f02039c015092a 0x1b410f80eb0a2a 0x28ac2d284ab0c3a) (w 0x100c3e284390866 0x2cdc06683ff0f86 0x1c433f8ba100de 0x14ec29480730a62))) (q (q (w 0x1b620780090062 0x14a403680930ccd 0x2620780090062 0x172403987d30891) (w 0x275c59b82310cc6 0x21d433f8ba101c2 0x322018c40f0012 0x100421986db094e)) (q (w 0x2e841ff84450892 0xc4207800910ea 0x1cc24f803c8063 0x24393840f0062) (w 0xf619580468063 0x1b6350866d026d 0x113421180390871 0x2443a87270062))))) (q (q (q (q (w 0x11aa004c40f1742 0x1dca018c5e103d6 0xf42d0406f8cae 0xc1405787a280e7) (w 0x1bca049c1170226 0x338c34140c9877a 0x33c5a640cd8da6 0x33e0048cc10e4e)) (q (w 0x31b2072c8351149 0x1c440540f38e06 0x22942a68bc48227 0x18f4344889b150e) (w 0x11c0b186a1017a 0x2f6336826b1146 0x228c089c4ef0225 0x44c05e411784d6))) (q (q (w 0x1a8205ec26b1146 0x44e3368047022e 0x10540848abf1881 0x22bc44c88a503b2) (w 0x44c343868b0d12 0x326205ec0bd105a 0x69468b41138ce2 0x2f60a880bd115a)) (q (w 0x1fa08bc2d50b2d 0x1fe2d8880b058e 0x11c09bc66f16c9 0x1fe03f80bd1142) (w 0x11c337868916fd 0x305209ec0bd1142 0x5962d885651892 0x16c40b287031829)))) (q (q (q (w 0x4f4451807f115e 0x4f661a880a80ff 0x1e320b2c24314cd 0x3e4078880709e6) (w 0x13b4274880b1146 0x69621080bd1142 0x1e3410fc10117c1 0x333416a84f308f2)) (q (w 0x108434c85a3100e 0x1a64008821e846b 0x9c3b184ae843f 0x10e404d847f195e) (w 0x11e2013c41317c6 0x9c3c6859108c2 0x31ac34c85a3043e 0x1fc45282350842))) (q (q (w 0x19a433c8248804f 0x1ad446682fd0df2 0x12f456888af0ada 0x10840d28235004e) (w 0x19bc0528699166a 0x11c03f88a50b46 0x1372013c0bd1142 0x75c3d3407f8cde)) (q (w 0x2fc2d285a7080a 0x29658588988137 0x202a0d2c7091891 0x4f210fc19701ea) (w 0x2f4450866f008e 0x228209ec8a50d12 0xe6a121c0bd065a 0x138427c4147828e))))))) (q (q (q (q (q (q (w 0x1a240728898848f 0x92635080e58d16 0x99e05e845f1141 0xd740a987350485) (w 0x20b40c884e9008e 0x92405e88a1059e 0x19bc283804701f6 0x2f401388a109d2)) (q (w 0x13a43378047014a 0x21220a9c0bd1142 0x29210fc185043e 0x2284274866f008e) (w 0x2a3407240a5817a 0x61445686a10c7a 0x15dc58788490a7e 0x11c2a684f70ae6))) (q (q (w 0x99c45780270a0e 0x2f445084e90cde 0x17e4456424382a6 0x229416481d9120a) (w 0x1ea4350868901ca 0x99c4578027008e 0x2f445084e90cde 0x2cd2052c0a502a6)) (q (w 0x219434488a5118a 0x2942c5848b0d42 0x141c0238243043e 0x2284274866f004e) (w 0x13a403f4027817a 0x2f445080271136 0x228c11a813c804f 0x13b45fd4047804e)))) (q (q (q (w 0x313460a407f8cde 0x3e411a80f10f1a 0x9e01388a3008e 0x178c500837306f1) (w 0x17f42a04047893e 0x2bc17140a5917e 0x1bfc2b08116817b 0x14cc4ff40e58aca)) (q (w 0x14cc30185cc822f 0x4f607283d902de 0x1f1a0a9c89504a1 0x642278015001e) (w 0x1a542b287f10f92 0x1c3445384a702a6 0x13fc17d85cc82a7 0x4f462b85c11266))) (q (q (w 0x229c0a988f905aa 0x43438683c905ce 0x1fc43e48c0682a7 0x1594453813d094e) (w 0x209209ec70d05fe 0xb9c0a9813d05fe 0x229c0e68d1e827b 0x87e17f8d4a82a7)) (q (w 0x195432f858f09cd 0x87a11ac6d90dba 0x87e17f880904a2 0x1ca41a58a271161) (w 0x19bc17386dd06a2 0x13fc60385330bd2 0x6ac1d1821f1036 0x54c0da88031316))))) (q (q (q (q (w 0x9ac17f8817114e 0x1a3c386857b05ce 0x17140134153827a 0x1c34453824a8357) (w 0x2e00585ca843f 0x266c4b287150a41 0x11408887350e66 0x1e0c219843b080a)) (q (w 0x2ba408687d50612 0x6c00884bf005a 0x5cc0da85070016 0x73423980ab18ae) (w 0x17a410f841b0926 0x4f4371870d05ce 0x461358153021a 0x19c440685c10105))) (q (q (w 0x5c184823b11f2 0x8d400d87290d9a 0x11cc62b86cb0016 0x106c2498563039a) (w 0x1b8c38683c905ce 0x9ac0a9810d027a 0x203442a400b8022 0x326c3ad89650e2a)) (q (w 0x1ca418487830ce2 0x164c29986dd06a2 0x44447800b043e 0x4f4371870d04d6) (w 0xcfc013400b82a6 0x1e0c3db88168023 0x25cc13482ea8037 0x1161d0868f12ca)))) (q (q (q (w 0x22a418e879f00e5 0xf0418140839022 0x8aa055c2b90d2e 0x2012088c1ff0072) (w 0x290c08387d707a2 0x1dd4412818d1046 0x9ec15480c90fca 0x8bc32e85d70c4a)) (q (w 0x2bdc2d585a908d6 0x1eec30f8033004a 0x79405181110f86 0x20c1a886190ea6) (w 0x1cc45483051012 0x3532019c811063a 0xc740198073906a 0x2082041c8111152))) (q (q (w 0x307c40c40c98012 0x57c12d85a68223 0x1b7436f83e10cba 0x50209ec5eb0cf2) (w 0x222c6a641418202 0x63c2fa895f0bde 0x56403b87e50306 0x1c2c343824f0282)) (q (w 0x20642ab839307c2 0x20141da88250046 0x17ac33c8ce91102 0xec44f0813d0a0e) (w 0x20241d983ab16ee 0x54e0aa825e8283 0x98c0f681090891 0x4040a9838107ba)))))) (q (q (q (q (q (w 0x32041d9813d0542 0x19e45bb85eb0282 0x4f61d8880913c2 0x4f20a0c30515a1) (w 0x27841d58ce91806 0x17ac33c83b30762 0x256a09ec80916ee 0x1edc289817b09d2)) (q (w 0x205c33b813d1006 0x8c40c85570726 0xecc40283b5104a 0x4f666088091102) (w 0x54e32e8b6b197d 0x55c13181e1197d 0xf7c38581530dbe 0x17ac33c83b113c2))) (q (q (w 0x54e09e880916ee 0x93c53981410529 0x19dc01188190d0e 0x1b6440b85070d46) (w 0xe4c0a98907176a 0x20642ab83b113c2 0x20141da88250046 0x17ac33c88810766)) (q (w 0x16b20a0c80916ee 0x1b7432e84d708f6 0x3a42f586790db2 0x139c2df87dc82a7) (w 0x5446928631117e 0x1a7425b8ca1081e 0x50407481530e16 0x27845bb8881027a)))) (q (q (q (w 0x2aaa074c3b11012 0x8540d5413d804a 0x35320a0c0091042 0xed41d881410012) (w 0x98c03b87e48283 0x200c0f0818306e2 0x93c2dd895f14e6 0x295c2f08687075e)) (q (w 0x14442ab86a51012 0x34346a64153902e 0x54c40b83af12be 0x3a441181411102) (w 0xed441283b3100a 0xec41d5880916ee 0x1adc15f41418726 0x54e41081ab0666))) (q (q (w 0x20640a986130361 0x2062074c0e90282 0x20d450584e9199a 0x1ae429741418d0e) (w 0x5044048cfd094e 0x204404181111042 0x205a074c68701d2 0x9a074c0e90192)) (q (w 0x2440b41119116 0x35346868cbe8283 0x3a637180e90c26 0x26ca0a9c79f004d) (w 0x17142e08d4d0b46 0x1f0a0aac2e70c26 0x2bdc20981090202 0x20241de890519fa))))) (q (q (q (q (w 0x55441080e9104a 0x11ac05784b081d3 0x556209805f165e 0x2aa20abc24f1415) (w 0x2f4c467415f8a22 0x104c210857c8357 0x85617888ce83db 0x19bc31e863f163d)) (q (w 0x8d621086ce843f 0x8ee221844b0a85 0x1412121c6431339 0xff2124c677017e) (w 0x73e33e81cf01e2 0xda117c22f004d 0x1a2c66e403781ae 0x170c66687c081af))) (q (q (w 0x2d3438783f9004e 0x1f12125c1bb01e2 0xdc125825181e2 0x794013424b81f2) (w 0x96e507888283cb 0x31e06382bd05c1 0x2d0a12fc5c311a5 0x99e07880f9006e)) (q (w 0x73c3c884e900d9 0xc5434586bd006e 0x3c4013824b04ce 0x272c5d9403781f2) (w 0x171436880b880db 0x2fbc39480270af6 0xde01b80970496 0x18fc34584cf119d)))) (q (q (q (w 0x1ac66387aa812f 0xaec1a74037806e 0x152c45a84348173 0x198416f41cf89ca) (w 0x29a412d424b8c9a 0x9a6004891084cf 0x9a02ac055004d 0x28cc013428f8456)) (q (w 0x1b6078806c852b 0xa8620e8ad50445 0x15cc237865d09f9 0xfc407d81c08587) (w 0x17dc0de82a0858f 0xa8643f8a610e0a 0x24942e08b35123d 0xb7e4fc8222859f))) (q (q (w 0xb962ba856f0445 0x12dc6508743117d 0xc1c1e742e98846 0x7e432742f186be) (w 0xcbc15c89170606 0x1dc637837e85ef 0x2e211cc239070e 0x92c12087c3014e)) (q (w 0xbdc0fc823909f6 0x1a5c3dd83c10156 0x892055c32f1006 0xc0c1de829d03ba) (w 0xcbc05581ff00a2 0x5e40c087e519fa 0x5cc15c8107100a 0x3ec1e4882b0d2e))))))))) (q (q (q (q (q (q (q (q (w 0xcbc17b84fa80a3 0x215c07e83c319f6 0x32ca055c6971076 0x182424440b98aca) (w 0xab45f9408d811a 0x56437d8347011e 0x3cc046864f1522 0x2e429283831026)) (q (w 0x37403a8239077a 0x1594080810910a6 0x1a5c08387e9108e 0x65c0be81890156) (w 0x1d61e4817300a2 0x62403a8107104d 0x2012028c05102fa 0x200a03ac18902f2))) (q (q (w 0x206203ac07516a6 0x23652c885702fa 0x2ae07d808f820e 0x2e65b08ce71031) (w 0x2de207ec83500a1 0x1ab43e141799732 0x3ec15c81010212 0x4243dd422582fa)) (q (w 0x50c07d817d044a 0x20141948136844b 0x89407e886101f6 0x3f4179885481fb) (w 0x1fe207ec107044a 0x2062112c7e5032e 0x23a0ccc1930332 0x1d2047c0fb01fa)))) (q (q (q (w 0x23e07d808f020e 0xd640be883519f9 0x3ec0478107065e 0x3f617484e6811f) (w 0x13bc325826b1251 0xb1464b4239821a 0x1c2408b424b8af2 0x32e413087bc822f)) (q (w 0x29c45918a4708de 0x2c0434986790b46 0x270a156c86d1296 0x7b415642e98d5e) (w 0x17320f6c94b1602 0x113a156c56d0ae6 0x8aa179c55f0ac6 0x2fe4182803d085a))) (q (q (w 0x33cc28385490fde 0xc94446859702e6 0x9ac0e884050e06 0x13b4179810d094e) (w 0x1e4a0e8c9cb04b6 0xc1401e832915de 0x7443d78ad1007b 0x102c3d2866d09da)) (q (w 0x9ac12d87911662 0xff45d28b4d1396 0x8ae381898083a3 0x20aa12dcba107f9) (w 0xf435042f39992 0xbcc01e813685ef 0x96c3c88c25004e 0x13bc17b403d87fa))))) (q (q (q (q (w 0x7443e2866d0d12 0x100c5d28c910f4a 0xf413381d3169a 0xd4405e403d87fa) (w 0x14444cd8ab113d2 0x1a1c34481d2817b 0x1e9401e8aa283a3 0xf4201834c83a7)) (q (w 0xb5212dc7a5169a 0x5c0e94267894e 0xb562b382e483a7 0x1b420ccc1990449) (w 0x1a2c5d542259662 0x21e0d4808685cb 0x134a179c69510cd 0x1a4c2f342f78886))) (q (q (w 0xc261838cf085f7 0x22f2196c5730d19 0x1a2c0f7405b80b6 0xa5e1dc829683df) (w 0x1d2a142c0090509 0xae444e433f8d5e 0xd1e3398868868b 0xe921a6c7030935)) (q (w 0x104c333434f8d2a 0x44e18e811286b3 0x4e205dc31f0175 0x171c3da4139848a) (w 0xdb633c8c72863f 0x21f21bfc5c71761 0x12e43a1438189d6 0x35634580d48707)))) (q (q (q (w 0x114a13fc6a504fd 0xc445de438789d2 0xe861838d348737 0x1aca1d2c3070cb5) (w 0x1bf431643ab860e 0x8fe18c823e8763 0x33218cc3070d4d 0xc6c1e240cd8daa)) (q (w 0xefe18b88ba8767 0x9a1e0c6870c5d 0xa74013429b8536 0xa7e14f8026853b) (w 0x9a0efc1df004d 0xa4401341dd83ba 0xa9615280268523 0x9a153c2a7004d))) (q (q (w 0xce401343338666 0xaa615480268673 0x9a149c293004d 0x1a401342218442) (w 0x1ae035802680d3 0x9a030c061004d 0x164013405d80ba 0x78e0f1802680b3)) (q (w 0x9a19bc337004d 0x7e4013432f865e 0x7ee0fd802683f3 0x9a0fec1fd004d) (w 0x80401342038406 0x7860f080268403 0x9a0f3c1e7004d 0x7fc013406580ca)))))) (q (q (q (q (q (w 0xcf619e802683ff 0x9a113c227004d 0x8a4013422d845a 0x836108820c804f) (w 0x82a104c2110411 0x8440f8420b8422 0x846108834083e3 0x1542114c5c70be1)) (q (w 0x99c21943418a12 0x18640f285aa878b 0x13a4004879087a3 0x9740f843d9969a) (w 0xf421eec5ab0b4a 0x1f021efc32b0646 0x1ebc38d83e197f6 0x1e4411184eb075e))) (q (q (w 0x19b41ef8009078a 0x96c5a6803d0806 0x1124226844507fe 0x8042de43df8f86) (w 0xf441858b4287f3 0xff61ef803d0806 0xc8419380370f25 0x1eba1fec3df07fa)) (q (w 0x88c5d183d915a2 0x100c2e182af0f82 0x11242268445169a 0xf661fe825b0cda) (w 0xf641fec06b0871 0xf661ff803d07be 0xc5c3c9812f0f79 0x40e08183290646)))) (q (q (q (w 0x2e6a1efc07111c5 0xf6420ac10d141e 0x1a5c5a08302883f 0x10541ff83fc8887) (w 0x245a64415807a 0x8261398208888b 0x232a139c69b07f1 0x1f0c1ec84ed03a2)) (q (w 0xffc2db41d1883e 0x100c5a685f714d2 0x11143c843f98f5e 0x7e41b841d183a2) (w 0xc8c33a8ad087ff 0xfe634983f8888b 0xf45a685d307c1 0x1e421f0c25b0cda))) (q (q (w 0x107c3e184ed04d6 0x112408183e08893 0x1ef21f0c41f0f86 0x40c3e144498266) (w 0xf41e84103883e 0x129201ec1d10806 0x11240e8803d106a 0xf843e284ef0206)) (q (w 0xf612d841f0f86 0xf2081c3f90f5d 0xfe6032825b8202 0x2d0a14ac3330529) (w 0xcdc080828f03ce 0x794147440385ce 0x100c411876f065e 0x24c434485c307f2))))) (q (q (q (q (w 0xfe6004891b166a 0xfe61fc8b3515d5 0x297417a81df051d 0x189c37641df80ca) (w 0x80408483f885eb 0x4641ea821b07f3 0x1d844fe87390ef2 0x190434481131262)) (q (w 0xc8c1ae81891196 0xce41f54113816e 0xa7c14982408233 0x79c209815a8437) (w 0x100e035843a82b7 0x2c5220cc6fd0831 0x2152224c2010666 0x3dc01e444b8ace))) (q (q (w 0x15401e40f7916e 0x79c11340f781ee 0x113e011880e889b 0x1084305847f17c5) (w 0x247c635820300da 0x17142e082cf00d6 0x2f8c01e42cf8c26 0x168c305847f08f2)) (q (w 0x114e210869918d6 0x10e222fc2cf1249 0x108465544618826 0xadc16644739a12) (w 0x19fc2ca40b18162 0x170448f840f056f 0x13bc27689110c26 0x2fe411144798d7a)))) (q (q (q (w 0x9a6276826888f7 0x21d43e2447f89de 0x2afc3e744858e4e 0xb7e5fc82de8913) (w 0x3844eb82310445 0x14ec0a842318a72 0x218a245c4ed1222 0x23842448bf90a52)) (q (w 0x124c24582228927 0x21fc276891111c2 0x283400881248917 0xcd4540449b91ca) (w 0x108419682de866b 0x17142e0806b123e 0x2064252c92505bf 0x103468444af8916))) (q (q (w 0x1036035849f087a 0x12c645f8caf0805 0x4d4172860102b1 0x86c19e812102f2) (w 0x9c147827b0552 0xbe188802f006a 0x4d631486210379 0x10f409a81e7004d)) (q (w 0x215c4688397005e 0x342425880f501f6 0x1ac43f80c50936 0x122c40c84af081a) (w 0xbe245881901f2 0x316078860f0875 0x88c45f8b63092a 0x108467c413590fe))))))) (q (q (q (q (q (q (w 0xd6224dcbf902b3 0x126e24d8d0900c6 0xbc0ac8ba719f1 0x126c206402f895e) (w 0x225c2ff8b7c82b3 0xfc21080fb041e 0x4d45fc856d0d6a 0x2064257802f02b2)) (q (w 0xe8419e402f8916 0x5661cb82d6826b 0x10842e2871b1249 0x3d442b42d799f2) (w 0x109410180ea8743 0x1d6c4b282e481d7 0x3ec4688309072e 0xbc41d83a11222))) (q (q (w 0xaa411742e580e2 0x9540f181c3081b 0xf24017806b1a12 0xb5c19e83a102c2) (w 0xb620e1c2e5094a 0x95615083b50772 0xb1c4fc8423041d 0x8f449f856d0446)) (q (w 0xfc40b58259036e 0x8b4117825507d6 0xdc43f806b0d8e 0xa9c4f582a10d2a) (w 0xb5c01780110e0a 0x2ae20dbc1c311ca 0x247a0e1c5a303ce 0x6dc252423d8b82)))) (q (q (q (w 0x33040e187dc836f 0x20ba0e1c5c1123e 0x1ba421a42558842 0x88c65084090db6) (w 0x96647084b717f2 0x96612c8423019d 0xe4c06a42c78386 0x24b437a892711a2)) (q (w 0x15b435a84230706 0x2b7c604822317f2 0x21fc12c82c7124a 0x239434a88191076) (w 0x2449242c791c2 0x1024216847a85af 0x70c24242d991c2 0xb1c02c82d705b2))) (q (q (w 0xb5a163c1b7005e 0xe424242e58b8a 0xb1e17282c68707 0xbc23f81c31249) (w 0x1212172c1b71032 0xb9412c805905b2 0xb641c142e5805e 0x8fc493425984b2)) (q (w 0x242838c47124a 0x96405b835d02a2 0xb1c0c488e105ca 0x6dc40c802f1076) (w 0xbe0db8819074e 0x6de27682d71221 0x8fe08280ff0f89 0x73a0dbc5c1036d))))) (q (q (q (q (w 0x41401c82c51aa6 0x12dc01784850db6 0x184c2078bc50842 0x13b448882d7039f) (w 0x2492162c1b7123e 0xb5416042c78b82 0xb1c48f8bc50a9a 0x40422942c19222)) (q (w 0x234411e802f058f 0x249401789290582 0x103c69242c1888e 0xb0648882c1124e) (w 0xb6613482c509da 0xb9623c841b1185 0x43417285c50385 0x24440e1c151124a))) (q (q (w 0x14f4168843485cb 0x11f40a88cc1081e 0xb4625b810d09ce 0x22fc16886990479) (w 0xb944938ca10446 0x21fc134892505b2 0xb1616284ed1222 0xbc162845f1031)) (q (w 0xb962e1806a85b3 0xe0e16284731031 0xa9c11781e71a11 0x206416c85c30022) (w 0xe0c48f88e5058a 0x247c162881905ca 0xe8c1d042c58706 0xb9641a8cf885b3)))) (q (q (q (w 0x34c21c1c40b1791 0xe8643f8223117e 0xbd44938135045d 0x79c23587750bc2) (w 0x12ac48f81790b86 0x10e421e89250842 0xe643438413059e 0x3424162802f1252)) (q (w 0x4d607d88d101ea 0x20620bcc5c105ad 0x33a0dbc135036e 0x1b0c12542cf8212) (w 0xe8424a85270d62 0x215c1cd8bc706a2 0x73c2a682d5124a 0x32840db891f1706))) (q (q (w 0x12dc29c802f1252 0x13b448882cf11a2 0x4d416280b91032 0xd8c1be8a48836f) (w 0x2e40db89270cda 0x23441cc83291076 0x20642768911059e 0xb140178929026a)) (q (w 0x6dc0708cc0836f 0x4d440c84ed1222 0x7cc0eb8026836f 0x249c396823e839f) (w 0x24a404680b90ffe 0x24440db82c5005e 0x23609a881909da 0xe9441d853d02a1)))))) (q (q (q (q (q (w 0xbc49483990d1e 0x13b448881b7058a 0x23604681351032 0x249c05cc47f0385) (w 0x6dc2768911011a 0x2442046c1351032 0x20640db84ed0172 0x206205cc927026a)) (q (w 0x88a0e1c13504d2 0x244465088bf05a2 0x2e40e184ed0582 0x6dc09a881910fe) (w 0x23604688d10d3a 0x2942014c0290279 0x151205cc2b30732 0xd74493883b0cf6))) (q (q (w 0x1a209ac2c506be 0x66451487eb042e 0x103c09a80b9021e 0x12dc0468819019e) (w 0x24a41cc83110d0e 0x43e03882c5005e 0x2433f8029057d 0xe408788d1011a)) (q (w 0x13b440c4029811a 0x15c0148911021f 0x18c1284057811a 0x24440878057011a) (w 0x308c14740578052 0x7943d1410f845e 0x4f64f988d0826b 0x21da0ccc6971291)))) (q (q (q (w 0x9bc11341b78402 0x17420641c38606 0x2394150891e80bb 0x247a10bc9251252) (w 0x1a540b5417982f2 0x5de34a81768447 0xa8c0cc803f0415 0xfac14b82a714ae)) (q (w 0x7e41a24199876a 0xdca105c37b090e 0xba436b868308c6 0x8fe28086af0bc6) (w 0x29ac1e38cdf04ed 0x92e34a856d0a56 0x306c60082210705 0x2d9a110c009181a))) (q (q (w 0x313c205842b17f2 0x170c1108b511126 0x2c141d885f711ce 0xfd43f886950446) (w 0x74a110cb170bba 0x6620e9c00d0026 0x7740ea41998666 0x15b42f0893e8447)) (q (w 0x7fc14a4251802a 0x17dc075426980b2 0x9040ee822e81d7 0x110a13bc1fb0076) (w 0x89214ac5ff03f2 0x89615385dd19ae 0x8b42ee8ce11979 0x89400882a700d6))))) (q (q (q (q (w 0xa8e0fe8bac844b 0xabe2998523055d 0x1842160c5631205 0x8c46742c58526) (w 0x312167c8e30016 0x14b4157878b0c0a 0x31635e81d301ca 0x3242072c5e518f5)) (q (w 0x79406682d19a5a 0x7c216ac6bd03a6 0x18d201acb6f006a 0xf20f8c5e1053e) (w 0x43a14fcc4d01f2 0x30445d280fb0242 0x129c201806b0846 0x17f457a412181e2))) (q (q (w 0x14d42928aad117e 0x74e0e985651892 0x17dc5c88a8f04d9 0xbcc28f85cc84db) (w 0x540e842d789be 0x1ad417ac00f0032 0x1a542b280f30dea 0x9de13b8226868b)) (q (w 0x6400a800f0079 0x3400981d0802b 0x11b400a4019802e 0xdce0e683e70b3e) (w 0x1bdc21086610905 0xed44c2833315ba 0x89a1bdc6950aca 0x9441a2820f07b6)))) (q (q (q (w 0x159449f83e304ba 0x1b1c2c180190ad2 0x129c15386330bfe 0x1dc14e826284a3) (w 0x7842d3407783c2 0x742131c6790bd6 0x8ba0e8c05500c2 0x191212bc25704ba)) (q (w 0x1aac07b425d83ba 0x20a07bc2b9067a 0xe2412e429d8646 0x20a12ec501065e) (w 0x46c07b43458652 0xcdc30c813501de 0x316c344881a81ef 0x18401e411b8b1a))) (q (q (w 0xdd41498277045e 0x186406380d30f7e 0x2102069c1e5067a 0x20f2089c8230226) (w 0x221409a427780f2 0xf8219bc109065e 0xdf600b800d0026 0x75614d81d507d9)) (q (w 0xfca1c4c44f1045 0x1c1c0da877103aa 0x6b452541d58672 0x92c02380148737) (w 0x11e35786fd0fe2 0x2324469831d17f5 0xe9e07d824b8ce2 0xe9a023c695008d)))))))) (q (q (q (q (q (q (q (w 0x101c63443a793e6 0x133c268850f0042 0x1e6c39d821c8043 0x190431f8ab70042) (w 0x2fc0cb86711196 0x1d8439c821c8043 0xa746a681970042 0x87642d881a8043)) (q (w 0x542b6852b01c9 0x1bf43f88419152a 0xec6498883d01cb 0x190434483b990de) (w 0xec21e3c0191416 0x232c31f868914f6 0xf1c00c87611376 0xa74010821d0b1a))) (q (q (w 0x2fec47340218496 0x8614e86710042 0x87648f885b11c9 0x864f983a70042) (w 0x841d3c4e9005d 0x31637f80c48043 0xf646a780d102b5 0x31457580f90516)) (q (w 0xec6078806b0032 0x129c38181210b39 0x842b283b10243 0xf1e3f882ae8763) (w 0x44e46d81d30225 0x2bac235835f1155 0xf6427a841303ce 0x19c4084810101da)))) (q (q (q (w 0x252a0e9c31d0032 0x353405f81d31872 0xf1c08941d3863a 0x44e2b287031892) (w 0x1e5c40781f10699 0x141c25380190226 0x27cc2b287031892 0x44e01083b103a6)) (q (w 0x74e2b281211aa1 0x1a821d8c1130042 0x239c34483b1053a 0x95a089c6710226) (w 0x11ac24e85ed023a 0x56c20981e7087a 0x3c406280f907b2 0x13b46a6801900d6))) (q (q (w 0x4862b28120853b 0x2d43bc81f5003d 0xacc0ac82f10756 0x2d1c40788050726) (w 0xd7c0f8834d069e 0x48440d88230d12 0x167428383c702e6 0xa7425387031892)) (q (w 0x1a5400c8671063a 0x13b404c80210aca 0x74c408401f8226 0x8408984ed003e) (w 0x8622b8912803f 0x11c41c40b5803e 0x641af835d1236 0x3ec0ab404791c6))))) (q (q (q (q (w 0x2942089c911119e 0x3d442a8185072e 0xacc02383a9049e 0x244405a811305ce) (w 0x244c34488e3063a 0xe4c51a4047803e 0x7c41a68b47119e 0xf1c0b9891b06be)) (q (w 0x4841158325102e 0x159405a84a70e06 0x244c18e8689008e 0x6434a801f11c6) (w 0x11e2f58076803f 0xc0c0c581f90d05 0xcbc12e8a5d057e 0x1de28086950572))) (q (q (w 0x3c408781e30079 0x11d40a340b581f2 0x2f620280bc8227 0xdf4062807702dd) (w 0x10ec2928480818b 0x12a40348cb30366 0x3e4087414786fa 0x1ac07b80b48317)) (q (w 0x183403740b5867a 0xdf42b287d301da 0x1a54197830303f2 0x9bc117406f8572) (w 0xcbc1be815300de 0x40401e81e300ca 0xa14062406f8212 0x520d9c37d003e)))) (q (q (q (w 0xdf429a8525014a 0x2962b287031892 0x6fc0ee805d07b1 0x41c1a6832f0202) (w 0x193a02ec37d0212 0x7940a981c303f2 0x252a0e9c32f0572 0x354433780f718c2)) (q (w 0x2c2c4a541dd803e 0x184c1d3866f066e 0x2bac5a5824683c7 0x144c642894b00ee) (w 0xd140f18d4f19ee 0x354448f81dd1a9a 0x7c30985c10f66 0x7746a641e3874e))) (q (q (w 0xcc5fd881a83bb 0xe9c0ee866f016a 0x32ec4974033803e 0x7761d3866f1aa2) (w 0xe9c3378bfb1261 0x2fec46941f58652 0x8ae19483a70cde 0x8aa12ec3290265)) (q (w 0xca41d381f50266 0x8ae19485b483eb 0x1a5414281d303e9 0xcc00f81e303ba) (w 0x34009803c83eb 0x321446d400d802e 0x1fc4984013924e 0x144412340178652)))))) (q (q (q (q (q (w 0x247c41e8b4b19ee 0xca40fa80170456 0x774142810d074e 0x7c00681e30066) (w 0x23244438132802f 0x25a4557834680ff 0x24a0fac5111336 0x155422c878f0122)) (q (w 0x7d43d48bcd0efe 0x1cec3a0814b0256 0xd44057814d09f2 0x4d44278833157a) (w 0x41c19781d302a6 0x23bc28881e500fe 0x5c46f88e911ca 0x78c01981dd050a))) (q (q (w 0x34337801f074e 0x10bc4a540178d2a 0x2d40378d4d068a 0x23d4171403395d6) (w 0x42c2a48c4f0f96 0x7c4600834f168e 0x129c34a81e50c32 0x15943818c49014a)) (q (w 0x1c0c052832500ba 0x7c019805d8242 0xce00b81b3001a 0x6cc019805d1aa1) (w 0x5e006801f002e 0x8ba019c3450d41 0x5c010406f8526 0x1fe078841e8043)))) (q (q (q (w 0x1ac19e80f70315 0x24412780328123 0x1a24471891103ca 0x841428b0d1226) (w 0x17400b801f10f6 0x21ec00f8021050a 0x2c343504017802e 0xa4413a822c803f)) (q (w 0x1abc0568ceb0de6 0x102010c7b30e02 0x234a019c0170b82 0xce1d3803313e6) (w 0x5c019870705ad 0xbcc66d801480bb 0x1ecc38086af0fbe 0x24e2b680148123))) (q (q (w 0x1974056c4670b49 0x165c364854908da 0xc943288267036a 0x1a540b7856505e6) (w 0x5c02e80330e0e 0x1761528bbe8067 0x1a402e83ff0459 0x70202ec333054a)) (q (w 0x2d64541802100d2 0x3ec19986970f66 0x1ea431f87948043 0x1fec28889af1332) (w 0x1ecc048805d15d6 0x1042e083b50cde 0x3ec6a680bf0646 0x353c2d78aea8123))))) (q (q (q (q (w 0x247c19180910042 0x10407d85c11a9a 0x861d38033002e 0x1c1c4c2841b06f5) (w 0x8601980170042 0xce1528069045d 0x246344868b11a5 0x252c6a68c85123d)) (q (w 0x8401b80410b82 0x82c0a940b5802e 0x5c01087b3016a 0x11b405640b58d2a) (w 0x99c32e85cd0b2e 0xbcc3648651086e 0x1c1c0ea8565018a 0x5c0108695016a))) (q (q (w 0x8600b8041029e 0x78400a856d1445 0x1c1415386c70706 0x2694035822f0d2a) (w 0x8415383c9101e 0x8ba056c019002e 0x24fc0f085e105de 0x306c00a856d097a)) (q (w 0x1a5438282a70d8e 0xe9c4f980ac816b 0x89c02c820e815b 0xa9c14b80c5845e) (w 0x24446580ac81ef 0x6405a40ad874e 0x5c05680210666 0x4861288324815b)))) (q (q (q (w 0x1c1430980ad0362 0x2d2056c0170042 0x6400b80210022 0x205c12788ca816b) (w 0x24444898689016a 0xe144e740b5815a 0x2d2095c06b0376 0x5c01087050242)) (q (w 0x162407d8816816b 0x24441b8891b1072 0x6c40cc816b052a 0x2d434b83b50666) (w 0x1c143098019015a 0x3da00cc0170042 0x1c1415381190446 0x2b6309812f0672))) (q (q (w 0x5425585710381 0x2c1c56a8633165a 0xb4c243838f0bfe 0x1ca401b87050d8e) (w 0xa9c19c80ad0ee2 0x3400b80210032 0x664f988d8802f 0x1ac1fe841300d9)) (q (w 0x8659a82030842 0x2b61d389f3101d 0x29bc08181e71171 0x98c00a8241097a) (w 0x80c2d18a470cf2 0x249a05acb3503fa 0x163409e40f788ca 0x8405680b501ee))))))) (q (q (q (q (w 0x1a4c37185a308de 0x27e42e640ad874e 0x10840358bf9065a 0x4661008b3481ef) (w 0x27cc46440ad815a 0x5c00680ad0232 0x124420040ad874e 0x108411a84f3097e)) (q (w 0x99c2cf4121900e 0x3409080ac8297 0x2fe465740ad802e 0x3ac035871d00da) (w 0x53621085f717ee 0x9b423784a30029 0x1c0c2b289fb0cba 0x17e42a1416b975e))) (q (q (w 0xcfc63f82e90ada 0xbec00689950cf2 0x9cc46d416f8e02 0x9ca0c5c5a302de) (w 0x62a0ccc4490cca 0x27cc00b80ad0842 0x3fc081418b874e 0x1fcc0bf8155109a)) (q (w 0xb3461f858b03ae 0x1e6c4cd872b0f52 0x266432080970c36 0x20c40af8b350406) (w 0x19bc3718b2b101e 0x6641a585af0082 0x5c07b80ad0842 0xe9c0c589f30a22)))) (w 0x5c2108199027a 0x4bc3a7015a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2576175535806559587752570792615984),(3,1823994134176776196),(4,1974485),(5,139103321989175),(6,163),(7,119860593524869),(8,106115288473640),(9,9298167919530025328665),(10,14631420108),(11,140203169316904),(12,1080963973643960373),(13,954848893110493205),(15,1135023662249476152),(16,15503401000),(17,139103321989303),(19,792724804889280552),(20,123159597285465),(21,66800826099900788803485832),(22,135255031431375),(23,140202765713497),(24,132504305901620),(25,869295894159302696),(26,633901773011124547591359340585),(27,12953264180),(30,9798992004),(32,16107708528),(33,140203907670151),(34,124826276897675129070723119),(35,9334899273145271853096),(36,8052809885671217246543739221180441),(37,69824693051417),(38,693273021504043192437245681669),(39,84628054292737532555853841),(40,9408875406115842981921),(41,1143994579432841342),(42,84121834545192),(43,15033172057),(44,9195020328),(45,7231862353554964619397),(46,58337681383401670097117224),(48,84121834528808),(50,9195003944),(51,132506654711860),(52,9731907624),(53,10268778536),(54,1040415635690012804),(55,8892159402077714448424),(56,1745049),(57,1080964526083833880),(58,711654513232584737),(59,77078356133898433675558952),(60,1139537164662710374),(61,68009641239055924328562821),(62,7822104099275181662264),(63,10268754052),(65,105563317280792),(66,1491011),(67,1085473623739867271),(68,596749970605233053198351302801),(70,123154429902937),(71,100609676443681),(72,15436529783),(73,140202699505868),(74,828760198508224564),(75,77077876446510860940517416),(76,548888),(77,462835199239806348869435394827056459456537),(78,7637744768021773295752),(79,7674638256169058181253),(80,15827675737901775355923),(82,140203907621021),(84,9335137985368414650420),(85,123157583765537),(86,9408794346271694823464),(88,93091568007182265675358227),(89,2576175539736011340464119670374431),(90,76473634929154334892474408),(92,314472435688512197734932324384),(93,93091567993669817861349381),(94,69290958676034209611202124917330583604),(96,4612235504314862706717),(97,14647097636781151133702),(98,69520023849412203543560232),(99,9002839860471919697972),(100,117108189823000),(101,86321663205428),(102,626470505813431943620986159156),(103,14295285812),(105,8892060312989568761896),(106,4611965271844411645977),(107,63777580441641),(109,689132665597231156),(110,86321663090740),(111,131955690823837),(112,117108525670452),(113,876598),(114,9408979020801029456029),(116,860288144343277592),(117,1148550411633877032),(118,123708951158946),(121,1148550411231813822),(123,1148549861878210600),(126,9335160508865452851362),(129,1040411787265081470),(133,68009604444658513650843700),(135,69520023849405603923410984),(136,130857387352104),(137,1961687838644820449342636554425488106048161370531629883417),(139,1139543211977056444),(140,15503646760),(141,69518843001042870689341493),(143,8302034746649542385821),(144,140203236532386),(145,1396185707835744309),(148,1139543212849635536),(149,9445818456957498105896),(150,4685909879624235917343),(151,106115153920052),(152,127008694124677),(153,68725382774839),(154,828762946682650664),(155,69824693075993),(156,1153060607929073824),(157,14093884496544566468639),(159,96718751334932021088870425),(160,132501352382488),(163,1013431972486324264),(164,138546787024920),(165,1153045214430707872),(166,1148550411634024488),(167,126458065199188),(168,1802453),(169,103366374359080),(171,7822104099273906331701),(172,287221736372633977464543240212),(173,9298239958433171284008),(174,7564052382712138514580),(175,37782916796574631043989524),(177,69827377692728),(178,762606125262424594248332877869),(180,107764019208325),(181,1148550411634614434),(182,531488533408915481),(183,77078356133924826116686017),(184,1139543209829220404),(186,139101174423664),(187,9408924951215812632733),(188,126458871324768),(195,27381252195),(199,2576158202832953021506340379885600),(202,693275741697817789794676277265),(205,725163659088871452),(209,139103322202266),(210,1139543211977195740),(213,9298113876332685008950),(216,123708011634800),(219,127006882062376),(220,980480551227337207140613373983),(222,140754603065563),(225,4989940759450500810370859561926696),(226,69824894476341),(227,1148557009375518910),(228,64876890841141),(229,1153060609002537147),(230,140752589545632),(231,792708303892570149),(232,689131016530862120),(236,140203236384951),(237,1315075283132653572),(239,9408699765737154191400),(242,11073388584),(243,11074052136),(244,15099961385),(245,11611185204),(246,1148557009308008502),(247,170427993727014),(251,262474118076930293647676858374),(252,100617059360808),(253,96218475716648),(254,127005338427432),(255,100616522227752),(256,127005875298344),(258,48384082116661),(259,127008761110663),(260,860287595594170409),(261,74356059200793091890380840),(262,1035927981061619753),(263,1035927981531652230),(264,864792845495762985),(265,314474553042879622396837797929),(266,7822239228153448603702),(267,8264708860154424852544),(269,1085469776657268776),(270,8486511185782484172853),(271,37783322674486047780020292),(272,77380661434357070962114624),(274,633902076238798204621919821864),(275,828759099600830504),(276,4259615217133407037070513422980605916079407148),(278,828759099600601128),(279,828759099466383400),(280,8265100725002743578676),(281,1153054010858930349),(283,846777896021688341),(284,139646433173529),(285,1008927826794635420),(286,126458870505568),(287,633902378470275652668515172404),(288,102266259734690),(289,172883050861806457100675712488001159561236),(290,1153054010859307168),(292,217903138801755258816901152793),(293,8486367065096313028661),(294,940927521831035310835316924436),(295,116558433886297),(298,1040448624193192072),(299,1067454278367510568),(300,9408848401016860442676),(301,12282019972),(302,562998336295460889),(303,126456051449897),(304,74357940935334443680751763),(305,139103388934184),(306,1135041262623973509),(307,15101280465),(308,1085473625350397992),(309,1843413),(313,1040455772025577512),(315,1139537164662259740),(316,2576175539735826751410799204630559),(319,314474552895139031673011953689),(320,138003005079700),(322,1148557009374953524),(324,38388006706510022328950809),(325,4612082381928203198493),(326,954848893111279748),(327,828753601908244520),(328,106114751782952),(329,132503030849576),(332,623994323171112632275012427829),(333,106114751766568),(335,132506251894930),(336,9408924972110694588512),(337,9076883578784056729640),(339,132504104607784),(340,132503030603816),(342,140203840495820),(343,139103322218702),(344,29319919496377373091422237),(347,9298240004068071751876),(348,12282388532),(349,12550823988),(350,12013690932),(352,1153054010859290831),(353,1148550411634467009),(354,76775681952659249202339880),(355,139654084747447),(356,1032479775274934820228047503413),(357,93091900066591091609247764),(359,1139534415010627648),(360,1153060609002537124),(362,633901773564531379452405776424),(364,8264830465590298140727),(365,846777896022474804),(366,9002857885867223318580),(367,1148541060550369376),(368,9002839868169239298100),(369,9002857882567748780084),(370,1008906928287809577),(373,93696104730989123407880230),(377,1153061708447400155),(378,119860593524789),(379,1085494518420775117),(380,846777894210412596),(383,139103321989273),(384,8781650092015765151889),(388,11363577191111229612061),(396,292173496529775498564542390301),(399,4132561606655657492524),(402,140754602959008),(407,101717106917416),(408,100615582687284),(410,633898145016013942411003928729),(412,106115287646248),(413,64077754475566205757743129),(414,101715093651496),(416,106390084249004992301891615),(417,6936804515419081547828),(418,105563317346361),(419,102763306790159455309414420),(420,1153060607928557725),(421,100065759141941),(426,96718677547955176494858271),(428,132505781993605),(434,1085491219482329172),(437,4132561609405778722832),(438,139103724667044),(439,69824894378009),(440,869298643609600157),(441,1153051811835936928),(442,9002853371271070253108),(443,139100906020916),(444,1139514621251829917),(447,33853944744784538091667500),(448,37782510914146418796437529),(449,16174915720),(451,940937193163679166728839299104),(452,8301904111468586385432),(453,139100905775156),(456,954848893110788124),(461,7121271961105254645893),(463,1720444884026351671),(464,8892339569704993620064),(466,35665710034614559919308829),(467,140202765656149),(470,869299742987010207),(471,69825498619960),(473,2576153250165031459983562138394644),(475,14093884489946423025695),(476,28136750191703114558617061465355394289338008641586),(477,833201118925619224),(478,1148522920622260386),(479,563003285439963161),(480,40047212550011432053880776452055957536),(482,123709689479364),(483,1148557009375469789),(485,531473140246126647),(488,124257967702056),(491,1135023664531472473),(494,9003029029247045247017),(495,105563384610880),(498,572010482681241625),(503,77380144655278989489971345),(507,633893309866241387797308178456),(508,1135034111972311080),(509,11806208971939372064785),(513,114362498097192),(520,117111210303650),(522,689131016330182696),(523,139654084747470),(526,16175128783),(532,1013430876397691040),(536,990909030036832393),(543,940872212921232512895949307908),(544,126454038667288),(546,572025878058803225),(548,9408879915220948369448),(549,1013432525932625950),(550,828759099600576552),(552,15503991007),(553,139654084747410),(554,1153060609002700976),(557,504463086280081412),(560,13288669317),(565,15839297700),(567,140203236540623),(568,8892312540409842696256),(571,139104395993264),(579,869298643609600052),(580,117111814070405),(582,126458064961577),(584,127008224362631),(585,1148538315798233245),(598,1148550411231371409),(602,1787978535727161362),(608,314474553079606472410241867796),(610,135256037703721),(618,35062427820024499074736153),(625,11437512784544570728501),(633,123709689479301),(641,2393557084698699248605933808640026),(650,56631358824473),(651,126035128930331057606770765),(654,2211045119104011747347490360803356),(663,114361491538052),(668,16443416628),(681,1144046804959764569),(686,311992929939422357805041467422),(693,633897843965317323446612262942),(703,38388006895667805359087654),(705,1153054011597529264),(708,563003283292266521),(710,4612122914324849532953),(712,1108012517094359175),(717,1153045213423599775),(727,4612082381927599218717),(733,314474553264218049226603929629),(742,131956026753228),(743,8302030241949530955840),(744,4686036005153149476917),(751,134156593717453),(758,1135039063399170220),(764,1139542661952815261),(771,2352920464969228040671787516952596),(776,1144045712428351662),(779,9297771570876174303316),(780,2007092),(789,633902075796053849198806286529),(797,1148549860200906950),(804,130568490055422470280331314),(805,1144030863786229849),(809,314471831225602389870454767636),(821,1085491220154163353),(832,9445872477611964604468),(833,1139514621251829812),(847,314474552046588804282506936349),(852,1711436585125765173),(861,37783433354930146722947097),(877,990909030104334388),(882,105557411676190),(883,314473646274561299195126587417),(884,9298167940976811319452),(906,11437553313092724842521),(911,1022420481855488052),(912,21103847425351937794003856275733348372),(913,314474552489432276835339001887),(914,1022418281489924148),(915,14295277620),(916,139101174472756),(917,3547445),(919,64876890751001),(923,3449113),(924,3514649),(925,3547417),(926,17047535735),(930,3514655),(931,3252517),(932,11363757329598631878681),(935,14499618272979467206722),(936,1783483730447679532),(939,1842030525603495980),(943,9076897086833690108082),(948,3137847),(950,3547447),(951,64876890726425),(952,106115556941876),(959,106390084249001693230137369),(960,9482765964655509372982),(962,126035018231867610875183154),(972,17047142519),(976,139648245465214),(982,3514721),(985,1966243),(989,5608481308422950846488),(998,9002857885865813893172),(1001,15167692852),(1004,3137857),(1005,77380587498725151291490356),(1006,702645114753810485),(1008,11843381719552337100862),(1011,114852565098911131373150253),(1014,1085494518890045575),(1016,140204713058511),(1027,15503991003),(1039,14610298723676822274079),(1044,1265559877963939895),(1050,15503646772),(1051,5756068777312087449624),(1058,9335088446319585181724),(1064,56630754844697),(1077,292173496529780003264486694941),(1081,132506251755653),(1082,117111142899764),(1084,871547570167862407739535269919),(1090,1080950232232017972),(1091,105565330546713),(1092,314471831225602389870454898708),(1107,140754468741339),(1108,100065759207481),(1113,38388006882151508784439321),(1115,828750302635253896),(1116,134155922079877),(1119,119860459266210),(1120,4686035998006323879967),(1121,1080985420899664029),(1123,53332018651189),(1125,64877092053017),(1131,1157564208629153856),(1136,17114505423),(1141,66498779315106999467942022),(1148,16107044928),(1150,132506252222623),(1154,17114734823),(1156,981901280825409620),(1159,12544348973408136634435),(1169,140203907670182),(1180,131955623100457),(1183,9408924967160811716770),(1189,131956831862838),(1190,64877092315192),(1196,77378373727307818400473245),(1202,3383607),(1204,3416445),(1205,2535603292888472296343975930331168),(1208,126456722620457),(1209,3383679),(1214,1067469668241768532),(1219,2576175539735826751408600114397213),(1228,64877092077621),(1229,3416405),(1230,2352999702804366491168061698342932),(1232,1144046262788145329),(1235,2287643992259098345492),(1236,84628386437726846977253396),(1242,279803768724218858952743911441),(1244,1139543211976663193),(1248,14093884498194169970750),(1250,96717644530288698027540505),(1252,11437377678205419708454),(1254,9297843613625530097688),(1255,132506252263560),(1258,2576175539735826751410799204818976),(1261,139649050722388),(1262,8523251547150365376678),(1263,11806488200064943972400),(1266,109412279795844),(1268,12544200349672429617172),(1273,5906030645),(1274,1098995421161300116),(1275,633902378027517747959585759394),(1278,3416373),(1283,117111746961555),(1285,64877092151349),(1286,725165861937872960),(1290,139104396099809),(1291,134156258173124),(1293,1153060609002946736),(1295,8892402623948336406704),(1302,10268737566),(1308,1013430876397371551),(1310,11400650854583918886972),(1312,21104030021515892747557267085877198886),(1315,16980394189),(1318,139103388934308),(1319,7822284264151601283133),(1320,292173496603584994507925897248),(1321,2535603292888287675761057946026020),(1322,1148550411634614448),(1327,131956831666206),(1329,11843372710703680684092),(1330,2535603292888472287334577115463712),(1331,93091568025198314727579684),(1333,139102919057565),(1340,9335160520960953245874),(1342,14020097521899197399100),(1343,314474552489270129104798400543),(1348,2352920464969264934159934936055828),(1349,38388006895680449608409117),(1353,2535603292888877994092713793224736),(1357,4949467541759335415035345249148948),(1358,102763233088753752615854100),(1363,981897982156128310),(1364,37782916774056632907137044),(1374,864776896871931929),(1376,2793753),(1384,69826773712952),(1385,14020088513050473570349),(1386,1153054011731583152),(1387,6715317487940734992405),(1394,127008694223055),(1397,138554573111420),(1407,1153045214363123869),(1409,828750302903738501),(1412,126454038077464),(1413,63777580449847),(1414,16913170549),(1417,139104396042404),(1419,140204713058492),(1420,105565330546729),(1430,1153054011731746992),(1434,1892518),(1436,96718751334932021088878623),(1437,134156593676493),(1438,68010268698597895616839708),(1444,14905446628856040955950),(1446,131951194325124),(1453,9372080965826292457557),(1469,14020088509750529458235),(1476,1148557009375445182),(1478,14020088509750529499195),(1479,1153061709319430303),(1483,9482446177196128600118),(1487,1157494381789184064),(1495,1148550411634614491),(1506,15503966421),(1507,15503851656),(1510,106390084249006641368006681),(1511,309514329408786541970809102356),(1521,13960265861),(1523,633902378359595187678180262094),(1526,114362498449543),(1530,96716463925153882997776413),(1536,16174915748),(1540,132505447014536),(1551,563014831117606968),(1558,1139534415615606868),(1560,123709353599124),(1562,531488533408841753),(1563,123709823770784),(1564,46733002727449),(1565,531488533610242103),(1572,1153054010859307228),(1573,1040453570586206340),(1574,132506251894917),(1577,5756068766866458976280),(1580,531478088048377909),(1581,531478088048451637),(1583,64877696294968),(1586,6715317451105015078933),(1589,1949927),(1592,123708817047688),(1594,48384216334391),(1595,1139543211977179300),(1598,1098995421160874117),(1603,135254830104711),(1608,139104396001444),(1616,16980287693),(1619,131951864651804),(1624,139654083887145),(1630,77380624486822979638263982),(1638,16175128801),(1640,50478740777295149074391069),(1646,531488533610160169),(1648,1153054011597119655),(1650,9445872500151751557277),(1652,9335151509363181977757),(1654,15347983837391013478448),(1658,8486204891529061244949),(1659,8486204919017993052181),(1660,126458870366249),(1664,131956428505129),(1696,131956831289385),(1702,131956831617048),(1703,131956831649820),(1704,131956831944768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c140de82c30029 0x2fc0af413d8bee 0x2b5409e41558646 0x4f615385f70e0a) (w 0x4840568017012e 0x2d204bc017001a 0x1a4c37185a308de 0x3403b81ec815b)) (q (w 0xfe446d4077812e 0x1a8203bc01700ee 0x16ac2eb8405043e 0x168c0f286190b4e) (w 0x23441a281ab0cde 0x40a05ac6bd1192 0x40408489dd03be 0x2d415c832f0402))) (q (q (w 0x5c371807701ee 0x5203bc3a7012e 0x1fc437e823f037a 0x5c4828076816b) (w 0x57e2d183d080ef 0x5220c5c8870d41 0xe9c1e540138026 0x62c40841998d16)) (q (w 0x19bc00b819901ee 0x1dc173868b074e 0x6ce61d88e48317 0x17dc05a82e70025) (w 0xefc40840138d26 0x340098199029a 0x5c0c58077012e 0x19bc03b868b0366)))) (q (q (q (w 0x9840814013874e 0x22e4151846f0482 0x19c0f286190bbe 0x3ac34986e30b46) (w 0x2d615c844880ef 0x16ac23784690c75 0x168c0f286190b4e 0x4f400b80970842)) (q (w 0x482009c0170026 0x3ae00b8097801a 0x3dc12740138026 0x46400b40f7802e) (w 0x4864f988ce8207 0x4c48880f70206 0x4f42fb8110827b 0x4460098121002e))) (q (q (w 0x4f4088814d049d 0x25c00980171222 0x340564111802e 0x1a2c188801f002e) (w 0x244407b8103119e 0x5bc47140ad8026 0x7c0098017015a 0x205c46783170d16)) (q (w 0x2b44718037016a 0x2444088801701ee 0x44403b80eb0026 0x3502009c00d002e) (w 0x4a00bc0130b8a 0x153415840778b8a 0x5417e8a78815b 0x7642d18679148e))))) (q (q (q (q (w 0x250400c8693098a 0x1dc1d380170026 0xe9c07d8018816b 0x3d442e401980ee) (w 0x6414c88f881d7 0x1dc49280b50d7a 0xd0a00cc017012e 0xaec3af40b5910a)) (q (w 0x236441a801681ef 0xc9c58580770032 0xe9c337801311da 0x5e03b804100ee) (w 0x5c00980971a81 0x1dc405a401780ee 0x4c00b89388033 0x249c0e3891e802f))) (q (q (w 0x33d4072893080ef 0x1a2400b800d0122 0x2e24056883c812f 0x2414125893101ca) (w 0x5c00685c300ee 0x4c19383c9074e 0xa14482893080ef 0x3403b80ad8b86)) (q (w 0x1de1c980170026 0x92c42c86fd171d 0x4c2e189051262 0xf2405ac3a7002e) (w 0x4c00680ad00ee 0x8844984077802e 0x4c00685c3120a 0x5c30986e3173e)))) (q (q (q (w 0xf5203bc077015b 0x1444072ca0b14c6 0x40e1af866f030a 0x5c2e18905123d) (w 0x1dc00983270206 0x24141254103874e 0x3ec40d4111874e 0xd7c07241218b86)) (q (w 0x5c055811081cb 0xc9c28880e50792 0x19bc1d380770026 0x215c08388d08157) (w 0x234a055c1030156 0x20d409040e5920a 0x298c35041038026 0x44c2c5411187aa))) (q (q (w 0x1ec41c388790682 0x1cec4cd89690efa 0x207c02487350e72 0x20d447d811106c2) (w 0x6142e180e50206 0x19bc00b8613072a 0x38c2888013064e 0x44e08388588223)) (q (w 0x4442e180e5106a 0x2ac00983a7002e 0x2cec00a411180ee 0x44417288d08243) (w 0x392055c0130156 0x44600b80130b86 0x20f438281ad0669 0x2f3a09ec8e71036)))))) (q (q (q (q (q (w 0x4f405f820502fe 0x16bc08885c3120a 0x5c009800d0642 0x53601b880e8223) (w 0x2f341c383410371 0x5be487817f0092 0x239a0a6c14d1191 0x170c072812f120a)) (q (w 0x184c00981110317 0x5dc41e4111802e 0x170c482885911ce 0x4c00683210b5e) (w 0x1dc0558111002e 0x184c009818b074e 0x33e203bc0ab002e 0x2ac03b88e50542))) (q (q (w 0x24a03bc0170026 0x1bf45c487f1047e 0x337400940938d2a 0x1dc34583a70cde) (w 0x197435a812080ef 0x1a542b286f50c9a 0x2ae00b80f30e06 0x82203bc39300ee)) (q (w 0x3122021c9230086 0x3ce2b28703078e 0x446164835f19d9 0x61458b83511511) (w 0x44405a8931012e 0xe9c03b866f002e 0x170c48f83270792 0x157204bc6410026)))) (q (q (q (w 0x1342c58475087e 0x1f9c2c284cd02de 0x25a428b87370f5a 0x1dec3be85111336) (w 0x1444e289310ef2 0x18fc04b81030126 0x184c00686e30c7a 0xc9c1d380770cde)) (q (w 0x247c071801701ca 0x1a8400985c311f6 0x4c19383a70cde 0x24e4828016809b) (w 0x4441dc404d809a 0xc405e8930812f 0xa1415c861903d6 0x1de432089fd012e))) (q (q (w 0x21640c283d30d42 0x19bc00b800d123e 0xc9c1d385c300ee 0xf0c1de89050026) (w 0x5c00680e5009a 0xd1a018c0130b86 0x1fec31f81951582 0xe041a883ef0d42)) (q (w 0x16bc41e813d017e 0xed409780ad0642 0x39448288e70e0a 0x184c00686e3042e) (w 0x4c2e1866f002e 0xc6018804d874e 0x1de345866f19b9 0x19bc1d380d70061))))) (q (q (q (q (w 0x17c43940318026 0x40414f803d037e 0xc940d883c30212 0x170c30988d3014a) (w 0x2ac00b87030026 0x99c4fb405f8062 0x17c2fb8baf0086 0x5c3818013001a)) (q (w 0xa7a02fc0310156 0x30d440d409781e2 0x5c2e1866f012e 0x1a2c018801303d2) (w 0x17c173804300be 0x5c00980310156 0xd5402487508063 0x1261ab8b7a8087))) (q (q (w 0x46a02fc6fd08a9 0xc7c35f40ab81f6 0x18f44b48517171a 0x10c08940ad8c7e) (w 0x1de439a80fb1036 0xa0c13e88fb1256 0x10e02880310026 0x144433780ad0d41)) (q (w 0x144055804280a3 0x1fec255805f1262 0x234c143827d0506 0x170c10c804d123e) (w 0x9ec00b86130026 0x4c06b83a70062 0x10e04983a70cde 0x24c2026c35f14a5)))) (q (q (q (w 0x4c2e1809301e6 0x2aa2028c043002e 0x33dc28385d709da 0x29462485831036) (w 0x170c0b587fb095a 0x1c0c13d800d0aca 0x14402181e9002e 0x1460188013050e)) (q (w 0x5c018827b14a9 0x8cc49f405f8086 0x159402f85c311ce 0x9ec021870300a2) (w 0x5c009800d0062 0x170c48289128063 0x4e01880170026 0x5e18e830b1191))) (q (q (w 0x3c420a80d90501 0x12dc34a8c8717ce 0x238417985cd0812 0x1c400940318026) (w 0x328415680fc8087 0x1463d984b70d2a 0x27945a680590869 0x1b6c43a88c30dd2)) (q (w 0x10243d984b70e4e 0xd144cc405f8b9a 0xbcc02f8d510122 0x10c47080510e32) (w 0x230c6a740918026 0x24e575858902a2 0xbcc02f80fb1a9a 0x24402888e10e32))))))) (q (q (q (q (q (q (w 0xbcc02f821d0026 0x4c47080510e32 0x9e0f2802680bf 0x1102048c0ff0079) (w 0x238404980a580e2 0x9ac02f804100a2 0x17c020823d0026 0x321c067801304d6)) (q (w 0x17e00984b70d2a 0x14438c80311a99 0x4c135802909de 0x294020403180be) (w 0x9ac01484ef0062 0x8ba014c05f0026 0xa2018c06503ce 0x22fa014c013178a))) (q (q (w 0x122424989e5140e 0xa202fc00d11c2 0x2062014c0130012 0x1312052c91f10a2) (w 0x12dc34a8c87041a 0x4c5e280290026 0x2f140288aea8157 0x162465340518026)) (q (w 0x2f14273805f1a9a 0x3ec01484b70d2a 0x14602880ab0026 0x240288d010051) (w 0x321c06740298026 0xa400984b70d2a 0x208a014c01304d6 0x108415b40519942)))) (q (q (q (w 0x1ac604405f9a9a 0x4c03880508157 0xa42b9856d002a 0x10c204805e80a3) (w 0x15cc2b680150026 0x2402886bd0052 0x108421940438026 0x10c447587dc80a3)) (q (w 0x10cc248806508c6 0x3420484210872 0x17c004809280bf 0x15b400a80131942) (w 0x10c08680290ae6 0x168c13283dc815b 0x328402180930cfe 0x15cc2b680150812))) (q (q (w 0x2b400480130052 0x2fb401e40438026 0x21d407086e913ca 0x328420489f50db6) (w 0x12dc02185390e4e 0x15b400a85650026 0x10e00680290ae6 0x2ac24f80510149)) (q (w 0x15940218409005e 0xa42b9856d002a 0xb7c02f402f8026 0x54017892502f2) (w 0x159402185730ada 0x2492017c0130052 0x4c2e2817905ee 0x15cc2b680150aca))))) (q (q (q (q (w 0xbe01780430052 0x10c017823104b1 0x4c01485650ae6 0xbe0ed80b08053) (w 0x10e006870b0449 0x181a028c1071009 0x3ec028405f856a 0x56431b886a80a3)) (q (w 0xc6c05b835d0566 0xe5c3488a508127 0x2961af82b3060e 0x168c33b85dd0135) (w 0x1e603c891e8137 0xf3a023c38d008d 0x22dc01e40ab8fc2 0x1ac58180f9015b))) (q (q (w 0x2d62538a388163 0x205a05ec9731381 0x2d6c48e40d7939a 0xf44d0844c81b3) (w 0x81c08085b9084e 0x1a742d1820104e6 0x38e629881681c3 0x39633a8a3d0595)) (q (w 0x1afc32380bb08b5 0x266c4b484cf13d2 0x2a7405f867713fa 0x2ee05f86771336) (w 0xc423581690bd9 0x3f6032815a81e7 0xeb2081c00d0481 0x344ac4111801a)))) (q (q (q (w 0x48600683788237 0xdc209ec00d090d 0x343414151801a 0x56e00688be82b3) (w 0x1f6a0b4c00d19c9 0x34076416b801a 0x5be0068c4a81db 0x14ba0bbc00d0821)) (q (w 0x340b84185801a 0x33600680cc82e3 0x34a0c5c00d13c9 0x3402e40d3801a) (w 0x666006825480bb 0x82a0d6c00d0435 0x340e141b3801a 0x4c62108130801b))) (q (q (w 0x29f43eb876d09c5 0x1a44183835d0732 0x4441f641b98cea 0x125420d8402837b) (w 0x1f5c3b682ec8383 0xc1c159868f14fa 0x6f20e1c35f072e 0x6f608d819f0536)) (q (w 0x24c2089c11311a5 0x1b020e3c8d30426 0x74e3528a7d0a3a 0x46c0de829102a1) (w 0x34606880fc8237 0x3ca07ec3070981 0x3ce20981e718e2 0x2702095c70f0255)))))) (q (q (q (q (q (w 0x206a0a8c3cd0fb2 0x125c00a41bd80e2 0x19402c803c83ab 0x76e0fb81ee83b3) (w 0x23720eec2cf1235 0x208a011c00b0046 0x2372005c3890016 0xa449941df8052)) (q (w 0x26e33c809a83c3 0x25120f1c55f0029 0x147402441eb8052 0x2182024c6710d52) (w 0xa447841ed8052 0x7c6014892883df 0x24320fac0291279 0x5944ef41f78052))) (q (q (w 0x5961ad831d0ce2 0x19e450b82af0069 0x10742d18b130bba 0x1e441e40358e12) (w 0x77448840799262 0xa4011892883bb 0x12fc0ec402383d6 0x99c22884e70876)) (q (w 0x8062108699100e 0x15c276826b03b9 0x9ac489420389de 0x81e0838854840b) (w 0x82e2768209919e 0x4e2106c26b07ad 0xa44a142138e12 0x8661358918842f)))) (q (q (q (w 0x7240ec819911e5 0x23ec0fb86870202 0x6dc4674199810a 0xd440ae83908393) (w 0x2e400a80a70126 0x64c57288cf10aa 0x12fc051810101fe 0x2f1c03481d90fee)) (q (w 0x9ac40383c504ce 0x15c10182050842 0x1a1c1b784ef09da 0x8e44f940938646) (w 0x2e60498029014f 0x108405c81b703bd 0x15a049c09303c2 0x2e627784ed040a))) (q (q (w 0x233c13384f30309 0x15c0aec26b100e 0x64e21084ef09da 0x2b44277820d00ad) (w 0x2e44f941f783d6 0x9ac01a89188407 0x4dc27780570b8a 0x1a2c19186710d42)) (q (w 0xa405380930406 0x29e25081d4806b 0x15c05c842102b9 0xd41b784ef09da) (w 0x23c42e281748173 0xdb20aec1df0052 0xa4261817713b6 0x171404d821682ef))))) (q (q (q (q (w 0xc8c39a89fd1336 0x26c19189a88137 0x77c0bb891d017e 0x756014823903c2) (w 0x40402989cf1961 0x13c40081d51252 0x5dc48e80bf0136 0x8e40ef842102ba)) (q (w 0xa404980b903c2 0xc8c33881f7006a 0x232a027c515006b 0x1a24135805380ae) (w 0x24c09b81dc8127 0x8c0f740938646 0x4a2049c0930047 0x129c23b80ed058a))) (q (q (w 0x15c10c826b119e 0xd740c486531196 0x24c34485b10ce2 0xd42e086e3009e) (w 0x26e0bc89108127 0x5a2049c0b70125 0x9ac41c84770526 0x26c10c87090126)) (q (w 0xd42e0804f0b62 0x23ca049c323026e 0x170c04940b984d6 0x9ac48e4093806a) (w 0x1dbc094c0291252 0xd4344804f0126 0x24e04f803c806b 0x13c493826b1235)))) (q (q (q (w 0x13e1918137006a 0x6a415580870125 0xd402781ea810f 0x13bc027c445006b) (w 0x27e01488428127 0x13bc01a83230265 0x5a608c81de82bb 0x24e04981e102ba)) (q (w 0x21a0aec0131239 0x214404940878956 0x13cc0b7409389de 0x24a440384210ace) (w 0x7b409484c30026 0x24c027816f83c2 0x12d400181da809f 0x1d5c3a881870c92))) (q (q (w 0x25944b98045073e 0x1cac2ec86150a1a 0x1d2435d80e50eb6 0x1a1c191867106d2) (w 0x244a001c2b30d4a 0x11641e885901be 0x215406fc0ff08a5 0x15c309804504d6)) (q (w 0xc022c4ed0126 0xe27680350dc6 0x5bc00181930225 0x2152001c093009e) (w 0x9ac27688e311fa 0x44e04980e580ae 0xe027800311f2 0x13c089804511f1)))))))) (q (q (q (q (q (q (q (w 0x5bc3718003016e 0x23f449440038126 0x111401481ef03da 0xc2e088f901ca) (w 0x2452001c093006a 0xc8c0fa826b026e 0xe04980031242 0x1e1425a8001005d)) (q (w 0x1d5c3a881870e8e 0x2b4c09b813b0092 0x156c4fe89690fc6 0x3543b3876d0ab2) (w 0xacc1d187151166 0x1a9434383230ce2 0x247c08c88d08003 0x244c21081c8805f))) (q (q (w 0x4017813704d6 0xc04980350646 0xa9c50f40018332 0x12610088e6808b) (w 0x15c2f784a7008a 0x1db43f186a11382 0xc8c33883a30e2a 0x9ac467404f8d0e)) (q (w 0x234c0c9816281ab 0x13c01780490362 0xd4191800111f2 0x14a000c0030126) (w 0x9ac471402f8d0e 0x27042f780450093 0x1c543b687e3026e 0x129c34383230746)))) (q (q (q (w 0x3540d88048809f 0xbc02781370093 0xc8c00085c111f2 0x60018093006a) (w 0x19c43458c350251 0xe0b480930646 0x1a82017c4b30141 0x1a24014804f8472)) (q (w 0x19c4000800303c2 0x13b448a40018646 0x24840fa826b02c6 0x24c01a83230002) (w 0x15642ad81d28003 0x1de42e380ab12d2 0x5f409f827f073a 0x2fc1af83230ce2))) (q (q (w 0xe3528687016e 0x9ac029c33b0411 0x2fc05c80030143 0x39601a80930002) (w 0x39404f8c3102b9 0x39605b80bf015e 0x39402b816303e1 0x39604980350646)) (q (w 0x13b44b480b903a5 0x1de42e385590ab6 0x4fc13f83b3038a 0x44e1af83230ce2) (w 0x8a2050c04b0142 0x25cc4fe8969049a 0x1de422e805f0ab2 0xe741d982790eee))))) (q (q (q (q (w 0xc8c338813f04fe 0x624352868706be 0x354135820680bf 0xd7c33881890ca6) (w 0x2e404980a100be 0xd400080e50096 0x28402b81628143 0x28601a80930646)) (q (w 0x5f446586410491 0x30e40ef810710c2 0x9ac009864b123a 0x41af80a103e2) (w 0x601a83230126 0x232a049c5c511f1 0xa2a050c6870416 0x17c05040e589da))) (q (q (w 0x62432980e50172 0x17e1af8671016e 0x2e402980030225 0xe2bd805f0096) (w 0x238c42a88fd0125 0x13b42d7404b8006 0xb1c48940538646 0x12406a86130b82)) (q (w 0x1b8c029804b0512 0x4dc02540538006 0xd4000826b0646 0xc2e280488097) (w 0x23e438782448093 0x124459854d0b8a 0x14c4718839036a 0x333447340038006)))) (q (q (q (w 0x4dc00140498b86 0xd400083230096 0x13bc02b400384d6 0xc029c1630097) (w 0x572001c0350646 0x17e10b84ed0012 0x4c4658ccd0e79 0xc02f82170012)) (q (w 0x85a02fc0010b8a 0x40404340938012 0x2ec39a81951002 0x27cc1b381ef03be) (w 0x36405f83810b1a 0x7b40498013123a 0x162404f86bd0646 0x15541b54087842e))) (q (q (w 0x1ea44ce81950efe 0x232c05d863f0e6a 0x2fc1c0815506ce 0x24c009891d01b2) (w 0xc8c338808702fe 0x7c402585c50d7a 0xc000803500be 0x304083880e8003)) (q (w 0xa441286a51006 0xe000826b102e 0x14940ad8be30121 0xc0d0811f016a) (w 0xe2538567020a 0x2044041807504f1 0x38c060880f0362 0x205c35286711006)))))) (q (q (q (q (q (w 0xdfa01ac001100a 0x156c4fe8969049a 0x1de422e850b0992 0x2ce454982790156) (w 0xc7435286870ce2 0x158c0f1404b873a 0x17e03481470706 0x1f9450581810095)) (q (w 0x205c343809900be 0x20840018035100a 0x4014882504d6 0x6d40e683f6810f) (w 0x21c40880918e1e 0xa44128003006a 0x441084a704d6 0x204404888028007))) (q (q (w 0x129c001835f06d2 0x502001c0011042 0x2084343831d183e 0xc40c8029104a) (w 0x41c1a540358002 0x1a1c0048817183e 0x20840008029104a 0x21e00080031032)) (q (w 0x1f92048c0010191 0x60c40180e900ba 0xebc4b58a8b0696 0x24440b80d7049e) (w 0x204404388050aae 0x1a9435e8671006a 0xc40c8029104a 0xc412d40358002)))) (q (q (q (w 0xebc182834b04d2 0x20441538009102e 0xc40c803506be 0x44108029104a) (w 0xabc076880e8007 0x159c00d81a51112 0xa441286710692 0x11dc13d870904d6)) (q (w 0x153409c40358002 0x19c400d81bf0e42 0x20141ce808304d6 0x401488251022) (w 0xb0408b80148037 0x1c2445385370242 0xd7401a801a80bb 0xa4c154805d1006))) (q (q (w 0x1c2423b881104f6 0x2e00088230016 0x2094343800902ad 0x2c00088190052) (w 0x6e00088210006 0x19c4004824f15a1 0x20840058819104a 0x6c40881750696)) (q (w 0x401480031046 0xa406f8d4c8007 0x2e00180010c26 0x76425f8ae5082d) (w 0xa44038267178e 0x184c6a680030c26 0x203a00dc0010006 0xd60008421036e))))) (q (q (q (q (w 0x7cc1db876905d5 0x1a1c6358b350bde 0x206401a805d8746 0x209400588050036) (w 0x184c6a680010052 0x382005c0010006 0xc141a58d4d0052 0x400186130016)) (q (w 0xc6668b088007 0x9c4308400b8002 0x2c410401b81da 0x206400185c50002) (w 0x12fc016400b8002 0xb634c841708a6 0x2c410800900f9 0x209434380030642))) (q (q (w 0x171433880010052 0xe07d80018006 0x2005c0210001 0x2c48f892f012e) (w 0x1d6c4b28122806b 0x13240e1407d8612 0xc2c33880fd0266 0x7441cd803c810f)) (q (w 0x28b2048c0f101f2 0x9dc41e808701a2 0x78448f807d00f2 0x1c4489800311a6) (w 0x2c01a80010c26 0x4407980ac80f3 0x1e46a882ff0376 0x2c48f806b01f2)))) (q (q (q (w 0xd600080350c26 0x1e600080110121 0xe92043c0710001 0x2461cc868b0322) (w 0x19c402681cf1481 0xd7c159830b0d4a 0x20e44dc8918809b 0x33a448440939222)) (q (w 0x246433c83830382 0x21c48d883912fa 0x2862e0800100d6 0x28449888451225) (w 0x40968351075e 0x3d442a40ab8016 0x40438c5b015b 0x2ac00580290e7a))) (q (q (w 0x3d442c40918122 0x24600b80908157 0x2baa049c0930c2d 0x40058927012e) (w 0x1cf40468a0a816f 0x4035800b0052 0x1c061802e8173 0xd4c5a480810ea2)) (q (w 0xfec0c08b3902ce 0x5940d187fd024e 0x1d143bb800f00b6 0x1ec20981e713fa) (w 0x1d9c3b58965003a 0x3c408e8123007a 0x30dc058893501f2 0x26429b81af1372))))))) (q (q (q (q (q (q (w 0xacc00b8001021a 0x100a003c1610732 0x129c1c188a702b6 0x2e4003883f0e12) (w 0x1ac0438093016e 0x404880350b82 0x1c1ae886a800f 0x5c00580290e7a)) (q (w 0x29ac1d040078566 0x20ec49288570706 0x764dc80ea801f 0x3c00e80f5104d) (w 0xd42e0806b016e 0x3d442f400f8002 0x69c109401d8002 0x9ac42a82190896))) (q (q (w 0x400e80b900fa 0x1c00780350b82 0x1cf462d40078122 0x1c4467800f8052) (w 0x229a00ec0010016 0x2a9c00e88d10f02 0x170403583830382 0x1c46988db1296)) (q (w 0x3162003c00b0002 0x2c1ef80290e7a 0x235c453401d8002 0xe0c00a801d11ca) (w 0x23bc6a8806b0382 0x5c0058001000e 0x2ac2d985d0800f 0x2c000857f1182)))) (q (q (q (w 0x2344f9401d800e 0x1fda017c00100d6 0x29441c818100be 0x100a02dc26b0432) (w 0x40d784a70852 0x1c4c57f814a80f7 0xa400081af00f6 0x157c2cc407b8d7a)) (q (w 0xe0c025801502e6 0x20fc4f981c1094e 0x9ec026850700f6 0x1ac017805b000a) (w 0x17041af810d0132 0x2f2025c001006a 0x2fd418c87770b66 0x2c014873d0096))) (q (q (w 0x12e01a839906be 0xbd202dc26b0159 0x129c59e855f0706 0x1ee61b800100d6) (w 0x166c2b58aff107d 0x141c03d871310ba 0x16c002827b009a 0xa408680990336)) (q (w 0x1ac01a85c10d7a 0x6e2002c02f0002 0x8640d380b50a0e 0x9ac00280c110aa) (w 0x17043528001005e 0x5c00e804b006a 0x25c4684005800e 0x252c03888cf18b6))))) (q (q (q (q (w 0xa439e8001000a 0x231c46440058016 0x157c2e78598802f 0x5c4728a0d094e) (w 0xe0c06084711066 0x354403581c107be 0x1c35280051192 0x3a002c00b0002)) (q (w 0x31343d040078016 0x85c48e800703e2 0x24cc0f785c100e2 0xa40058001000a) (w 0x140c0a280a0800b 0x494533817306a2 0x266405789fd09d2 0x75c17589a70ece))) (q (q (w 0xa9c116822f03e6 0x1cf433885c111f2 0x441e4800b0052 0x403582b30616) (w 0x244a003c5570746 0x1c41e80870562 0x1e4185800b0aae 0x32f4670822c800f)) (q (w 0x297c2ee82a70e16 0x1ac07a800710be 0x400880290016 0xa9c6a74007800a) (w 0x155c0f985bb045a 0x400883a314fe 0x1cf418580790566 0x2152007c00b0052)))) (q (q (q (w 0x1ac07a800f00e2 0xc2c4cc84e90002 0x1c00580290e7a 0x16bc0f54007800a) (w 0x1e40218553013e 0x17040388217123a 0x2c00080071266 0x1e18580050052)) (q (w 0x8bc1168cd10135 0x44005806b0256 0x170447c82a70002 0x4ac41d83c9006a) (w 0x1e41e485c111f2 0x4ac16c8001006a 0x41e485c111f2 0x4ac47c400f806a))) (q (q (w 0xd400781f10b82 0x141e48001000e 0x2e5c2f78a1a800f 0x155c545824311b6) (w 0x20c410a884d02f6 0x1e407a84e918ca 0x252c03882a7119e 0xf2439e86710b82)) (q (w 0xa446e8001000a 0x3e005800711a6 0x3c468812b1295 0x2c0008005000e) (w 0x244a002c00101f6 0x3e40004007875e 0x17140e389328017 0x1182007c0050b86)))))) (q (q (q (q (q (w 0xa400780118842 0x247c0038932801f 0xa400880050642 0x31f2003c0050b86) (w 0x3c003867b096e 0xa7c49740078002 0x170c2e280010262 0x3c401e8007000a)) (q (w 0x1fa003c00b0002 0x2c000800f80c6 0x4c40364007800e 0xc003400b801e) (w 0x3ec02e88c88007 0x23c41908001109e 0x23942e188e70052 0x142e288ed0092))) (q (q (w 0xe00080f50006 0x247c48984e900ed 0x408688d3037a 0x1182003c0050b86) (w 0x108407c803d001e 0x4003800f81e2 0x18ac3f6800a800f 0x1c3c253856306e6)) (q (w 0x1a005c1bb0cd6 0x1714020800b01f6 0xc01480050002 0xe08180f70003) (w 0x33c21180590871 0x40a002c001081e 0x168c2c840078522 0x24bc20780cf0d32)))) (q (q (q (w 0x2400085c50b86 0x79463b4005800a 0xddc0e540098002 0xdd4081400b8002) (w 0x5e38f85a68023 0x7fc1978039051d 0x93c63a401d8002 0xcf4014c80f102e)) (q (w 0xbe0008005060a 0x1ac147803f021d 0x8600081e50042 0xd601e8061021d) (w 0x1ac01a803f051d 0xbe01780208073 0x4c45487991299 0x140178817049e))) (q (q (w 0x3c62f848c805f 0x140098799000a 0xa41e4802f1632 0xf240178b19000a) (w 0xaf405182e08053 0x2044153822f03b2 0xeec0f286190042 0xdc412402f8002)) (q (w 0x238a01fc00103de 0x1418a8037183e 0x307c40b40418002 0xc5400281490082) (w 0x3c4b840418002 0x2042007c001006e 0x4020800f02e2 0xbc00280130f32))))) (q (q (q (q (w 0x82007c001029a 0x13a466e80010776 0x53401b88e30cde 0xa400280130f32) (w 0x8dc54d402f8002 0x353453285a306a2 0x1c8c402811b106e 0x52438880d70d4a)) (q (w 0x93c009857b0c32 0x123c00288170cde 0x20840f280330fca 0x7ec14740418002) (w 0x1f4c0ec803d0206 0x1c7c15e82bb04c6 0x1864020872905ba 0x5341dd800103ca))) (q (q (w 0x20440078013007e 0x4002802f0052 0x205c127866f19ba 0x140098799005e) (w 0x3e0008029029a 0x1c7c02a806f02b1 0x31c5898c91006a 0xa600081e50c32)) (q (w 0x18641298257002d 0x5e00081e5045e 0x272431c85b30dcd 0x20e43bb89650d42) (w 0x65c1a8838b079e 0x247419d891b0732 0x452017c0010026 0xbc17180af1052)))) (q (q (q (w 0x2c4c64889130cca 0x247419d83991236 0x65c00280130c32 0x13bc4a6800103ca) (w 0x233c09b81de805f 0x4c3cc802f0083 0x3c08688a9000a 0xbc20e848c805f)) (q (w 0xc00a4043800a 0x19c63585df0bf6 0x170c48985a30d32 0x1401786190086) (w 0x1e64277894d0002 0x43400288a90026 0x7f40b54003801e 0x244c2d18b35149a))) (q (q (w 0x15ec1e487170b82 0x247419d891b1232 0x40f280050026 0xac1388010802b) (w 0x29c180808b013a 0x14fc023819d02b6 0x79430c8a6b0bf2 0x53a008c00100d2)) (q (w 0x1534008823b082e 0x141c4da818f0fee 0x65c277857b002a 0xcec48d83991232) (w 0x4c48e83e510aa 0x1448c85c5000a 0xc02084ef129a 0x1e64007810d1152))))))))) (q (q (q (q (q (q (q (w 0x246a001c0050026 0x5618b80118266 0x5400080050151 0xc5c4a6800511c6) (w 0x4c3cc800f09de 0xf200ac003000a 0x43b887cd05f2 0x1c94012828c8057)) (q (w 0xec0158ad71536 0xce41538227045e 0x13bc086861903ca 0x140d588cf001e) (w 0x9600088db0d4a 0x94017c32b026d 0x232400988dd001e 0x1400a88cf0006))) (q (q (w 0xc00a88c902e2 0xc407340158002 0x40c14883e9033e 0xb6c08680050222) (w 0x79416e82bb057a 0x98c00083390c32 0xce400887290e3e 0x215418b84ef03ca)) (q (w 0x14009891d07ca 0x246447185c50002 0x3c00a8003000a 0x3c2778317129a) (w 0x4600280130f32 0xaec1178017000d 0x1dc400c82dd00b2 0x419c81e50c32)))) (q (q (q (w 0x10140af894a800f 0x123c003883109aa 0x79419c80330fe6 0x232400a800f11b2) (w 0x44467866f0006 0x23740178001000a 0x3c0098011119e 0x1640154003800a)) (q (w 0x18641538339045e 0xf2003c00103ca 0x3e00087d3020a 0x1440b85c301a5) (w 0x1e7427840118002 0x143428d874f0d42 0x9ec0a889870be6 0x2c3402a8a4f045e))) (q (q (w 0xa406380350292 0x21430c81e5067a 0xc4434885b1122a 0xdc471815d0732) (w 0xc0088839102e 0xd942e18001000a 0xc00289191222 0x419e80288023)) (q (w 0xabc24c82d4802b 0x5440c87090012 0xb8a00ac0010006 0x415e40178002) (w 0x9600086188033 0xeea014c0010571 0x409e402b8002 0xc60008680805f))))) (q (q (q (q (w 0x252019c00102b1 0x419840358002 0x10600087ba8077 0x522021c0011069) (w 0x409740478002 0x12e00080ca8093 0x372026c00101b5 0x408540558002)) (q (w 0x176000837480b7 0x792030c0010199 0x401b40638002 0x19e000833c806f) (w 0xce2035c00100e5 0x4047406d8002 0x1c6000832e80df 0x54a039c001018d))) (q (q (w 0x409a40778002 0x1ee00082d480f3 0x53203ec0010365 0x4013407f8002) (w 0x19c03980388003 0x2084013c063004a 0x170c02385b1002a 0xe62d88026802b)) (q (w 0x12c0c580590875 0x1560a180550082 0x199400c800f00b5 0xf42928358801f) (w 0x3fc08280b503b2 0xf040b98181100a 0x6b4007801706a2 0x30043f2805500ba)))) (q (q (q (w 0x2094031805f094e 0x9445480050026 0x2007c0031032 0x4140348089041e) (w 0x5cc0c680750fca 0xd8c34f89d504f6 0x3004007880301c6 0x16c41cc88a9094e)) (q (w 0x4c41280630ce6 0xe400280031032 0x2cb2000c011002a 0xa9c11380c504ea) (w 0x4408802b0e1e 0xe440c80630b62 0x2082000c5c30006 0x62e180010072))) (q (q (w 0x239400987990795 0x1402b8819006e 0xa7a007c0110006 0x94031806700e6) (w 0x5604b800e8023 0x400a8ccd1035 0x4c0164015801e 0x40078015125e)) (q (w 0x4dc4944001800a 0x24440008013062e 0x1ea007c003000a 0x1c240048c2d0932) (w 0x18200ac0051236 0x2416882af0932 0x7a004c0630e12 0x13b400280130f32)))))) (q (q (q (q (q (w 0x24000830f002a 0x4dc19d4015801e 0x400bc30f000a 0x8e412e4019802a) (w 0x6400fc0050026 0x40a00ac0150002 0x285423b803104e2 0x333449887090016)) (q (w 0x4341e482110b86 0x3c00a80170017 0x7c00540178002 0x5c000800f002a) (w 0x31413a82268017 0x5603682a7008a 0x7bc002813711c5 0x33342538015062e))) (q (q (w 0x3c005800100c6 0x77409b8022802f 0x661898003000a 0x170c00fc1371225) (w 0x13c6668313000a 0x2c00780190cda 0x1e6400080170626 0x4da005c0050026)) (q (w 0x2464000800f862e 0x2c10b80050016 0x234400888d88003 0x2e000880f0006) (w 0x2c46c8ccd04bd 0x2e001800111a2 0xf240058887026d 0x2e0028001119e)))) (q (q (q (w 0x2a6c2d184a70029 0x20c456b86a50a32 0x18c004800711b6 0x13b408688c9004a) (w 0x234446c800b00fe 0x1400088cf0006 0x1c0f48136800f 0x14467800b00fe)) (q (w 0x1e001800111a2 0x4003801311b9 0x19c0104001800a 0x1c186894c800f) (w 0x15c00289110d1e 0xc40c803711ca 0x140078910800f 0x3532003c0070006))) (q (q (w 0xb40008613004e 0x1c37180010c26 0x7c2e080008013 0x260048005062e) (w 0x184c00386e30059 0x2003c0090002 0x1e00380098b8a 0x4c412802d004d)) (q (w 0x7c40008613000a 0x1e64397400b8006 0x140ae80050026 0xfa005c0070016) (w 0x1c00983170622 0x1e004800b000a 0x252a004c0131049 0x4c0008613005a))))) (q (q (q (q (w 0x14003800311a2 0x205c00e804c8003 0x1c403c8063000a 0x1a7400640038002) (w 0xa4023803303f2 0x403b807100c6 0x2e0fc800c800f 0x246c64880330cae)) (q (w 0x18c01480051232 0x36000807700e2 0x5b2005c00b0065 0x14009873d0cde) (w 0x1c007c0010086 0x13a402b4007801a 0xec039803c801b 0x40388063004a))) (q (q (w 0x20c13c80508023 0x1dc1a880050012 0x424008806f0792 0x4402085190002) (w 0x403880790212 0xe00380030ce6 0x21ca004c05302b9 0x56253818500ca)) (q (w 0x1419480090002 0xc00380051232 0x4c39e816c8013 0xc0008043000a) (w 0xe00380090ce6 0xf2003c4eb00ad 0x1e401480350096 0x89a004c00100e2)))) (q (q (q (w 0x238c153802f03f2 0x1c403180051232 0x5e001800100ee 0xa403e800b11dd) (w 0x403b807100c6 0x2e000869d0006 0xb9c0f780b30dc9 0x20cc28c867306a2)) (q (w 0x2af400b80070016 0x1f4408800911ca 0x42400880770d3a 0x23b400a80030002) (w 0x403b869d00fa 0x3c03540038006 0x42400880030c26 0x140a740078002))) (q (q (w 0x1c00080030086 0x1a7403e8d50800f 0x184c00080770086 0x170c001c0070006) (w 0x1400080431226 0xc9c00686a0800f 0x14009873d0cde 0x1c00080030086)) (q (w 0x7a409b8046800b 0x11da004c0070006 0x40218a150036 0x10c6a086e30012) (w 0x1600180050002 0x10c004c5c303c1 0x171400280030002 0x340b140058006))))))) (q (q (w 0x2e0018327000e 0x24bc40d80ef053d 0x400180430b86 0x4dc00185c50016) (w 0x240018327000e 0x1400080030086 0x170c02488e6800b 0xc00080430b8a)) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h52 h60 h64 h75 h100 h107 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u101 (R u65 Z1703 65) 101),Z2842⟩,⟨⟨Z305,Z4003,Z305,Z305⟩,Z1191,(R u101 Z1995 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u107 (R u75 Z554 75) 107),Z4093,(R u107 (R u75 Z554 75) 107),(R u107 (R u75 Z554 75) 107)⟩,(R u75 Z1386 75),(R u101 Z2320 101),Z3294⟩,⟨Z785,Z1540,Z2448,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u107 (R u100 Z1799 100) 107),Z2895⟩,⟨⟨(R Z429 u11 11),Z4023,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1222,(R u100 Z2050 100),(R (R (R u60 Z3075 60) u64 64) u188 188)⟩,⟨⟨(R u75 Z597 75),Z4135,(R u75 Z597 75),(R u75 Z597 75)⟩,(R u60 Z1409 60),Z2356,Z3327⟩,⟨Z807,Z1571,(R Z2511 u50 50),Z3745⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3959,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R Z3180 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4163,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1445 u124 124),Z2376,Z3458⟩,⟨Z825,Z1597,(R u60 (R u52 Z2652 52) 60),Z3835⟩⟩,⟨⟨⟨Z181,Z3980,Z181,Z181⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨⟨Z504,Z4066,Z504,Z504⟩,Z1338,Z2168,Z3210⟩,⟨Z724,Z1515,Z2411,Z3569⟩,⟨(R u114 Z922 114),Z1642,(R u114 Z2792 114),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3921,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R u100 Z1749 100),Z2852⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,Z1200,Z2009,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u107 (R u75 Z558 75) 107),Z4099,(R u107 (R u75 Z558 75) 107),(R u107 (R u75 Z558 75) 107)⟩,Z1397,Z2332,Z3304⟩,⟨Z789,Z1544,(R Z2460 u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1038 u116 116),(R u107 Z1811 107),Z2905⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4029,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1227,(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨⟨Z621,Z4140,Z621,Z621⟩,(R u60 Z1413 60),Z2362,Z3337⟩,⟨Z811,Z1579,(R (R u114 Z2590 114) u116 116),Z3759⟩⟩,⟨⟨⟨Z149,Z3963,Z149,Z149⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u57 Z2929 57)⟩,⟨⟨Z489,Z4050,Z489,Z489⟩,Z1310,Z2130,(R Z3184 u64 64)⟩,⟨Z693,(R u85 Z1478 85),Z2380,Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3984,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨⟨Z508,Z4073,Z508,Z508⟩,(R Z1362 u11 11),(R u60 Z2235 60),(R Z3234 u64 64)⟩,⟨(R Z747 u11 11),Z1519,Z2416,Z3575⟩,⟨Z926,Z1653,(R u114 Z2796 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u100 Z1753 100),Z2858⟩,⟨⟨Z366,Z4014,Z366,Z366⟩,Z1213,(R Z2034 u36 36),(R u57 Z3014 57)⟩,⟨⟨(R Z586 u11 11),Z4115,(R Z586 u11 11),(R Z586 u11 11)⟩,(R u60 Z1401 60),Z2341,(R Z3311 u124 124)⟩,⟨Z793,Z1551,Z2469,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3945,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R u100 Z1857 100),Z2909⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,Z1235,Z2064,(R u121 Z3137 121)⟩,⟨⟨Z648,Z4152,Z648,Z648⟩,Z1423,Z2368,Z3408⟩,⟨Z817,Z1584,Z2594,Z3764⟩⟩,⟨⟨⟨Z173,Z3967,Z173,Z173⟩,(R u85 Z1103 85),Z1905,(R u121 Z2933 121)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,Z1314,Z2141,Z3199⟩,⟨Z703,Z1500,Z2386,Z3521⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1630 u64 64),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨Z261,Z3988,Z261,Z261⟩,(R u85 Z1159 85),(R u101 Z1941 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4078,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,(R Z1366 u11 11),(R (R Z2245 u36 36) u43 43),Z3258⟩,⟨(R u75 Z757 75),Z1529,Z2424,Z3608⟩,⟨Z930,Z1657,Z2815,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u52 Z1007 52),(R u114 Z1758 114),(R u52 Z2865 52)⟩,⟨⟨Z401,Z4018,Z401,Z401⟩,Z1218,Z2045,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z591,Z4120,Z591,Z591⟩,Z1405,Z2348,(R Z3316 u124 124)⟩,⟨Z797,Z1560,(R Z2483 u108 108),Z3713⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3950,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1062 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z2915 57)⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨(R Z665 u69 69),Z4158,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1431,Z2372,Z3437⟩,⟨Z821,Z1588,(R Z2642 u116 116),Z3817⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3974,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1107 85),(R u37 Z1909 37),(R u121 Z2937 121)⟩,⟨⟨Z500,Z4061,Z500,Z500⟩,Z1331,(R Z2164 u108 108),Z3206⟩,⟨Z718,Z1510,Z2398,Z3546⟩,⟨Z897,Z1635,Z2768,Z3880⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,(R u85 Z1171 85),(R u37 Z1972 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u107 (R u75 Z547 75) 107),Z4086,(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,(R u75 Z1377 75),(R u101 Z2307 101),Z3262⟩,⟨Z780,Z1536,Z2432,Z3615⟩,⟨Z967,(R u37 (R u1 Z1677 1) 37),Z2838,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3918,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R u101 (R u65 Z1704 65) 101),Z2849⟩,⟨⟨Z308,Z4004,Z308,Z308⟩,Z1193,(R u101 Z1996 101),(R u121 Z2982 121)⟩,⟨⟨(R u75 Z555 75),Z4094,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1389,(R u101 Z2322 101),Z3298⟩,⟨Z786,Z1541,(R Z2456 u64 64),Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3938,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1032,(R u107 (R u100 Z1800 100) 107),Z2899⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4025,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1223,Z2051,Z3105⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,(R u60 Z1410 60),Z2358,Z3328⟩,⟨Z808,Z1572,(R u121 (R u114 Z2516 114) 121),Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨Z479,Z4046,Z479,Z479⟩,Z1288,Z2117,(R Z3181 u64 64)⟩,⟨⟨Z671,Z4164,Z671,Z671⟩,(R u21 Z1449 21),Z2377,Z3460⟩,⟨Z827,Z1598,(R u60 (R u52 Z2656 52) 60),Z3841⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3981,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1128,(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨⟨Z505,Z4068,Z505,Z505⟩,Z1339,(R Z2169 u108 108),Z3211⟩,⟨Z738,Z1516,(R u107 Z2413 107),Z3570⟩,⟨Z923,Z1646,Z2793,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R u114 (R u100 Z1750 100) 114),Z2853⟩,⟨⟨Z335,Z4009,Z335,Z335⟩,Z1202,Z2011,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u75 Z559 75),Z4100,(R u75 Z559 75),(R u75 Z559 75)⟩,(R u60 Z1398 60),Z2335,Z3305⟩,⟨Z790,Z1545,(R Z2461 u64 64),Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3942,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1039 u116 116),(R u100 Z1845 100),(R Z2906 u116 116)⟩,⟨⟨(R u65 Z449 65),Z4030,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,(R u100 Z2056 100),(R u57 Z3117 57)⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,(R u60 Z1414 60),Z2365,Z3339⟩,⟨Z813,Z1580,(R (R u114 Z2591 114) u116 116),Z3760⟩⟩,⟨⟨⟨Z152,Z3964,Z152,Z152⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1311,Z2135,Z3192⟩,⟨Z694,(R u85 Z1481 85),Z2381,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1627,(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3985,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1144 21),(R u101 Z1938 101),Z2946⟩,⟨⟨Z511,Z4074,Z511,Z511⟩,Z1363,Z2236,(R Z3235 u64 64)⟩,⟨(R Z749 u11 11),Z1520,Z2417,Z3578⟩,⟨(R u114 Z927 114),Z1654,(R u114 Z2797 114),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u114 (R u100 Z1754 100) 114),Z2859⟩,⟨⟨Z369,Z4015,Z369,Z369⟩,Z1215,(R u100 Z2042 100),(R u121 Z3036 121)⟩,⟨⟨(R Z587 u11 11),Z4117,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1402,Z2342,(R Z3312 u124 124)⟩,⟨Z794,Z1553,Z2470,Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1052 21),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2910 u116 116)⟩,⟨⟨Z463,Z4035,Z463,Z463⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u121 Z3138 121)⟩,⟨⟨Z651,Z4153,Z651,Z651⟩,Z1425,Z2369,Z3432⟩,⟨Z818,Z1585,(R u52 Z2601 52),Z3774⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3968,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1325,Z2142,Z3200⟩,⟨Z710,Z1501,Z2390,Z3522⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1631 u64 64),(R u101 (R u85 Z2745 85) 101),Z3876⟩⟩,⟨⟨⟨Z262,Z3990,Z262,Z262⟩,(R u85 Z1166 85),Z1957,(R u57 Z2952 57)⟩,⟨⟨(R u75 Z543 75),Z4081,(R u75 Z543 75),(R u75 Z543 75)⟩,(R Z1367 u11 11),(R u37 Z2278 37),Z3259⟩,⟨Z777,Z1530,(R u107 Z2425 107),Z3610⟩,⟨Z936,Z1658,Z2823,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u52 Z1008 52),(R u107 (R u100 Z1796 100) 107),(R u52 Z2871 52)⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,Z1219,Z2046,(R u121 Z3040 121)⟩,⟨⟨(R u75 Z592 75),Z4122,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1406,Z2349,Z3321⟩,⟨Z804,Z1561,(R Z2484 u108 108),Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2918 57)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,(R u121 Z1268 121),(R u121 Z2100 121),Z3155⟩,⟨⟨(R Z666 u69 69),Z4159,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1432,Z2373,Z3439⟩,⟨Z822,Z1589,(R Z2643 u116 116),Z3820⟩⟩,⟨⟨⟨Z178,Z3975,Z178,Z178⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨Z501,Z4063,Z501,Z501⟩,Z1335,(R Z2165 u108 108),Z3207⟩,⟨Z719,Z1511,Z2402,Z3563⟩,⟨(R Z906 u50 50),Z1638,(R Z2776 u50 50),Z3881⟩⟩,⟨⟨⟨Z291,Z3996,Z291,Z291⟩,Z1182,(R u101 Z1985 101),(R u121 Z2978 121)⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4089,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,(R u75 Z1379 75),(R u101 Z2310 101),Z3263⟩,⟨Z781,Z1537,Z2435,Z3616⟩,⟨Z968,(R u37 (R u1 Z1678 1) 37),Z2839,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z980,Z1712,Z2850⟩,⟨⟨Z309,Z4006,Z309,Z309⟩,Z1196,(R u101 Z1998 101),Z2999⟩,⟨⟨(R u107 (R u75 Z556 75) 107),Z4095,(R u107 (R u75 Z556 75) 107),(R u107 (R u75 Z556 75) 107)⟩,Z1394,Z2325,Z3299⟩,⟨Z787,Z1542,(R Z2458 u64 64),Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u100 Z1801 100),Z2900⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,Z2052,(R u57 Z3106 57)⟩,⟨⟨(R Z617 u108 108),Z4137,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1411,Z2359,Z3331⟩,⟨Z809,Z1573,(R (R u114 Z2588 114) u116 116),Z3756⟩⟩,⟨⟨⟨Z141,Z3961,Z141,Z141⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1302,Z2118,(R Z3182 u64 64)⟩,⟨⟨Z677,Z4167,Z677,Z677⟩,(R u21 Z1461 21),Z2378,Z3465⟩,⟨Z830,Z1599,(R u60 (R u52 Z2665 52) 60),Z3854⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3982,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1129,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,Z1340,(R u107 (R u75 Z2214 75) 107),(R Z3232 u64 64)⟩,⟨Z740,Z1517,(R u107 Z2414 107),Z3572⟩,⟨(R u114 Z924 114),Z1647,Z2794,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,(R u100 Z1751 100),Z2855⟩,⟨⟨Z336,Z4010,Z336,Z336⟩,Z1204,Z2026,(R u57 Z3010 57)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,Z1399,Z2339,Z3306⟩,⟨Z791,Z1546,Z2463,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u116 116),(R u100 Z1848 100),(R Z2907 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1230,Z2057,(R u57 Z3118 57)⟩,⟨⟨(R Z643 u5 5),Z4149,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1421,Z2366,Z3341⟩,⟨Z815,Z1582,(R u114 Z2592 114),Z3762⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u121 Z2931 121)⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,Z1312,Z2138,Z3194⟩,⟨Z697,(R u85 Z1490 85),Z2382,Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1628 u64 64),(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨Z188,Z3986,Z188,Z188⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u75 Z539 75),Z4075,(R u75 Z539 75),(R u75 Z539 75)⟩,(R Z1364 u11 11),(R u60 Z2239 60),(R Z3236 u64 64)⟩,⟨(R u75 Z751 75),Z1521,(R u107 Z2420 107),Z3579⟩,⟨(R u114 Z928 114),Z1655,Z2803,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u52 Z993 52),(R u114 Z1755 114),(R u52 Z2860 52)⟩,⟨⟨Z377,Z4016,Z377,Z377⟩,Z1216,(R u100 Z2043 100),(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R Z588 u11 11),Z4118,(R Z588 u11 11),(R Z588 u11 11)⟩,(R u60 Z1403 60),Z2345,(R Z3313 u124 124)⟩,⟨Z795,Z1556,Z2476,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1866 100) u108 108),(R Z2911 u116 116)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,(R u57 Z1242 57),(R Z2086 u43 43),(R u121 Z3143 121)⟩,⟨⟨Z654,Z4154,Z654,Z654⟩,Z1426,Z2370,Z3433⟩,⟨Z819,Z1586,Z2639,Z3810⟩⟩,⟨⟨⟨Z175,Z3970,Z175,Z175⟩,(R u85 Z1105 85),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨Z498,Z4059,Z498,Z498⟩,Z1326,Z2143,Z3204⟩,⟨Z712,Z1504,Z2391,Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1632 u64 64),(R u101 (R u85 Z2746 85) 101),Z3878⟩⟩,⟨⟨⟨Z284,Z3991,Z284,Z284⟩,(R u85 Z1168 85),(R u37 Z1960 37),(R u57 Z2953 57)⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4082,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,(R u75 Z1373 75),(R u37 Z2281 37),Z3260⟩,⟨Z778,Z1532,(R u107 Z2426 107),Z3613⟩,⟨Z956,Z1659,Z2829,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,Z1016,(R u100 Z1797 100),Z2888⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,Z1220,(R u100 Z2048 100),(R u121 (R u107 Z3041 107) 121)⟩,⟨⟨(R u75 Z594 75),Z4123,(R u75 Z594 75),(R u75 Z594 75)⟩,(R u60 Z1407 60),Z2351,Z3322⟩,⟨Z805,Z1563,(R Z2486 u108 108),Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2919 57)⟩,⟨⟨Z474,Z4043,Z474,Z474⟩,(R u121 Z1271 121),(R u121 (R u107 Z2102 107) 121),Z3158⟩,⟨⟨(R Z668 u69 69),Z4160,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1434,Z2374,Z3449⟩,⟨Z823,Z1592,(R Z2644 u116 116),Z3823⟩⟩,⟨⟨⟨Z179,Z3977,Z179,Z179⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z502,Z4064,Z502,Z502⟩,Z1336,(R Z2166 u108 108),Z3208⟩,⟨Z722,Z1512,(R Z2408 u43 43),Z3564⟩,⟨Z920,Z1640,(R u114 Z2790 114),Z3882⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3999,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1187,(R u101 Z1986 101),(R u121 Z2979 121)⟩,⟨⟨(R u75 Z550 75),Z4090,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u75 Z1381 75),(R u101 Z2311 101),Z3292⟩,⟨Z783,Z1538,Z2436,Z3618⟩,⟨Z969,(R u101 (R u65 Z1692 65) 101),Z2840,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R (R Z1735 u36 36) u50 50),Z2851⟩,⟨⟨Z331,Z4007,Z331,Z331⟩,Z1199,(R u101 Z2000 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u107 (R u75 Z557 75) 107),Z4096,(R u107 (R u75 Z557 75) 107),(R u107 (R u75 Z557 75) 107)⟩,Z1395,Z2329,Z3300⟩,⟨Z788,Z1543,(R Z2459 u64 64),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1037 u116 116),(R u107 Z1808 107),Z2901⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4028,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1226,(R u100 Z2054 100),(R u57 Z3111 57)⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,(R u60 Z1412 60),Z2361,Z3333⟩,⟨Z810,Z1574,(R (R u114 Z2589 114) u116 116),Z3758⟩⟩,⟨⟨⟨Z146,Z3962,Z146,Z146⟩,(R u21 Z1079 21),(R u101 Z1891 101),(R u57 Z2928 57)⟩,⟨⟨Z488,Z4049,Z488,Z488⟩,Z1309,Z2121,Z3183⟩,⟨Z678,(R u85 Z1475 85),Z2379,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1600,(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3983,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,Z1341,(R (R u107 Z2217 107) u108 108),(R Z3233 u64 64)⟩,⟨(R Z745 u11 11),Z1518,(R u107 Z2415 107),Z3574⟩,⟨(R u114 Z925 114),Z1649,Z2795,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R u114 (R u100 Z1752 100) 114),Z2856⟩,⟨⟨(R Z352 u69 69),Z4013,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1205,Z2031,(R u57 Z3012 57)⟩,⟨⟨Z578,Z4102,Z578,Z578⟩,Z1400,Z2340,Z3310⟩,⟨Z792,Z1550,Z2465,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u116 116),(R u100 Z1851 100),(R Z2908 u116 116)⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,Z1231,Z2061,(R u121 Z3132 121)⟩,⟨⟨Z647,Z4150,Z647,Z647⟩,Z1422,Z2367,Z3399⟩,⟨Z816,Z1583,(R (R u114 Z2593 114) u116 116),Z3763⟩⟩,⟨⟨⟨Z158,Z3966,Z158,Z158⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1313,Z2140,Z3198⟩,⟨Z700,Z1496,Z2385,Z3519⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1629 u64 64),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨Z258,Z3987,Z258,Z258⟩,(R u85 Z1157 85),(R u101 Z1940 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u75 Z541 75),Z4077,(R u75 Z541 75),(R u75 Z541 75)⟩,(R Z1365 u11 11),(R u60 Z2242 60),Z3245⟩,⟨(R u75 Z756 75),Z1527,(R u107 Z2421 107),Z3598⟩,⟨(R u114 Z929 114),Z1656,Z2806,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z1002 52),(R u114 Z1757 114),Z2863⟩,⟨⟨Z399,Z4017,Z399,Z399⟩,Z1217,(R u100 Z2044 100),(R u121 Z3038 121)⟩,⟨⟨(R Z590 u11 11),Z4119,(R Z590 u11 11),(R Z590 u11 11)⟩,(R u60 Z1404 60),Z2346,(R Z3315 u124 124)⟩,⟨Z796,Z1559,(R Z2482 u108 108),Z3710⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,(R u85 Z1060 85),(R (R u100 Z1867 100) u116 116),(R u57 Z2914 57)⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,(R u57 Z1245 57),(R u121 (R u107 Z2093 107) 121),(R u121 Z3144 121)⟩,⟨⟨Z657,Z4155,Z657,Z657⟩,Z1428,Z2371,Z3434⟩,⟨Z820,Z1587,(R Z2641 u116 116),Z3816⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3972,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨Z499,Z4060,Z499,Z499⟩,Z1328,Z2161,Z3205⟩,⟨Z715,Z1507,Z2392,Z3525⟩,⟨Z883,Z1634,Z2753,Z3879⟩⟩,⟨⟨⟨Z287,Z3992,Z287,Z287⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u57 Z2956 57)⟩,⟨⟨(R u75 Z546 75),Z4085,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u75 Z1375 75),(R u101 Z2304 101),Z3261⟩,⟨Z779,Z1533,(R u107 Z2427 107),Z3614⟩,⟨Z959,(R u37 (R u1 Z1666 1) 37),Z2837,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,(R u100 Z1798 100),Z2889⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,Z1221,(R u100 Z2049 100),(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨(R u75 Z596 75),Z4134,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1408,Z2354,Z3325⟩,⟨Z806,Z1566,(R Z2487 u108 108),Z3742⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3957,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R u57 Z2921 57)⟩,⟨⟨Z475,Z4044,Z475,Z475⟩,(R u121 Z1274 121),(R u121 (R u107 Z2106 107) 121),(R Z3179 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4161,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1437,Z2375,Z3456⟩,⟨Z824,Z1595,(R Z2645 u116 116),Z3833⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3979,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),(R u37 Z1915 37),(R u121 Z2940 121)⟩,⟨⟨Z503,Z4065,Z503,Z503⟩,Z1337,(R Z2167 u108 108),Z3209⟩,⟨Z723,Z1513,(R u107 Z2409 107),Z3566⟩,⟨Z921,Z1641,(R u114 Z2791 114),Z3883⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4000,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1190,(R u101 Z1987 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u107 (R u75 Z551 75) 107),Z4092,(R u107 (R u75 Z551 75) 107),(R u107 (R u75 Z551 75) 107)⟩,(R u75 Z1384 75),(R u101 Z2317 101),Z3293⟩,⟨Z784,Z1539,Z2439,Z3619⟩,⟨Z970,(R u101 (R u65 Z1698 65) 101),Z2841,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
