import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 35737416572945) (lf 123709085573321) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026781) (lf 14698569883) (lf 2007251)) (node (node (lf 35736342732817) (lf 15772418144) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 139653010940110) (lf 139104127525053)) (node (lf 128104447385737) (lf 8560262142083443753096) (lf 1908841) (lf 3178813))) (node (node (node (lf 11074084997) (lf 876574) (lf 11074084997) (lf 11074084997)) (lf 132504104607913) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 14295408773) (lf 13423370312) (lf 14295408773) (lf 14295408773)) (lf 139100906021021) (lf 51132995575837) (lf 958549)) (node (node (lf 319523) (lf 16108052592) (lf 319523) (lf 319523)) (lf 97926090784102505085681668) (lf 141302345474265) (lf 9445881521099733975230)) (node (lf 1532079) (lf 6241755205) (lf 62129453998121) (lf 3293515))) (node (node (node (lf 40133315338245) (lf 876579) (lf 40133315338245) (lf 40133315338245)) (lf 4279914870218672078868) (lf 121510330785941) (lf 508967238281003056)) (node (node (lf 118757994430600) (lf 17046683715) (lf 118757994430600) (lf 118757994430600)) (lf 69823350956091) (lf 139103322218653) (lf 974951)) (node (lf 125905424130181) (lf 47834058006599) (lf 15504023779) (lf 1157564758318907584)) (node (lf 12684992677) (lf 5436465223) (lf 1080992018976014504) (lf 3252619))) (node (node (node (lf 86321394720901) (lf 15771959336) (lf 86321394720901) (lf 86321394720901)) (lf 532521) (lf 64877494984774) (lf 9445818464107209818288)) (node (node (lf 6936696433977169445004) (lf 14227955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 292768064666468384) (lf 69825498701903) (lf 16980599003)) (node (lf 15503532199) (lf 44535120437257) (lf 9003074085041038983332) (lf 3260709)) (node (lf 11879702671) (lf 14966972559) (lf 68726792429645) (lf 15771762704)))) (node (node (node (node (lf 286739) (lf 139648446742556) (lf 286739) (lf 286739)) (lf 91880723694654925561987088) (lf 123709085573265) (lf 69826572574823)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311925) (lf 68725987057755) (lf 2023635)) (node (node (lf 10625612834976808796176) (lf 126459138850916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1614019) (lf 53332689952801) (lf 9445872513899808129212)) (node (lf 1044928033423917192) (lf 1679555) (lf 57731273498665) (lf 3309887))) (node (node (node (lf 11074183301) (lf 17046683678) (lf 11074183301) (lf 11074183301)) (lf 8855301943827497320616) (lf 6107603027) (lf 140203773452495)) (node (node (lf 117110136348821) (lf 1597526) (lf 117110136348821) (lf 117110136348821)) (lf 106115557073053) (lf 105181121531399715726917660) (lf 8389566517)) (node (node (lf 55528357437477) (lf 17047576702) (lf 55528357437477) (lf 55528357437477)) (lf 125907840344261) (lf 141302345441489) (lf 141304359002353)) (node (lf 1417261) (lf 14027432133) (lf 128108608659625) (lf 3293521))) (node (node (node (lf 9731907717) (lf 17046683683) (lf 9731907717) (lf 9731907717)) (lf 1098981675319574692) (lf 134705007206549) (lf 132507192107185)) (node (node (lf 14631256219) (lf 123158724870216) (lf 14631256219) (lf 14631256219)) (lf 69823216705567) (lf 139103053652125) (lf 7986798679)) (node (lf 125906229436549) (lf 47834057990151) (lf 59930162274341) (lf 3326211)) (node (lf 15906349229) (lf 7449731143) (lf 876643) (lf 85771570872336))) (node (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (lf 4094124083) (lf 15101272265) (lf 958547)) (node (node (lf 8117414157133615890572) (lf 139652204838996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691323553) (lf 52232909938719) (lf 9372081034554964132026)) (node (lf 2751782949) (lf 468418346611146760) (lf 4353927054535982596134) (lf 3260711)) (node (lf 16040452263) (lf 62127843434569) (lf 110016824881924623630434348) (lf 10469228572)))) (node (node (node (node (lf 1089541) (lf 12885426206) (lf 1089541) (lf 1089541)) (lf 106114751783057) (lf 132506252353741) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 125357211287616) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810909) (lf 68725718605853) (lf 2056371)) (node (node (lf 106113677893777) (lf 138553766936676) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 53332622835744) (lf 69826438225983)) (node (lf 368675) (lf 1794255) (lf 7047274537) (lf 3227973))) (node (node (node (lf 2617319431) (lf 548899) (lf 2617319431) (lf 2617319431)) (lf 3557187603) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 1220745) (lf 15302418532) (lf 1220745) (lf 1220745)) (lf 139100905971885) (lf 139103053766869) (lf 16980549861)) (node (lf 55528894275589) (lf 125908377247941) (lf 8302034753247350751392) (lf 141304358904001)) (node (lf 4094009381) (lf 14832738501) (lf 132506789388489) (lf 3318163))) (node (node (node (lf 13490004101) (lf 13087604776) (lf 13490004101) (lf 13490004101)) (lf 1098981675319459988) (lf 9002984002601856041108) (lf 132507057660081)) (node (node (lf 33537319477269) (lf 15772221512) (lf 33537319477269) (lf 33537319477269)) (lf 140200686117051) (lf 9298154428528259072156) (lf 2056315)) (node (lf 1026919682631049348) (lf 127007486189767) (lf 4280131071041755185188) (lf 3326223)) (node (lf 3288719399) (lf 4058707078566841466894) (lf 1925347) (lf 105562780467216))) (node (node (node (lf 9961593105864873598982) (lf 116560312827956) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819341499) (lf 4501428942933745877018) (lf 1007715)) (node (node (lf 279240771163602958) (lf 876630) (lf 279240771163602958) (lf 279240771163602958)) (lf 141300197728417) (lf 69825364418591) (lf 563017031416119388)) (node (lf 7046832169) (lf 119311039013061) (lf 131407277777063) (lf 3244331)) (node (lf 8781505959783715618958) (lf 62128917192781) (lf 132507057823917) (lf 105563585773596)))) (node (node (node (node (lf 4630814725) (lf 704542) (lf 4630814725) (lf 4630814725)) (lf 132503030833321) (lf 132505178546321) (lf 110621361578709332567638062)) (node (node (lf 10537312389) (lf 131954281152576) (lf 10537312389) (lf 10537312389)) (lf 106115557187741) (lf 68725987057741) (lf 9224480056518695862450)) (node (node (lf 15101075617) (lf 131956831289446) (lf 15101075617) (lf 15101075617)) (lf 46734143692805) (lf 123710025212065) (lf 572024230268092478)) (node (lf 10994736881380318609442) (lf 1053962173398220994) (lf 7047258185) (lf 3162443))) (node (node (node (lf 1122313) (lf 704547) (lf 1122313) (lf 1122313)) (lf 1532083) (lf 522468140014780484) (lf 62129856946257)) (node (node (lf 1777801) (lf 1925315) (lf 1777801) (lf 1777801)) (lf 9298023808194401632412) (lf 139103322218709) (lf 16443547829)) (node (lf 95119098552453) (lf 7822338331541218279556) (lf 9445746396616225063072) (lf 141304224555201)) (node (lf 11879686309) (lf 14832738445) (lf 1080992019110461640) (lf 3309933))) (node (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (lf 135252682358950) (lf 531476438915366982) (lf 141303419117745)) (node (node (lf 88521223397525) (lf 14227783764) (lf 88521223397525) (lf 88521223397525)) (lf 17114325179) (lf 53332690034719) (lf 8523833435)) (node (lf 10846892702916925472774) (lf 1646665) (lf 9003074085041039229092) (lf 3326229)) (node (lf 7449468967) (lf 14027448463) (lf 62129722662989) (lf 9664380944))) (node (node (node (lf 2951695233922430500872) (lf 126455917625396) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12819325083) (lf 14832853147) (lf 4501537042519412064306)) (node (node (lf 53328528793629) (lf 17046683734) (lf 53328528793629) (lf 53328528793629)) (lf 9445602264933595480224) (lf 140202833862875) (lf 4612235521360850026556)) (node (lf 128104447402149) (lf 7969930299079227113608) (lf 9076870068535266394278) (lf 3277107)) (node (lf 35737416622097) (lf 62127843385361) (lf 139104127590605) (lf 10469687324))))) (node (node (node (node (node (lf 155653) (lf 15771861020) (lf 155653) (lf 155653)) (lf 62126769446953) (lf 132505178595529) (lf 9298240007368015970476)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 68723839311931) (lf 9224371956933029675162) (lf 2007219)) (node (node (lf 53328528777233) (lf 131956428636256) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 139652943790286) (lf 9445872513900345131228)) (node (lf 792726454291169416) (lf 876623) (lf 62129454243941) (lf 3195197))) (node (node (node (lf 13221568645) (lf 1925150) (lf 13221568645) (lf 13221568645)) (lf 132503030800529) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 14295670933) (lf 14227767363) (lf 14295670933) (lf 14295670933)) (lf 106115557138605) (lf 68725718556701) (lf 958517)) (node (node (lf 417827) (lf 16912449643) (lf 417827) (lf 417827)) (lf 97926681079912863791333380) (lf 141302345474257) (lf 9445881521099197104318)) (node (lf 1925295) (lf 7315497029) (lf 7047028777) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 1925155) (lf 40134925950981) (lf 40134925950981)) (lf 103915996995733) (lf 117112149942421) (lf 508967238012370992)) (node (node (lf 32437673615379) (lf 17047249022) (lf 32437673615379) (lf 32437673615379)) (lf 35738356146207) (lf 139103053717709) (lf 974935)) (node (lf 99517413499013) (lf 56630687899719) (lf 1053968771944571074) (lf 1157563658807279808)) (node (lf 11611185293) (lf 6376005711) (lf 1925227) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 131952670539816) (lf 95117487743109) (lf 95117487743109)) (lf 171528109326376) (lf 123709622493385) (lf 9445818464106941382832)) (node (node (lf 8117288054694580748428) (lf 15772319828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691421873) (lf 53332689936415) (lf 16980598971)) (node (lf 15503581351) (lf 468418346611163204) (lf 1892455) (lf 3309861)) (node (lf 16040468655) (lf 16040714383) (lf 68726792429613) (lf 131951059927056)))) (node (node (node (node (lf 9518817198302440767492) (lf 286750) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783081) (lf 123709085556937) (lf 62129856897103)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311917) (lf 53332555816989) (lf 2023603)) (node (node (lf 10805813393) (lf 15301697636) (lf 10805813393) (lf 10805813393)) (lf 1630403) (lf 53332622934096) (lf 9335178535360133824700)) (node (lf 1044931881915957384) (lf 1794253) (lf 7584161895) (lf 3350935))) (node (node (node (lf 13221666949) (lf 11274616867) (lf 13221666949) (lf 13221666949)) (lf 8855234388183685070992) (lf 5704933395) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 139101174472877) (lf 123709890978005) (lf 7852564565)) (node (node (lf 55528894308389) (lf 138554572243056) (lf 55528894308389) (lf 55528894308389)) (lf 125908377215173) (lf 141302345441441) (lf 141304359002337)) (node (lf 3288703013) (lf 14832771277) (lf 132506789404873) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 98967321215016) (lf 92918464454789) (lf 92918464454789)) (lf 1098981675319574676) (lf 9003002018649834406084) (lf 141303419363537)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (lf 69823216607263) (lf 9298167940976811344076) (lf 17114783975)) (node (lf 810742502202318980) (lf 56630687883271) (lf 4280131071041755430980) (lf 3350935)) (node (lf 15906218125) (lf 5302181903) (lf 1007723) (lf 9663922192))) (node (node (node (lf 918828891648401540) (lf 12080144436) (lf 918828891648401540) (lf 918828891648401540)) (lf 8254890043) (lf 123159866671304) (lf 1007735)) (node (node (lf 34636831121435) (lf 15033172054) (lf 34636831121435) (lf 34636831121435)) (lf 141300197744817) (lf 69825364451359) (lf 2072701)) (node (lf 3288670247) (lf 114912455614661) (lf 4353900032388126785574) (lf 3326247)) (node (lf 12819226767) (lf 62128917192783) (lf 110016824868412175078228012) (lf 10469269532)))) (node (node (node (node (lf 4630585349) (lf 1597470) (lf 4630585349) (lf 4630585349)) (lf 132504104607919) (lf 123709085556881) (lf 69826438291535)) (node (node (lf 46732801122309) (lf 126456722931776) (lf 46732801122309) (lf 46732801122309)) (lf 68723570745373) (lf 53332555767885) (lf 1859795)) (node (node (lf 123708011454621) (lf 139653278580836) (lf 123708011454621) (lf 123708011454621)) (lf 46734412161093) (lf 53332488618016) (lf 572024230805094494)) (node (lf 876589) (lf 1925327) (lf 7584161893) (lf 3211591))) (node (node (node (lf 4764803079) (lf 1597475) (lf 4764803079) (lf 4764803079)) (lf 11289668610479358230546) (lf 119860996235458) (lf 9372026984762365821102)) (node (node (lf 1777813) (lf 15436636262) (lf 1777813) (lf 1777813)) (lf 139100905971869) (lf 121510733455517) (lf 16980549845)) (node (lf 88253503491431971867082756) (lf 117111747289221) (lf 9445746397716005191840) (lf 141304358772929)) (node (lf 7315234853) (lf 15906480325) (lf 132506789388457) (lf 3228003))) (node (node (node (lf 110512261111941) (lf 109962437656616) (lf 110512261111941) (lf 110512261111941)) (lf 1564839) (lf 9003002017000365523092) (lf 141303419314385)) (node (node (lf 51129505521685) (lf 131954818023496) (lf 51129505521685) (lf 51129505521685)) (lf 12953575599) (lf 1826911) (lf 8523849851)) (node (lf 1368103) (lf 113263121064130) (lf 130307766132933) (lf 3178773)) (node (lf 4228259887) (lf 14027448519) (lf 2056427) (lf 13087408144))) (node (node (node (lf 13825851535) (lf 12080300084) (lf 13825851535) (lf 13825851535)) (lf 12685107379) (lf 14967087323) (lf 1007699)) (node (node (lf 1318945) (lf 1925206) (lf 1318945) (lf 1318945)) (lf 869299194305052832) (lf 69825364353055) (lf 563017031416119356)) (node (lf 3837138962656239321096) (lf 114912455598217) (lf 128108608413863) (lf 3309867)) (node (lf 1450033) (lf 53331750395921) (lf 139104396091597) (lf 13087506460)))) (node (node (node (node (lf 2508919334607006007301) (lf 15033171998) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 106114751766673) (lf 132506252353681) (lf 110621361574202983892762670)) (node (node (lf 12147990677) (lf 138551351017536) (lf 12147990677) (lf 12147990677)) (lf 139101174472891) (lf 53332555702301) (lf 2007157)) (node (node (lf 123708011454609) (lf 138553901154406) (lf 123708011454609) (lf 123708011454609)) (lf 55530236715013) (lf 123710025113761) (lf 572022031244836926)) (node (lf 1433773) (lf 5436448837) (lf 7047258153) (lf 3195211))) (node (node (node (lf 22541129293831) (lf 15033172003) (lf 22541129293831) (lf 22541129293831)) (lf 1482805) (lf 522468140014780436) (lf 62129722695729)) (node (node (lf 10805747849) (lf 16107724912) (lf 10805747849) (lf 10805747849)) (lf 9298010295745849426076) (lf 123709890928797) (lf 16443416757)) (node (lf 125905692598437) (lf 8412634141899923931268) (lf 1859683) (lf 141303419248833)) (node (lf 12685025453) (lf 15906480269) (lf 1080992019110461608) (lf 3211631))) (node (node (node (lf 13490266249) (lf 125355600674856) (lf 13490266249) (lf 13490266249)) (lf 4362510377) (lf 51682885648454) (lf 9445818464107210014928)) (node (node (lf 103914654638229) (lf 123159530176596) (lf 103914654638229) (lf 103914654638229)) (lf 17114325167) (lf 53332690001999) (lf 8523833403)) (node (lf 10847144907794593103878) (lf 44535120453701) (lf 8707908163813707907236) (lf 3244321)) (node (lf 7449600047) (lf 14966972615) (lf 62129722662957) (lf 123154966773776))) (node (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 14967070931) (lf 2023669)) (node (node (lf 35736342749201) (lf 125359358771296) (lf 35736342749201) (lf 35736342749201)) (lf 1153027620231053472) (lf 140202833862863) (lf 563013732344234044)) (node (lf 97318121824393) (lf 8560226109437932765320) (lf 9076843046387410583718) (lf 3309875)) (node (lf 62126769446959) (lf 62128917192721) (lf 139104127590573) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (lf 62125695639569) (lf 114912858284177) (lf 9298226494919463764140)) (node (node (lf 369322658980069395) (lf 12885450816) (lf 369322658980069395) (lf 369322658980069395)) (lf 68723570860085) (lf 1810525) (lf 2056439)) (node (node (lf 53330676293661) (lf 138553498501216) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 1843297) (lf 9445872513900345131196)) (node (lf 1044931881915957412) (lf 12175328519692063703106) (lf 7047274597) (lf 3309885))) (node (node (node (lf 11074117765) (lf 16107044894) (lf 11074117765) (lf 11074117765)) (lf 132504104607889) (lf 1728595) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (lf 106115557138589) (lf 68725718491165) (lf 8389566565)) (node (node (lf 811043) (lf 16913358972) (lf 811043) (lf 811043)) (lf 97926681115943859833552900) (lf 123709890896033) (lf 9445881518900173848766)) (node (lf 1925307) (lf 5167947789) (lf 132506789404901) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 16107044899) (lf 40134926016521) (lf 40134926016521)) (lf 134702859460773) (lf 121510599237829) (lf 508966138500743216)) (node (node (lf 12483526811) (lf 116561655005256) (lf 12483526811) (lf 12483526811)) (lf 69823350956079) (lf 121510330736797) (lf 8523800679)) (node (lf 125906229502117) (lf 47833655336967) (lf 1876069) (lf 3227907)) (node (lf 15906218149) (lf 7449747535) (lf 893035) (lf 3219847))) (node (node (node (lf 112709673787525) (lf 138549740404776) (lf 112709673787525) (lf 112709673787525)) (lf 1531963) (lf 15101272277) (lf 9445818463007429755056)) (node (node (lf 8117414157133615939732) (lf 131955623329876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691421857) (lf 69825498701855) (lf 17114816731)) (node (lf 126455515512999) (lf 468414498119122952) (lf 61029942616135) (lf 3326245)) (node (lf 12819226791) (lf 1712209) (lf 68726792233005) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 11274616862) (lf 1597573) (lf 1597573)) (lf 97318524493969) (lf 132505178579145) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 12885606464) (lf 29139004465157) (lf 29139004465157)) (lf 68723839311901) (lf 68725718605909) (lf 2056419)) (node (node (lf 12953329821) (lf 15772450916) (lf 12953329821) (lf 12953329821)) (lf 1728707) (lf 436900847076114464) (lf 9445872510601273245884)) (node (lf 1044931881915941000) (lf 1925325) (lf 62129454243881) (lf 3178821))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 8855301943827497320592) (lf 6107619411) (lf 131407143362735)) (node (node (lf 954862087519248516) (lf 15033983072) (lf 954862087519248516) (lf 954862087519248516)) (lf 139101174472861) (lf 139103322218715) (lf 7852564533)) (node (node (lf 55528088969221) (lf 139654083887216) (lf 55528088969221) (lf 55528088969221)) (lf 117111478853765) (lf 141302345375905) (lf 141304359002305)) (node (lf 4094042157) (lf 15906513101) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 110510650499205) (lf 105564391079976) (lf 110510650499205) (lf 110510650499205)) (lf 1098977826827436180) (lf 8117540287063797563540) (lf 132507191877809)) (node (node (lf 33537319477275) (lf 126457259802696) (lf 33537319477275) (lf 33537319477275)) (lf 11732417495893935505438) (lf 8265136760400524181660) (lf 2089207)) (node (lf 1026915284316102788) (lf 98530627489893313900199942) (lf 4280131071041755430948) (lf 3227913)) (node (lf 8707709976289488437388) (lf 7449862223) (lf 1941739) (lf 92368640737296))) (node (node (node (lf 918828892453732493) (lf 13087703092) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228341811) (lf 6376104027) (lf 974931)) (node (node (lf 52229017165851) (lf 15301640278) (lf 52229017165851) (lf 52229017165851)) (lf 106115557105825) (lf 69825364418639) (lf 68727732019293)) (node (lf 3288670245) (lf 110514274869385) (lf 4353927054535982366758) (lf 3162411)) (node (lf 16040583343) (lf 53331750395977) (lf 139104396091621) (lf 92369446043676)))) (node (node (node (node (lf 2483200005) (lf 13422362654) (lf 2483200005) (lf 2483200005)) (lf 106114751766697) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 10182836931262867980292) (lf 12885778496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 95507501207548606221221916) (lf 68725987057749) (lf 1859763)) (node (node (lf 12953329809) (lf 15435915366) (lf 12953329809) (lf 12953329809)) (lf 55530505183301) (lf 123710025212121) (lf 572024230805094462)) (node (lf 876591) (lf 1794243) (lf 62129454227529) (lf 3227975))) (node (node (node (lf 2617368583) (lf 13422362659) (lf 2617368583) (lf 2617368583)) (lf 1482931) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 1319049) (lf 1925187) (lf 1319049) (lf 1319049)) (lf 139100905906333) (lf 139103053766813) (lf 16980549813)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 9445746397716005126304) (lf 141304224686305)) (node (lf 4094009357) (lf 13758931085) (lf 128108474212521) (lf 3309923))) (node (node (node (lf 11342585993) (lf 116559507521576) (lf 11342585993) (lf 11342585993)) (lf 2023615) (lf 9003002018649834291348) (lf 141303419314353)) (node (node (lf 51129505521677) (lf 138551887888456) (lf 51129505521677) (lf 51129505521677)) (lf 17114341567) (lf 53332690034775) (lf 8389615707)) (node (lf 25841275035655) (lf 126457260597442) (lf 130307497435301) (lf 3227925)) (node (lf 7449485359) (lf 14966989007) (lf 1941613) (lf 109960827043856))) (node (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 12685107355) (lf 14832853203) (lf 1007667)) (node (node (lf 18144022470673) (lf 16107044950) (lf 18144022470673) (lf 18144022470673)) (lf 1153027620231151792) (lf 105785658228184424664121374) (lf 563017031415988284)) (node (lf 97318121824421) (lf 128107668971721) (lf 131407143297191) (lf 3326251)) (node (lf 26941189333009) (lf 62128917192777) (lf 139104396091565) (lf 109961632350236)))) (node (node (node (node (lf 9463472261) (lf 15301640222) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 14295474325) (lf 139650862661696) (lf 14295474325) (lf 14295474325)) (lf 103916399665309) (lf 68725987057693) (lf 1024117)) (node (node (lf 1008911880453062800) (lf 139653412798566) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 55531042086981) (lf 141302345490593) (lf 9445881521099734106334)) (node (lf 1532077) (lf 6241787981) (lf 7584161865) (lf 3244363))) (node (node (node (lf 40133315338247) (lf 15301640227) (lf 40133315338247) (lf 40133315338247)) (lf 4094074901) (lf 522464291522641940) (lf 62129722499121)) (node (node (lf 14563942549) (lf 16912449603) (lf 14563942549) (lf 14563942549)) (lf 1564735) (lf 139103322218701) (lf 2023543)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 6913040483) (lf 1157564759124345056)) (node (lf 11879686285) (lf 8707854109071898083468) (lf 1049465172316979368) (lf 3285391))) (node (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (lf 532533) (lf 64877494984786) (lf 9445818464107210014896)) (node (node (lf 121506840682645) (lf 125358553464916) (lf 121506840682645) (lf 121506840682645)) (lf 1144019871287689390) (lf 69825498701911) (lf 114248139091603012690067514)) (node (lf 11745435815) (lf 40136939708425) (lf 9003056068993060733092) (lf 3326241)) (node (lf 11879702695) (lf 16040714439) (lf 68727060930637) (lf 125353990062096))) (node (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 16846151899) (lf 2056437)) (node (node (lf 53328528793617) (lf 126458870415456) (lf 53328528793617) (lf 53328528793617)) (lf 1153027620096835744) (lf 123160269373646) (lf 141304224653501)) (node (lf 128104984289447) (lf 8560262138234951729288) (lf 9076870068535266164902) (lf 3326259)) (node (lf 62125695688721) (lf 101553310987325458780586000) (lf 130307497500845) (lf 125354795368476))))) (node (node (node (node (node (lf 155655) (lf 138548935098396) (lf 155655) (lf 155655)) (lf 62126769446929) (lf 132506252353743) (lf 1957999)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 68723570860061) (lf 53332555817045) (lf 2023651)) (node (node (lf 53330676293649) (lf 139653010145376) (lf 53330676293649) (lf 53330676293649)) (lf 811075) (lf 53332690051105) (lf 9445872513900345000124)) (node (lf 8560081976655523119240) (lf 1695949) (lf 57731273498697) (lf 3326269))) (node (node (node (lf 13221601413) (lf 16912449566) (lf 13221601413) (lf 13221601413)) (lf 7084346957107568115856) (lf 5839167571) (lf 132507191861423)) (node (node (lf 117108525670533) (lf 704579) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472885) (lf 105180088500219139439820828) (lf 8389566549)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 117111747322053) (lf 141302345474209) (lf 9408965512754617893054)) (node (lf 128655344124076) (lf 7315628109) (lf 128108608659657) (lf 3211601))) (node (node (node (lf 9740205152082650513412) (lf 16912449571) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 846776247694688404) (lf 121510330671253) (lf 132507192107217)) (node (node (lf 14631010459) (lf 13422477384) (lf 14631010459) (lf 14631010459)) (lf 69823350956063) (lf 139103053717661) (lf 8523800663)) (node (lf 125905692565637) (lf 56630687948871) (lf 59930162520133) (lf 3252619)) (node (lf 12684992653) (lf 6375989319) (lf 909419) (lf 3309947))) (node (node (node (lf 95118293082253) (lf 139649252048936) (lf 95118293082253) (lf 95118293082253)) (lf 4228358203) (lf 14564368585) (lf 1007733)) (node (node (lf 8117414155484147122316) (lf 138552693194836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197744829) (lf 69825364451415) (lf 17114816699)) (node (lf 1384489) (lf 468418346611163144) (lf 4353927054535982596166) (lf 3227943)) (node (lf 11745419407) (lf 53331750412361) (lf 110016382146554406048989228) (lf 139647641436176)))) (node (node (node (node (lf 1589380) (lf 12080021534) (lf 1589380) (lf 1589380)) (lf 132503030849705) (lf 114912724066449) (lf 69826572574799)) (node (node (lf 46731190509573) (lf 123158187999296) (lf 46731190509573) (lf 46731190509573)) (lf 68723570810925) (lf 51133398294557) (lf 2056403)) (node (node (lf 15100813469) (lf 131956697071716) (lf 15100813469) (lf 15100813469)) (lf 1859779) (lf 53332622934048) (lf 2089087)) (node (lf 385069) (lf 1695939) (lf 7047274569) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 5839151123) (lf 140203773255855)) (node (node (lf 1319061) (lf 15301640259) (lf 1319061) (lf 1319061)) (lf 103915996946589) (lf 123709890977949) (lf 7852433461)) (node (node (lf 55528894341157) (lf 139654889193596) (lf 55528894341157) (lf 55528894341157)) (lf 125907571875973) (lf 9445746397716005191888) (lf 141304358904033)) (node (lf 7315267629) (lf 14027432077) (lf 128108608430249) (lf 3211615))) (node (node (node (lf 11342520453) (lf 11274838056) (lf 11342520453) (lf 11342520453)) (lf 9002857884217955877012) (lf 9003002018649834406036) (lf 141303419347153)) (node (node (lf 51129237069845) (lf 13422649416) (lf 51129237069845) (lf 51129237069845)) (lf 12953575611) (lf 9298167940976811278492) (lf 2023655)) (node (lf 1026919682362613892) (lf 98531217785703672605851654) (lf 4280113054993776934948) (lf 3326221)) (node (lf 1433647) (lf 7449731087) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 17043571204103) (lf 109963242962996) (lf 17043571204103) (lf 17043571204103)) (lf 8254906427) (lf 8255168603) (lf 974899)) (node (node (lf 52228882915343) (lf 15435874390) (lf 52228882915343) (lf 52228882915343)) (lf 141300197728433) (lf 52232641437727) (lf 68726792364093)) (node (lf 3288670217) (lf 119311039013063) (lf 131407277777095) (lf 3195179)) (node (lf 16040452239) (lf 62127843418185) (lf 132507057823949) (lf 98966515908636)))) (node (node (node (node (lf 4630683653) (lf 14227767326) (lf 4630683653) (lf 4630683653)) (lf 97318390276241) (lf 123709085524113) (lf 110620845065368920025317422)) (node (node (lf 10182981046450943836164) (lf 15772155968) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106115557187765) (lf 53332555767837) (lf 1728691)) (node (node (lf 15100813457) (lf 15772467302) (lf 15100813457) (lf 15100813457)) (lf 55531042054213) (lf 123710025212113) (lf 572024230804963390)) (node (lf 876603) (lf 1925339) (lf 62129454227497) (lf 3260743))) (node (node (node (lf 4765048839) (lf 14227767331) (lf 4765048839) (lf 4765048839)) (lf 12550840499) (lf 51132995510293) (lf 1974385)) (node (node (lf 1777825) (lf 1597547) (lf 1777825) (lf 1777825)) (lf 7084401006900703232156) (lf 123709890928845) (lf 16443547861)) (node (lf 99517413531813) (lf 125908377182341) (lf 9445746397715736690848) (lf 141304224686273)) (node (lf 7315365933) (lf 15906611405) (lf 132506789159081) (lf 3178861))) (node (node (node (lf 13490069641) (lf 11274993704) (lf 13490069641) (lf 13490069641)) (lf 2023591) (lf 52232641470535) (lf 132506789224625)) (node (node (lf 51131384602653) (lf 139651399532616) (lf 51131384602653) (lf 51131384602653)) (lf 140200686117039) (lf 69825498701915) (lf 8389615675)) (node (lf 56628003282983) (lf 126457663250626) (lf 9003074085041039229124) (lf 3293461)) (node (lf 4228243495) (lf 16040730831) (lf 68727060930661) (lf 116557896908816))) (node (node (node (lf 1771031555610981269512) (lf 125356405981236) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16845873339) (lf 16846135515) (lf 811091)) (node (node (lf 35736342749213) (lf 16912449622) (lf 35736342749213) (lf 35736342749213)) (lf 1153027620231151776) (lf 105785658223678075989245982) (lf 563017030879117372)) (node (lf 92919941079177) (lf 8560262142083443769540) (lf 9076870068535266394310) (lf 3178801)) (node (lf 62125695688745) (lf 53331750363153) (lf 132507057627309) (lf 116558702215196)))) (node (node (node (node (lf 10000343173) (lf 15435874334) (lf 10000343173) (lf 10000343173)) (lf 106114751733905) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 12147925125) (lf 13422362691) (lf 12147925125) (lf 12147925125)) (lf 139100906021045) (lf 68725718556749) (lf 958565)) (node (node (lf 303139) (lf 16107044971) (lf 303139) (lf 303139)) (lf 55531042021381) (lf 123709890961617) (lf 9445881521099734106302)) (node (lf 1925293) (lf 7315529805) (lf 7584161833) (lf 3260747))) (node (node (node (lf 40134925950983) (lf 15435874339) (lf 40134925950983) (lf 40134925950983)) (lf 33538661720085) (lf 522468140014665748) (lf 508967238281003088)) (node (node (lf 14563942537) (lf 16913031292) (lf 14563942537) (lf 14563942537)) (lf 35738356244511) (lf 123709890863261) (lf 1040503)) (node (lf 125906229469349) (lf 1630279) (lf 106993846205060452603936802) (lf 1157564759124213952)) (node (lf 15906250925) (lf 1695823) (lf 1080992019110232232) (lf 3342703))) (node (node (node (lf 9887797121271134789636) (lf 11275165736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 434217) (lf 64877025181766) (lf 8892402629997261095088)) (node (node (lf 121508719763613) (lf 126458065109076) (lf 121508719763613) (lf 121508719763613)) (lf 1581121) (lf 53332690001951) (lf 17114833147)) (node (lf 127005338443943) (lf 44535120453641) (lf 9003074083391570215076) (lf 3227941)) (node (lf 12819243183) (lf 16040845519) (lf 68727060930605) (lf 126453501706256))) (node (node (node (lf 7674638256168252850312) (lf 131953475846196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548349) (lf 14967070875) (lf 2007267)) (node (node (lf 53330676293663) (lf 15033262176) (lf 53330676293663) (lf 53330676293663)) (lf 1597507) (lf 139653010940122) (lf 141304224522429)) (node (lf 128104984289445) (lf 8560262142083443769480) (lf 9076870067985174806694) (lf 3326265)) (node (lf 62125695672337) (lf 101553901283135817486237712) (lf 9298240007368016167084) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116236ec5cb0db9 0x136c22c49318686 0x1240074933868e 0x91c3418250926b) (w 0x2940a182af048f 0x29409e8246926f 0x24ee36987169273 0x10e249ec42708b9)) (q (w 0x154249fc6f10ce6 0x25062eb83170b2a 0x250e16882d7034d 0x251633686730e2d) (w 0x14e24a3c051001d 0x19b422d49498e66 0xed4035445b88c2 0x1c3433e870888c3))) (q (q (w 0x1c3626f845a8e13 0x116a4a5c2a50495 0x19fc2b0494d8686 0x1a542bc455b8ab6) (w 0x182438a45618d16 0x4fc09b8600929f 0x1a5c22183b3049e 0x1a24347871c8887)) (q (w 0x17b4015833a92a3 0x1b84381844b089e 0x3124a9c4310d66 0x9d406440d981b2) (w 0xe624aac0e301d2 0x11324abc4fb09f2 0x113a226c4550d02 0x115635987030d1e)))) (q (q (q (w 0x256635986df0e05 0x3a4adc4270875 0x1b4c37a495d813e 0x258633d824a92bf) (w 0x258e055832d08a1 0x1da24b2c68f0cfa 0x17b443b47698f7a 0x159a4b3c87f1102)) (q (w 0x119c43849698a7a 0x1cb4383496b90de 0x28c227496d8dbe 0x22442f6895892df) (w 0x222c44d889d1132 0x25ce3e2879a92e3 0x21624bac1191035 0x1c1a4bbc85508ca))) (q (q (w 0x1ad44b649798dbe 0xac4383497b854e 0x236a4bec72b0dbe 0x23124bfc8c908ce) (w 0x25fe4bf846908ca 0x231a4c0c58b0c85 0x222a4c1c8eb08d2 0x155a4c2c88908ce)) (q (w 0x1b4c38949878b6a 0x116433987129313 0x10fe350843e9317 0x223a193c3270895) (w 0x241a4c6c88908d2 0x206a4c7c8d708d2 0x1c124c8c81508d2 0x1aec4b749938dbe))))) (q (q (q (q (w 0x4fc48681a6932b 0x1cac4bc4997826e 0x266e2c288fa9333 0x1fa24cec6bf0e29) (w 0x28c3fb499f821a 0x8540d349a18fde 0x269611082fc9347 0x1c2a4d3c4150a71)) (q (w 0x212a4d4c4850baa 0x1c224d5c8550146 0x1acc43849ad8bda 0x220c05188e8935f) (w 0x26be35a89ae9363 0x26ce43f80a311c9 0x1c5a4dac6091301 0x1ec43d049b78da2))) (q (q (w 0x26e60cc83850ee6 0x262a4ddc625034d 0xbd21e5c3cb079e 0x4dc12343cf8442) (w 0x26fe312865c937b 0x270635a82a70e0d 0x1dd60cc874b0ee9 0xbd24e1c4270879)) (q (w 0x271615381371286 0x21c24e3c6e3034d 0x26864d0809b013a 0xdfa4e4c2350495) (w 0x69a4e5c37d0752 0x17cc38449cd8372 0x1b3c2be49cf8992 0x274e159824a93a3)))) (q (q (q (w 0x69a4eac0a90d66 0x46443449d785b2 0x46444549d990ea 0x46444649db91b6) (w 0x14f42a749dd91d6 0x43c086888e93bf 0x278e087881a93c3 0x1c5a4e1c6a11385)) (q (w 0x1dcc0cc49e58db2 0x279e304871a8ee7 0xf6c23983b10731 0x159a4f4c5370a72) (w 0x6324f5c53d0c12 0x4dc0c649ed8432 0x88417d49ef842a 0x27ce4a2845c93e3))) (q (q (w 0x27d6086809b0181 0x274a4fbc813001d 0x62a4e9c2350d6a 0x3a4fcc5b70442) (w 0xab417e49fb9186 0xa4437a49fd821a 0x175c37d49ff893a 0x280e24286f49403)) (q (w 0x28160f281dd05e5 0x1572503c0990181 0x25cc3dd4a098656 0x1c724b9c617070a) (w 0x1f043a24a0b8dbe 0x283e0058771141b 0x155c2ae81c50c05 0x6fc0e2818c9423)))))) (q (q (q (q (q (w 0x1ba434c4a138c06 0xa7c15881a6942b 0x2c506879c942f 0x50c1264a0d870a) (w 0x286e3e0879c9433 0x116250ec6710a99 0x92a50fc6c709ba 0xad40d34a2184fe)) (q (w 0x1d2c3a44a238542 0x1d2e33b854a8e93 0x8e434c4a258872 0x26de15e89b6944f) (w 0x28a621386c708b1 0x10ea515c6d30de1 0x1abc24b8a2d8122 0x28c616782f6945f))) (q (q (w 0x28ce44883171111 0x19741e985f70731 0x196a51ac30b0cc6 0x181451bc663037e) (w 0x1b9c0d34a398cb6 0x28f62ef86f29477 0x10e251fc3fb0a21 0x1d140054a41862e)) (q (w 0x77417a47458e8e 0x107c32d474783ca 0x291613f86f49487 0x291e46585d711a5) (w 0x2926437831710ed 0x922525c3a30de1 0x57c0d34a4d846a 0x294615e8714949f)))) (q (q (q (w 0x2932507ca0f0331 0xfd41b14a53828a 0x1dc63b8819894ab 0x152a52bc16110a5) (w 0x1e741c24a598ce2 0x296e14b81a68f3b 0xa76157829d034d 0x1bd252ec8970fe2)) (q (w 0x298621c8a5f8ce6 0x298e18b859506c5 0x1562532c1c10495 0xc4421e4a678bf6) (w 0x29ae33a871694d3 0x1c7a536c4970a1d 0x13745144a6f85aa 0x28ee2e98a3a9453))) (q (q (w 0x10e2538c4d30a1d 0x1b7c38f4a738622 0x29de19b855c94eb 0x1bc253cc02d001d) (w 0x29f63528a7b8bae 0x219a53fc6750de9 0x2132540c85709ba 0x3cc2884a8382c2)) (q (w 0x1abc24b895a950b 0x2a26024807c950f 0x1072543c091150d 0x2a2e03f807b075e) (w 0x10ea546c4c7089d 0x3e42874a8f810e 0x177c14786f29523 0x2a560f3807a9527))))) (q (q (q (q (w 0x1c9a54bc0611511 0x30254cc6e705b2 0x81c1704a9b80b6 0x2a7e14887f0953b) (w 0x92c550c2a314b5 0xae2552c1631547 0xb1c38b4aa78382 0x128c4ad4aa989e2)) (q (w 0x1972555c6a90122 0x1ca556c663075a 0x286452d4aaf83ce 0x6e40a64a5b8496) (w 0x22e421986989563 0x2ace2e983970ba2 0x116a55ac0f30101 0x159a55bc34309e2))) (q (q (w 0x2aee22f8ab98cee 0xbec17b82111541 0xbdc2fd8942957b 0x2afe36f82a70e0a) (w 0x1c1434881b90491 0xa44b04ac1837e 0x2b0e33d8235149a 0x10ea562c6090e25)) (q (w 0xb4c0d34ac78946 0x18ac0d34ac9859e 0x78c0dd822a9597 0x91a566c2fb05ee) (w 0x1992567c2fd0372 0x2a82568c6610ae2 0x69a569c2a7124a 0x220a14cc2990552)))) (q (q (q (w 0x2b5626984f10e42 0x28cc56bc6ab0879 0x14f42b44ad99122 0x1e3e3e2878e95b7) (w 0x2b7636984a30de9 0x5341244adf8d4e 0xbf2570c19d046e 0x49c1234ae38226)) (q (w 0x2b9e1ee863295cb 0x2ba630986151371 0x532575c6770ad5 0x28cc1b24aed805a) (w 0x15042bc4aef86b2 0x2bce3048ada95e3 0x93257ac6090ad1 0x2bde04f80c10042))) (q (q (w 0xa6257cc21305f5 0x2bee17d82fd05a6 0x84c0d382991461 0x159a57ecafb043a) (w 0x5a42a64aff8ce2 0x14f457986a50bae 0x2c060ee816482d3 0x1445034b0384b2)) (q (w 0x2c1e3628168960b 0x1bca56ec29115b9 0xcfc2bf4b098bae 0xaf449d4b0b8c0e) (w 0x1c7c2b88258961b 0x175c2a84b0f85aa 0xd861b085509623 0x23dc49784f1104d))))))) (q (q (q (q (q (q (w 0x22241fc87d09627 0x221c0608947126a 0x92c1388aa6962b 0xfe41b44aa7849a) (w 0x77417d4b17808a 0x2a8410d82fc9633 0x46c55e82d71286 0xb4c10e81a6957b)) (q (w 0x2c6e17b82fd059e 0x15aa58ec16304b1 0x2c8629e8b1f8686 0x117a591c69d12bd) (w 0x2c8a592c34315d6 0x29e42264b27890a 0x69a594cb2714f3 0x1afc49d4b2b859e))) (q (q (w 0x962597c4f1165b 0x3a598c6cd05aa 0x2cce11a82591586 0x91a59ac3110a9d) (w 0x2b9259bc01f0042 0x1a7421d4b39810e 0x1fcc59dc4a3084e 0x257445f88a51152)) (q (w 0x92c043809b0146 0x46417b8739046a 0x1a6439986e8967b 0x2a840ee825705f6) (w 0x22e4186830f072a 0xa9c08c824312ba 0x2852121cb3d052e 0x1ba6186830f072a)))) (q (q (q (w 0x28562d185911199 0x1143eb84a30f91 0x2c8c3798173148e 0x250448940458d3a) (w 0x291e49688e911ae 0x2352022c69d008a 0x2c4c47b891b129a 0x1143698a46967f)) (q (w 0x1ec50a8b3f0d3a 0x94010846508d2 0x1ba40078af70292 0x79c0b182fb0e76) (w 0x54c08c81a303ba 0x11612b8127046a 0x2acc007846515ed 0x95c0228aa11172))) (q (q (w 0xa94153827f0232 0x239a022c235052e 0x1c7a59fc69d0d42 0x7745508a3b0b9e) (w 0x95c022873305f6 0x8d412682a30232 0x1c12022cb3d0486 0x1c1449242438bda)) (q (w 0x6e40d385d30b9a 0x2cf65698a4d05fa 0x2b1c472860911bd 0x1a7435f86d30e2a) (w 0x244c4a0892c9683 0x1a745a08a469687 0x279e35f89e6948f 0x24bc495891b1626))))) (q (q (q (q (w 0x237c21388ee9683 0x1161298044968b 0x23a45a3c2351661 0x109c5a388f89693) (w 0x2cc52d4b479692 0x8d412c82d3001e 0x23dc0b488f49693 0xbf447687390e76)) (q (w 0x2a8452681b9028a 0x23cc16782d3034e 0x1fe456f88f682d3 0x2ccc4a5827f054e) (w 0x2d140b4c1690166 0x168c11a8b490d9e 0x236447988a91306 0x2d1c33681190a0a))) (q (q (w 0x2adc40b466d88ca 0x2d243678b451667 0x109c45288e312fe 0x11942828b470cda) (w 0x1ce439d8b408cdb 0xb3c15e8119167a 0x2b1c3f44b4185a6 0x92c043809b168b)) (q (w 0x13c440b88231542 0x11945a0869d165a 0x2d1e16982bd046a 0xbf4404873b148d) (w 0x6e40a280870136 0x2a84526824b024e 0x2d1c4948b41034e 0x46415e82cf05a6)))) (q (q (q (w 0x291e11a846908ca 0x24745a0c34308bd 0x2d1e11a8b3111ae 0x2d0446a8adf0fe9) (w 0x2d2c599897e9697 0x2d2e11a82590d7a 0x23744888adf0ff9 0x1ffc56f88de969b)) (q (w 0x2d1c5a58b4f9236 0xa9c11a82590d7a 0x2cc125894b04fe 0x11a42328505148e) (w 0x11411a8b310cda 0x2cc5598aa28cdb 0x19b4367825905a6 0x19b62328045046a))) (q (q (w 0x8dc4e6c1df1399 0x94617e824b04a2 0x1b3c47c816911dd 0x8d45a48b310d7a) (w 0x23cc45489830b46 0x1414232866d11b2 0x3a0b4c0450232 0x1ce459e466d9152)) (q (w 0x1af616982cf0dd6 0x109c59684f11689 0x2cbc40b48a98d42 0x2a8e45488a4948f) (w 0x1ba259ec6a1158d 0x1af400782551172 0x8d457b8b31059e 0x1b0c49e42558232)))))) (q (q (q (q (q (w 0x1ba605184508d7b 0x13c437486bd1149 0x3c34483091026 0x19b412a825913f6) (w 0x46411a8b3115ee 0x2d162698b2c84ab 0x1af25a3c6091311 0x1a541244b4b89e2)) (q (w 0x1a541264b518cfe 0x78c17d4b538cfe 0xbec0f1871e96ab 0x1d240054b579286) (w 0x1d2615e82f68017 0x19125acc2131541 0x2c6412c4b5b87f2 0x2a8433d8b1985a6))) (q (q (w 0x3040078b3715ee 0x95c12a4b5d846a 0xb3c4e64b5f8cf6 0x2a8417b82fd048e) (w 0x8d408c8b5f1632 0x116022825496bf 0x3c3368aa313f5 0x27c17b82bd05aa)) (q (w 0x2d7c55080870136 0x11433d8b190d76 0x29ba12ac119046a 0x23ca551c67d0cf6) (w 0x24a45afc8231696 0x173c4718aa316c3 0x11435d825516c7 0x2d9618b8b1684ab)))) (q (q (q (w 0x231c47688f50fb2 0x2b7c583880496cf 0x2d363758b4d169e 0x235c5a7cb650fcd) (w 0x244c4968947126a 0x243a461cb4d1186 0x230a5b2c59f0b36 0xa941738aa1163a)) (q (w 0x230e5b2823504fe 0x19b44fd8b4b1025 0x230e4618b37001e 0x237c1738b1d1541) (w 0x23940078b07166e 0x230c45288e911ba 0x230e5b282350182 0x27ec4098b4b1149))) (q (q (w 0x27c409c00f0cda 0x230c5b088e296d3 0x95439d873316d2 0x11433d86b90d76) (w 0x22a45b342558232 0x2d3c49648a996ca 0x22a4461c98f1226 0x291c47448a996ca)) (q (w 0x21c04d88a911b2 0x27340d382470436 0x2c6c15e82d5059e 0x22a655082f705fa) (w 0x2cb4523c4f11045 0x2c645b188a8969f 0x22a635c867b046a 0xb9c5508b1d1699))))) (q (q (q (q (w 0x2d9411a827f054a 0x31c1c88aae969b 0x69c115827d00fa 0x2b241798259140a) (w 0x91c0a1802501d2 0x1fc4614ac9846a 0xbbc5a6825903ce 0x204c56482e71542)) (q (w 0x2d9411a81670172 0xd840b948c38166 0x54c4ae8247024e 0x191413f86070af2) (w 0x2c1c46f86f30c82 0x237447286d30bae 0x1a74452897f11d2 0x2d84461436196ca))) (q (q (w 0x148429485c106c2 0x1ae4454873b0e66 0x5a433d867d0cfe 0x141412a846508d2) (w 0x2d7212ac11902ce 0x1ad445f892512ba 0xd8608c8255008a 0xb3c4e680b3048d)) (q (w 0x249456982f705fa 0x5a433d86b51632 0x46412a823506c2 0x2c4c35e88f682d3) (w 0x1aec454c8e706c3 0x5a439c8733008a 0x1194454404584aa 0x5a439c8733008a)))) (q (q (q (w 0x24d4060404584aa 0xb4c550416992ba 0x20212ac2fd05f6 0x2e4007824d004a) (w 0x238a461c2350166 0x2c4e35d8b0796be 0x3a5a6cadf11c5 0x22e44948b1315ee)) (q (w 0x46417d825505aa 0x2b7c4024b5d846a 0x1f7c57987dc96c3 0x1f7635f8b61040a) (w 0x2d8649682050fcd 0x23744728af311bd 0x2a82579c6bf0fba 0x2d845798b1302c6))) (q (q (w 0x9fc15282e704b2 0x3044098b370092 0x19ec35c86bb16d2 0xc242284b13846a) (w 0x204c00780a3061a 0x5ac08c8b1315ee 0x2d74399873b046a 0x2c4e02281f302e2)) (q (w 0x24ac10281690fc9 0x1ce439d8b13117e 0x1140f9811916ba 0x200c5a6892482d3) (w 0xa9c15282d51252 0xbf417d825504fe 0x79c03f87dc9627 0xb9c550825902c6)))))))) (q (q (q (q (q (q (q (w 0x2d7c564827f054a 0x19ec11a81f302ce 0x263a3eec6b90cfa 0x2cc34e87dd1686) (w 0x237a3eec6b90172 0x2a844a6825902c6 0x205c56484f105ce 0x238c4bf88d911d2)) (q (w 0x59c33d867d0fba 0x204c05c80b3046a 0x296a3eec1f31626 0x1b3c5598b4902c6) (w 0x2d8413f814915e6 0x230c4a5824b049a 0x2cc409800d0fba 0x205a3eec1f3046a))) (q (q (w 0x14143ee48c389e2 0x1ccc39d816b02da 0x119458985290a42 0x46402281f302e2) (w 0x1ce439988a902d2 0x4640b484651626 0x2aa2022c04503e6 0x18740b241698d8e)) (q (w 0x1b3438f82590c4a 0x5c616c827702d7 0x5323eec2db13ad 0x68415c48a98042) (w 0x932113c1bb044e 0x29e24ebc6b90292 0x7a412c4ab38972 0x1b7c16d871f1593)))) (q (q (q (w 0x2b7c4454af38d9a 0x2c4e35a86bb1136 0x221c56f8b291115 0x222a594c27f0fe2) (w 0x226c5598b438d7a 0x9fc589824d1652 0x13c43f88235110e 0x1aec5a14ab3911a)) (q (w 0x22342788ab30496 0x29cc0174ab3846a 0x59c0b882b9038e 0x29ce3f8889b0946) (w 0x109c5398a011131 0x91444d888b0946 0x224434f86b50d76 0x9843f8823513ae))) (q (q (w 0xef44ab424584fe 0x1c842ff851b0a32 0xae416c827702e2 0x2bcc0d343bd8d9a) (w 0x9401683bd053e 0x59c122824d1432 0x8d44eb8897110e 0x134c35e424584c2)) (q (w 0x50c44587dd0e42 0x92c123867d0d76 0x8d444b86cd048a 0x1b3c58e424584c2) (w 0x914559889c877b 0x2234408810f016a 0x114443895d001e 0x94c2bf424584c2))))) (q (q (q (q (w 0x22622ffc16b0c3a 0x2d2c44e85ff162e 0x2bbc19f83431126 0x222c3e888891466) (w 0x1aec01c8935128e 0x30433d867d0cfe 0x22442cd824515ee 0x20444ae888d13ae)) (q (w 0x8d44438167001e 0x1162122c04504c2 0xaf459645ff867e 0x2866532824c928f) (w 0x2bdc126852714f1 0x13c435e888b0d76 0x3c408895d111a 0x1902532c887046a))) (q (q (w 0xde44444a738c12 0x222c0b285751282 0x29e412c81a11532 0x49c01687dd0572) (w 0x1474293852d016a 0x9341258a19021e 0x2264366889715ee 0x1cac44d869d0e5e)) (q (w 0x257400789d71122 0x28ca4a0c235110e 0x128c21c831106f2 0x43c29680b50fe2) (w 0x191410287d094f3 0x29e40608b15126a 0x222c213845f067e 0x22442eb89410d76)))) (q (q (q (w 0x257444689d70d86 0x221c11a8167001e 0x167c395889b0d3a 0x2b924a0c72f1132) (w 0x250444e495d84fe 0x914022826114ca 0x80c10087e2848b 0x80e13b86988403)) (q (w 0x2506251828d12bd 0x2042532c2bd04b1 0x1194445888d1696 0x92a53cc045048a) (w 0x1ad45798a170166 0x3a2559c2350e56 0x58c52e8247004a 0x224c49b87dd04b2))) (q (q (w 0x121425183430fe2 0x275c519843908be 0x11a405980b7001e 0x14144c68887046a) (w 0x119444584270d42 0x226c366888d0d86 0x225c53c889d1566 0x15aa022c045048a)) (q (w 0x1b4c55442458a7a 0x2abc5444a798d8e 0x1c844ab84fb00ca 0x2c82032c6cd04b2) (w 0x9840224a898d92 0x2aa6278893a808b 0x2b9611a8af3142d 0x532577ca3b0e3d)))))) (q (q (q (q (q (w 0x12e42274b138656 0x21c423280a1162b 0x1a5c56a8b178d7a 0x2c7640782590d22) (w 0x1b3444184f1162d 0x3c4078b1d0d12 0x69c16982fb03ba 0x21a439c82ab0536)) (q (w 0x21b4130850513b2 0x2c5e022825f10fa 0x5c258ecb4b101d 0x6ec10981a70472) (w 0x1c940f18a3a82e3 0x1af440784d315aa 0x220c16a82fb0376 0x14144ec8869163a))) (q (q (w 0x2b5612f804504c2 0x2c863998b1d1105 0x114130886915aa 0x2c9c2264ad584be) (w 0x3c05080c10046 0x21c42328b2990da 0x114434b8b189687 0x30449a80230456)) (q (w 0x6ec0b8800f0142 0x2d0c44182d505f6 0x119413f887d10da 0x2ca4441493590e2) (w 0x21c423289350e66 0x2764434816715aa 0x220413f82610a0a 0x24d612f8045162e)))) (q (q (q (w 0x1b344418b1d1685 0x276458b8881126a 0x11412f82610a0a 0xa6c0d3493584fe) (w 0x97c58e4ad58556 0x104c0324b17808a 0x6ec0b8800f0456 0x1c8458c82fb12ae)) (q (w 0x19f433d873305aa 0x2d0c44040658d06 0x1944418b17135e 0x27644348167126a) (w 0x21f443682610a0a 0x21cc13f804504be 0x2202032c04504be 0x8c22684b9165a))) (q (q (w 0x3c23280a10182 0x203c27886bd10e2 0xbdc15e82d51106 0x98428289d910d2) (w 0x194022825f10da 0x9844348b2100cb 0x157a0b8c04504be 0x175c43b86b70a82)) (q (w 0x121443c8a2b0baa 0x8c437844d129a 0x13c4060802100a2 0x21b4007880f0142) (w 0x5c443884650d3a 0x1ccc440887f1106 0x21a403287390e76 0x97c130850513b2))))) (q (q (q (q (w 0x11412f8873008a 0x1abc0488ac6808b 0x66c0d082ba80cb 0x2b540f18a7482e3) (w 0x255e348871e926b 0x2b72563cb1903c6 0x8c2284add8d52 0x19ec05080c1162f)) (q (w 0x81444c4b1d8d12 0x154c3814b218fa2 0x1c843128a3a9653 0x286c3c84b438e4a) (w 0xc8e1918a1b870a 0x9325a4c5d70bba 0x17d42f68aed95da 0x25bc22684550d2e))) (q (q (w 0x2d3605184650972 0x93450c85550c01 0x113422a86970766 0x28c23284b912de) (w 0x25bc2e6845492df 0x2d3405184650972 0x168c2cf88d292df 0x9545ac8b1a969b)) (q (w 0xa8c10e82fc84ab 0x2d76346855e96b3 0x94434885cd0e09 0x94615382f70496) (w 0x1c8e39186850e49 0x1c9646a83171221 0x2d8601281c30299 0x18d2230c02708c1)))) (q (q (q (w 0xc2c1ab46358b9e 0x18c62e7863086af 0xd4a2a1c30f0a85 0xc3421943538616) (w 0xcf6184833c8867 0xcea19cc3090671 0xc2c1aa433b8612 0x18ce2e7863286ab)) (q (w 0x180a300c5cd0c01 0x173430246038b9a 0x2b9e2e78ae68c0b 0x17aa4a5c09b1295) (w 0x17142f445eb8b8a 0x179e2e285e68bd3 0x5624b0c68b12c1 0x4840ad41598242))) (q (q (w 0x8ce091823282b7 0xd32192c3010649 0xc0c1a7434d8606 0x4ce08f8132869f) (w 0xc8230cc5c70c31 0x171c30d43218602 0x185e2e386168c37 0x4d229fc5c90a7d)) (q (w 0x1ad44be4135823e 0x282635b8a0892fb 0x2a5a533c6b114cd 0x1adc53b4a978216) (w 0x1ba635d86e894ef 0x24c2544c5871511 0x1b144a74b638d92 0x24ce3648932929f))))))) (q (q (q (q (q (q (w 0x27a2560c2b11581 0x67c51a49e98612 0x284e2e68a12946b 0x254a55ec7331579) (w 0x17342214953872a 0xf2e27683ca8887 0x1bc25b3c49d1521 0xbbc49a4b698d4e)) (q (w 0x2c3e3668b0e926b 0x2ba25a4c5c51691 0x1ac455f4ae98b8e 0x2d063648b40957f) (w 0x6623b6c76d0331 0x1de411941998ede 0x1de63bd82328edf 0xe12119c77d0465))) (q (q (w 0x1e6c1c2477b8f32 0x1e663cf83848efb 0xe123cdc7a10709 0x1ecc29f43858f46) (w 0x14fe3da853e8f3f 0x1db236ec7c70db9 0x1f0c3bd476d8f86 0x1e0e3e287828ef7)) (q (w 0x1df20ccc7c50331 0x1f043a6477d8f8a 0x1d563e087548e9b 0x1d9a3afc7c10ebd) (w 0x1f043c847678f82 0x1e563e087948f23 0x1d823cfc7c10f3d 0x1ef43cb47618f7a)))) (q (q (q (w 0x1e663de87988f2f 0x1ea23abc7b10ead 0x1ec43cd47a18f62 0x1d463c587508f37) (w 0x1daa3b2c78b0ec9 0x1e2c3ac476b8f16 0x1e1e3c587868eb3 0x1d723a7c78b0e9d)) (q (w 0x1e2c3bf475d8f16 0x8ce3c582328eff 0x3a3c5c8b9001d 0xc34007438f871e) (w 0xc26184800e861b 0x3a3d1c833001d 0xbfc00747a9916e 0xc2e185800e85ff))) (q (q (w 0x3a187c30f001d 0xe5400743898712 0x1ec6428800e872b 0x3a3d9c8b1001d) (w 0x229400747b59142 0x1f06443800e8f7b 0x3a3e1c8bf001d 0x22cc00747c59176)) (q (w 0x20ce456800e8f8f 0x3a428c86d001d 0x1fcc00747d38fa6 0x360068398801f) (w 0x1e7a1ccc1250a7d 0x1ad4560453f824a 0x1fce1c589528f3f 0xf2a221c6810885))))) (q (q (q (q (w 0xb8c49a43cb8d8e 0x221e1808b4890db 0x157a450c72d157d 0x22b637d88a58baa) (w 0x113422884850d26 0xcb418648b18d6e 0x1acc25c844f089a 0x168c2cd88ca9167)) (q (w 0x16c41958380916f 0x286445448b9882a 0xcbc1c048a9849a 0x2c2245dc5b1082a) (w 0x1b3c2bd48bf8d4a 0xada4a9c161126b 0x1c0c33286e30432 0x16cc35885ed0e12))) (q (q (w 0x17bc208865a957f 0x2c260e487069583 0xecc3478b498c02 0x1154359844f089a) (w 0x77c1164b6b8972 0x286415c824a96db 0x1ec25b7c6910dce 0x175c5ad4b718142)) (q (w 0x16dc1bf4b73840e 0x1a7c46e4b75882a 0xd0c43c4b778d42 0x187432e4b7990de) (w 0xd143a24b7b8b5a 0x2df622e845b085e 0x2dfe27784e90f35 0x2e0643f860910f1)))) (q (q (q (w 0x2e0e489831711ad 0xc245c2c30b06f9 0x2e2609e824c970f 0x2e3635a8b8b846a) (w 0x2e3e43f859310ed 0x2e4648985931259 0x2e4e46b85991225 0x2e5640e85991029)) (q (w 0x2e5e2c9859d1195 0x23925b7c67d16dd 0x24625ccc8dd0b26 0x1fba5cdc5850b26) (w 0x1c0a5cec289051a 0x1a7c4884b499692 0x101c2974b9f8d3a 0xc242264ba189f6))) (q (q (w 0x1a7c35188769747 0x112c1d98b48974b 0x12e435989590dbe 0x21bc2cc8876974f) (w 0x96416c89cc9753 0x16b42b0818b0312 0x2eae0b086cd0c3a 0x28ea5adc59d16b5)) (q (w 0x1c7c2bc85f102be 0x1504365861d16f6 0x5842bc4bad8b66 0x15045d8c61d175f) (w 0xbea5d9c6cd0b66 0x21b656a886d05ae 0xbdc108821b1655 0xb4c17d4bb585fa)))))) (q (q (q (q (q (w 0x2ed456a8211176f 0x2eee18884529773 0x922436c86d05ed 0x2b8411b8bbd8052) (w 0x1e7c0ef81a715c3 0x2efe12882fd05ee 0x3a25e0c78d0641 0x1bc25e1c24716c2)) (q (w 0x2f16352854d0ce2 0x10ae21584291419 0x153a506c3f10a25 0x21c33b8247024e) (w 0x2f1e355843f0872 0x2f261db81c50c01 0x1a2c38287070492 0x6fc4e34bcb8d0a))) (q (q (w 0x1c824e3c7090e0e 0x1ad45df4bcd8dbe 0x7140a64bbf854e 0x1a44124824b0052) (w 0x92a5e7c7090e0e 0x69a570c23715c2 0xbca10dc21b0422 0x135c4f24bd1857a)) (q (w 0xfac1f8838493cb 0x2f5636c847097a7 0x26a628989a90c89 0x2f5e30384d30e39) (w 0x2f662e285c70c81 0x17ae3cd87b90bd5 0x143a5edc5470cf1 0xb544144bdd89ae)))) (q (q (q (w 0x2f861db860097bf 0x1c1a5f1c1e3034d 0x124c5064be58dc6 0x2f762458bdc941b) (w 0x113a5f3c4c3064d 0x343e04be98156 0x2fb6030808097d7 0x183c36d84931371)) (q (w 0x279438d87170a16 0x184026808097df 0x2fce3968bcc97e3 0x1c5a5fac4850875) (w 0x153441e4bf78592 0x152a5fcc11f024a 0x22bc45e8bfb8bae 0x144a5fec301060e))) (q (q (w 0x1bcc4914bff892a 0x22fa600c5c50b96 0x1e0414a4c038da6 0x9ae135876d0f03) (w 0x30162eb84951789 0x301e08f883d108e 0x9aa604c2d50e4d 0x9ae37d86f10b96)) (q (w 0x302e1da80270675 0x1bd2606c5cb0de1 0x30461438c0f8dae 0x1c524b1c6bb12c5) (w 0x10e20e9c1d303aa 0x264a609c3050602 0x1edc2f44c158e5a 0x1e922f4c5c50ef6))))) (q (q (q (q (w 0x1ede1ff87a58ef6 0x285a60bc5c90a99 0x2d0a60cc5cf03d2 0x1cc416a82f50546) (w 0x30362e28c0c9837 0x1bea60ec53d0cf1 0xc745124c1f835a 0xa0c6074c218bc2)) (q (w 0x7540e88ada981f 0x309629e854c9847 0x309e1e383cd0acd 0x30a615382a5100d) (w 0x30ae35a82a71391 0x198a190c39b0641 0x14f42a54c2d8c3a 0x30c61f3879c985f))) (q (q (w 0x30ce35a82a71499 0x154261ac2d505e9 0x1c1a61bc3a1074e 0x1c4a61cc24f0d22) (w 0x226261dc5cb0b8e 0x24b261ec7290e5a 0x30fe61e889d0e6e 0x24ac44d8731125d)) (q (w 0x1ad461c4c3f987e 0x310630e87229873 0xdea621c6bb11cd 0x1b041224c458832) (w 0x305e2e28c16848b 0x6b62f181ad0de5 0xc22623ca590de5 0x28740d64c49805a)))) (q (q (q (w 0x17d40a641ad8bc6 0x313600687b29897 0x1d0a60fc1af183d 0x313e39087270c3a) (w 0x310a628c6c115b5 0x225c5f54c438d6a 0x314e093855097d7 0x31563f382251259)) (q (w 0x133a62bc6db0e29 0x282a62cc4510762 0x17d44c94c5b8c46 0x294262ec6b50562) (w 0x1ca44bc4a518c0e 0xe6c1cf893e92f3 0x1e6c3dc85e698bf 0x318e3df861698c3))) (q (q (w 0x1c7a632c4950a1d 0x18742bc4c679286 0x58c2bc4c698b56 0x1ca462e4c6b8c42) (w 0x306c10e8b4298db 0x31be39886cd05aa 0x31c6479800d0cd9 0x1c82639c2d305e9)) (q (w 0x1b7c3948c5d0fba 0x1c6c335871898eb 0x1cc44a18b428e33 0x84c4a18aee8e37) (w 0x2722577c731043a 0x31de35d82a50152 0x143a63cc6e30e09 0x3419d4c7b893a))))))))) (q (q (q (q (q (q (q (q (w 0x31fe2eb864498fb 0x1c9a640c4850a1d 0xfcc2894c8387ba 0x87410981a687e7) (w 0x321e1fb8510990b 0x173c2e9871d1251 0x322e1fb87d69913 0xbf262ecc5d1285)) (q (w 0x9fc5304c8d8222 0x2ac0074bc7978e 0x18445f74c8f8152 0x324636a86f097df) (w 0x272e4e5833d06f9 0xdda2a1c5d10a85 0x92a649c37f0046 0x188c51c4bbd977a))) (q (q (w 0x17cc2618958992b 0x326636886f4992f 0x326e054829d0495 0x1c145de8c4b0491) (w 0x152a342c6850d16 0x312e35283150bc2 0xd32613cc270a21 0xc7449f434d806e)) (q (w 0x159a2f0c6a50bc2 0x309c1e0c3c50782 0x32763dd8618984f 0x14425e3c6a5178d) (w 0x57412c44e389c6 0x32860d98132993f 0x328e30e85ab0aed 0x15a25d8c5ad1761)))) (q (q (q (w 0x1b4433887270c0e 0xd4a652c6c10dea 0x137c2874ca787b6 0x32ae26f880c9953) (w 0x137c42b4cad8a1e 0x32c63398b62995f 0xd5a5a3c6c5168d 0x256c42b4cb387b6)) (q (w 0x12e43f688550122 0x6fc38484850982 0xb3c56a81a705fa 0x21845df884b05a6) (w 0x1ec265ac85b0d3e 0x8d435a8cb795ee 0x1ec265cc25d1096 0x1c14346855f065e))) (q (q (w 0x69c17e85fb0372 0x1ac416982cf15aa 0x32e44268739196a 0x1ec265ac46910c2) (w 0x28442a4cbb960a 0x1ec402880c115ba 0xb544338cbb0fda 0x30256ec25d109a)) (q (w 0x2b3a65ec051013e 0x2b3e39989430546 0x212c65fccbd0f61 0x32d44328add1983) (w 0x1ad41284add88d2 0x1ec265ac73904a3 0x330e23480c100a2 0xdf2660c4691981))))) (q (q (q (q (w 0x2c0c01585750ae2 0x2cc405887b10e3e 0x13c449e4cc58d9a 0x28442b8855198f) (w 0x332643386bf0f62 0x69c13b8273198a 0xbdc17d81710376 0x32ee65d86eb10c2)) (q (w 0x213465d87331991 0x11a4660823b04ba 0x32ee6618add101a 0x219c660c6cd14e9) (w 0x28442b88551696 0xbec56a81e30f62 0x32e4426873905ee 0x2b746618cbb10ca))) (q (q (w 0x2b762348861101a 0x71c017831114c1 0x5ac3ee8143048e 0x2d44af88670e5e) (w 0x280443180af0f62 0x216c42a828d0946 0x1ad435c86bb10ca 0x2134430867d0d36)) (q (w 0x8d408787ed0232 0x219c3958af29973 0x22cc50b88551696 0x92c234880d10c2) (w 0x2bc11a88571972 0x2a642ba83789977 0x6840b2852d0a3a 0x15d428d8c928a5b)))) (q (q (q (w 0x14b438f87210ae2 0x219c366825902ca 0xae40d0827714f2 0xb465d8865154e) (w 0x93450c824b10ae 0x213405787b1016a 0x11a4406810f0232 0x265228dccb9046a)) (q (w 0x25044af8855090a 0x1c0a296c28d0d12 0x146c42545758e6a 0x2b7408c884d04ba) (w 0x8d4057824a8a37 0xb1c54e49418d6a 0x1cac39a886710c6 0x45c3e6880d01e6))) (q (q (w 0x250413f8119109a 0x219c5a58856953b 0x2a744b78ae510aa 0x1ad4430880d1282) (w 0x25be26984589283 0x25dc54ecb4b10cd 0x203457b88571566 0x8d435a89410f62)) (q (w 0x11324a0c50510c2 0x17b43814ab38972 0x219c663880c95bb 0x1b344364c9390ae) (w 0x1afc649486d85aa 0x1fcc2104c9390ce 0x14cc1ea85030716 0x324c42a84b90a72)))))) (q (q (q (q (q (w 0x21844368a9c9927 0x2b546428bb6953b 0x215a65ccb1b0536 0x21b46498977153a) (w 0x46439c8bb9101a 0x2504425825d109a 0x250628d850510c2 0x1ec254ec317178d)) (q (w 0x2cf40438c9393ae 0x1a9c52f8a9d10b6 0x324a65dc2350946 0x216c0578c93846a) (w 0x9744258cbb0b32 0x2134146851b10a6 0x219408787ed0232 0x14b44334cc39282))) (q (q (w 0x1814568452d8d9a 0x11344318525096e 0x1664016816516e6 0x324c12c885b029a) (w 0xae411381a10a5a 0x2864553824b049a 0x212c4d582350d76 0x146c429825d0d3a)) (q (w 0x46442681170f9a 0x2504432810f0fda 0x1414661897710aa 0x113450c8aec844f) (w 0x166465d88550d76 0x8d40578c9310b6 0x149c295825d1096 0x1fb4426828d044e)))) (q (q (q (w 0x146c429810f0232 0x302113c94110ca 0x21544d586bb1152 0x1cbc210452b9096) (w 0x11fc43385310a66 0x38c5a583910716 0x74024885712aa 0x121404d80c10f62)) (q (w 0x166465d8a9d0fda 0x2cdc3d8401d90a6 0xa343f6809b0182 0x7440640e384fe) (w 0x212c11a852b01c6 0xd0c42e401d90b6 0xb6c12c845f02c6 0x219c3668bc3053a))) (q (q (w 0x21c3f6880d14f2 0x2f1c21e84850946 0x215c18b86c3084e 0x216c2cc801d12ee) (w 0x1a74429850510c2 0x1ec200ec84b046a 0x212c00e8c93013e 0x2504432851b04ba)) (q (w 0x8d465b401d844e 0x11fe3528c4681c7 0x302295c3170bae 0x141442a897716e2) (w 0x1b9c5f1452d844e 0xbec39087230376 0x219c39982d505ee 0x2184367880d1696))))) (q (q (q (q (w 0x134c22f834310ba 0x215c35e86c3084e 0x89c28d88530a5a 0x250a296c01d109a) (w 0x197417d85318be2 0x1b2c30e8aee9357 0xbdc1398b02954f 0x1cec1138c8505a2)) (q (w 0x218400e884d154e 0xb5417d42d18d9a 0x215c5a5880c95a3 0x2f1e2f7866495db) (w 0x216c168861d1355 0x163c2cc886310ba 0x214c43085810b3a 0x213439982270a36))) (q (q (w 0xd1450749ab803a 0xd9c2ef8089011e 0x2d6c59d84a31822 0x1f340e787ed07f2) (w 0x218455e8aa1054a 0x1a9c42f884f1056 0x1b345638298941f 0x283c42580650fda)) (q (w 0x7cc213886105c6 0xbda507c73315a2 0x214c3998a0f05aa 0x146c56882d110c6) (w 0xe4113894110ca 0x7442687330a5a 0x215c57688671356 0x19f40dc855e941f)))) (q (q (q (w 0x1c7442d85411286 0x17542eb885d0e46 0x191418883430c0e 0xf941b483670c86) (w 0x7cc39988610a6e 0xc445b8844c957b 0xe41f2851706d2 0x12dc00687b08a2f)) (q (w 0x13e427d85171292 0x1b3401c8861157a 0x2b44168886310ae 0x146c42987331356) (w 0x14b400e884d044e 0x1414507897710aa 0x38a00ec94110ca 0x25dc42a884b0d76))) (q (q (w 0x2c8c147877081c7 0x12145be82cb0592 0x203422684f1165e 0x2c43d880110046) (w 0x1afc42f884f1056 0x146c429885701c6 0x14b4113894110ca 0x1414507897710aa)) (q (w 0x143200ec01d10ce 0xfdc07e80b1890a 0x214c3e6844d09be 0x1440248023101a) (w 0x7442c87b110ae 0x1172071cb710182 0x2dc422742278ce6 0x3cc657850f090a))))))) (q (q (q (q (q (q (w 0x137c22e42d1901a 0x215c28bc6c30a1b 0xb4640682d1084a 0x1acc6578c7b10c9) (w 0x4343f680f305a2 0x1b0c22e42d1901a 0x216c2c988628a37 0x2506212851a8a5b)) (q (w 0x2b5417a86491829 0x2d9a324ca750c4a 0xb44426497789ca 0x7442c80e304ba) (w 0xb46655885681c7 0x29d24d5c72d10d9 0x1cdc65c4a0f8e5a 0x2b1e1fa8510957b))) (q (q (w 0x215c36182d11279 0x38c42a801d10b2 0x2bb602480c081c7 0x3f43f687cd0132) (w 0x3cc3d8880d01f2 0x15be2b7863096e3 0xa625f1c3fb0c89 0x215a5abc2a916ae)) (q (w 0x144a5b8cb71195a 0x12544324c4787f6 0x7442c89d316e2 0x38c425809b10aa) (w 0x1fb424b8b709927 0x324c00e885510b2 0x2d644a182f69927 0x32de26f86bc995f)))) (q (q (q (w 0x32ee429858f10b9 0x2722342c6851795 0xb43d84cc38146 0x26542268697049a) (w 0x746558858998b 0x745b88858998f 0x28c2428cc496e3 0x38c4258c930d76)) (q (w 0xcb458940e396e2 0x2dc61dd86029627 0x1572649ccc710ad 0x324c35e4cc596a6) (w 0x38c42b846710aa 0x331e50c814c9927 0x3326350808712b5 0x29ca665c0f30a1d))) (q (q (w 0x1b6c4dc4ccd8b16 0x1c6438b83c90c22 0x2fbc38c4ccf88b2 0x3f45634bef8d7e) (w 0x27407480670f9a 0x213c4158bef10aa 0xab408683f510be 0xb3c0d381a9057a)) (q (w 0x203427282d310c2 0x1ec242ac2d510ce 0x3a40de822b00c2 0x43415682f30166) (w 0x3242188452837b 0x3a4072802708d6 0x6f40d080b30f62 0x11aa0dec10d055a))))) (q (q (q (q (w 0x216442a81bd0d66 0x11aa0dec63710a6 0x324c07181bd098e 0x3e428841bd803a) (w 0xb54406886709ca 0x3e4406485587ea 0x2fca668cac717df 0x134c5408cd38d9a)) (q (w 0x2164429885519a2 0x7464981bd0fda 0x3e42728ac6837b 0x334626f850a90ab) (w 0x21641fa8857101a 0x33566498853003a 0x441a08b7d0f39 0x213c41587b108b6))) (q (q (w 0x215c65586c310be 0x216466a84890932 0x214c0de8865003a 0x321c3e641bd9926) (w 0x218455e80f3022a 0x1fb424e850a909f 0x21845428afd190f 0x219a542c84f10ca)) (q (w 0xbec56882bd1276 0xfdc3e68115044a 0x1b0c4278865150a 0x214c0de886310ae) (w 0x213e00e88591926 0xbca542c6bb0495 0x1a7424e8b0d148a 0x219439888670da6)))) (q (q (q (w 0x1f3411281150e6e 0x2fb43d84a4587ee 0x29143f68b0d8172 0xfdc3e68115044a) (w 0x251c4324a4587ca 0x251e39888670e6e 0x192c0f3856104b1 0x2c3403d82990ca6)) (q (w 0x1f34112806105e6 0x1ec4406851101fa 0x218c08688610172 0x2c364a6885c8c97) (w 0x1b0c52289470c96 0x21945228c8710c6 0x215c361884f0e6e 0x324c42981bd10c6))) (q (q (w 0x6f600e885901c6 0x215c0de86cf1619 0x2c8a0decc9310a6 0xb440de464b84fe) (w 0x218a0dec01d10b2 0x1274325484f8b3a 0x29161fa850a928f 0x2902586c4df0a21)) (q (w 0x32042294c878d56 0x8d412687b1005a 0x33562a085589957 0x117254ec5991539) (w 0x3fc6558cd7884a 0xb4440686c30d76 0x2164059885708d6 0x324c071825d1096)))))) (q (q (q (q (q (w 0x7600e81bd109a 0x2b22071c6c71275 0x1b2449e41bd83da 0x9640a98a8885a3) (w 0x324e1ef86309593 0x2cc2655c3e50cc1 0x58c315895792ae 0xab4263896c99b3)) (q (w 0x89e113871299b7 0xf4266ec1bf05e9 0x183c1a083cb8796 0x2b163628ac487a3) (w 0x28ea5fdc6a517f5 0x1f743918721037a 0x338618b854e99bf 0x338e231832b0895))) (q (q (w 0x2ee2672c4150cc9 0x21c50c4bb98236 0x33a61578a5299cf 0x190a675c0a513ad) (w 0x160c2a64ced840e 0x13542874cef8a7a 0x1b4c4ce4cf18912 0x33ce20a8536933b)) (q (w 0x2ff6457859317f9 0x2cae17a8c731655 0xbf417b82791399 0x112c015844e99eb) (w 0x33e60278a0699ef 0x114c67dcc49048d 0x33fe07e8a3e99fb 0x2652680c4df1521)))) (q (q (q (w 0xc0c22f4d0388ca 0xd442bb4d05860a 0x342636586291a0f 0x1c72685c13f048d) (w 0x343e3658d0d8c3a 0x34461828303143d 0x1c8a034c06912a9 0x34563118d1389f6)) (q (w 0x27f268bc1c50295 0x33d41234d198442 0x346e2cc854e99eb 0x114268ec33708a5) (w 0x131c3854d1f8656 0xaac3824d218d66 0x348e2fd86b10dbe 0x114258ac6b31629))) (q (q (w 0x113a692c44f0762 0x3fc2874c5998b2 0x9ec13c87209a4f 0x34a625b844c84f7) (w 0x92a695c32b0aad 0x1ba422686970dfe 0x347a696c4670146 0x1acc5f34d1f8d6e)) (q (w 0x1acc04e8a8c97cf 0x34be2428cca951b 0x14ca56ec6b115b9 0x2672698c7390232) (w 0x884332499d8c12 0x28c195844c9a67 0x6140f282fa9a6b 0x31e62f68c7883cb))))) (q (q (q (q (w 0x180a45dc0511175 0x15042ae4d378396 0x90e35882429a73 0x120a66dc6b319b5) (w 0x1c8a69dc4f90dca 0x1c0a69ec3d507ae 0xea41d6844b0d1e 0xa2c51e4d3f8d66)) (q (w 0x81c1fc8642947b 0x350e0dc8a669a83 0x351636f82b30485 0x19726a3c4030cc5) (w 0x59c2de4d498c4e 0x43404d80e49a97 0x34d62338d349a9b 0x155a6a7c4950871))) (q (q (w 0x1a04349855d1a2e 0x354620a83809a2f 0x341645386c31a09 0x1c0a6a9c1610311) (w 0x1ac436f85ed0e52 0x355e0a9856a9aab 0x356625c86b30895 0x356e25c872b12b1)) (q (w 0x357605186bb0499 0x30aa6afc6c308b1 0x33744c94d618146 0x8d435c824c99bb) (w 0x316e27d8c5a9ac7 0x334a6b2c13f1ac5 0x14c0c44cd397be 0x1341bc4d678b5e)))) (q (q (q (w 0xe1c2038c94809b 0x343de4c958e5e 0x27c3de4d6991c6 0x35b604c87bc9ad7) (w 0x9226b7c1e30c65 0x268a6b8c13f046e 0x83c32e49a38416 0x35ce3848a230c42)) (q (w 0x57e0af820f0315 0x117a6bac6cf04b1 0x111c19e4d77884e 0x1b2c2bb44478056) (w 0x289e3678a269af3 0x15f630e86cb0af9 0x1fc26bdc02d0295 0x7640ac4d7d8566))) (q (q (w 0x254a6bfc5670ad6 0x3fc3e54d818a82 0x24c0054d83820e 0x12545304d858116) (w 0x163c2ce89189b0f 0x33063ee8cc09b13 0x1c0c0e48271034d 0x1b4c4ff4d8b8e0e)) (q (w 0x363623380c093ff 0x3f42884d8f80b6 0x27c50c4d9187ee 0x4e410b81869b27) (w 0x17f42af4d958096 0x36062d48d808bfb 0x18c2193c4b7064d 0x2c620f7c1ef07c6)))))))) (q (q (q (q (q (q (q (w 0xa645ab83e38d22 0x1b3416a873305ee 0x1afc16389f296af 0x2a9412c4d9789e2) (w 0x1b3c42182350d76 0x36662138b40954b 0x1e8c6cdc09f13ad 0x6ec0c14d9d846a)) (q (w 0x36861698c9e9b3f 0x10ea6d1c4e50e2d 0x1b2458f4ce799ce 0x2fe258fc1250242) (w 0x11326d2c83d0bae 0x36944224da79892 0x36ae57a883e9b53 0x36b641b84271071))) (q (q (w 0x92c13f8b2708a5 0x36b46d7c6bb0146 0x367441e854f0622 0x47c0918679084a) (w 0x1a742c08235024a 0x2e226d6c6d30d7e 0x9626d8c6bb0156 0x93450c81790fba)) (q (w 0x36ce36682351086 0x1cc438f4db58146 0x296c55281bd0b76 0x1f744eb8db30d9a) (w 0x8d435d80ab1432 0x9844174a5b9086 0x20ac4b28a5b1b6f 0x1aec6d688491b66)))) (q (q (q (w 0x119c3d188370156 0x41463d4a5b906e 0x134c397883b1b73 0x28ec3f58a9902d6) (w 0x58c4178c9b034e 0x16f412c8571154a 0x28644eb87dd0b82 0x36cc36682351086)) (q (w 0x20dc35d87a30156 0x296e52d8dad1092 0x20ac2da85b71b51 0x2a6634e858104c2) (w 0x47c6ce8ce11079 0x20d434e8581024a 0x338254cca5b1532 0x20aa552c125023e))) (q (q (w 0x2ef43d14ce184c2 0x464287883a9b53 0x1cc412a84d301e6 0x77425185bb1836) (w 0xa9455087eb02c6 0x2cc452d86cd1086 0x212454c882f046a 0x5922ddcd9d1b5a)) (q (w 0x306e5988747161e 0x1cc441d8c071089 0x19f460d8c078e66 0x1bac2c085bb1b52) (w 0x2a64417823514b6 0x16ee6ce8dad1092 0x5f45508c0705e9 0x2cc46ce85bb02ba))))) (q (q (q (q (w 0x296c54c882f05aa 0x210c3758dad1092 0x36aa2ddc581046a 0x2a9452dc8350b5e) (w 0x1a7c2c081250242 0x358441b4a998d7e 0x212409f883d1532 0x211c61981791662)) (q (w 0x2caa603c2350b76 0x5fc60388450e6e 0x210c1538c33026e 0x20e2595c5bb108e) (w 0x16b441a883f163e 0x202a603c5810b6e 0x296c4228ac709ca 0x160409281210d7e))) (q (q (w 0x1ad46da4a5b908a 0x212260dc5bb108e 0x4146038c1b14b6 0x211c11a89d50fd6) (w 0x2756595882f0b76 0x36cc52dc09f0f45 0x2cae2dd88470d6a 0x2a6441e85a91b55)) (q (w 0x20dc59588490d7e 0x484603884513aa 0x27566708581024a 0x27544178a5b1855) (w 0x2e324eac5bb108e 0x20ac3d18a99813e 0x211c4ea883b008a 0x27c5c445bb8b76)))) (q (q (q (w 0x275611a867b0f46 0x128c35e84d31949 0xa745a587eb1092 0x20fc129815d0b0a) (w 0x354c0c4884704fe 0x13c54c8837048e 0x202c6d8809f027a 0x210c09087a31072)) (q (w 0x20f434f85bb046a 0x6222ddc9d51b3a 0x6124eac13d003e 0x340c41d4b2b83be) (w 0x20dc5918485093a 0xa9442387eb15be 0x1b3442486891856 0x8d433d824b04fe))) (q (q (w 0x2e262dd882b1b6e 0xb6c42484f113e5 0x258a4f9c6c3057a 0x2d2c41b8c0788ce) (w 0x2d2e0908a89106a 0x301c60dc6bd106d 0x1e8c0908a89106a 0x27cc12c8163107e)) (q (w 0x202c41c8d9d107a 0x1ccc41d4ce1846a 0x338426984df0e46 0x20fc5a58849037a) (w 0x8d44f9825902c6 0x367441e880b1072 0x20ac6db8b890f46 0x134c22e4b4b8b76)))))) (q (q (q (q (q (w 0x3676361872719c3 0x21246d5c4f108b9 0x2d2c34784251b3a 0x202c11a81bd13e6) (w 0x27ce5c488390d86 0x27ca578c16315e1 0x1b4c42449f394b6 0x137c60d4a5b8cf2)) (q (w 0x36a440588390d76 0x2a84022883b046a 0x16ec4158261105e 0x256a2ddc9f31086) (w 0x125c54849f38d42 0x106c08b807e9523 0x2e2634b824c9697 0x306e25e86010e09))) (q (q (w 0x29d26d4c14514cd 0xd8a6d6c61d0d96 0x12142854db38746 0x28fa6dbc70b1b6b) (w 0x4dc0c24dbb8206 0x181c26987229b7b 0x37061d983389b7f 0x2bd26e1c11905f5)) (q (w 0x1c4a57ac1250242 0x26526e2c6d309ba 0xa5c6b84dc79902 0x250c57c4dc98d72) (w 0x2be66578b591542 0x27412082910fd5 0x1aa408f8123010e 0x1e8a5acc5bb105a)))) (q (q (q (w 0x1fac0868467160a 0x20b41448291105e 0x32be41a88370b76 0x119c226832d0f45) (w 0x1aa45ac8a031b97 0x20d465785bb105a 0x280c2274caf906e 0x16ec41686a90d6e)) (q (w 0x373468d883c9b9b 0x1aa4092811f0622 0x346e5ac85bb105a 0x11326e6c2d513e1) (w 0x116a68dcb591a36 0x1d4c3bd84db0682 0x119441d849d012e 0x1bd424283a71a36))) (q (q (w 0x2400282410de6 0x20dc4208831023e 0x19e42128caf085a 0x4942dd882d0d52) (w 0xf741a940058246 0x202a04bc5790013 0x62a386c33f0e1a 0x175c42282210b5a)) (q (w 0x58441e85990a9a 0x137c4a6883f1b02 0x47c3d1804f1016 0x16ec41686a9024a) (w 0x21062c78b1e8ea7 0x119441d870d0ea5 0x20ac3d1804f0182 0x2d642dd882d04be))))) (q (q (q (q (w 0xa4441787eb021a 0x32bc41b80050512 0x18fa002c5bb105a 0x1aa46d2470d8c0e) (w 0x254a3a9c5bb105a 0x1d4c4224097812e 0x32be2d685a9163f 0x14c65d6853116f5)) (q (w 0x2dee2dd825d1059 0x202c41d84851951 0x363c07981191b96 0x351a5d6cb7b105e) (w 0x2d645d64d1b8c46 0x16ec12d882c975b 0x17c43988c6684b7 0x1adc19585410aae))) (q (q (w 0x20f442286cb0c3a 0x16442cd859f107e 0x2eb4415825b105e 0x1b4c42486d11086) (w 0x1cc4298425b8b02 0x211441e882f154e 0x16645bd883f1056 0x210c2c785a30b3a)) (q (w 0x1b4c424825b106a 0x346c1ab837c84b7 0x211441a873108ce 0x50441f87531082) (w 0x62c0c68161005a 0xba298c7a3009e 0xcdc0a0855b16e2 0x88410a88450ea6)))) (q (q (q (w 0x2d643d1804f0a62 0x16ec416825f1056 0x96c36988490dd6 0x20dc0028b7b105e) (w 0x16dc2da8b1e8a63 0x32bc41f8841106a 0x16ec416825f1056 0x14c441b800504b6)) (q (w 0x96e11c8258800b 0x14c641d8cb71015 0x210c03287eb16ae 0x9744178005084e) (w 0x48c52d85bb105a 0x1421386a9024a 0x31923a9c5bb105a 0x46441d880b09be))) (q (q (w 0x974417875301e6 0x1600285bb105a 0x268a3a9c33f1b01 0x210c4fe810d1462) (w 0x269e23489a69463 0x20b435785991549 0x9744174a5b8b76 0x16ec4168119154b)) (q (w 0x10ec04887ea963f 0x20b435784850982 0x9fc1204b598b76 0x296c41e86b10e0e) (w 0x20b4357811f0246 0x134c49e4a5b8b76 0x296c41a84690a66 0x1442386d1163e))))))) (q (q (q (q (q (q (w 0x296e2dd882d0122 0x296c552c7391549 0x1abc09281230cf2 0x109c5ac85bb105a) (w 0x28c2091c005108e 0x974415882f055a 0x28c62dd882d04be 0x296e1dd81cb0c01)) (q (w 0x28c254dc4691535 0x211c09187eb154a 0x14c42dd882d000a 0x14c613f82f48247) (w 0x2b52552c11505f5 0xf5429c4b1f8c4a 0x1b846718b4896b3 0xf5421085030862))) (q (q (w 0x14e44368cb91a7e 0x210c08c8bb91a62 0x21b625c84650d66 0x2bc25b8c4dd0a1d) (w 0x164c5fc4af18d9e 0x16ec41686a3107a 0x2eb61e9835696f7 0x16d4633c37d0702)) (q (w 0x32be233805b0656 0x20dc2b18841106a 0x20b412f882b0246 0x5043d148358b76) (w 0xd4c2d485411412 0x5842d4857907ba 0x1e8e3678d810a82 0x20dc3d18835107d)))) (q (q (q (w 0x20b412f882b0246 0x1ce443647a38b76 0x1b3416a8a0e906b 0x2bd430388491083) (w 0x48609281210ad2 0xb5460a8cd915a9 0x21b636788430e5a 0x1a5422d8b0b044d)) (q (w 0x282626e86cf04b2 0x2b5436886391b6d 0xaf416987170e32 0x21b442484dd1412) (w 0x1754090883f02c2 0x1e8c41e859316f6 0x97c41586b31086 0x97441788351076))) (q (q (w 0x48c41b85bb105a 0x62a090c005108e 0x16b4424c161016a 0x122c2f4486d8442) (w 0x153c613850f0746 0x21b441f858517f2 0x1e8c405883d09be 0x2af451880f30fd6)) (q (w 0x20ec09088450e6e 0x974415882f106a 0x48c41b86a304be 0x47c4218005108e) (w 0x20b44188191024a 0x6fc30040058b76 0x163618004823f 0x302090c11505f9))))) (q (q (q (q (w 0x16141224123809e 0x160028838824b 0x180a0c8c02d0671 0x134c56341bf876e) (w 0xe661838398848b 0x34da29fc3070a7d 0xec422345bb8776 0x1e8e3968d22888f)) (q (w 0x35aa3f5c7291b59 0x118c45c480b8146 0x20b63978ba09057 0x2ec2417c58518a1) (w 0x1ae467448318d96 0x20de35b8ce2906b 0x31e241cc3ab1a7d 0x11a445d483b8d62))) (q (q (w 0x20fe35d8be8907b 0x57a421c7291a89 0xa946a6415f8b5a 0x211e35c8d70908b) (w 0x22ca3f9c4b10fe5 0x160c4f548b388c6 0x22ee2ca8b729173 0x17824f5c6df16dd)) (q (w 0xe4c64a45e1893e 0x27fe35489fe9463 0x27124b8cc3f12e1 0x1cac5d349c58e5a) (w 0x2c2e33d8bca95eb 0x29825b7c0a31745 0x17142f54a618d4e 0x2dce3668c748bd7)))) (q (q (q (w 0x3082512c6ab1449 0x1aec64d4b7b8d4e 0x2e9e3348a5e9743 0x2f3a342c67b0d09) (w 0x1cc457c4bb18d6a 0x2f2e3988c5c95f3 0x33f25cfcb9f17f9 0x82c0f24bcf8d76)) (q (w 0x2fa63678cd883cb 0x2ee25fcc6bb1a59 0x1b2455d4bb98e72 0x2d5e0868b569577) (w 0x35da5fdc59317f5 0x1a9c62f4bfd8d86 0x6b60d581ac9843 0x337a1e8c4ed07a1))) (q (q (w 0x1b1c1134c278d9a 0x313e3658c4e844f 0x35ca324c72d0c91 0x1b0c5044c518b5a) (w 0x317634e8ca49413 0x13fe27f83910a01 0x22e2280c2610039 0x1b1c6e248b98d8a)) (q (w 0x2dee24f8b7a98bf 0x30825f4c2db17d1 0x1a940d64c21893e 0xf461f483d0835b) (w 0xfa61be802b1395 0x272e2c8859b1211 0xe1263ac1371865 0x32ea243c4870926)))))) (q (q (q (q (q (w 0x296c0744493942a 0x282a52dc709142b 0x13043f84c798e56 0x326e1d98708992b) (w 0x321c21e8d85090d 0x159a243c0050d5e 0x329629e86af8686 0x11641b184251775)) (q (w 0x31364868c4c9973 0x32ee36f86cd0d31 0x33662fa82b10e11 0x337e20a84630a5d) (w 0x219a671c34508bd 0x1ebc27a4ce98b36 0x121428944f58efa 0xc542ec854a99fb))) (q (q (w 0x10e2691c6770cd2 0x2bb2696c49f1496 0x331c6ae4aed813e 0x302663c0a30d76) (w 0x36c269bc4650232 0x2a243ff4d3f846a 0x351e08185129a8b 0x114a6a6c49d07ee)) (q (w 0xe241ca8309099e 0x35c626f894c9ad7 0x35ce27284df11f1 0x35cc40c84dd1051) (w 0x35de26f8ac69ae7 0x2e5c487859911a5 0xa9c35d8d6a972f 0xc340518d3f054a)))) (q (q (q (w 0x1aec4e44d6b9a7e 0x35ae0518d6b1b4b 0x143a6d6c5d716b5 0x287445f4db79ae6) (w 0x1fe463d88f6943b 0x1f2c08187e89b8b 0x3e407e87c89b97 0x173c5654dcb9b96)) (q (w 0x373e365857f1597 0x6fe22281bf0aad 0x11163f0800d0fa5 0x190a5accb590a65) (w 0x2cc26e8c1d103b2 0xa2c37a4dd382c2 0xe8c2ed89b89bab 0x375e002854f0a9a))) (q (q (w 0x1c4a026c32d0099 0x89a6ecc6d909ce 0x13b44dc4ddb89e2 0x114a6eec00509ce) (w 0x143a6efc67f0d26 0x2ba26f0c511073a 0x142154ae9800a 0x2e002800a8857)) (q (w 0x1dca3a2c0050e89 0x143ba4773800a 0x1dc600287708eeb 0x6623b6c0050ed9) (w 0x145be4199800a 0x9ae002826a96fb 0x333a4dcc0051371 0x146c24ccf800a))))) (q (q (q (q (w 0x361623984fc800b 0x29aa6f1c3e71371 0xc542a5466f8cde 0xfd446343159372) (w 0x5842d4857894d7 0xfdc3f24de58a82 0x141c247e591aa 0x7140dc865e9bcf)) (q (w 0x1dc43b381589bd3 0x37b61fa86429bd7 0x37be480800d1065 0x37c62f9840d0cb5) (w 0x2b8a6f9c00b0709 0xfd41914ae38532 0x10542f686649beb 0x326e1d88c9a9bef))) (q (q (w 0x1c1438486e10999 0x2c7e58f8a0e9bf3 0x37ee0c580210309 0x37f635f86c11239) (w 0x129a6ffca4f13a1 0x18fa253c77b0f56 0x183e30787130786 0x1eae0cd81a1056d)) (q (w 0x380626d84d50f39 0x1c9a701c6c713c9 0x72c0364e058fba 0x8c01580c09c0f) (w 0x119c2264e098672 0x383619680a11c17 0x383e35d80ab08a5 0x10fa6d5c6c71b55)))) (q (q (q (w 0x384626088030122 0x2492709c1610afd 0x14e42428dad1c22 0x88422284211242) (w 0xc5c12f8861043e 0xe4c1c681f306b2 0x385617582e9072e 0x256e351895b11e5)) (q (w 0x218270bc25f10c1 0x1e2a70cc9210442 0x386e0488803160a 0x134c59682d51251) (w 0x12143848533124a 0xbac15e85cd12b6 0xb8c70a88d11c36 0x2fd429c4e1585d2))) (w 0x386c35182eb082e 0xbf585d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,16040657095),(5,1842008532686258180),(6,1053962173398220933),(7,10470064156),(14,1376296),(34,1843241),(38,65289853509024612403519621),(50,562996688168853533),(52,66498963782546637051822213),(75,74357498236005667636060326),(88,995348850271715360),(108,102265387180181),(113,572025878461734974),(143,1080994217999302833),(144,1153027620096835729),(145,972870438983204997),(146,56631627399206),(153,10773132750418941878276),(154,10773348927599370608644),(172,1324083581899038726),(173,1324114368627269638),(175,1085494515534733448),(180,572024228724351007),(181,77380661420846269798432936),(184,1135011022027219100),(200,954875284611965093),(204,1769972931565568044),(214,563007134804353069),(222,135255970693295),(223,41875631369449486008200266757216837804),(233,572024230804594735),(242,77379812613877415105822880),(247,131957436235919),(256,1080943079768596521),(257,74357940935336641697374386),(269,1053948428160475281),(275,69826371108951),(281,1842004136921817106),(289,9445872513900143747260),(290,1004364845820747808),(291,103366241058964),(296,9445872482560035258516),(298,9445818461905300660384),(301,135252682432678),(309,2535588435189964629980699823538204),(317,9445881518899099820187),(332,1053948428361777309),(334,1053946228801650845),(360,56631157776469),(383,1081411),(388,1613956),(389,1630340),(390,1728644),(391,1859716),(394,10597091255186772397815503801025967503148503646252),(400,11953868506667541897220),(401,2150183033198643116711202311913476),(402,11953940565911115702276),(403,73752777004220180550230217),(412,954875284611965060),(413,1026932878649892996),(414,1026937276964839556),(422,12027664488512367419431),(423,12027736546106405347334),(425,13826064583),(426,15436677319),(427,15436726471),(432,139654889177173),(450,15053020595190753755202),(452,1679492),(455,1695876),(458,1794180),(460,222108194734179),(478,127006345150639),(480,4353900032388126875727),(485,38387453479846891496267846),(487,9445818439365111021737),(488,572019280922140745),(497,9445863504498644082848),(500,574473094970082794893888102536),(505,436899746557460497),(533,262468981064678267941168398340),(537,14631469267),(543,50583239688212),(545,594282855571058041966338416809),(546,981897982155816976),(547,125359158239381),(550,990910679573102740),(554,77380587570808037050065044),(557,6308945990),(560,108313439240333),(575,4612172464368527114300),(579,144296507045528899218114112860379381407750),(585,126457260343401),(595,2150173130585465956269840052797468),(625,436893149621911583),(634,2555846082366163931527589801771038),(639,17047486687),(640,1376321),(646,531478088182808607),(651,53332153090079),(653,6308946002),(661,37783101295547712356819004),(662,1080989266169634856),(664,1153027620231053373),(671,218259904036963),(673,15436906723),(685,1062977070777794724),(688,1071984270166614182),(695,8855513643798457016494),(698,76473782561672966145056988),(702,9408924972660920205478),(733,138554573168781),(752,68726255427661),(755,13429734148748914294828),(756,307042983687519092713074475052),(757,307042076661112988414421516332),(766,73752924623204367514050724),(767,896281203341713490),(768,1080994217999302828),(769,1135039063399170220),(770,1135037413527748780),(775,38387896309805347112812623),(779,13503521126143398363182),(780,13503584177088541343790),(781,13503584176538181550126),(792,1080995317645164718),(793,1144046262788145326),(794,1144045712428351662),(804,631425893670531660574887518398),(805,103912372674652),(822,1081430),(823,69825297104947),(834,77380587620352029118341288),(855,35667370430758769427931209),(862,6308946005),(878,14905536733288342437946),(884,972894631594852533),(900,1153060608667254972),(902,1076422440597127248),(908,69826371108926),(909,77078097884013042943402156),(913,1153061708313116862),(914,9298185943824139460677),(930,1787965337157812228),(931,1153027620096827559),(932,1153027620096704575),(933,4280131071041755308100),(934,3252489),(935,3350797),(936,3350799),(937,127008962322503),(938,3252501),(939,3318037),(940,3350805),(942,3350817),(943,3252517),(944,3285285),(946,3350821),(947,3252519),(948,3285287),(949,3350823),(950,1751958533056086060),(951,1801471740275482642),(952,1783483730447679532),(953,1819512527466643500),(954,1842030525603495980),(956,1819486138784964626),(957,14352044320389790793794),(958,14499618272979467206722),(959,3350841),(960,117268165960611931365933084),(961,3219773),(963,3350845),(965,1925252),(967,3219781),(968,3252549),(970,3252551),(971,3285319),(972,14794766178158820032578),(973,14942340130748496445506),(974,14610298737421724516418),(975,1153060604975915181),(976,3318097),(977,1148557008569901229),(978,12433582936723997425730),(980,1081451),(981,864795044384989340),(984,11275370536),(985,15301902436),(986,13422854216),(987,2271892346101135253292025345753104),(990,14228160596),(992,12885983296),(993,16912515196),(994,16107208816),(995,15436120166),(1001,9664757776),(1006,140203437580460),(1010,9298059812248247607377),(1013,1148557009375518910),(1017,77380587593325485431103688),(1029,12147925076),(1033,17047388292),(1045,8892362091552025682056),(1046,9408924968811891458255),(1047,60480052568102),(1048,1148550411634622633),(1049,15033466976),(1050,125906229502109),(1051,8449622216635707965641),(1052,9445872495206566863053),(1053,9445872508951535780027),(1054,1085493419378811013),(1055,8117540287063797440645),(1056,140204713033921),(1057,9408979020804116619421),(1058,990898033041580186),(1059,1031427681311695017),(1060,1044962118955507873),(1063,1080956276592681000),(1064,12080676916),(1066,4685981954811332124701),(1078,1085494516742693025),(1091,309519165997544756919897989124),(1104,77078356106902126760206496),(1106,9003042556542897651821),(1108,73752887527039391577047177),(1110,4949474988140540958171541778694204),(1112,4645206653715735568190285802274876),(1113,1139534415078695060),(1115,125357748199465),(1116,572019281996062790),(1117,4612194980715517452305),(1119,563017031214735420),(1121,954832946366963796),(1176,4353895523839958990921),(1177,463924093772251215),(1178,1044962122311188646),(1179,99517413433477),(1180,846776247090651269),(1181,572025880072405054),(1182,64877494984789),(1183,4612208495363965493316),(1184,14160740439),(1185,1148546560793501868),(1186,69825297276990),(1187,851250156950790173),(1188,77077323026176458423279776),(1189,1098984424098644125),(1190,56631157776457),(1191,572024230469492798),(1192,1153061708313116883),(1193,1044962122311188649),(1194,8117549265122437005452),(1195,77380661402830222222934182),(1196,9445881522748330311893),(1197,1058396495671631892),(1198,99515734925349),(1199,572025879938170940),(1200,135802303979668),(1201,7969952822025367494789),(1202,9261238419633185661061),(1203,8744567407048492089396),(1204,4353927054535982620742),(1205,977380080823631924),(1206,9408979022452780179644),(1207,1004367593928802374),(1208,544751650374046837663964233792),(1209,2271904730338006202848682145497134),(1210,106113677393950),(1211,572025878662602781),(1212,9408979022454189686972),(1213,1148557007965921461),(1214,9408979012007419617453),(1215,119303454752840),(1216,508967237945262128),(1217,119303454769224),(1218,977386677893398592),(1219,73753182891143743537709225),(1220,572025880072536158),(1221,4686004479957704302662),(1222,977386678698704960),(1223,1144033610820223048),(1224,119303454654494),(1225,9445881522748867313852),(1226,990910679573217461),(1227,6863004042621361627236),(1228,9408979022453115945148),(1229,1026943867390058592),(1230,572025879736934462),(1231,106113676853276),(1232,81919253839900),(1233,1053948428160475305),(1234,9445818439364976648352),(1235,9445818456959310438560),(1236,42041906573270440252408935167459459104),(1237,1148557008905445536),(1238,9445872508951536042172),(1239,139104663273524),(1240,1143996227424780340),(1241,1080945831702069300),(1242,572019281995890736),(1243,1130508518354239582),(1244,262470492037476332793191841836),(1245,9408924976509412130988),(1246,846776247359185044),(1247,77380661380311127191584943),(1248,9445872513898734166197),(1249,47834460618772),(1250,631425893227580086235621040293),(1251,633901773675270397285614624942),(1252,134153036538004),(1253,126459138875433),(1254,1053947328648847525),(1255,9445872508949925167261),(1256,1071984270166769830),(1257,139100368904340),(1258,8560104494653659848837),(1259,1031423832416747653),(1260,810736450055700532),(1261,954851638131720256),(1262,88517129191488),(1263,4280113056093489889316),(1264,88521222914112),(1265,88521222914078),(1266,572022030372397118),(1267,572019281996005438),(1268,633896030576569881606447734944),(1269,9408969986663605567636),(1270,8892375573760652378248),(1271,8560158544446727987336),(1272,9445818439365110866080),(1273,50583374045204),(1274,972883634532098184),(1275,1081374),(1276,8892235973167320187016),(1277,17046732926),(1278,1153060605781213341),(1279,572025878662783005),(1280,4612208498113348599868),(1281,995364245313847356),(1282,869298093920936096),(1283,972865490979455109),(1284,8523251537251001966679),(1285,9445881522749001547998),(1286,508960089911697440),(1287,9408979023553499766974),(1288,5111771407403575510474127448834244),(1289,76171182140357687318487176),(1290,594282856124500891624589729940),(1291,1139539361270243502),(1292,1098977826827509908),(1293,11990861078954968186946),(1294,309520072839564499570345345060),(1295,572010484829143110),(1296,1098977826827305021),(1297,1139539361270186141),(1298,3984965149814021595204),(1299,9224471042172615540923),(1300,572010484829167686),(1301,572025879938302044),(1302,4280059003001081602077),(1303,436895898602479645),(1304,77078319244940828349309135),(1305,8412616123095850721344),(1306,633898146676441616215547707565),(1307,9445818464106941382829),(1308,5192920853161189796119410466488524),(1309,140204578291884),(1310,4612235521361185349677),(1311,508960090515308561),(1312,4280099539246220197961),(1313,42540184515162581868990440970974199952),(1314,508960090515800137),(1315,129201139867735),(1316,8412616116498780954676),(1317,4612235521359776161861),(1318,134153036538020),(1319,8634116660276118233255),(1320,1076465322825826422),(1321,1099004215777730733),(1322,4169432588350818664516),(1323,1040441476293132328),(1324,4538421519069932724292),(1325,5192923328738667914020240177209492),(1326,7084401004151520624668),(1327,563013731270418492),(1328,563000536661000252),(1329,4169419070955336572998),(1330,135251876954175),(1331,9335097462319832473764),(1332,887272903971323924),(1333,900782054391332945),(1334,436900846605959197),(1335,9445881521099734106305),(1336,122602056810528),(1337,4685981960860727042096),(1338,9445881522749001547966),(1339,8560320698775009263749),(1340,572025877991792671),(1341,4612235521361185644636),(1342,563017031214735452),(1343,563013731270230067),(1344,1144006670839177256),(1345,1040437078246555688),(1346,959370086871089300),(1347,436896998315434013),(1348,463926292795432998),(1349,4868332964281059952614886513688712),(1350,1139529467276443805),(1351,671100122327326802),(1352,436900846605951005),(1353,4612235521361185251373),(1354,53199193175658590463164552),(1355,936835043887792261),(1356,139100369002629),(1357,1013420428419661972),(1358,6678284360167790911561),(1359,7084252354570109820981),(1360,1053948428361834670),(1361,1153061708783009985),(1362,1153027620231053457),(1363,9408924973760431792305),(1364,4686036009552672440351),(1365,562997787881807901),(1366,9445818464106941358256),(1367,13825794191),(1368,1026918033095172228),(1369,9335065929974743072916),(1370,7674638247921580048417),(1371,572013783363952671),(1372,4353927054535982473286),(1373,495453140528324678),(1374,1139543212580937888),(1375,42540427911503349861769561325069213852),(1376,77380144857964065217847501),(1377,135802303979653),(1378,572024230469492830),(1379,508960090515644448),(1380,74355948470745069173530697),(1381,1148549312122667180),(1382,633897844481704544924962390160),(1383,631420150497895528918162866324),(1384,1153061705292841120),(1385,869298644079460476),(1386,1139539361538744494),(1387,454910297112084500),(1388,68916151280401209981665300),(1389,4353927054535982620710),(1390,9445872513900143747292),(1391,572025877857533981),(1392,9003038032051945513128),(1393,77379886544978794094379165),(1394,9445881522748195840181),(1395,1144046262788087982),(1396,314470321470415540720478142508),(1397,4353900032387120152614),(1398,972877036052947077),(1399,77078097884015242771964081),(1400,1071984270167023791),(1401,1153061709319389359),(1402,631425893449098665299034153170),(1403,9002983985007522218117),(1404,9408924973757881557152),(1405,9445786914166779674781),(1406,9445818461905300488349),(1407,4538430527368699109446),(1408,126455716839591),(1409,9076834016644946075816),(1410,972888031169323141),(1411,15772319871),(1412,77380587633871627382128813),(1413,77380587620358628872519861),(1414,436896997979717663),(1415,77380661420841874503508146),(1416,37783212016546201601605668),(1417,7859218307238809895077),(1418,9335065929974743187604),(1419,73752444949314401467441285),(1420,9445840957362442461344),(1421,9445818461905300717728),(1422,1112507869511811205),(1423,631425893670518145924963221693),(1424,8855301925678172479529),(1425,69827377725500),(1426,4353900032387388612646),(1427,121504558719036),(1428,633901773896676369315980345541),(1429,8560149533948669903012),(1430,69827377741886),(1431,572025877991768095),(1432,140200686010534),(1433,7821991501036213928009),(1434,7268539639779721756708),(1435,103366240837765),(1436,103366240018453),(1437,562997787881611284),(1438,562996688168656916),(1439,16913170549),(1440,56630687973449),(1441,77380661402831873436532908),(1442,122604070346814),(1443,572025879736934494),(1444,633901773896676373164203933900),(1445,8892344050210917433480),(1446,131954817966121),(1447,1058415739809751102),(1448,124807187701924),(1449,124806717800596),(1450,9445809432165856174240),(1451,1148546562941001885),(1452,9445746396616225054880),(1453,508966136420106257),(1454,9261364533069014925476),(1455,15771623509),(1456,125355601207437),(1457,463922444504809545),(1458,131956697014313),(1459,563003286043746333),(1460,563017030879117397),(1461,633901773527669425848832401556),(1462,8855301951524280041616),(1463,990910679572979844),(1464,572010485164728352),(1465,9408979020804452499637),(1466,72846082639502610793832584),(1467,15302557813),(1468,8486403092793753395252),(1469,563007134804648013),(1470,119990241451739539671891972),(1471,122407650373614628820762655),(1472,8855473082259450224692),(1473,9371972920119111884869),(1474,8560262138234817020036),(1475,1044953874295750788),(1476,1098994319703179412),(1477,1098977826223325317),(1478,1139510222869659781),(1479,1080989266974941236),(1480,1144046262049292393),(1481,1144039663100477545),(1482,125357748199454),(1483,131956697792617),(1484,1080989269122424916),(1485,131956831232101),(1486,810733703222796349),(1487,138553766846531),(1488,8634035592734449189021),(1489,990910679572709508),(1490,15302295669),(1491,68725651431484),(1492,1026930678283706420),(1493,9408924973760431595656),(1494,15436751047),(1495,9076870068535266394281),(1496,77380587534779238151790760),(1497,1148550411634647209),(1498,9445786914167584981137),(1499,1153027619291521184),(1500,1139539363686260881),(1501,9003002017000365129797),(1502,1098981675319574661),(1503,633901773306308479369782558880),(1504,14315051745353585434628),(1505,564567155771003225575670390932),(1506,4612172464368527310884),(1507,77380144830940816776732848),(1508,1080994217999442085),(1509,77078356138430072930951349),(1510,9445881522749001416894),(1511,8117526774614171492500),(1512,869298093987987519),(1513,123314603042287727034376258),(1514,4685896383670841393178),(1515,9445881521099733065823),(1516,62129588469808),(1517,302093037177446991626880196658),(1518,572010485097168925),(1519,106115690905630),(1520,1080994217999442092),(1521,4169450606599229276177),(1522,9445872510600199241915),(1523,9335025395928628043977),(1524,1153061707843117231),(1525,981897982156210240),(1526,62870636594536924620849285),(1527,756658066396815389),(1528,62871559003799854209179781),(1529,9408979023552426025150),(1530,319902813824561791036769334861417299984437),(1531,4686022498754260066335),(1532,9482765981703913111733),(1533,563012082607079492),(1534,5839167558),(1535,563003285440167968),(1536,138546250604604),(1537,572025879736918076),(1538,37783101295547713162223652),(1539,959382182841196677),(1540,9408965512754617893057),(1541,125357748953229),(1542,68727262240860),(1543,563013731270271035),(1544,563013731270221853),(1545,63777849122883),(1546,9408979022453853921468),(1547,522476387627212836),(1548,1139542110049312935),(1549,42540427933790804778689814218281549996),(1550,36876591452321773685194802),(1551,563013731270139949),(1552,68725181653069),(1553,4353900032388327940143),(1554,4280131071041889673252),(1555,9445881512302029979820),(1556,869298644079050780),(1557,139101174407316),(1558,77380661380308928101482672),(1559,4280131071041889673284),(1560,980480551227314684194674253890),(1561,139101174407332),(1562,1153061705292939440),(1563,4280113054993441464356),(1564,77380587498732848476881044),(1565,69826908086366),(1566,1157565308946219072),(1567,1157494381789184064),(1568,9445881516150925017278),(1569,134702322122836),(1570,72846340826363998915141768),(1571,508960090381090833),(1572,1613989),(1573,4612154448320548937801),(1574,1026940575633997924),(1575,631425591586592153365460287678),(1576,5192923329041194579903115133526173),(1577,6087948021261535060036),(1578,9371815281487770419216),(1579,572022031244574779),(1580,5111771402567281864138860839272596),(1581,77380661434359820882550991),(1582,42374132388109497791028127430919815206),(1583,572025879535558743),(1584,2271899778577775274351287710793772),(1585,15053047628335000698926),(1586,563003286044188704),(1587,8560325196876273451144),(1588,77078097884011393944461478),(1589,9076883579334148505775),(1590,1148557009375109293),(1591,1148550411030372533),(1592,119860593524822),(1593,1153027620096835759),(1594,1139516820744937641),(1595,117110941851805),(1596,9408979023553500029150),(1597,563003286043754525),(1598,70730573144651400432124101),(1599,4612194982366664065072),(1600,121502545199136),(1601,77078245480477032680317118),(1602,1085496166010273969),(1603,454914145604223049),(1604,1153056760309465214),(1605,7822068058931142991945),(1606,9445602263833278390417),(1607,117110136283164),(1608,563013732344234075),(1609,1080995317645303982),(1610,9335065932722111774748),(1611,9445881522748665798861),(1612,1130472233732112444),(1613,1153060606586691772),(1614,14462814868921438027822),(1615,1107989973884592297),(1616,10773389459995748507652),(1617,77078097884011393944461510),(1618,35667370430758769629257801),(1619,14966915271),(1620,436899747228549151),(1621,9445818464107209556049),(1622,6198542908513637957664),(1623,1035953822672429225),(1624,553999385324347465),(1625,15436865735),(1626,9335065917328211574932),(1627,53332153114655),(1628,332152148205239737023341769194789487059014),(1629,9408979022453182972082),(1630,972888032578633861),(1631,7969898762884705681448),(1632,9445881522748464644268),(1633,134154714316981),(1634,73753035317174659844440212),(1635,8412674663849934520452),(1636,81919790997589),(1637,88517196365916),(1638,572019282331623472),(1639,1416257952161376861082128031654718503565901868),(1640,436899747228942367),(1641,9408979010356339785758),(1642,9003074085041173471396),(1643,116006396346455),(1644,9445872508950931742893),(1645,1148557007496159389),(1646,633902378470266619079974944941),(1647,77380144799411771899814089),(1648,122603466055762),(1649,531472590289051655),(1650,77380144848956865694474416),(1651,604169449632423212874912669778),(1652,1144006672785416293),(1653,1031423832416821381),(1654,4169459613797343305745),(1655,4280153591239049781284),(1656,563003285842878496),(1657,77380144799411771631280288),(1658,633896029395852145253445492884),(1659,9003002018649834406021),(1660,972870438983278725),(1661,108314513285268),(1662,121502545084448),(1663,508960090515300369),(1664,436899747228540957),(1665,1013430876733325493),(1666,67),(1667,74357719601440902302261449),(1668,9408884439714182586569),(1669,1031427680908943508),(1670,77380661420849022000488670),(1671,9445881521099398504670),(1672,69825498636355),(1673,9445881514501254799550),(1674,9445881516150522241214),(1675,70126147096801536703266948),(1676,9445872508949119705245),(1677,77380661380308926490812592),(1678,73752924596187168735658117),(1679,8449581680390569533588),(1680,9335178530960543547549),(1681,4169432590550513066057),(1682,9002984002601856114836),(1683,436900847075991583),(1684,8302007727800557535380),(1685,73753182904656193365123273),(1686,4612235521359306440781),(1687,121506840191070),(1688,9335065933273747882177),(1689,77380144848956864553558185),(1690,1031445275242733749),(1691,1013427027099943048),(1692,9003056070092773687460),(1693,9408852908469007302810),(1694,1153061706366836926),(1695,117110136447109),(1696,4169459613796873543697),(1697,9335097462319832506541),(1698,69518990466903570945196060),(1699,436899746758762513),(1700,77380144848956864486310063),(1701,1049465172316979241),(1702,563003284634443793),(1703,4612208489316181753924),(1704,72846340934460285912645768),(1705,1044962118485704840),(1706,1148557009375502556),(1707,6161744002556537618502),(1708,9335065929974743187652),(1709,1148557009039925461),(1710,117110136520868),(1711,51682885648454),(1712,139102516682933),(1713,125906229428372),(1714,125906229469332),(1715,8523301078498788278405),(1716,981901280825409620),(1717,1008923427472842921),(1718,116558769856596),(1719,1144046262788145329),(1720,463924093772177439),(1721,17046446175),(1722,127006345150630),(1723,4169401057655868620831),(1724,9408911461862038323398),(1725,887308094182588581),(1726,9334917296341484306460),(1727,727944410248868925175312482310),(1728,127008962560169),(1729,79171347292193),(1730,123160269398222),(1731,4612208489316181639228),(1732,131956831232073),(1733,633901773896676369865131942062),(1734,959377232287137928),(1735,959377232891216020),(1736,436900845800644625),(1737,1098977826827509893),(1738,8560068465856640852101),(1739,69824827367455),(1740,56630687998025),(1741,125906229543045),(1742,77078245480485827631571026),(1743,6973648475517619568776),(1744,1107991623152033961),(1745,4686022498754461417503),(1746,117110606307476),(1747,990910679572848788),(1748,9335097462319832539309),(1749,69824827506719),(1750,4612194980715517313041),(1751,64383048409795006278131837),(1752,959366238378991749),(1753,4021858626415561875526),(1754,121502545199184),(1755,139644487041056),(1756,563003286044024861),(1757,508960090515283985),(1758,8560104498502420471974),(1759,1153061705090981983),(1760,1067469673342738564),(1761,1153045212618539184),(1762,9297861628024106696736),(1763,65289853518020809763569696),(1764,1031430430090764457),(1765,85771571437601),(1766,9445881516148374446240),(1767,77077544414117043620905126),(1768,508963937866604583),(1769,1148544911525953705),(1770,4612235521359776063533),(1771,1293597046759004971236982133828322460260745252),(1772,572022031244812375),(1773,69826371051551),(1774,2576128491667288936085707345477676),(1775,1022438075987951764),(1776,53332622811168),(1777,17614238560735380151456110419145769004),(1778,1108016365720871081),(1779,2150158272886700134584118252052486),(1780,8892402627796626940069),(1781,32038674249289998237229062),(1782,4169459613798484222000),(1783,1008926177124515936),(1784,77380587593335931865243849),(1785,262470492037476332790507159556),(1786,153825244147689483557369369362417890902020),(1787,633901773564580930594388123824),(1788,5192923329947888899567644306800796),(1789,1044931881915957381),(1790,17047535735),(1791,589330189420618157237992784041),(1792,119687567288493311217205314),(1793,572010485097619518),(1794,77078245480485830585467052),(1795,1067465272343003277),(1796,7969948315127138263200),(1797,990909029500354708),(1798,120960574890117),(1799,8117526774614708363397),(1800,626468692572334957833157640245),(1801,9076870067985174806697),(1802,4766923395164936533438578364686389),(1803,15771959349),(1804,1058452027183333416),(1805,71032361801110798276665365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17342e784150cb5 0x5d433d85789c3b 0x10f4188855b0aae 0x109c5fa8e1d0456) (w 0x67c2d38e1b11e6 0x17442e681a30b9e 0x243435182eb05d2 0x1ac43824bf59c2a)) (q (w 0x31c270ac5cd0ba6 0x108429b84d30d7a 0x387e1cb8393071a 0x6462ab81910ab1) (w 0xba470f82211c2d 0x6425fac2eb17ea 0x6462e885cd071a 0x2fd65fa821f1c2d))) (q (q (w 0x2c8c26b82851371 0xf3445a85c30c22 0x24a43658c8889af 0x177c28584d309ae) (w 0x121a26bc4950bba 0x1041e485d90856 0x298c6f68645007a 0xfdc45a85c306d2)) (q (w 0x135c4924041862e 0x24346f686451c2a 0x111449083f70082 0x7cc70b821f0442) (w 0xe4c6f782e305d6 0x1064688397071a 0x1042d1859d1c31 0x1b3c6f2404191a2)))) (q (q (q (w 0x121e24a843a8857 0x121424a87091249 0x386c4ad84d78b9a 0xe345fa8def0082) (w 0xbac17483970726 0x169c695495b85c6 0x298e2e885cd0d6e 0xb544948d7301c5)) (q (w 0x13740714bf5857a 0x174c35987049a57 0x2d3c4944ded8b9a 0x249447982bd05aa) (w 0xb8c4ad88e31bda 0x19ec5d7495b85d6 0x16bc2e685d30e0a 0x24025a7c5cf0ba2))) (q (q (w 0x2d3c4928bf508d2 0x256c1718e1711e6 0x1b3c5d7495b85d6 0x31325a7c5d10b9e) (w 0x7cc5a785a91b5a 0xe5c1c9821f088a 0x24844ad88d1071a 0xc5c7084baf8442)) (q (w 0x12144718c4d0082 0x1c2438286b31c2a 0xe342e98baf124a 0xb8c2e683970726) (w 0x1064ad88d105d6 0x256e4798bf51bdd 0x385a5d7c5a50af1 0x1aec66140418082))))) (q (q (q (q (w 0x33ec34b86e89c23 0x386635d80a30496 0x240270dcbbd0f15 0x13c46384e1f808a) (w 0xb544948823165a 0xe3470d86b5124a 0xb8c15e83970726 0xd3a710c04110fa)) (q (w 0x200a711c79d0f2a 0x3896043809b1676 0x10443e82351c41 0x134c26e8c888083) (w 0x23442348def0d7a 0xe5c1c9838d1b32 0x369604f8da49c43 0x2b0c6d28e2111c5))) (q (q (w 0x2cdc04f80c118e2 0x2cde1cb8393071a 0x17342e986b50e09 0x28c71288e29b4b) (w 0xe4c27e8c889c43 0x2cdc3c54c89872e 0x245c17482e305d6 0x25344684b378082)) (q (w 0x238c05080c100a2 0x208c47984f10d7a 0x10448b82d51252 0x21f2174c2e90f16) (w 0x256c4924e259c2e 0xe4c1c68ded08ca 0xd2c6f3495b872e 0xc746448a291c06)))) (q (q (q (w 0x10e4499867b189a 0x27cc49287051c2a 0x17342e185d317ea 0x109c35182bd116a) (w 0xe341c98def09ae 0x291c22c4933872e 0x23441a182d51252 0x1b04213893308d2)) (q (w 0x290a499c95b11c6 0xe4c1c685cf044a 0x24cc638495b8b9a 0xbac1cb8393071a) (w 0x21f4020891705c6 0x155a020c2e9166e 0x17442e6832b0d6e 0x24ce022895a85d3))) (q (q (w 0x40c4adc4970a25 0xe341c98def1006 0x27d4514c8e3072e 0x3874174837106e6) (w 0x196c6bd83e51266 0x173c0cf85570ab2 0x111443085d10b9a 0xe341cb8393044a)) (q (w 0x290e07985129267 0x21f226bc2f709ae 0x135c1528a4784be 0x37bc1fb88e31452) (w 0x135e1cb838d0726 0x2b4c401849d1a8d 0x21f40d18e1118ee 0x135c514c3f704be)))))) (q (q (q (q (q (w 0xe5c1c9838d1bde 0x24cc2d888d1008a 0x89422288610082 0x135e1c683970726) (w 0x24ce1958a2911a1 0x125421f80871391 0xc446bd893311c6 0x37bc49285570ab2)) (q (w 0x1cec39b865505de 0x17442e6819f09ae 0xe4c112844510c2 0x291a26bc38d072e) (w 0x135e43084d70d72 0x13b41cf87a507f9 0x89c3218dd909ba 0x22d42e1860914e6))) (q (q (w 0x5243c547a58d82 0x97c43e86b9149a 0xbbe486886105de 0x1b4c38984e51045) (w 0x1c7a499c6c10c12 0x24cc4948a298d9a 0x1c0a539c5cf0ba6 0x385435882ad099a)) (q (w 0x174c2828a73124a 0x29ce2e68397071a 0x2cde2e785d31451 0x24840208a731c3d) (w 0xbbc430890d09ae 0x38541538a4694e7 0x16fc0df4a4790c2 0xf9429b853508c6)))) (q (q (q (w 0x46c389864309a6 0x248435b85d1033e 0x37ba08dc9250da6 0x291c492811b1266) (w 0x29cc59b89290c12 0xe4c1c681f30d82 0x8ac2b18041072e 0x24842c681a3033e)) (q (w 0xbbc430890d09ae 0x6fe2ef89b88237 0x174c2e780411451 0x1b3427e872685df) (w 0x1041cb83930e66 0xbbe17785d30b9e 0xe341c9839718e1 0x16360b2825889af))) (q (q (w 0x30cc1268e211249 0x36bc47145bf846a 0x2b0c13f8ad315be 0x200c2df814d005a) (w 0x2c0c33d86891296 0x1040d1819f046a 0x24a408d85450ac6 0x331a08dc4d705de)) (q (w 0x46c71244d7980e 0x16fe0508d368237 0x175c5f145df80a2 0x28a636687269267) (w 0x238c523c0a10181 0x29ce3c58b5f009e 0x18244798ddb1045 0x88449082ef1252))))) (q (q (q (q (w 0x1b2c38f411b8236 0x16bc2d5822a85df 0x2cde19f845a9587 0x24940d18ad31b49) (w 0x15646bd85569b4b 0x46c5a789169bb7 0x1c9c4944de79c2e 0x37b622d84d309e2)) (q (w 0x15fa507c6cb141d 0x16bc0be86cf06a6 0xe4c2e78de71c2e 0x379e08d89170ba2) (w 0x13c40228d911bdd 0x195422282ef1252 0x174c46885c1044a 0xe5c1c9838d0b9e))) (q (q (w 0x208c3c58d9b11e6 0x8d46ba816110c2 0x245c0208de710fa 0x32dc47144458236) (w 0x30423484671bde 0x11145618057022a 0xe4c1c681a3033e 0x27c41188f3072e)) (q (w 0x21f408d89170f16 0xcfc6f644459bce 0x23cc41184450aee 0x17442e785d30d9e) (w 0x10608d89170082 0x7208dc09f0f15 0x13343854445808a 0x24946d287390d6a)))) (q (q (q (w 0x17341cb838d0ba6 0x16ac2d782288e17 0x2b0e02081a3033e 0x32de1bf84170459) (w 0x109c34c86bb11c5 0x36962e885d3084a 0x225a6f3c4df1045 0x380e0208ded8a02)) (q (w 0x21f2708c235198d 0x16741b14e1584ba 0x24344cb85589c2f 0x17442e681a50346) (w 0x15fc5618352932f 0x173c3678161169e 0x2b0e70185d10726 0x17442e786cf1c25))) (q (q (w 0x32de5ba8cb69c27 0x253c33886af0f49 0x88c490858b0c12 0x245c36081f30fc2) (w 0x386c43e47a59586 0x19ec020889704ba 0x208a4a7c27f0d16 0x1e944a782e101f6)) (q (w 0x23cc020889703e6 0x1e9416388228f4b 0x114a3d2c041112e 0x1b34494494f966a) (w 0x97444b47a58f4a 0x367270ec041166b 0x248449288bf0ce6 0x1c9c27e872f0e56))))))) (q (q (q (q (q (q (w 0xe4c2e785d30e3e 0x387e47987a5072e 0x240446889d51535 0x369407f8b410f16) (w 0xb8407982351046 0x225c0f98e1f057a 0x387443e87a50082 0x387e561891711e6)) (q (w 0x1040d281a305b9 0x389611a825885bb 0x21f43d28e1f05ba 0x1ae44cb42dd9c3a) (w 0x24e43c547a5921a 0x1ad4492828d1006 0x9fc43e8041112e 0x265c11a8e1a932f))) (q (q (w 0x21f43d282dd04fe 0x6dc2a642dd9c3a 0xba446849978362 0x386e2c2858f121a) (w 0x21f470eca990f15 0x76c4dc4e1f84ba 0x13c09e81889c4f 0x93404d82b89c53)) (q (w 0x38ae0d2819f0492 0x2432716c68304b1 0x1a8434f88e305d2 0xb7616e8e0285d3) (w 0xe5e1cb839309f9 0x173c2e986cd0e3a 0x387c3a14e2f8a0a 0x19541148505112e)))) (q (q (q (w 0x1040cf82dd1c5e 0x12343784e1f8346 0x1df41908e2f8daa 0xf041fe87a70f1e) (w 0x152c32280190736 0x7cc45a85c30a9a 0x175c56189170a7a 0x16041ac85b5121a)) (q (w 0x1d456189170d82 0x38aa03ac9250d3a 0x97443e82350d72 0x5fc03a85b9112e) (w 0x1cac490822d0452 0x1040d1819f0caa 0x387c48082dd1586 0x134c35e88e280eb))) (q (q (w 0x1b3411a871d1aba 0x111412e817f10fa 0x10444b85cf0ba6 0x240403a88f305ba) (w 0x357458340759c3e 0x9740bf887d046a 0x10444b82dd0a02 0x59203ac0751252)) (q (w 0x5d42ac417b82f6 0x1d42e885cd02fa 0x243435b850102ff 0x225c03a81531512) (w 0x2b0c48b88d10082 0x1adc0bf42dd91e6 0x49419f8cb682ff 0x54c020819f08c6))))) (q (q (q (q (w 0x5f416e81a302f6 0x2434561891700ea 0xb82190ce0302fe 0x17a439186ef057a) (w 0x6cc23683a709a6 0x153c2a585130a22 0xdfc18883e50cb2 0x7cc45a85cf06fa)) (q (w 0x14f416e82e902f6 0xcfc3608adb0792 0x24340be8e1b024a 0x2b0c48b8e0302fe) (w 0x1f84083807502a6 0x18dc44b83211202 0x67c0d18041045a 0xff63ba87be8783))) (q (q (w 0x24a416e84670781 0x195623382dc8783 0xafc27b84570cf1 0xb843d7826f04da) (w 0x11b413f877d1372 0x174c28985111352 0xf240f988b50b86 0xdfc1f28adb0c1a)) (q (w 0xba42a585d90bb6 0xc445fd89250d66 0x5ec16e865506fa 0x2404092833f0346) (w 0x386c02088970642 0x1b0403a815302fa 0x14f41e082231242 0x245c701817f121a)))) (q (q (q (w 0x3fc411426d9586 0xc84480826d04df 0xb82136c041112e 0x1c4457485e90506) (w 0x14440d9846d074e 0xf942a7854b0a26 0x41c1be837f0622 0x5ec0f988b50caa)) (q (w 0x14f416e82e90346 0x1f84092833f0c26 0x2b6c30489210446 0x386c3608041112e) (w 0x243403a815302fa 0x2b0c48b826d02fe 0x118c5ba42bf9c06 0xcfc49082bf1202))) (q (q (w 0x9b456d81250c12 0x5f40bf8e1b121a 0x5ec0a982dd1c06 0x245c36081a300ea) (w 0x2dd40b2417f9586 0x54c48b8125067e 0x68c561807502f6 0xafe3d28e1484db)) (q (w 0x11a4479834311a1 0x105c0be837e85bb 0x67c136822d0452 0xcfc0d1817b0082) (w 0x54c5618917024a 0x2a24479417b80ea 0x21f43d2815311a2 0x140403a817d04ba)))))) (q (q (q (q (q (w 0x2b0c48b8041112e 0x97443e87a502f6 0x225c280807502fa 0xb74092417b8082) (w 0x5f443e87a502f6 0x10444b850104ba 0x2b0c48b807502a6 0x5f42d8822882f7)) (q (w 0x1d402081a3033e 0x5ee0bd89008347 0x225c03a817d0a01 0x1ae470a417d8082) (w 0x225c0bf817d0322 0xafc280417d8082 0x225c2a2817d0346 0x18344dc417d8082))) (q (q (w 0x225c137817a8323 0x389c17041a38082 0x1bec0d186d50bc6 0x12542f08c0f0dea) (w 0x93413f86b5124a 0x21f411a811b048e 0xf24280825d02ea 0x24342c28adb024a)) (q (w 0x238c350817b02fa 0x22d42e186c102fe 0x245c020889703e6 0x10603a81531586) (w 0x92a03ac6d30de5 0x1374563411b8146 0x5f62448ae882f7 0x200a0bfc33b0895)))) (q (q (q (w 0x137428541a3893a 0x29ba116c3f50453 0x9b62e785d30d9a 0x2a72137c0290295) (w 0x13744a642bf892a 0xc860a9882e85d3 0xf062a78ca10a95 0x9fc15281a31645)) (q (w 0x138430987128347 0x13de1608c5689c3 0x1bc22a7ca631219 0x1bca2e1c6d508da) (w 0xd4a2ecc6d7050a 0xe4c5a78e130b5e 0x9b6399826c8bd3 0x195629e831717f5))) (q (q (w 0x196649486cd1911 0x1912377ce13122d 0xe7431f478f873a 0x1dca3d2c5dd0de2) (w 0x30223d3c2c50582 0x174e2e785d30d9a 0x34b22a7c54f11a1 0x1efe34e87af884e)) (q (w 0x2d7c3c58db111c5 0x26a622288b5846a 0xb7619f82dd0ddd 0x11145398465160d) (w 0x21f412e88970232 0xae2377c9011352 0x4f40608247021e 0xb7422f42b9809e))))) (q (q (q (q (w 0x1b3411a8da50d86 0x2a6404f82b885bb 0x67c22282dd0f16 0x1bbc4948901034a) (w 0x1bbc494890104da 0xae459a887c8573 0x1bbc494890104da 0x252c385426d91e6)) (q (w 0x1bac35a82a71ac2 0x41c3f042b9846a 0x9b41f284190a22 0x2cb40d18bd085bb) (w 0x197a377c26d0082 0x19c42b442dd85ba 0xb72385c609158a 0x1042e685cf0b6e))) (q (q (w 0x240653688e285bb 0x1bfc4018e0d01f2 0xbcc17d873d055a 0x26a613685050082) (w 0x3cc08a8a3f0fc1 0x26a43c547e184da 0x1f8641186370fc2 0x208e33087371249)) (q (w 0x23442db87370cb9 0x245c4f38b631242 0x249450f833f1c26 0x240440149a9928a) (w 0x2724079810d0d76 0x249471081a30dde 0x68e13684dd0572 0x68c44b88b50a01)))) (q (q (q (w 0x1abc46841a39252 0x2b1430487e10ce2 0x1b0c12e889709ba 0x17a448b826d1252) (w 0x68c43e825f10c2 0x238c04e8d8e8573 0x2c8c174849511a2 0x1cdc13f82bb124a)) (q (w 0x6940cf82fb05e6 0x225c494826d0082 0x21842f4891704ba 0x24840d1887d04be) (w 0x27fc411419f8572 0x434288880307ca 0xae4490819f01e6 0x137402085cd0b9e))) (q (q (w 0x68c43e825d112e 0x26a20cfc26d1252 0x225c0cf82bd17ea 0x21f412f825d10c2) (w 0x1042e685cf0346 0x67e136892909ba 0x245c5b182dd11a1 0x369470e87431062)) (q (w 0x379c36685d1046a 0x14140cf870f0cb2 0x38546f6889704da 0xe5c2e941a3912e) (w 0x67c13685050346 0x68e24c83f2833f 0x6960eb81db0ad1 0x23ca15cc3e506f1)))))))) (q (q (q (q (q (q (q (w 0x1254114419f833e 0x1cdc39889251252 0x248432f865d07ca 0x1042e685cf0b3e) (w 0xb76136819f0b02 0x107c2ce865f1241 0xe5e02a805b11a2 0x218428082dd112d)) (q (w 0x5042c2890c85bb 0x16045a7878b122e 0x1604020818d033e 0xb741cb82dd033e) (w 0x17341c9838d0b9e 0x160413685050082 0x153a020c8f3033e 0x386c48b859b0b46))) (q (q (w 0x67c2c0804111c6 0x9b45a7886084db 0x1044718e1b122e 0x190a020c19f0b02) (w 0x19120cfc3cd0786 0x19e2136cc210bba 0x65e2e581970ede 0xb763cc87ad0951)) (q (w 0x1bca0cbc5c9032d 0xa9c6be438d8bc6 0xa9c39c8bb08727 0xfce3618dd8872f) (w 0x206a254c6d70de5 0x153e15382fd0e72 0x19e22e6c63f123d 0x1c3439345cf8dba)))) (q (q (q (w 0x7dc60f826a8ba3 0x30ac488426b8c8a 0x17a610386448ba7 0x13b436987af0709) (w 0x34428465989ce 0x1bbe35086588dbb 0xd3a386c28b0719 0xabc5e1476f983a)) (q (w 0x26c1528bc28f17 0x17b42d886648f33 0x1f8604d89d28f5b 0x1cac401c6df15b9) (w 0x2204441887710fe 0xa0c254482390ea 0xc641a08df28953 0xa9c39c82fc8633))) (q (q (w 0x21f635c89c890c3 0x225e44d87e10fe1 0x55e1a381571371 0x1e6245ac7e11011) (w 0x25ec4044799821a 0x252a468c799100e 0x234444b48e3846a 0x23ce3cc87fc91a3)) (q (w 0x240638389b705ed 0x1c2461c85d518a5 0x123c2508df2921b 0x172433c448f811e) (w 0x46443044a18b96 0x248636d8bf6922f 0x11a420a85b106ed 0x225e44b8868924b))))) (q (q (q (q (w 0x1b6e36d82670e2d 0x169430e85411af1 0xd0c3cd83989253 0x43c4d343998682) (w 0x26de0208cc09353 0x1e7250fc0410fb9 0x1ff2531c49f091a 0x1fd2537c8fb0982)) (q (w 0x156a539c8c90982 0x223a561c5ed0b62 0x2d5c4484b07992a 0x2cd602088fb0ffa) (w 0x2d3e35887010abd 0x2d7e41384c10fd1 0x241c43a897b1209 0x2244401889897eb))) (q (q (w 0x355443f48039136 0x2fde44188771102 0x220a45ac97b1169 0x43457e4c099856) (w 0x30760208809125a 0x2f32610cc09125d 0x1c0c2fd86cd0fba 0x1f7602086b10dbe)) (q (w 0x30e639587291205 0x20743ee87291049 0x191c511870898a7 0x43c63c85350c4a) (w 0x243c3fe8a6f0d9a 0x29be0208c3911f6 0x322647f84c11001 0xc6618983450631)))) (q (q (q (w 0x2d0c50582711375 0x2b0c2ab81c10d0e 0x90c2f686b10b62 0x117a4ddc0410dbe) (w 0x2b0e04584270632 0x2b0a64ac46919e5 0x13044d44ca189d2 0x26a640a881b0fd2)) (q (w 0x22723eec7dd14dd 0x1cdc4474a6f983a 0xe8c3224c1d8e6a 0xb741d3878e996f) (w 0xe1216ec19f08da 0x2fca1d3cbd3196e 0x241a3c7c6cd05aa 0x2d5c4034cb78e72))) (q (q (w 0x104497889b120a 0x2cd659a89129983 0x33ce396872b111d 0x32de6798cb71139) (w 0x2eba669ccd31021 0x2ebe36585410c3a 0x34b636682d50e41 0x117a6bec23f0df5)) (q (w 0x141c28da5878e 0xd926eccd05084e 0x34b201fc345007e 0x30cc43a4de78e62) (w 0x220a6f6c905111e 0x209c44b88b519a6 0x134c26f84dd092e 0x1214280825f0d7a)))))) (q (q (q (q (q (w 0x27cc0228833116b 0x97c47d88751b36 0x22d44f94cd3808a 0x46718322916b) (w 0x334c11a88749c07 0x22d645a825f008a 0x1f0a3eecc390fb9 0x2204488823513ae)) (q (w 0x12f462d86dc99a7 0x1cac411887f095a 0x1b7602088751106 0x220c43486df1a59) (w 0x316e34685569047 0x223a247c089091d 0x140448288751856 0x22d4043825f008a))) (q (q (w 0x385661588109c27 0x220c434872d1045 0x209c2808e151047 0x21c70984df09ba) (w 0x97c35e84d3116a 0x384e2d28556916b 0x241c44e811904a1 0x2b3c17b4e15996e)) (q (w 0x52a70dc0410232 0x1b4438e414b8bf6 0x385670a88829c3b 0x250a709c5411c25) (w 0x1040d349438082 0x27a602089e8834f 0x288a4e2c0411389 0x10414e4a238082)))) (q (q (q (w 0x28460208a10853b 0xa62550c0411541 0x10445042998082 0x28e60208a389143) (w 0x95257dc04115f5 0x1044e642558082 0x2c6e0208b1a939b 0x285a56ac04115a9)) (q (w 0x1045724a178082 0x2eae0208baa95cb 0x2efa006c0410019 0x1045da4bbf8082) (w 0x271e02089c6976b 0x2dca10dc0410435 0x1045774b738082 0x1c6e020871a95df))) (q (q (w 0x2e8263ec04118f9 0x1045674ba18082 0x19260208648959f 0x2be2642c0411909) (w 0x1045e54af98082 0x2a9e0208aa69797 0x26aa55ec0411579 0x10457e49ab8082)) (q (w 0x309e0208c2695fb 0x2ee267ac04119e9 0x1045ab4bb98082 0x362e0208d8a96af) (w 0x31424d1c0411345 0x1045714c518082 0x38160208e0495c7 0x293a6ffc0411bfd))))) (q (q (q (q (w 0x10458f4a4f8082 0x2c7e64a887e8083 0x387e0b386eb1169 0x313a710cc0d1245) (w 0x2092713c893143e 0x1cc443f4e2b95f2 0x2f7c17b8e2b1c63 0xa540d48d731c4e)) (q (w 0x117c1a787930f06 0x136c26f850509a6 0x1e23c1c27f09ba 0x6c401d8173006a) (w 0x1d6c14a8109183e 0x2543ab87550f0a 0x3441358783000e 0x1bec36886d701e6))) (q (q (w 0xe8c1d287af0a26 0x97c213839b0626 0x5c21b86bd09be 0x1e201ac6c30d42) (w 0x63c60f81b500e2 0x6cc09a403b852a 0x81460f85e680e3 0x63c6e885e680f3)) (q (w 0x1c403c817302b6 0x144c084803b0df6 0x19e41ad835d0dae 0x2c044808308be) (w 0xc8c26f825f084e 0x1dac3b28751002e 0x14fc1c2875d0f0e 0xd43cd87b91c02)))) (q (q (q (w 0x10dc36188b51c42 0x136c26a86a11c3e 0x338c0b38d050d7a 0x22d471080350646) (w 0x1a842138437002e 0x136c70f8d050d86 0x2e0b386bd09aa 0x22d401ac6a11a9d)) (q (w 0x2e0b384270016 0x21d411a8d9b1065 0x114038c8fb0077 0x8d467587c080f3) (w 0x252c40441358fe2 0x1e20adc23518de 0x2e005807984be 0x386c17d81e31541))) (q (q (w 0x28820c7c7330232 0x242c37c822f0d72 0x17142e5887b0942 0x6d65a083228367) (w 0xe8c28980d10df5 0x136c68281b50736 0x5c24a86bd09aa 0xd6e3508427006a)) (q (w 0x6d600b8d050369 0x244c49686b902b5 0x3cc40788111c56 0xe6c1d1851304d6) (w 0xd40d9835b036a 0x1a8421388b5092a 0x21c269825f0d86 0x137426d84df0016))))))) (q (q (q (q (q (q (w 0x2e0b386bd09aa 0x1e209ac1351121 0x31bc481400b8016 0xb5458c858c80f3) (w 0x27220adc2350d9a 0x9ae40481b3854a 0xd6e08681190ff5 0x1c8a0d9c1b30ff5)) (q (w 0xd76567818f831e 0x9ac0d9873306b6 0x6ce59a81350d72 0x20141d2c73b04a9) (w 0x3045a0898c8943 0x109c59e81348a7f 0x226c12f88690016 0x12544f941359c3e))) (q (q (w 0x2cec4a587fa8df3 0x23ec43a86b9046a 0x2c37c813504be 0x1d5e04f800e8ea3) (w 0x6ce0d9875b8136 0x6cc4418b570fdd 0x134c12f87511676 0x2c37c81350d7a)) (q (w 0x1d460f982f28367 0x22d23b2c00d10a1 0x1fa20d9c1670366 0x121447986b911c6) (w 0x252a3c1c80f02ce 0x2cec3c147858d72 0x4d4005825f13e6 0x22d435e81b309e2)))) (q (q (q (w 0x1ebc4dc400b82ce 0x4d63508c0f1baa 0x3a0d9c87d11f5 0x1e0e3fe82351b36) (w 0x2a43ec61d1af1 0x1eda005c1670a02 0x203a0fac1f703ea 0xcc0b98127048e)) (q (w 0x144c0aa81f508be 0x9fc14980d11372 0xbca068c0871a0a 0x7de4088bdf1542) (w 0x21a44418de710fd 0x7d428980f303ee 0x117c019817303e6 0x175c4dc81cf02aa))) (q (q (w 0x1bec36885490bc6 0x304468280d10dea 0x136c26a8e010e8a 0x1b0c2698d0509be) (w 0x2f144ae86fa8067 0x241c03c80d18bae 0x1e60228875111e 0x1af4269825f0066)) (q (w 0x2dec0478089010e 0x109c21c800b190e 0x8cc5ed40338d42 0xcc36986591456) (w 0x1a8421384391822 0x341412f86bd0d86 0x2c7a019c0890016 0xa520aaca4913b2))))) (q (q (q (q (w 0x1cc44124173932e 0x20220fbc72303eb 0x7dc6b94233821a 0x181c269881117be) (w 0x178c2eb815715b6 0x19e436b81730df6 0x20c22f8e230a7a 0x1d543c38095000e)) (q (w 0xc5c18e8e01070a 0x137426a8035063e 0x1a8421384df09b6 0x1af4682825f0d86) (w 0x1e20abc0330016 0x21c35e84d304be 0x1e600586a102ae 0x151c04a80830cf1))) (q (q (w 0x1b4c32c8a2b0eb2 0x109c21c831f00f2 0x97c35e86c30d42 0x27cc019800b1a0a) (w 0x223c3cc87fa8067 0x1db43c0407990ea 0x21a439d815482af 0x128c222807882ab)) (q (w 0x97c0198485092a 0xce005854502ce 0xa941238127182d 0x128c60640798136) (w 0x21ec44a80791002 0x2c12f86a10066 0x1e60de8e048067 0x91c33e82af053a)))) (q (q (q (w 0x1b3411a809b049a 0x5ce43a89070ff6 0xce0b385010065 0xa564828c2b10e9) (w 0xa9c3428bcd1ae5 0x209c411881117be 0x134c0b384df09ba 0x21c3968c088eab)) (q (w 0x1d5441389f31022 0x1af412f84df09ba 0x1d56019800b0a8a 0x1d544478cc90529) (w 0xa56019825f008a 0x125c41388d11045 0x121426984df09ba 0x1e065fa888e8eab))) (q (q (w 0x1e023c3c8231101 0xa543aa8485088a 0x97c00585450066 0x2ac23dbc1670d7a) (w 0xe5c6f6854f0052 0x203c4ba88271856 0x1d543db84f11022 0x15140b386bd04be)) (q (w 0xa5424280330016 0x38140de8a168017 0x1b3436f8a190496 0xce35a8907046a) (w 0xa563668a1f0e41 0xe5e39586df12fa 0x2a2a7c00d0f8d 0x2462005c1670a02)))))) (q (q (q (q (q (w 0x374a3aac89318de 0x6c409947b7846a 0x6c62eb8c050df6 0x240a411cda509e9) (w 0x293245ac7330e62 0x34b409b82a30cfa 0x1d12468c235184e 0x117c04780890696)) (q (w 0x109c5bd843b0f3a 0x15f2047c6c30d42 0x82c14c48e38b5a 0x1ccc17d82f711e7) (w 0x25f6089895d85aa 0x23c3f4810d15f1 0x20940fb861d0eaa 0xc74700875f0362))) (q (q (w 0x2f7c4138035063e 0x341426986a1084e 0x135426d800b0476 0x2b3c399818e83ef) (w 0x25d4715418f90b2 0x1d5406888268eab 0x7de35081f71992 0xbea3aac00b1019)) (q (w 0x2443f4810d17be 0x20941108a21901e 0x35f40d841f583ea 0x1d7c41385d7180a) (w 0x10e418f831d1c02 0x1a84213875503ea 0x27cc0fb8d050016 0x2a6c64388148363)))) (q (q (q (w 0x7d604389751036 0x7de4828a9b11a9 0x2c21381f51019 0x22220d8c9f30362) (w 0x7d62138a9b190e 0x204218fc427190d 0x321c46b41b18362 0x219c21380871536)) (q (w 0x20a23aac9f30016 0x2a3c0c741b18362 0x1a8421388590232 0x34445a88d10016) (w 0xd720c7c6a1010e 0x24141aec7330232 0x250a0c7c087031e 0x234617d82fd0546))) (q (q (w 0x2a84547c94305ed 0x2346468820b042a 0x1fb20c7c18f13e5 0x2164425806516ae) (w 0x2ac6005842710ca 0x137c4ec8aab06b5 0xbf415489429557 0x240c11082a985f6)) (q (w 0x35f45e24acf916a 0x2443fd8acf0bae 0x2c6643a89f30d42 0x10e258fcc8711a5) (w 0x556350842702aa 0x5540488c870fe9 0x1ccc2a2842715c6 0x88417d82d70442))))) (q (q (q (q (w 0x2c643998427163e 0x1bec11f8a4882ab 0x5542eb8bc5144a 0x151435080871536) (w 0x134c55589f31632 0x321c46a415589be 0x10ec48280871536 0x109c0aa89050232)) (q (w 0x134c0c78ab10d42 0x1d520aac1b109be 0x137c0aa89070232 0x16dc6a841558362) (w 0x2634188818f80b6 0x223c64384391112 0x289619f845e8eab 0x2aae234805b16ea))) (q (q (w 0x109c06887551131 0x2c44d884d0d42 0x27840fa47559992 0x213404380910fe2) (w 0x21a44f9888f0016 0x6c426f81550eaa 0x144c5068df482ab 0x1ae466241b18602)) (q (w 0x23420fac13f0b66 0x1a2c38d47558e66 0x1ae4685824d0546 0x8544a14a0d827e) (w 0xd9a558c2f705fa 0x1418c8109007a 0x9b41d383230eba 0x22c04880171a0a)))) (q (q (q (w 0x22e005801c807b 0x22d4136c4df1049 0x1a2c34889430e42 0x1ae4685824d0546) (w 0xc66269890f027e 0x207401a831103e9 0xd621384df104e 0x2be408c8a0d11f5)) (q (w 0x1a442ea85d083eb 0x9342af82e70d16 0x4fc35c8d0b16a6 0x3cc28488d1103a) (w 0x10e418880170362 0x109c26f84db09aa 0xe9e04384d30d42 0x9fc21c83111159))) (q (q (w 0x4fc35c8d0b16a6 0x109c1d388fb120a 0x134c043835d0d42 0xc6401a81f486bb) (w 0x7d604384d306ba 0x2a6c4698ca10871 0x4341368903104a 0x109c43f8091100a)) (q (w 0x21c68286c30d42 0xc6626f8a2084db 0x27641adc09106b5 0x88418c8ad106bb) (w 0x22c0fa826d0e62 0x2f7c179426d82aa 0x3cc413803d03e6 0x109c21c80170362))))))))) (q (q (q (q (q (q (q (q (w 0x7f408443198d42 0xe8c1c289b90eba 0x1bd437d8c1f0dae 0x5c0d88d05007a) (w 0x24435084270872 0x203c18c827f104e 0x10e400b81b10a12 0x109c26f84db09aa)) (q (w 0x55404581f50d42 0x1b44696403d84da 0x1ccc558827f0dea 0x134c350888110ea) (w 0x2ac4399881a8213 0x11bc1d188228363 0x1b0c21c86f50df6 0x1a840d8827f1a0a))) (q (q (w 0x1bea0d8c827084e 0x10e45618887047a 0x24c36186a1084e 0x10e2049c4e909de) (w 0x241454d88d51586 0x109c0d884e90126 0x42468286c30d42 0x7d4136803d06ba)) (q (w 0xf6045808702aa 0x16cc09d85f10ab5 0x42601e8d728127 0x342c5a9827f1159) (w 0x20a20d8c13f0d72 0x6c444181f59942 0x241c08c8a9b11ae 0x244c21c83110212)))) (q (q (q (w 0x109c043803d125e 0x34140aa86c30d42 0x359201ec9f30116 0x137c4084109810e) (w 0x1b3450f8b4284db 0xce4027818c8633 0x2224650881086bb 0x278444788851536)) (q (w 0x6c443480910fe2 0x1b0c21384390622 0x213444d8891010e 0xf413686a10016) (w 0x1e3c01ec9f302aa 0x8dc4d1415589a6 0xa9c123824b138a 0xa6c4d141b18d6a))) (q (q (w 0x14265e583ce874f 0xa6c4a189a305f5 0x17463968ab10556 0x1426153872d0a11) (w 0x27bc31885710305 0x1c740cd8215026e 0xe442848b0b0c02 0xedc08c80bb099a)) (q (w 0x6c460a809b1562 0x1b7c35a82a712f6 0x4642e840bb8e5a 0x268c4a182f48363) (w 0xa9c05d8dc90f46 0x9e44d140bb8e5a 0x13044fe82f701ca 0x38540488809055a))))) (q (q (q (q (w 0x241c08c8cb7010e 0x37243718c1a8983 0x82c3cf89a3138e 0x1ad41538861134a) (w 0xbdc16789a28ebb 0x268c5db479f85fa 0x208e3cf829b15aa 0x219c6b984c10875)) (q (w 0x2c350842702aa 0x13061368155807a 0x218635a8ae51391 0x191c52d4885810e) (w 0x1c2433d86b118f2 0x22b629a86df0e0e 0x278445682b50529 0x21a404887f1160e))) (q (q (w 0x1b7c2698087110a 0x2cc2994295911e 0x227414a89f2910b 0x554260803d196e) (w 0x16dc512837a807b 0xd4643881500b6 0x137c00583e5101a 0x10e418889f3010e)) (q (w 0x1d0c35084270d86 0xba01ac2df0a0a 0x15409e815580c2 0x20343f48d8313ee) (w 0x2c01a8513020a 0x10e4188808709be 0xf44f986a1084e 0xa5612e880e806b)))) (q (q (q (w 0xa2437d44c189be 0xf401a84c0938b 0x309c09b89ec806b 0x2054412805b0b6e) (w 0x209c40e8c8701a2 0x109c04582351aca 0x27cc04384df09a6 0x137c14a80350d42)) (q (w 0x1f9a01acd73007a 0x97444149ef820e 0x28862d48d38941b 0x23c0b9813d0729) (w 0x103420188fd1bde 0x16c2db837b1756 0xc4460988c91206 0x321c11d86a10872))) (q (q (w 0x2462561c33f084e 0x43c2d78805011e 0x16c54d8aab06fa 0xc4460986c308d2) (w 0x2b4635084270872 0x1fd43da8937184d 0x34344664ae3846a 0x2b8c065808f13d6)) (q (w 0x2b0c56888d30e5e 0xb7c269833f078e 0x321c0458c13006a 0x27cc04380d1084e) (w 0x117c36686a1007a 0x24b2047c6c3084e 0x23c48388d71556 0xd42138c8701a2)))))) (q (q (q (q (q (w 0x1b0c35089f3010e 0x24dc50f408f8116 0x24240b087b304b2 0x1d140448783036a) (w 0x2074277879d1c06 0x359404789130d9a 0x5c60980870116 0x1a8421386c30872)) (q (w 0x2a6a047c23513e6 0x232c3fe8783821e 0x6cc12586b910b6 0xe8c37d827f051a) (w 0x2c047831d0626 0x10e44f98087006a 0x8d43508427007a 0x205454e881c811f))) (q (q (w 0x1fa440d810f1536 0xa3412586b90116 0x13a423786f504fe 0x21c01a8235011e) (w 0x23e350803d13e6 0x43c43f8b9d1401 0x21d45248a9b1556 0x151436186a1084e)) (q (w 0x21e20d9c01d04ba 0x109c0da845f0ea6 0x2e720dac8770d86 0x21bc37d8a9b021e) (w 0x13a40da83130746 0x6cc43a880f09de 0x1a842138439011e 0xf401a89f3010e)))) (q (q (q (w 0xf412e808b0016 0xe1c0b08630811f 0x1b412c872f037a 0x71c50f8c271c0a) (w 0x1f0c09e802f048e 0x2a6c08b810f13d6 0x332402d82350d9a 0x219416f83110e4a)) (q (w 0x16c5ba41b38016 0x6cc21c41c788d2 0x134c35084270a8a 0x23c482892f007a) (w 0x33246b241b3806a 0x23c43281b31222 0x328446a41b38016 0x201c0878a9b104e))) (q (q (w 0x10ec21c80870122 0x22f448281b31102 0x109c01a808f10ca 0xd600586c30d42) (w 0x23e2d985ed0ab5 0x1e20c7c469031d 0x35cc03cc6df0d9a 0x21c1258a19142e)) (q (w 0x8d435a84d313e6 0x1cac6738c268367 0x1a84213886710b2 0x11be11a86b50016) (w 0x3324019872b10c1 0x6cc2378a9913f6 0x26ea019c03509a6 0x278c3f441b38e52))))) (q (q (q (q (w 0x1c9634a857a88df 0x10e23a9c0550181 0x151435084271492 0x21842db8ce490c3) (w 0x21fc50f85f50432 0x2c42588750dba 0x1b7661c86cd0dd6 0x1fb44028aab0fe9)) (q (w 0xc840c54861821e 0x16dc10c88fd11f6 0x287c30e805b0366 0x218442c89031192) (w 0x1b0c213846f1942 0x282c3038bcd1a0a 0x24436684d31872 0x12d46f741b38622))) (q (q (w 0x288c2fa89cf0e12 0x240c3fd8a1f0c46 0x314a190c2db1872 0x20945af89a9190e) (w 0x234a430cc390dd6 0x376245ec8631536 0x1f7418e89690696 0x187464a88cd14e6)) (q (w 0x21842748ca1117a 0x21c04881b30642 0x181c36e843b0872 0x109c61c8a0b179a) (w 0x1b3400586c30d42 0xd401984c11a0a 0x173a0d9c4d3007a 0x151c1408b7f0ef2)))) (q (q (q (w 0x1904170839b0bd6 0x1f3c04482070c86 0x3cc08781170fde 0x6cc21c89f31a0a) (w 0x13bc35084270d86 0x181c375880f09d2 0x287c0d482bd18f2 0x130443a872b179a)) (q (w 0x134c01a86cd007a 0xc4c0da40358066 0x2a6c524886f0a8a 0x203c27784e9006a) (w 0x1304005884b10ea 0x10e44f980870066 0x9743508427007a 0x7d446b4035807a))) (q (q (w 0x35cc483810f1536 0x10e404380911012 0x219c46088830876 0x1a842138033006a) (w 0x285a019c00b0d86 0x1f84413403580f2 0x137c24a84970fd2 0x7dc432403d8066)) (q (w 0x88c2db818a8113 0x1ae409f8a208367 0x7d609e8832836b 0x1ad452682b10069) (w 0x7d40b984a3120a 0xcc269800b10b2 0x32fa01ac235007a 0x20d43c5417388d2))))))) (q (q (q (q (q (q (w 0x19540b1885c83eb 0x218c42d8bc3053a 0x1ec412c872f19d6 0x214c0fa8a1f184e) (w 0x1fb404d810f02e6 0x5ce36682350016 0xb6c50f829d1379 0x1ed41a187c683eb)) (q (w 0x58422f829d1272 0x8d40fa825902ba 0x43c54d809b0d9a 0x7de36184270136) (w 0x4dc140cd9f048d 0x8d412c80b5143e 0x94c39343218d9a 0x5843ff8adb0c0e))) (q (q (w 0x27ac3fe832102a6 0x2bc36686c31aca 0x13c14044c18232 0x287c0078281826e) (w 0x173e366823504b2 0x173c0a981611a89 0x359454d87fd0fea 0x5cc0fb84c10eae)) (q (w 0xcc24284d30946 0xe5c4324173806a 0x181c41741f78016 0x54c36682531b3a) (w 0x109c19081611236 0x334c08c810f13d6 0x5cc1cb81f7015e 0x134c0198485006a)))) (q (q (q (w 0x287c14087c28643 0xa06366823504b2 0x54c0b08a891235 0x2c66980890502) (w 0x22404f87c28113 0x5cc0fb83970642 0x1214269803d006a 0x288c45640358066)) (q (w 0x137c407403d8e56 0xa2c0994089806a 0x21dc2eb847f0aa2 0x4419f8b791b02) (w 0x5ce425885108be 0xda45bc80391755 0x1cbc29a83e506c6 0x2a6c437817310fe))) (q (q (w 0x36045bc41739096 0x5cc524845f067e 0x121426984271536 0x21a4087800b1096) (w 0x21d425187ef16ae 0x1d7c04486c30d42 0xd4435803314c6 0x7de04c885082e7)) (q (w 0x7dc0b984ef101d 0xd401984a30fde 0x33c03780f082e7 0xf94676406f891e) (w 0x11a4555852f10fe 0x109c037843d1492 0x21ac24286c30d42 0x1fbc079800b1096))))) (q (q (q (q (w 0x134c08b87cf021e 0x220435884ef0e56 0xb6c442803c80df 0x1b3439586df0e42) (w 0xd8c1a2848e807b 0x1fbc3508427087a 0xf944378a49007a 0x1bc299853508d2)) (q (w 0xaf416d8d8b0d62 0x31e427787210c0e 0x1e1c40786df0e56 0x22443a81731102) (w 0x134c01a886b0d9a 0x278201ac033090a 0x16bc392406f84ba 0x232447e8dd302c2))) (q (q (w 0x117c19f83450696 0x308c03b40898d9a 0x3bc061805f1372 0x33bc042812f01da) (w 0x11c44383230462 0x20cc71180110e8a 0xe143a7874d08be 0x20ca023c3591156)) (q (w 0x2164023846b19f2 0x26441940478ff6 0x2fc41ba8dfa80bf 0xa64235883302ba) (w 0x87c02a82f30182 0x10f402f80470fb6 0xe1416a8089000a 0x109c21a8a6309ea)))) (q (q (q (w 0x127c0378acf1156 0x2c42c846d006a 0xcc24a84a30ff6 0x109c6d286c30d42) (w 0x97444740478d86 0xcc24a804700bf 0x8640d34047806a 0x16dc0c3806f841e)) (q (w 0x2164cf881080ef 0x21441389ab1021 0x137c019849704ba 0x17a044c035008e) (w 0x241401a84d30f1e 0x2132023c0470112 0x2042044c7ed16ae 0x11bc04487e912ba))) (q (q (w 0x43c3f840c38a0a 0x338c44440cf8232 0x109c04380051536 0x28ca076cd050d86) (w 0x14fc54d88931b02 0x1414213804f0132 0x3c66c0889281df 0x117c19f80ef0f81)) (q (w 0x109c4ae80ed1386 0x33c00580890d86 0x5c410a8a3a81db 0xb543cf8d2d05f6) (w 0x3b43f880ef8e66 0x11b4375849f070a 0x341401a823b0066 0x22426980c309de)))))) (q (q (q (q (q (w 0x22602380cf0016 0x33043c7803d0fe1 0x121426980cf0112 0x97402385050066) (w 0x3142414089806a 0x10042058beb0187 0x14144c688890a5e 0x2b62062c6810232)) (q (w 0x362c35880c506b2 0x1b3439082db05b2 0x109c44d86df0e56 0x244065848509a6) (w 0xcc04484a3006a 0xd412e80470232 0x21943c7884c818b 0x3be077889a81db))) (q (q (w 0x11a46c586b115b1 0x1e3c5e6853305b6 0x1b3407786df0e56 0x134c005842701da) (w 0x32c023823b090a 0x22425180350122 0xd412e80c50066 0x1ae409f8a4c806b)) (q (w 0x60c0ef829c808f 0x27ec027813d1272 0x8d4367816104b2 0x31629e8d7e8113) (w 0x338c044891d0686 0x2a6c6b288d71226 0x298c3b3810f0136 0x1b0c21388831b4a)))) (q (q (q (w 0x241c460800b10ce 0xcc2518809092a 0x33e44fd4089806a 0x360448e40ed931e) (w 0x2e0c22f8b41067e 0x3be21386c306b2 0x3bc6718dd90879 0x1a84213811301da)) (q (w 0x2c433846d0d86 0x202424a8907093e 0x22401a80330946 0x3b612e889c8067) (w 0xce01a80890066 0x32dc044c1191045 0x3be44e8d73120e 0x219c0b9ca9913f5))) (q (q (w 0xd4019892f0016 0x2c43380ef141a 0x1af401a8033125e 0xf6c1ee871c8067) (w 0xf7c27e403586ae 0x2faa077cbcd14ea 0x78c50b41f7896a 0x10346f887050cca)) (q (w 0x19820f1c6b50be6 0xa7c50b806f0c4a 0x17cc38187050756 0x3a118c6b50dbe) (w 0x359447d4281801a 0x1b54238432190ea 0x11c602d8baa88db 0x120e40a8c871039))))) (q (q (q (q (w 0x198a247ca991065 0xbea25ac4150b6e 0x130639982d5042a 0x16b430e82190cb9) (w 0x14d616781a689eb 0x254a29fc4dd0d79 0x35d22a8c7c70b5e 0x1ce43ae45cf82c2)) (q (w 0x1a0661589048bd7 0x1b763408cb5104d 0x69a392cc2b100d 0x4f44fb474d84fa) (w 0x175c250474f848e 0x2b7c37987fb0ffa 0x35943a7827f054a 0x1b4c26e84f112ea))) (q (q (w 0x1b74250c0330d42 0x13742788975010e 0x1d6c25046dd8066 0x209a250c6dd1676) (w 0x25d4250881b0bd6 0xcc27884dd0116 0x1b7627888108943 0x83c0c1474f8066)) (q (w 0x1286250874e8eaf 0xcc3a7c4f1101d 0x14d2250c4a10eb7 0x128435e453585a6) (w 0x19e404187788943 0xc8c6078a2b0a8e 0x1b4c3508017086e 0x15443da45478f36)))) (q (q (q (w 0x184438a4551861e 0x28ac18b87a70bce 0x10dc2a38dd5026a 0x1e6c3dc86c3084e) (w 0x4d636986a10f5e 0x10de1908a9b1195 0x151e00380830edd 0x400a89df069d)) (q (w 0x359421b8547012a 0x964528857e802b 0x14ec40f86cf02c2 0x10de11a80830cf2) (w 0x10dc04a801113ed 0x117c19f80151682 0x13b43be87930da6 0x13c423784e71a0a))) (q (q (w 0x4d421c84a309ba 0x13b4273808b084e 0x19643ac86d30f5e 0x1b0c01984a11a0a) (w 0x359440e40158d42 0x13c3da4095862e 0x10de54d8814826b 0x2cec23780951036)) (q (w 0x1a842138015087a 0x22c01984f109ba 0xd845c689f6802b 0xcc278870f002a) (w 0x27c4fb40158116 0x1af401984f1002a 0x36045738de4802b 0x543ad408b8d9e)))))))) (q (q (q (q (q (q (w 0xb7441240158d7a 0x6240c185ad03e6 0x360440e8c37024e 0xcfc01c881f02c2) (w 0xe7422f8b4106d2 0x2440028dd90dde 0x1a842138ce3087a 0x13c426e80150d86)) (q (w 0x10e4682803309ce 0x10da002c6a1084e 0x10f4043809108de 0x137400a86a1084e) (w 0x206c019800509e2 0x203401984f109ba 0x1601984f10016 0x222201cc73b15f9))) (q (q (w 0x360440f409584ba 0x117c5a0833f05bb 0x109c18b881d06c3 0xda6361803309e2) (w 0x20544c88b0513ed 0x128c23787e906d2 0x10de01984f109ba 0x2644698825d1021)) (q (w 0x121421b882706d2 0x13c426e84d3002a 0xd82002c0050066 0x2a6c24188150d86) (w 0x27cc043809108de 0x137400a8427000a 0x137440d803309e2 0x1902002c03309e2)))) (q (q (q (w 0x13c440640158c22 0x1af400580050066 0x22240e38898800b 0x17b43588c5a8067) (w 0x22621b0cadd0b66 0x6121b4c889031e 0x346221bcdfb02a2 0x235446987f50e6e)) (q (w 0x7140d3446f9112 0x88439b82f48907 0x151e20186348943 0x173a1cec39d06c5) (w 0x1abc38a8915057a 0x17242e385cb0d86 0x18463a88bd88bcf 0x200413f89390f51))) (q (q (w 0x172c2e284a30de6 0x360448a464190f6 0x305c19f834b1216 0x2082099c13308be) (w 0x172c361871309e2 0x245232cc0050b8e 0x171c0a981610ad2 0xc5c2a546ef8b92)) (q (w 0x1abc48a8d811216 0x171c2e286c30d42 0x2c002885f0b92 0x5642b4834e8ea3) (w 0x248a1a7c7690f2e 0x27cc24283970c82 0x1d441a781970106 0x117c26f833f11fe))))) (q (q (q (q (w 0x1a8421386791042 0x6541c185cb0d86 0x2c42f85c90b8e 0x1443d8659124e) (w 0x1d84099408389a6 0x20c0038001032e 0x64c36186a1084e 0x1af4002800b10be)) (q (w 0x1e04d87828003 0x1c5448f82bd0c21 0x2cc408989270072 0xa2424a889511fe) (w 0x1bcc378880104fe 0x171c2e585c500ca 0x249c2f388ce80cb 0x3224087803d1536))) (q (q (w 0x208201ec80111fe 0x24401e808389be 0x1bbc0328923010e 0x19e4117800b10be) (w 0x1b0c00085c90b96 0x134c00284270d42 0x109c5128750807b 0x1cac29741338d86)) (q (w 0x18fc27883e5124e 0x63c234891f1042 0x23fc26985c70b8a 0x10f424283110106) (w 0x194491803d13e6 0x8bc005885f0dde 0x42e485cb0cf2 0x233c21386a10d86)))) (q (q (q (w 0x635e80050266 0x163cf88f315f5 0x2b9c2bc400b821a 0x156c2dd802e807b) (w 0x60c0dd8a1e80cb 0x55a041c6cd04b2 0x55e0ed8133836e 0x64e11a8da11541)) (q (w 0x6ca0cac13b14cd 0x137c693419780b2 0xe0e3138660869f 0xe5e50b8701041e) (w 0x2bfa21ec73515b9 0x16cc2ac45cb8c12 0x299c0d345e78bda 0x190608c85ea8c23))) (q (q (w 0xcf41ed838b0a05 0x63c0e384150a5e 0x12f419e46598e6a 0x184219ec18f0cb2) (w 0x77450b884716a2 0x16d4308c189031a 0x30232cc13f00b6 0x44417946ef9996)) (q (w 0x1d6652c8a7a8ea3 0x1d6e04d829d048d 0xe2c1d685030a5d 0x1d765a48703070e) (w 0x52308c13f0c21 0xac6e041d383a6 0x934015c55d0ab2 0x69a3afc6870d16)))))) (q (q (q (q (w 0x4dc0d34761839e 0x1d9e1258247046e 0x6fa243c6a7090d 0x1a9c21c41bf8bba) (w 0x1fbc15688688ed3 0xe5e20383968edf 0x18442f3804f061d 0x156a308c13f0b66)) (q (w 0x179a3bcc5ef0652 0x11cc26647838a82 0x7ec00a478b876e 0x1e4e1a188b8802b) (w 0x1e5e0c583511add 0x156a3d7c62906a5 0x1ee62da8141065e 0x1f7633d86870ab9))) (q (q (w 0x354a1ffc10707fd 0x12344dc48018b52 0x9fc5e84821893e 0x268c175825a906b) (w 0x71c4f4818e85d7 0x13ec318418f882a 0x28ec39048479ba6 0x14e2171c21505c6)) (q (w 0x1034332485f8822 0xb8c11c884690c3 0x2ac2171ca3b0e3e 0xa6417e48478532) (w 0x4344234885821a 0xb5c10582fa908f 0x5746494847908e 0x19f45988d2d1546)))) (q (q (q (w 0x49c12048878d06 0x211e0868846915b 0x22f61a583471be5 0x35d411c8acb0ac1) (w 0x248e175818a91e7 0x179a49cc5af1aa5 0x10f6358843d0d1a 0x271a4aec2c713cd)) (q (w 0x25d64fe82ad0416 0xa84511806f1a91 0x17d429a82f48543 0x1b1c498498f8442) (w 0x26a651187069263 0x7da4ddc0911011 0x77c4e341f78992 0x26f6363845c8993))) (q (q (w 0x270e29e812b0a99 0x2f323d1c7a31285 0x273e36f871f07be 0x1d1e12c87470b19) (w 0x2742357c6c90d5d 0x17d44a149df8c3e 0x8bc532866e93c7 0x27a615581508cdf)) (q (w 0x35ec19c82ab1935 0x16942ab8559005a 0x27ce2a086b10bda 0x942500cd430a69) (w 0x128c10d0136 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(2,1153027618821636253),(3,1013420429225042077),(4,16040657095),(5,140750441750685),(6,119860593524869),(7,10470064156),(10,4685981960860726730799),(14,1376296),(21,604184865318429938479321612437),(25,68009383128760124764127296),(26,9445881521099734040775),(28,1085491218207735965),(29,125909114552372),(30,5152341178370962201361576002699430),(31,3837314620635906121735),(32,77078356160951919358492861),(34,1843241),(35,125906699329705),(38,65289853509024612403519621),(47,123158187999285),(50,5111761501465224958596606862622853),(52,66498963782546637051822213),(55,132503634845865),(56,123152013983796),(58,572025879938302012),(59,72845197060661489580671112),(60,9408979010355333554348),(65,77075994671426125643939976),(66,88514981249052),(68,1153060607928836265),(69,9372026980363983503529),(71,9335137994714465509540),(73,1085493417432424617),(74,109964048269365),(75,74357498236005667636060326),(88,995348850271715360),(93,77078356052849585382924457),(97,75566055071195379099189404),(98,727944410248868926824579923974),(103,123705863176220),(104,448179029088841898906497097820),(108,102265387180181),(113,572025878461734974),(118,139650862661685),(119,77380661434359819741642942),(120,8449500604049652498496),(132,125906229469205),(141,1098995419684708530),(143,1080994217999302833),(144,1153027620096835729),(145,972870438983204997),(146,56631627399206),(153,269902967459890680502558244892),(154,109962505297992),(165,76473302878739515617616004),(170,59243416400319521383055493),(171,2251617368972795316747496375877660),(172,1324083581899038726),(173,77380661330747888367894688),(175,1085494515534733448),(180,572024228724351007),(181,77380661420846269798432936),(184,1135011022027219100),(185,1144053405721108606),(189,4685981954812271992864),(190,21104030009139818081447655068085469228),(191,4949472510447811748475113492250756),(199,77380144799408472089501856),(200,18777597050402363529304283675741339692),(201,1107991623890280617),(202,9335097462319832473769),(203,1085478022457639057),(204,1769972931565568044),(207,508963938873499696),(209,563003284902903825),(210,4353900032388126728239),(211,12483674284),(214,563007134804353069),(216,1148557008301465769),(217,8892235959972979155080),(218,1040457421158785193),(222,135255970693295),(223,2535581007852476998544656895000622),(227,1085491218744918185),(233,38387896309805347112812591),(241,633901773896662857965731651765),(242,77379812613877415105822880),(247,131957436235919),(250,9408699764637844086932),(251,9335047910077265846336),(256,1080943079768596521),(257,74357940935336641697374386),(269,106115355779217),(275,69826371108951),(276,572010485164728400),(278,4685981954812607651913),(280,77380661434357069687201961),(281,1144020419029745692),(289,9445872513900143747260),(290,1004364845820747808),(291,103366241058964),(296,1153060605781254301),(298,1153054008711487648),(301,135252682432678),(309,76775792425931166672994332),(310,864744461145137216),(311,810742502202318997),(317,9445881518899099820187),(320,981897982155915292),(330,12080128030),(332,106115557081245),(334,103915996954781),(336,5192923329041194570882719658877085),(340,9445881489758954455197),(348,7969898772232433369169),(351,6678284360168126455881),(360,56631157776469),(366,1031433177661227038),(369,23386869877184989799806561759428164304694649651369),(372,572013784035156041),(373,9482734445509794406566),(375,9445881521099197178046),(383,1081411),(388,1613956),(389,1630340),(390,1728644),(391,1859716),(394,10597091255186772397815503801025967503148503646252),(396,1153061708514443436),(399,454914145738465353),(400,8264902534729476866100),(401,2150183033198643116711202311913476),(402,11953940565911115702276),(403,73752777004220180550230217),(412,954875284611965060),(413,1026932878649892996),(414,42208120912556818846592186433345495172),(422,12027664488512367419431),(423,436899747228819487),(425,13826064583),(426,15436677319),(427,15436726471),(429,7121168344774156394517),(430,574468258824028433212132106404),(432,77380587593330983257538729),(436,68009309341783829925920832),(449,77380144848943670346776751),(450,15053020595190753755202),(452,1679492),(454,4612235521360380002349),(455,1695876),(457,1139514621720789020),(458,1794180),(459,5192923329040788692973502147764393),(460,2150183035919168982243682177048642),(462,3837341644433029382212),(466,1085491218207908000),(467,1139516821281841321),(478,127006345150639),(480,5922750837791199965689772211765252),(485,38387453479846891496267846),(487,9445818439365111021737),(488,572019280922140745),(497,9445863504498644082848),(500,574473094970082794893888102536),(505,69826371084375),(510,1652879341253935148),(511,6815166954715201037145109479039009),(533,130857387729065),(537,14631469267),(539,70126110063690805182537894),(542,76473450452716847795347620),(543,50583239688212),(545,594282855571058041966338416809),(546,1843368),(547,125359158239381),(550,990910679573102740),(554,77380587570808037050065044),(557,6308945990),(560,108313439240333),(566,4612109407376003186714),(567,60452526538736303841214492),(568,1148550411634417833),(575,4612172464368527114300),(577,130304611565733),(579,563003285440184340),(583,1139533863175135328),(585,126457260343401),(592,9335137974922853712041),(595,2150173130585465956269840052797468),(596,563013732344012859),(602,77380144857960215047700649),(608,9408852893622512984224),(612,77380587606836832391102641),(619,68916630976875698041798824),(624,4686022498754864357455),(625,436893149621911583),(634,77380661380311127124451497),(635,572022031244599355),(639,17047486687),(640,1376321),(644,9408979020801700700329),(646,531478088182808607),(651,53332153090079),(653,6308946002),(661,37783101295547712356819004),(662,1080989266169634856),(664,1153027620231053373),(666,12953575596),(671,69825498636373),(673,15436906723),(675,76775681952659249403863214),(679,1035947774888738918),(680,891805643811110984),(685,1062977070777794724),(688,1071984270166614182),(695,8855513643798457016494),(698,76473782561672966145056988),(702,9408924972660920205478),(710,9076834016644946051240),(733,138554573168781),(735,1013427027099844741),(737,563013732344258651),(741,38387933203293494263472198),(742,8854932610720404930640),(743,127006345150633),(744,1148557006153785504),(745,8412584591855373484132),(748,563013732343963701),(751,1013427027637182597),(752,68726255427661),(755,76473561187226685007012004),(756,4169450606598088564753),(757,9335065917328211648672),(766,73752924623204367514050724),(767,896281203341713490),(768,1080994217999302828),(769,1135039063399170220),(770,1135037413527748780),(775,38387896309805347112812623),(776,9335151512112632078505),(779,13503521126143398363182),(780,13503584177088541343790),(781,13503584176538181550126),(792,1080995317645164718),(793,1144046262788145326),(794,1144045712428351662),(800,1139534413736353961),(804,77078356160953571847184574),(805,103912372674652),(810,4612194981816908292169),(812,1139536613296480425),(822,1081430),(823,1107976776321843251),(832,8265010639265697071200),(834,77380587620352029118341288),(855,4058752127208774099017),(862,6308946005),(877,572022030170824763),(878,864760953819553856),(884,972894631594852533),(887,7969660047360678150236),(892,563003285574426644),(900,1153060608667254972),(901,38387748713329811161595942),(902,4612235521360380043309),(908,69826371108926),(909,9408947495606255362220),(913,1153061708313116862),(914,7121258449756281077788),(930,1787965337157812228),(931,633899657538392573543294845096),(932,1153027620096704575),(933,4280131071041755308100),(934,75564874335436931207626906),(935,810717758291107892),(936,7121298999746992775313),(937,972870438983205009),(938,9408852893623049855136),(939,8892118866382667677832),(940,309520072839564499570345607236),(941,99517480599709),(942,42540448223629862202429939193430638808),(943,611616132442295039257380036772),(944,12483657775),(946,981897982156111924),(947,9002857884217687482516),(948,563000536661114948),(949,3350823),(950,1751958533056086060),(951,9334903780586948034588),(952,1783483730447679532),(953,1819512527466643500),(954,1842030525603495980),(956,8892375604549394178212),(957,14352044320389790793794),(958,14499618272979467206722),(959,3350841),(960,67707963033333395198836788),(961,76473561187227784719966372),(962,1031430429688086685),(963,8191165085937522180148),(965,8744765619865237749916),(967,140204712902849),(968,3252549),(969,4685981958111746515017),(970,3252551),(971,42207857236281420364848136389787959432),(972,8412706195644597207197),(973,14942340130748496445506),(974,14610298737421724516418),(975,1153027620096778400),(976,3318097),(977,1148557008569901247),(978,37783433390990833404936269),(979,14905541226988472623148),(980,1081451),(981,864795044384989340),(982,77380587593330982452273328),(983,1148549312122781895),(984,11275370536),(985,15301902436),(986,13422854216),(987,1148544911525978281),(988,1062975419631083653),(990,14228160596),(991,563017029469773901),(992,12885983296),(993,16912515196),(994,16107208816),(995,15436120166),(1001,9664757776),(1006,1112516666678870180),(1008,16980025501),(1010,9298059812248247607377),(1013,1148557009375518910),(1017,77380587593325485431103688),(1024,1040457419346706568),(1025,633902377252547285096134901824),(1029,12147925076),(1033,17047388292),(1040,2535563671855448907461402672087084),(1041,1153060605781156000),(1045,8892362091552025682056),(1046,9408924968811891458255),(1047,60480052568102),(1048,1148550411634622633),(1049,15033466976),(1050,869291495843684413),(1051,8449622216635707965641),(1052,9445872495206566863053),(1053,9445872508951535780027),(1054,1085493419378811013),(1055,8117540287063797440645),(1056,140204713033921),(1057,9408979020804116619421),(1058,990898033041580186),(1059,1153061705292783773),(1060,1044962118955507873),(1063,1080956276592681000),(1064,12080676916),(1066,4685981954811332124701),(1071,77380144799410672119685280),(1072,77380144848956864352297136),(1078,1085494516742693025),(1086,9408924972660920434886),(1090,1153027619291512989),(1091,77380661398327724590244009),(1099,864759302471450652),(1104,9408979014204630933664),(1106,9003042556542897651821),(1108,73752887527039391577047177),(1110,6087947994869833023508),(1112,4645206653715735568190285802274876),(1113,1139534415078695060),(1114,1157565304919687264),(1115,125357748199465),(1116,572019281996062790),(1117,4612194980715517452305),(1118,2150190460839210870385628521054212),(1119,563017031214735420),(1121,954832946366963796),(1128,9445881489759290073248),(1137,9408924972108949561510),(1145,9408884439711766380710),(1152,42540427918928269018173440490214441054),(1158,42540427859497475283016244316735316036),(1163,1139534413736353968),(1168,572022030170808351),(1169,77682560753265417339060360),(1170,8892362091551220351172),(1172,1148550411634647238),(1176,4685936917166730920009),(1177,37783101295547713161920529),(1178,1044962122311188646),(1179,99517413433477),(1180,1040442026183917704),(1181,572025880072405054),(1182,64877494984789),(1183,4612208495363965493316),(1184,14160740439),(1185,140200686117036),(1186,69825297276990),(1187,851250156950790173),(1188,77077323026176458423279776),(1189,1098984424098644125),(1190,56631157776457),(1191,40545916528978668292919869428718125092),(1192,1153061708313116883),(1193,1044962122311188649),(1194,8117549265122437005452),(1195,77380661402830222222934182),(1196,9445881522748330311893),(1197,436895898468089885),(1198,4685981958111276572703),(1199,572025879938170940),(1200,135802303979668),(1201,7969952822025367494789),(1202,9261238419633185661061),(1203,8744567407048492089396),(1204,4353927054535982620742),(1205,977380080823631924),(1206,9408979022452780179644),(1207,1004367593928802374),(1208,544751650374046837663964233792),(1209,2271904730338006202848682145497134),(1210,77380587606836832525164701),(1211,572025878662602781),(1212,9408979022454189686972),(1213,1148557007965921461),(1214,1148541612990996637),(1215,119303454752840),(1216,508967237945262128),(1217,119303454769224),(1218,977386677893398592),(1219,73753182891143743537709225),(1220,572025880072536158),(1221,4686004479957704302662),(1222,977386678698704960),(1223,77380587593335379492044969),(1224,119303454654494),(1225,9445881522748867313852),(1226,990910679573217461),(1227,4280113054993776877613),(1228,9408979022453115945148),(1229,1026943867390058592),(1230,572025879736934462),(1231,106113676853276),(1232,81919253839900),(1233,106115355779241),(1234,9445818439364976648352),(1235,9445818456959310438560),(1236,77380587633871626240901277),(1237,140204712665248),(1238,9445872508951536042172),(1239,139104663273524),(1240,1143996227424780340),(1241,1080945831702069300),(1242,572019281995890736),(1243,1153061709319880876),(1244,262470492037476332793191841836),(1245,9371648620261259255829),(1246,69825297309778),(1247,77380661380311127191584943),(1248,9445872513898734166197),(1249,35062833733975160203419689),(1250,4612208495363965329461),(1251,77380587606836832189685934),(1252,134153036538004),(1253,126459138875433),(1254,105015844151461),(1255,9445881522749001294014),(1256,1071984270166769830),(1257,139100368904340),(1258,8560104494653659848837),(1259,1031423832416747653),(1260,810736450055700532),(1261,954851638131720256),(1262,88517129191488),(1263,8892375605649039999142),(1264,88521222914112),(1265,9408979020804653588671),(1266,572022030372397118),(1267,572019281996005438),(1268,76472970675221550867980420),(1269,9408969986663605567636),(1270,8892375573760652378248),(1271,9371594577066536214561),(1272,9445818439365110866080),(1273,42540427911503954656738780763856994472),(1274,972883634532098184),(1275,1081374),(1276,8892235973167320187016),(1277,17046732926),(1278,1153060605781213341),(1279,572025878662783005),(1280,76473118411324068967473329),(1281,995364245313847356),(1282,869298093920936096),(1283,972865490979455109),(1284,8523251537251001966679),(1285,9445881522749001547998),(1286,139650057355329),(1287,9408979019154983493822),(1288,623995533130310267332200071364),(1289,76171182140357687318487176),(1290,594282856124500891624589729940),(1291,139100905971886),(1292,1098977826827509908),(1293,11990861078954968186946),(1294,309520072839564499570345345060),(1295,17114325164),(1296,9003051565391419875492),(1297,139100905914525),(1299,9224471042172615540923),(1300,1148555359906676926),(1301,572025879938302044),(1302,4280059003001081602077),(1303,436895898602479645),(1304,77078319244940828349309135),(1306,633898146676441616215547707565),(1307,9445818464106941382829),(1308,633901471333153050184327495884),(1309,140204578291884),(1310,4612235521361185349677),(1311,508960090515308561),(1312,4280099539246220197961),(1313,88517196349520),(1314,508960090515800137),(1315,972894628238917765),(1317,4612235521359776161861),(1318,134153036538020),(1319,1040433780048076967),(1321,1099004215777730733),(1322,4169432588350818664516),(1323,1040441476293132328),(1325,5192923328738667914020240177209492),(1326,7084401004151520624668),(1327,563013731270418492),(1328,563000536661000252),(1332,887272903971323924),(1333,900782054391332945),(1334,436900846605959197),(1335,9445876949321391800348),(1336,122602056810528),(1338,9445881522749001547966),(1339,8560320698775009263749),(1340,572025877991792671),(1342,563017031214735452),(1343,563013731270230067),(1344,1144006670839177256),(1345,1040437078246555688),(1346,959370086871089300),(1347,436896998315434013),(1348,463926292795432998),(1349,4868332964281059952614886513688712),(1350,1139529467276443805),(1351,9445881489759759859872),(1352,436900846605951005),(1353,4612235521361185251373),(1354,53199193175658590463164552),(1355,936835043887792261),(1356,139100369002629),(1357,1013420428419661972),(1358,6678284360167790911561),(1359,7084252354570109820981),(1360,106115557138606),(1361,1153061708783009985),(1362,1153027620231053457),(1363,1148550411634352305),(1364,4686036009552672440351),(1366,9445818464106941358256),(1367,13825794191),(1369,9335065929974743072916),(1370,7674638247921580048417),(1371,572013783363952671),(1372,4353927054535982473286),(1373,495453140528324678),(1374,139104395731104),(1375,42540427911503349861769561325069213852),(1376,77380144857964065217847501),(1378,572024230469492830),(1379,508960090515644448),(1380,74355948470745069173530697),(1382,633897844481704544924962390160),(1385,869298644079460476),(1386,139101174472878),(1387,454910297112084500),(1389,4353927054535982620710),(1390,9445872513900143747292),(1391,572025877857533981),(1392,9003038032051945513128),(1394,1153061709319479477),(1396,314470321470415540720478142508),(1397,4353900032387120152614),(1398,972877036052947077),(1399,9408947495607329104049),(1400,1071984270167023791),(1401,1153061709319389359),(1402,631425893449098665299034153170),(1403,9002983985007522218117),(1404,1148550409084117152),(1405,1153027619291398301),(1406,1153054008711315613),(1408,126455716839591),(1409,9076834016644946075816),(1410,972888031169323141),(1412,77380587633871627382128813),(1413,77380587620358628872519861),(1414,436896997979717663),(1415,77380661420841874503508146),(1416,37783212016546201601605668),(1417,7859218307238809895077),(1418,9335065929974743187604),(1419,73752444949314401467441285),(1421,1153054008711544992),(1422,1112507869511811205),(1424,8855301925678172479529),(1425,69827377725500),(1426,4353900032387388612646),(1427,121504558719036),(1428,633901773896676369315980345541),(1429,8560149533948669903012),(1430,69827377741886),(1431,572025877991768095),(1432,140200686010534),(1433,7821991501036213928009),(1435,13355434071),(1436,103366240018453),(1437,562997787881611284),(1438,562996688168656916),(1439,16913170549),(1440,56630687973449),(1442,122604070346814),(1443,572025879736934494),(1444,633901773896676373164203933900),(1445,8892344050210917433480),(1446,131954817966121),(1447,76473007717346079250292900),(1450,9445809432165856174240),(1451,140202833617053),(1452,9445746396616225054880),(1453,508966136420106257),(1454,9261364533069014925476),(1456,125355601207437),(1457,463922444504809545),(1458,131956697014313),(1459,563003286043746333),(1460,563017030879117397),(1461,633901773527669425848832401556),(1462,8855301951524280041616),(1463,990910679572979844),(1464,572010485164728352),(1465,1148557009375445173),(1467,15302557813),(1468,8486403092793753395252),(1470,119990241451739539671891972),(1472,8855473082259450224692),(1474,8560262138234817020036),(1475,1044953874295750788),(1476,1098994319703179412),(1477,1098977826223325317),(1478,1139510222869659781),(1479,1080989266974941236),(1480,1144046262049292393),(1481,1144039663100477545),(1482,125357748199454),(1483,131956697792617),(1484,1080989269122424916),(1485,131956831232101),(1486,810733703222796349),(1487,138553766846531),(1488,959366238379032733),(1489,990910679572709508),(1490,15302295669),(1491,68725651431484),(1492,1026930678283706420),(1493,1148550411634155656),(1494,15436751047),(1495,1148550411634647206),(1496,77380587534779238151790760),(1497,1148550411634647209),(1498,1153027620096704657),(1500,139103321989265),(1501,9003002017000365129797),(1502,1098981675319574661),(1503,77380587534764394274947232),(1504,14315051745353585434628),(1505,564567155771003225575670390932),(1506,4612172464368527310884),(1507,77380144830940816776732848),(1508,1080994217999442085),(1509,9408979020801700782261),(1510,9445881522749001416894),(1511,8117526774614171492500),(1513,123314603042287727034376258),(1514,4685896383670841393178),(1515,9445881521099733065823),(1518,572010485097168925),(1519,106115690905630),(1520,1080994217999442092),(1521,4169450606599229276177),(1522,9445872510600199241915),(1523,9335025395928628043977),(1524,1153061707843117231),(1525,981897982156210240),(1526,62870636594536924620849285),(1527,756658066396815389),(1528,62871559003799854209179781),(1529,9408979023552426025150),(1531,66497561474192870334038068),(1532,9482765981703913111733),(1533,563012082607079492),(1534,5839167558),(1535,563003285440167968),(1536,138546250604604),(1537,572025879736918076),(1538,37783101295547713162223652),(1539,959382182841196677),(1540,9372085506262982180916),(1541,125357748953229),(1543,563013731270271035),(1544,563013731270221853),(1546,9408979022453853921468),(1547,522476387627212836),(1548,1139542110049312935),(1550,1157564208629153856),(1552,9371815265544851914804),(1553,4353900032388327940143),(1554,4280131071041889673252),(1556,869298644079050780),(1557,139101174407316),(1558,77380661380308928101482672),(1559,4280131071041889673284),(1560,980480551227314684194674253890),(1561,139101174407332),(1562,1153061705292939440),(1565,69826908086366),(1566,1157565308946219072),(1567,1157494381789184064),(1568,9445881516150925017278),(1569,134702322122836),(1570,72846340826363998915141768),(1571,508960090381090833),(1572,1613989),(1573,4612154448320548937801),(1574,1026940575633997924),(1575,631425591586592153365460287678),(1576,633901773564598946092073427101),(1578,9371815281487770419216),(1579,572022031244574779),(1580,5111771402567281864138860839272596),(1582,42374132388109497791028127430919815206),(1583,572025879535558743),(1584,2271899778577775274351287710793772),(1585,15053047628335000698926),(1586,563003286044188704),(1587,8560325196876273451144),(1588,77078097884011393944461478),(1589,9076883579334148505775),(1590,1148557009375109293),(1591,1148550411030372533),(1592,119860593524822),(1593,1153027620096835759),(1594,1139516820744937641),(1595,117110941851805),(1597,563003286043754525),(1598,8412697195593711812805),(1599,4612194982366664065072),(1600,121502545199136),(1601,77078245480477032680317118),(1602,132504104681649),(1605,7822068058931142991945),(1606,9445602263833278390417),(1607,117110136283164),(1608,563013732344234075),(1611,9445881522748665798861),(1612,1130472233732112444),(1613,1153060606586691772),(1614,14462814868921438027822),(1615,1107989973884592297),(1617,77078097884011393944461510),(1618,35667370430758769629257801),(1619,14966915271),(1620,436899747228549151),(1621,9445818464107209556049),(1622,6198542908513637957664),(1623,1035953822672429225),(1624,553999385324347465),(1625,15436865735),(1627,1157564200911634496),(1628,332152148205239737023341769194789487059014),(1629,9408979022453182972082),(1630,972888032578633861),(1633,134154714316981),(1635,8412674663849934520452),(1637,88517196365916),(1638,572019282331623472),(1639,1416257952161376861082128031654718503565901868),(1640,436899747228942367),(1642,9003074085041173471396),(1643,116006396346455),(1644,9445872508950931742893),(1645,1148557007496159389),(1646,633902378470266619079974944941),(1647,77380144799411771899814089),(1648,122603466055762),(1650,77380144848956865694474416),(1652,1144006672785416293),(1655,4280153591239049781284),(1656,563003285842878496),(1657,1157565308946088000),(1658,77378373745324965554774164),(1659,9003002018649834406021),(1660,972870438983278725),(1661,108314513285268),(1662,121502545084448),(1663,508960090515300369),(1664,436899747228540957),(1665,1013430876733325493),(1666,67),(1667,74357719601440902302261449),(1668,9408884439714182586569),(1669,1031427680908943508),(1671,9445881521099398504670),(1672,69825498636355),(1673,9445881514501254799550),(1674,9445881516150522241214),(1675,70126147096801536703266948),(1677,77380661380308926490812592),(1678,73752924596187168735658117),(1679,8449581680390569533588),(1680,9335178530960543547549),(1681,4169432590550513066057),(1682,9002984002601856114836),(1684,8302007727800557535380),(1685,572025878663061566),(1686,1153061709118423233),(1687,121506840191070),(1688,9335065933273747882177),(1689,77380144848956864553558185),(1690,1031445275242733749),(1691,1013427027099943048),(1693,9408852908469007302810),(1694,1153061706366836926),(1695,117110136447109),(1696,4169459613796873543697),(1699,436899746758762513),(1700,77380144848956864486310063),(1701,1049465172316979241),(1702,563003284634443793),(1704,72846340934460285912645768),(1705,1044962118485704840),(1706,1148557009375502556),(1707,6161744002556537618502),(1708,9335065929974743187652),(1709,1148557009039925461),(1710,117110136520868),(1711,51682885648454),(1712,139102516682933),(1713,125906229428372),(1714,125906229469332),(1715,8523301078498788278405),(1716,981901280825409620),(1717,1008923427472842921),(1718,116558769856596),(1719,1144046262788145329),(1720,463924093772177439),(1721,17046446175),(1722,127006345150630),(1723,4169401057655868620831),(1724,9408911461862038323398),(1728,127008962560169),(1729,79171347292193),(1730,123160269398222),(1731,4612208489316181639228),(1732,131956831232073),(1733,77380587633871626241040558),(1734,959377232287137928),(1735,959377232891216020),(1736,436900845800644625),(1737,1098977826827509893),(1738,8560068465856640852101),(1739,69824827367455),(1740,56630687998025),(1741,125906229543045),(1742,77078245480485827631571026),(1744,1107991623152033961),(1745,4686022498754461417503),(1747,990910679572848788),(1748,9335097462319832539309),(1749,69824827506719),(1750,4612194980715517313041),(1751,64383048409795006278131837),(1752,959366238378991749),(1753,4021858626415561875526),(1754,121502545199184),(1755,139644487041056),(1756,563003286044024861),(1757,508960090515283985),(1758,8560104498502420471974),(1759,1153061705090981983),(1761,1153045212618539184),(1762,9297861628024106696736),(1763,65289853518020809763569696),(1764,1031430430090764457),(1765,85771571437601),(1766,9445881516148374446240),(1767,77077544414117043620905126),(1770,4612235521359776063533),(1771,1293597046759004971236982133828322460260745252),(1773,604186074354943536044875022504),(1774,2576128491667288936085707345477676),(1775,1022438075987951764),(1776,53332622811168),(1777,17614238560735380151456110419145769004),(1780,8892402627796626940069),(1781,32038674249289998237229062),(1783,1008926177124515936),(1785,262470492037476332790507159556),(1787,633901773564580930594388123824),(1788,5192923329947888899567644306800796),(1789,1044931881915957381),(1790,17047535735),(1791,71939646596761015184359593),(1792,119687567288493311217205314),(1794,9408965512754617893036),(1795,1067465272343003277),(1796,7969948315127138263200),(1797,990909029500354708),(1798,120960574890117),(1799,8117526774614708363397),(1800,1026937825176912004),(1801,9003096605238333579460),(1803,508950743257497668),(1804,118761551528117),(1805,77380661308229890700910740),(1806,9445881518900173848699),(1810,135252682383526),(1812,1044934630695026821),(1814,135256373444774),(1815,563013732344225877),(1816,9482774977906641600564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac42ab83291bf1 0xbdc50082fc944b 0x14d45aa8af09403 0x150450082ab15aa) (w 0x28ce0ee89d09403 0x52e2ab814b0ab9 0x248e36781611245 0x19720a5c6b10295)) (q (w 0x2a9c30e87eb13c6 0x15042f68a249493 0xcbc0a4855c944b 0x296664d833894a3) (w 0x82c17a4a638292 0x15da532c08b0a6a 0x31242ab4a678cfe 0x166c47d4a738ab2))) (q (q (w 0x97c00e4a7b90b2 0x4645128a7a9557 0x28962c082fd13fa 0x214a296cb650a59) (w 0x167c4024ab1969a 0x212417e4ac38fda 0x17b40a84acb8442 0x18840c28dfb0cba)) (q (w 0xaac14d8ad5149e 0x2b3e11d82211596 0x2e1a568c2391ae9 0x354c05b8ad98282) (w 0x464481859311f6 0x2b8e2c0805b0f3e 0x2324573c1190f3d 0x2aac567853f15c6)))) (q (q (q (w 0x62a571c0010b02 0x4645004aff9346 0x1fd454388c9160f 0x293c57f805b172e) (w 0x2b8c155829b055a 0x42c08aab159e 0x90c3468a72959f 0x23f2539c5ed0d62)) (q (w 0x1ffc6728ae3945e 0x29cc14d82ad190a 0x272c2cf89190bda 0x1ffa58cc58110ba) (w 0x2c571c11915c6 0x2b3c4668b191046 0x244a567c001084e 0x29cc5248b1999d2))) (q (q (w 0x167c4964b1f8b02 0xc240a54b3590ce 0x2f344e78473001a 0x25b44c983b70f46) (w 0x1ac42a08b350d96 0x2d0e2c08b1f0a5a 0x166c32e85ed1225 0x292456a88670c42)) (q (w 0x2d4614d8581190a 0x2b54507c62b141d 0x2d442968b350f46 0x28bc4024b439686) (w 0x28bc3fe4b51884e 0x2d462138b510b26 0x2d4e481859311f5 0x211c2e8811916a2))))) (q (q (q (q (w 0x2c4044b519722 0x3ba5aac427145e 0x1e8c4b68bcd08e6 0x2d545afc6b10d96) (w 0x6c44814b558a0a 0x2b9c48341b1925a 0x174408c8b5e95cf 0x2d445aa8ae716bf)) (q (w 0x15e2573c5811596 0x235c3658b518c56 0x62c0a8805b0a82 0x268c5278dfb030a) (w 0x2b9c155829b15aa 0x2b9e11d85811686 0xa6c56a8c85137d 0x167c48c85ed0486))) (q (q (w 0x26fe36f85811396 0x21744238ae30ba1 0x2b3c573891d137e 0x212a567c001084e) (w 0x2322571c8770b36 0x12145b88119144a 0x2b845d880f3190a 0x10d457186b5177e)) (q (w 0x2b3c000858114e6 0x21fc2cf884a944b 0x13746658a0095cf 0x2b0c2968581092e) (w 0x2c1c4814a0184a2 0x167c58388589587 0x14b42c08a011586 0x2b3c0008a2515ce)))) (q (q (q (w 0x3214310865c9403 0x2b8c5738ad50bda 0x1604500829b054e 0x3402500cacf0002) (w 0x21244d24a25892e 0x280411080010b02 0x1ae409f8782934b 0x271c07e8c808f07)) (q (w 0x1ac410f820b0f9e 0x27f451287ee9587 0x1e7a512c80f1586 0x203c2788a2513b2) (w 0x293c0c24a25971e 0x372409f81951346 0x2a444024ac38a82 0x2a443fe4b07904a))) (q (q (w 0x13745838593103a 0x2b0c320825116a6 0x2b3c4d28581144a 0x2bfa4d2c0011402) (w 0xa9c527886f00b6 0x2694512c2ab0536 0x2b3c00085811402 0x167c5398918934b)) (q (w 0x2dc2500c5811396 0x23f440f849701f2 0x1ffc500885d0c82 0x269443c8251054e) (w 0x36124d2cacf0002 0x22845e689cf0232 0x2cd43d186cb12f6 0x22865a18b1f0a5a)))))) (q (q (q (q (q (w 0x26fe48e89bf10b9 0x26fc5a182a71141 0x220c5af8b8e9143 0x2ec3c58992937f) (w 0x9445618b9112f6 0x2b2c4df86b50c82 0x242205dc581086a 0x21e432c85091736)) (q (w 0x2ea128c91d119a 0x26944508251144a 0x2ee0008581159e 0x15642ab82a714c5) (w 0x1ac42a085ed13e6 0x1604249886310b6 0x50452c855684a3 0x1ac42a085e70bda))) (q (q (w 0x19062c08aca8a13 0x2e5c2a0819514c9 0x190638785810c82 0x160452485091725) (w 0x2e5c5af892c8f17 0x190621a86410f16 0x4541d583d7083d 0xbf4332865d0232)) (q (w 0x242411085ed135a 0x9442c086411b12 0xd642d1859d0b32 0xf4c1a94641886a) (w 0x2b5431086631bfe 0x1e2e14d82ab0442 0x1e2c4d18dfb0f89 0x1e2e14d82ab149e)))) (q (q (q (w 0x7b457f80b505f5 0x2b542f6865d03d2 0x1e2c6c489090442 0x166412886410536) (w 0x2ec1ac85a30b3a 0x2ee0008581086a 0x1cdc128c53f1205 0x14fc42c46418e72)) (q (w 0x2cd439c86410b3e 0x2ec000872d0e6e 0xcbc0a08a208c83 0x2e5c02d89228f17) (w 0x14fc41948a18b02 0x248e35887390f16 0x2284491853f1191 0x1af2450c7390e6e))) (q (q (w 0x228465b872d1ae6 0x190600086410176 0x190447e853f1239 0x190605d872d0e72) (w 0x1cdc0868cf90f89 0x2b0c43f8a87100a 0x2e5c23588631206 0xd642d1859d1b12)) (q (w 0x2ec39b87390c82 0x2ee21a80010b02 0x19064318a7310b5 0x199235eca731039) (w 0x17b44d68df90756 0x29b447d48a18d62 0x1af427888a10ffa 0x27f417e80f30232))))) (q (q (q (q (w 0x42c084350442 0x248e51789028d7b 0x208c0058119100a 0x234c487865910fe) (w 0x244a35ec4270d7a 0xbd408c88a105aa 0x10d411089fd05fa 0x13342398d2c934b)) (q (w 0x14144c9896d076e 0x6c436f88470d62 0x1af44d2892d121e 0x42c084350c82) (w 0x1ce41288c3e8363 0x162c2c281b10e6e 0x2ec37580010b22 0x2bfc0f4865c8363))) (q (q (w 0x16c56a85ed04a3 0x201423787fd1346 0xab414d86eb0fda 0x216c6fb885888df) (w 0x17b447d464190a6 0x2bfc0f484b50cba 0x22446446bd80b6 0x321454386410d7a)) (q (w 0x2bfa044c0010b02 0x234c431805b02ba 0x160414d8ad50112 0x16040d8846f0002) (w 0x42c2858b0b22 0x268c12840898176 0x21fc4b3805b15aa 0x1bac044886f1096)))) (q (q (q (w 0x16040d882a70536 0x42c2858b0b22 0x248c43f40898176 0x22439b8739100a) (w 0xab415380010b16 0x366405d84270362 0xf42bd40898176 0xaac4a18a0e807b)) (q (w 0x16c453940bb95aa 0x94663a85348363 0x1ed2237c4150f59 0x57421b4641801a) (w 0x243c2c58908886f 0x1eb641d8c848d7b 0x1974370861f17d5 0x7040dc8c9b0486))) (q (q (w 0x15042ac8ddb0aae 0x226444986b10bda 0x166c2cf85911122 0x39a423c58102ce) (w 0x3f43f8850f090a 0x13c413c888f145e 0xb44088d7506d2 0x54411c80250052)) (q (w 0x6cc10c806f0fa2 0x224c0b08d530316 0x160421385450b0a 0x222402d88690002) (w 0x100c0fb40e79132 0x1bc23786651142 0x224441d85ed135a 0x160421a889901ce))))))) (q (q (q (q (q (q (w 0x44238889109a 0x1e5c21541b38112 0x224444981611b02 0x6cc31b85930b16) (w 0x211c426858100b6 0x224444870f0002 0xd461a889de8367 0x226444885091125)) (q (w 0xd642ce85990b1e 0x21342c084350366 0x6ce0448001108e 0x1bc13982711ae9) (w 0x16c541818b08df 0x6cc423884d0b02 0x224c2c988991112 0x6ce04480010b0a))) (q (q (w 0x22442f687b90f81 0x4423884d0366 0x1f02284c0891112 0x162c449878b8f16) (w 0x211c42685091132 0x224435888890002 0x2afa0d9c0890366 0xce41d483b118a2)) (q (w 0x15042f385570282 0x224444985ed0d62 0x16742cc858f1132 0x211c426858106b2) (w 0x6cc5d5889c8763 0x2224423884d00b6 0x22421a80010762 0x7de15081f68a13)))) (q (q (q (w 0x12140fb8a2d0fe1 0x224440185ed0486 0x109c28488930b0a 0x21a42c086a10dd6) (w 0x227436f8847109a 0x10d400083b10366 0x13d20d9c6370112 0x7de30e89b70bea)) (q (w 0x1b2c0d38a4f16a1 0x224c358878a8543 0x22642c9858b1122 0x21341d888890366) (w 0x2240008435108e 0x1d9c04f87c08367 0x213435a805b02be 0x6cc2cd85851126))) (q (q (w 0x22400085991112 0x12d429f888e8763 0xec450b8621041e 0x22242cd884d0366) (w 0x42c288930b32 0x18744db43b18112 0x224c1d8889d18da 0x6cc04480010b0a)) (q (w 0x1884201865a8763 0x20ec37081a717d6 0x28ca27ac5ed0486 0x188432d865d06d6) (w 0x155c19484f5142e 0x222444985411b52 0x1ad42c085a30b22 0xdcc03b43298bda))))) (q (q (q (q (w 0x222432e86651832 0x285c14f858f041e 0x1a342a082431126 0x213409f808f0ab2) (w 0xec444885ed0652 0x1ad404480010b02 0x196442640778366 0x164c2ce88911112)) (q (w 0x6cc03b88990b3e 0x39a03bc0890002 0x166c42685990b26 0x28bc3f8408f8002) (w 0x23c02d815f1446 0x30fc4448893183a 0x16642c2884d1132 0x1bac213859b0b26))) (q (q (w 0x22443480770002 0x30fc29f8c1c811f 0x1bac03b863701cf 0xca619f8bfc8367) (w 0x162c449836b9b02 0x444c859f109a 0x22404788910366 0x167c0738898811f)) (q (w 0x1dc04480010dd6 0x156437e804681cf 0x2244449813f0a82 0x6cc44c85930b16) (w 0x23c35a80e7109a 0x224000858100ee 0x2262fa81a680ef 0x1a343718c6b0e12)))) (q (q (q (w 0x187c683408f8e0e 0x6ce0ee865c81cf 0x288c15a8625136d 0xdce2c48c24856b) (w 0x33520d9c1e90365 0x18c453a43b18b4a 0x42c582885089eb 0x19661d68b488a13)) (q (w 0xada27ac9cf09e9 0x1964381478b84e2 0x1e5e3158af08cb3 0x10ca0c8c60b0321) (w 0xeec70344818902 0x200e04e8d6c8777 0x212423c2351b35 0x16c43bc40858196))) (q (q (w 0xd462d583508ef3 0x2622450c5951a45 0x1a7451549238d7e 0x179e35885e692cf) (w 0x31aa4d2c6b914a1 0x16ac07349bf8d9e 0x277e3648ca481cf 0x2a4a4f9c6cd1c09)) (q (w 0x1b142704a018d52 0x283e3528b1089c3 0x373201cc1130071 0x1aa44e24a218e62) (w 0x8c63948230938b 0x29220c7c469031d 0x139467f4a238e62 0xad639482b4944b)))))) (q (q (q (q (q (w 0xc8a515c6a71b0d 0x1ccc70d43238602 0xc1e1838398945b 0x1d7a03cc19b00f1) (w 0x17140df43998cf6 0x1d7e18188bc837f 0x2b0a45ec737131d 0x1b14385498f8b52)) (q (w 0x6462e381908e17 0x270a517c69d0de9 0x1cd41cb49c38b12 0x34634f80d0872f) (w 0xcf2519cc171bad 0x1b1c667433d88d2 0x92c34b8bce9493 0xacc05486b5098e))) (q (q (w 0xace2c389de8153 0xc1a2c3c6b10c21 0x1ab44e143078b92 0x3462c980d08b93) (w 0x37ca308c31715ad 0x2221f7c3ef0086 0x22638387090dc6 0xbf2371c4f112b9)) (q (w 0x360208fc705023e 0xd92004c42b0012 0xd962d0836307de 0x9244c98ae10905) (w 0x186a124caf315ca 0x111c1bc43ef87fa 0xcbc18443fd8182 0x17ec382868d0abe)))) (q (q (q (w 0xbdc1678535139a 0x922241c6b105fa 0x22b2124c6b5046a 0x11cc39145a18cde) (w 0x78c32e84cd03be 0x210c56e85ed0b62 0x1b7c1218a170c4a 0x13e43b241e38e52)) (q (w 0x5740c544cd89f6 0x272414f8a1700de 0x285c3b3461b8d6a 0x118623080e88cdf) (w 0x2072358c8b710a5 0x2172384c80d0b36 0x1d9e4e5885b0b0a 0x203642c859111f9))) (q (q (w 0x22dc358859910b5 0x219c2c8891c8d63 0x2d344278ab09087 0x285c312865a909f) (w 0x1ca40f18243082a 0x15ea0f1c5ed0dbe 0x160436781630652 0x1da32dc5410002)) (q (w 0x1ca40fb48538a02 0x1bc51a82a083ef 0x9740fb888290b7 0x247242ec85300ee) (w 0x21e2456c9130b0a 0x97445bc8770b0a 0x1dc000885d12bb 0x266e4cd88fc90bb))))) (q (q (q (q (w 0x1da4e1c4dd08b9 0x97443b49cb84ba 0x272c6cb880e93bf 0x214a42ec85d00ee) (w 0x27b21b5c85d06d6 0x1ee442849ed80b6 0x272c43c858f10de 0x214c42e85ed0002)) (q (w 0x159422c436b86d6 0x21760fb81728acb 0x26dc1ef847b0a9d 0x31b43948b730462) (w 0xf7c23d8c4c8a9f 0x16145b98231136e 0x32ec3948c6d0a9e 0x8d442e8543115a))) (q (q (w 0x1ad433742318d6a 0x214c118800088f7 0x14fc247423186d6 0x161c1b588530462) (w 0x69a2a7c36b10a6 0x19be35a8a1717ca 0x1ecc19e85990f69 0x16642c288cc867b)) (q (w 0x232c2c7890890bb 0x2a6419e485d90ba 0x421a82310e1e 0x8c62a7836b10a6) (w 0x68431083531bfd 0xe5c006830e867b 0x12b425e868d0486 0x8c409f843d0bce)))) (q (q (q (w 0x214c1b5854f0e6a 0xdae5cd86bc8463 0x8c403b825d171d 0xc2c2a843978002) (w 0xd6442983971532 0x8c41b58563172e 0x164c40243978002 0x8e4150443d8ffa)) (q (w 0x58450f8d750d2a 0x21fc2c58878895b 0x196c256808a897b 0x15040ca80010b02) (w 0xe5c11880010b02 0x97425e408b90a6 0x1dc11880010116 0x574595825880ef))) (q (q (w 0x1f7437e87010cde 0xac411a813f0ab6 0x1a842138a69008e 0x1dc1cb88530b02) (w 0xe5c03b81090002 0x162c466407790a6 0xb544e7408b91a6 0x2ee05d896c8213)) (q (w 0x29dc118c0290899 0x8444e34397866e 0x2c244ac42f985f2 0x69a2a7c6b30dbe) (w 0x1ca448345e782c6 0x29c07446218e6a 0x132417e465b80c2 0x7140a844c985ee)))))))) (q (q (q (q (q (q (q (w 0x69a35ec1851bf6 0x1b3c04b46fd83be 0x974445409782c2 0x15040a08a7690a7) (w 0x181c59b89d0938f 0x13744e186730e26 0xc3c18589529387 0x139c2168bd492a7)) (q (w 0x10b4450879c9397 0xf44450c45d16fa 0x1a546ba49d189ba 0xcfc30382bd0afe) (w 0x117422d8227128a 0x294627882278d9e 0x26a635984c71351 0x10ac19f86071315))) (q (q (w 0xc224c5c6c71b02 0xc342294a59866e 0x270a531c00d18fa 0x16b44e1c6c702c2) (w 0x1e363c6832494cb 0x270a534c6c7044d 0xe2c27e4a738b5e 0x9d415b44fd870e)) (q (w 0x2a1e216845c84eb 0x37842888bdd1861 0x34c436e889c9527 0x28441946dd89a6) (w 0x2afe39c88229563 0x2b0e05080af0f82 0x1b745618cd71629 0x12e4232844504ba)))) (q (q (q (w 0x294440d4ac38d86 0x2b0c4838aab02c2 0x29444074ac38d86 0x220c43a844502c2) (w 0x1322528c6c31586 0x344a94acb8e72 0x14e45ac87f30822 0x1cd423284b9031e)) (q (w 0x11bc4244acf8b5a 0x16b40b08acf011e 0x1b3c39a84b90d66 0xc341848d58811f) (w 0x2d643f98411001a 0x119425c89a70a72 0x1dd4631446f8e6a 0x212619d8d588eeb))) (q (q (w 0x1dc528825d10e1 0x222c55f8aaa934f 0x294443888db134e 0x9744ed49a780ee) (w 0x1dc5288871134e 0x2742638a5a934f 0x1b3416a864894b7 0x1c0417683828c93)) (q (w 0x17d429a4abf95aa 0x422567c2f50cca 0x1a2c26b41098d9a 0x12c45a444d78d12) (w 0x1e3c16a84fd01de 0x13f636f86b30d9a 0x1acc25884310895 0x2b5e1ea86608d17))))) (q (q (q (q (w 0xbd2579c4b112d9 0x2bca4f1cc1513c6 0x1b3416a80ef0082 0x1922579c5050d66) (w 0x33dc18446498d66 0x1c040dd8ad6960f 0x188c6c58a1f1416 0x1b3436f8beb01de)) (q (w 0x2c2602d89f895af 0x30e37084310185 0x962583cb070895 0x1144588c6890d2e) (w 0x19742f686bc962b 0x2332527c5ad149e 0x208a58fc7df07ee 0x19dc4a74b2b816e))) (q (q (w 0x9cc65d494f884a 0x35542a78543056e 0x1eac56b84b10862 0x325c11d86b3056a) (w 0x141455582b583ee 0x188c4db4ad79132 0x1c1c2fa84b117d6 0x1b7c3598ad71326)) (q (w 0x3ba56bc899192e 0x250c0204b358d9a 0x9cc34c40418556 0x35542a78543056e) (w 0x1fac07784b10862 0x198215bc6df0d66 0xada2a1c5f50376 0x12c431287071352)))) (q (q (q (w 0x1b7c35980ef14ea 0x150e1ea8542856f 0x6146fd89e90e09 0x29641b046bd8d7a) (w 0x2d241d9844c86c3 0xece36f86b312b2 0x216447d85c911f9 0x46423745c990ea)) (q (w 0x27a655588749353 0x9be2af826f08a5 0xa6c56a8c850705 0x29d650f82b68707) (w 0x1b344db85431415 0x13e468745438c46 0x37bc34289ce966f 0xa9c4bd8bcb0962))) (q (q (w 0x9844474685992e 0x46a342c8590d0a 0x1acc15382430d22 0x1acc5dd890c8237) (w 0x90e4e0868f054e 0x293c47e899b185d 0x17cc1888def0c4e 0x115422680c30baa)) (q (w 0x88447d869f1656 0x6840cd86b312ea 0x222061c64909fe 0x2ac4061408995aa) (w 0x2266b586b30112 0xf3c0f883d9157d 0x884411815d0a6a 0x12c46f786270336)))))) (q (q (q (q (q (w 0x100c56740c38986 0x23220f8c2210b6e 0x21b447e81f1156e 0x1acc4f189071036) (w 0x30c56a822105fa 0x30e26184b11bde 0x223c27fc25d10e9 0x130c6f7448f891e)) (q (w 0x19261b086278962 0x24361108d4915a9 0x298a16bc2d71a25 0x1fcc35984550be6) (w 0x11bc3f9c0af08ab 0xd5a4e0c4b908ca 0x27064e081c7011e 0x12e423280a308a9))) (q (q (w 0x71c706830a88ab 0x20b4506889c93c7 0xcea506c4b908ca 0x28c55986971b62) (w 0xcee25c84651a06 0x71a506c387141a 0x12e45068cdf07b6 0x1c1c3478b06941b)) (q (w 0x2122527c6b30f56 0x212625c86b319ee 0x1a3c34b8d8b1591 0x224c52788490d12) (w 0x1194237810f011e 0x224444484b90d66 0x17542e4408f870e 0x1acc05d895912f6)))) (q (q (q (w 0x10da2e4c907111e 0x82c05d897b0b72 0x2ee359896d15aa 0x3bc344846717cd) (w 0xe2c4a185c90176 0x1b7c3598b490a9e 0x1e0205dc88f120e 0x42437586271556)) (q (w 0x114a077c88f120e 0x10c4359868b017a 0x2ac405f844e817b 0x2f42a98555031a) (w 0x37bc10584310ba2 0x25644b685f915aa 0x223c48386b30c4e 0x36fc55d40bf81de))) (q (q (w 0x241c084888e81df 0x119408c8948886f 0x119405183b28aa7 0xc346ac45c98972) (w 0x13e452c800d0f03 0x17e425c84651a62 0x2a3413a4a4f9ab6 0x26642188d3b1a06)) (q (w 0x9d623286b30972 0x1a3c05083090895 0x1acc232875d16d6 0x4645ac475d8972) (w 0x18bc16b4a6388ca 0x2544681878a85af 0x14bc08783d71a7a 0x254627d846516b2))))) (q (q (q (q (w 0x1acc2a98a4f0cb1 0x22a527c6df0972 0xb5c56a408b9b12 0x2afe25c86b31332) (w 0x11941d980af0a71 0x12e435986df0cb2 0x2d0e10f82fa959f 0x21225a4c9a91125)) (q (w 0x18d433048498d1e 0x196441c8848969b 0x1a2a424c4b90d66 0x2ca635986e11652) (w 0x36c3c587ab09e9 0x12e435989990a9e 0x19be66c866e81b7 0x21d20c7c119031d))) (q (q (w 0x1a165558af30d0a 0x2aac342824910d1 0x45455e46858a02 0x2d4608a87e68f57) (w 0x2d565b1867302d1 0x2d7e44e8d611105 0x90c5b5cd2f177d 0x10c00d42438146)) (q (w 0x1e743a2812d0636 0x34c2458341068a 0x142c65c849b01aa 0x212c6b0884c8087) (w 0x36443d587ce81ab 0x2df2096c869101e 0x3e47088a930022 0x1bac12188971022)))) (q (q (q (w 0x22221a2cd1109ba 0x4b2549c86f0486 0x166c61d8a93068a 0x1a7c5af84dd01aa) (w 0x35636186851556 0x4b628780f3177d 0x1a1643a8d61111d 0x144a06acaab01aa)) (q (w 0x140406a4a938936 0x2dd66b0887681ab 0x3545ba85011121 0x2bcc43440d59556) (w 0x19ba5bdcaab16be 0x26dc4e786251b0a 0x31b43668b73143e 0x2d7e5bd823b16be))) (q (q (w 0x21425b9c0f31579 0x12141218b7b9c1a 0x383470842438a1e 0x90e5b9824296ff) (w 0x38445bf8d2f1979 0x2aac121886908ce 0x742cd8b5f09ba 0x2dd206ac0d50d3e)) (q (w 0x35606a88911556 0x223c5558d6110e9 0x1b3453a40d581aa 0x35628080d48487) (w 0x2bcc4c9854317d5 0x5140d34a758d66 0x20ec3d68c3318e6 0x17b453a889d054e))))))) (q (q (q (q (q (q (w 0xa9c1c187649077 0xa9c52c826e8707 0x1f02137c6b30556 0x2d7e4348a75908e) (w 0x26b4346868f04de 0x2af2137c5ed15ba 0x17b41c183e51486 0x20ec44143839556)) (q (w 0x13746658abc9077 0x1acc1c189931076 0x130c25884850bda 0x2aac5af8aab04de) (w 0x27a2137c50101aa 0x35613780d50236 0x9bc06a8501111d 0x28c4c2844c81ab))) (q (q (w 0x250c31787228237 0x220a137c2ab15aa 0x22721c1c86909fa 0x9261c182a70492) (w 0x28943e7821b1549 0xa6c1558535101e 0x86e555887f10d2 0x46c4c284850ddd)) (q (w 0x3574454802d068a 0x1a7c11a8e110146 0x86c1538891112a 0x1dc555824909ba) (w 0x35429686c30d66 0x12145f78cac8437 0x1acc66d896d0fda 0xa6e08a82f88493)))) (q (q (q (w 0x3cc0818a5b0fd9 0x1acc14d87cd147e 0x1b4438b82bd10c6 0x219c36186b30e0e) (w 0x1fb217cc2491502 0x1214263850f17de 0x21341248a8105f2 0x2aac5d888828493)) (q (w 0x47a17cc6b312da 0x47e07986b30dbe 0xd1640480f91051 0x1e1a08fc50f023e) (w 0x1bac08f84d31556 0xbe426184c7090a 0x28c5f98c08823f 0x134c26f8b0b17be))) (q (q (w 0xbe408f823b16d6 0xbe607c8810823f 0x131c3f8826d0a1e 0x227436f8707090a) (w 0x1f3a08fc6b3023e 0x2aac43f8a3f0536 0x13743618717057a 0x9b635987070da2)) (q (w 0x1b0c13680f31201 0x47c5d886b309ba 0x21fa136c0d50436 0x152c095839b1492) (w 0x2922095c9450a9a 0x6a4095890f07e2 0x19c438285d50c02 0x1c5c4f289450da2))))) (q (q (q (q (w 0x1d2426e8c3b1a22 0x2e94287850b01e6 0x130c09684dd0d86 0x14b4359826d090a) (w 0x86c08f84dd0492 0x2ec4434412b81aa 0xbe43f8412d9556 0x1214263850f0493)) (q (w 0x47c26e812b025a 0x47e28080d50436 0x4ae181830508b1 0x4b63668a1f139d) (w 0x214210dc3930edd 0x26ac3b280bd066e 0x25642fc82a70212 0x9b65728868817b))) (q (q (w 0x26c461040bd817a 0x2aac05e829b913a 0x2f608f80770dd6 0x9be153826f0ec9) (w 0x9bc3b283df136d 0xa6c13682ab054e 0x2f425884c31556 0x2d3a05ec0770dd6)) (q (w 0x12c40068a59061e 0x1e8c59a426d8986 0x1acc36f87070962 0x2faa137c11f017a) (w 0x17e42fd826f025a 0x1b7c38384b11326 0x2f608f80bd0d66 0x1dc3758aab0535)))) (q (q (q (w 0x15c1c040bd817a 0x38344fb412d88ce 0x844552426f902a 0xc0e51f87ce85f3) (w 0x21fc29a8ad505f2 0xa9c15584dd1556 0x2b5417c87ce860b 0x2aac10d85350206)) (q (w 0x2f415582a7060a 0x19cc4de42f981aa 0x2aac5af4305958a 0x2b1433989308707) (w 0x47c17c83828727 0xcac233844a85f3 0xe6e6b0887e8707 0x21bc24181150605))) (q (q (w 0x35841cd84dd02f6 0x2f408f80d51556 0x131c6e540bd85f2 0x3cc35984c9176a) (w 0x21a205ec2f9017a 0xbe405e8aab1986 0x119c68f40bd8d66 0x2f628080bc823f)) (q (w 0x1a120bdc0a308a5 0x2f442c8aab04c2 0x114c2338c0a817b 0x3a4690868f151a) (w 0x1acc04e810d142a 0x2a4a17cc2ad098e 0x36d4021430387e2 0x119c66b844e8087)))))) (q (q (q (q (q (w 0x10c00189d087bf 0x1b0c61d8d050d66 0xc051880e8007 0x14b403b86eb0536) (w 0x141405e872d01f2 0x224417c87fc8007 0x1cb417c88088087 0xfc424d850a8907)) (q (w 0x182c1a3896887e3 0x1c4c0ed86168937 0x1132258c673128a 0x2741ef44c9813a) (w 0x1354245850e87bf 0x17ee4a28b628a97 0x347230bc32b1c15 0x2504707462f884a))) (q (q (w 0x8d46ae8cc7005a 0x1bfc61f84dd14ea 0x8d435980a30496 0x1cdc43486eb0c6e) (w 0x2aac2808505017a 0x2b1c37f811a8d0b 0x384412580f9005a 0x8d405188111aba)) (q (w 0x1cb461e8869112e 0x140455586b30dd6 0xe0018ac68237 0xbe428088770fde) (w 0x46c3a0839b07ea 0x2aac28280bd00ee 0x1c9237fc01d0d0a 0x1bfc05185d30006)))) (q (q (q (w 0xe6c28086eb07ea 0x1d0417c801d1556 0x141405e80770236 0x12145bd40038d0a) (w 0x3e4407439b8a1e 0x21bc3f7839b0ba7 0x46c3a082f91556 0x1a1428280bd00ee)) (q (w 0x46c3a08d610006 0x1a1428280bd00ee 0xa6c39688108007 0x1dc37584dd09be) (w 0x2f42808ac70237 0x1a14555887f0a0a 0x18407e87ce8537 0x131c0748851101e))) (q (q (w 0x174c10d87ef1342 0x2aac280829b01e6 0x144523429b80ee 0x25ac1cd80f310a2) (w 0x46c03b829b10de 0x141405e8aab0a02 0xa6c6b08a748537 0x2aac280811b0006)) (q (w 0x2142001c505017a 0x13f4496411b8142 0x208c27e8b508537 0xa6e282829b07f6) (w 0x2b521cdc2cb0e31 0x1fc17e82fb03d6 0x174e10f8055022a 0x1f12342c0f31045))))) (q (q (q (q (w 0x3e441246ff8142 0xc1440f4713900a 0x1c6607c881514e6 0x224a0b9c1731105) (w 0x90a392ca65129a 0x90e44187290a9e 0x1f0230dc0a30c35 0x1d064448d8f0142)) (q (w 0xf7e40a83df0fd1 0x22243a4ce0d0f81 0x119c7068b6e8edf 0x22823c3c8d310fe) (w 0x1cdc69947cd8682 0x20ee2e8892c8fdb 0x226461f84c712e9 0x213635986eb100a))) (q (q (w 0x1a12431c00910f1 0x35ac40748a18e6e 0x25c2454c0030a0a 0x131c480c6370e4a) (w 0x253448c49318fe2 0x213642689599316 0x20241c9898b0ffd 0xbca4b4c7f11356)) (q (w 0x1f7c10f80670a6a 0x25b607980fd1b02 0x119c02d85b50701 0x1acc1ef49718656) (w 0x1fd41f2897087bf 0x25d624284c70a16 0x103c34584050501 0x1f24195846712e2)))) (q (q (q (w 0x18bc22e440f8fea 0x2843da462f8f6a 0xf944b886b30c5e 0xf944b888148c5f) (w 0x3e413784850a16 0x1f5403087b484df 0x274156861701d2 0x25d41ef80fd081e)) (q (w 0x9be079874104de 0x2e9434f8d6b1121 0x21b44a68b1e87bf 0xd6439b88230f56) (w 0x6c1af8458881f 0x4c4046805d0962 0x20461f894d0636 0x87c2e987bb16fa))) (q (q (w 0x1df43ce8055022a 0x243c43f891f0fc6 0x14143758d6b081e 0xfdc1f383e51a0a) (w 0x98c15a89788037 0x1c943bf8c3f113a 0x6c44a8899070a 0x59c35986eb0916)) (q (w 0x1b0c28280031a0a 0x201200dc48507ce 0x227202ec40f05f2 0x2264449872503ee) (w 0x6c001894d00ba 0x2b1c288850f1bc2 0x253453288788037 0x117202ec5050486))))))))) (q (q (q (q (q (q (q (q (w 0x2534484808d929e 0x2422121c1270146 0x90c334869f16c6 0x16b44a942438d86) (w 0x34fc11a8d5d0486 0xb7c00186b300ba 0x143c242801b04ba 0x3574093808c80bb)) (q (w 0x21fc4d9869f046a 0x1b0c3598077121e 0x143c1fa848500ba 0x6e00d825d0a22) (w 0x225c61f8ad714dd 0x1bac31b88a10e4a 0x17600d80f90006 0xe4c3ff8161044d))) (q (q (w 0xbe440286850906 0x1f3465c408d81f2 0x1f0400883f5098e 0x225444c87f1013a) (w 0x3e402e8043011a 0xc00d8d050d66 0x228440880438d86 0x60a02ec01b0006)) (q (w 0x207c0b086cf0b42 0x20a402a821f0726 0x26ac454808d8f96 0xc1ef80f30e26) (w 0x32c02e80430a0a 0x6c06b80d30206 0x32c4088713148a 0x89e02e80430036)))) (q (q (q (w 0x89c40882f90fd1 0x203a021c04300ba 0x41412e87e90152 0x6c02180ff00bb) (w 0x10e56388988037 0x1fb41f28cfd06c1 0x2a62f685b30e6e 0x2a428784851201)) (q (w 0x151400180770dd6 0x256441d40a98036 0x2b1c6c887e3022a 0x2a4021801b0006) (w 0x12145aa8bf68087 0x18dc2c388630a1e 0x9742a283590dd6 0x21fc4d98d64844f))) (q (q (w 0x9741138243958e 0x6c00180770086 0x2a456388248087 0x161c40740a98086) (w 0x2a412e824304ba 0x6c00180770086 0x131c32d88508087 0x86c68587ef0f9e)) (q (w 0x3cc07c80fd1342 0x24c2054c077101e 0x3e42a286eb1142 0xc00d804301fe) (w 0x3e4426421b80ee 0xc00d804301fe 0x25b4074421b8436 0xcfc1a180f1055a))))) (q (q (q (q (w 0x25a4263809d1972 0x3fc07c821b07ea 0x3cc00186c30d66 0x2092078c01b0086) (w 0x26ac046421b9142 0x3cc08180d701a6 0xb72046c3f50a16 0x27465c833f0686)) (q (w 0x142c242808d12d2 0x1a8c408821b07ea 0x3cc00186c30d66 0x236078801b0086) (w 0x2a409f80a31ac5 0x6c0218003011a 0x6e02180f100ba 0x1cdc5958cd7160d))) (q (q (w 0x38343e240438d66 0xaf4504405d91a6 0x233422e8a57128a 0x4542e888d7060a) (w 0x2360b386c30faa 0x2a614d872d13f5 0x2a453983050f8d 0x1741fd808d1c1a)) (q (w 0x144400d80030086 0x1dbc361850f090a 0x18bc28784850036 0x1b0c288850f090a) (w 0x1ed2021c01b0006 0x10c12e886f1a7e 0x214202ec0030036 0x2652046ce0d04ba)))) (q (q (q (w 0x174233808d1282 0x1fd2021cc810086 0xbe438988d70e32 0x17607988a10ba2) (w 0x27400780f913ed 0x2360798d8f0142 0x172054c0ff1029 0x234054874104de)) (q (w 0x1b0c00d804301e6 0xacc48a401b8006 0x171c2e640438b8e 0x28c23d405d8b8a) (w 0x76464e408d901e 0x10c1598a890efa 0xd8c00983248087 0x1e3c40840a986ce))) (q (q (w 0x6c26f84d31ae6 0x8d403c40d384ba 0x137c069880f011a 0x35cc001801b09a6) (w 0x130c5f5401b8036 0x23650f8d7480f3 0x1282069c30510fd 0x2bca06bc2a704a2)) (q (w 0xcac5c240f18e5a 0x86e4e3846700b6 0x1a62113c59d11ad 0xa8414f82370886) (w 0x2242121c6df0d96 0x2222128c8930b0a 0xdf2131c8910b32 0x119c02d8971175a)))))) (q (q (q (q (q (w 0x162c402426f8656 0x89c496429b8ffe 0xdac137808a844f 0x18d432e42a18b02) (w 0x57456a88bd03e2 0x27e4110873701e2 0x160442e825100b6 0x107a078c0030036)) (q (w 0x19741eb83610986 0x88439b87ed0f56 0x163c44441f18bda 0x9bc0f882b59126) (w 0x1604001850501e2 0x88413140f18036 0x5842c089531bf6 0x3834345807884c7))) (q (q (w 0x2c2449c87c11892 0x98c233805b06a2 0xc078801b02c2 0x98e184855680f3) (w 0xb762f68541138e 0xc35980f100f2 0x257403cc01b0b02 0xc02d861b0036)) (q (w 0x3c600d885d0b02 0x1e2a192c00d0619 0xadc2a1826d0382 0x1ca46aa8993098e) (w 0x9b62f686b30d9a 0xade48e858f11ad 0xd4643c858f10dd 0x9bc03c801b04ba)))) (q (q (q (w 0xc078801b0b02 0x1bc0ae818486bf 0x4fc023829f142e 0x160400180f106be) (w 0x270c5c940f18036 0x131c08e435f8b02 0x254c0508e0d1b1e 0x1604282835f032e)) (q (w 0x58403c82df0036 0xb7400180f103ee 0x160400186b301e2 0x162c44940798036) (w 0xa8400140f19132 0x2b420cbc0790036 0x22420fbcaff059e 0x2e4216ec8990b26))) (q (q (w 0x254c09c84ad1386 0x1604001805b1aa6 0x1e400d8b97032e 0xf7410d835280f3) (w 0x65c03c842b1b02 0xe001801b0b02 0xc60e844501a9 0x28c459401b8a02)) (q (w 0x35623384c880f3 0x65e0b484f11961 0x35745fc8a191625 0x86e11a86b30146) (w 0x18241afc3431575 0xc05e8cb71192 0xc47e89030a02 0x356200dc01b109e))))) (q (q (q (q (w 0xd8c5b18311084a 0x14e429983e509a6 0xd0c25c811908ca 0x254413a8bea87bf) (w 0x356c4cc854f0bf2 0x108213ac4b90d66 0x119429c88391772 0x103e25c811914c6)) (q (w 0x6a221c0a11a2d 0x36c29c401b888a 0xecc2e486590d12 0x1acc36f872b15ea) (w 0x86c43a40db8972 0xc05e801b1556 0x30c044401b888a 0x226001888f183a))) (q (q (w 0x85417686011325 0x1b7c2e884c30d7a 0x54c65b89070176 0x16e44648a890f26) (w 0x23ec447801b0d66 0x2e8a05dc0031206 0x119c70680031562 0x37ac0978a328187)) (q (w 0x279c490834b03ae 0x13c445c8adb07e6 0x14f434f86c30c12 0x2b541728c9e83af) (w 0xba10dc6970d12 0x1c1430083bb038a 0xcb4228868f0436 0x16c17c86b31066)))) (q (q (q (w 0x2bc411811508ce 0x86e00184c31046 0x86c65b81d71035 0x2ec0618627077e) (w 0x35ac43a80891206 0x23fc4cd88fb111e 0x341400d81670006 0x307404789c08177)) (q (w 0xe1c22a408f8006 0xc60e808f0676 0x23e25c89e31352 0x2522061c0bb0036) (w 0x1ce408c875d1092 0x22720ebc4650972 0x224406d88890f26 0x119406181d71132))) (q (q (w 0x293c3ae41d78176 0x86e25c873914c6 0x75c10d84b90e91 0x253205dc0c30176) (w 0x123a061c2b30e22 0x2ec00181d785be 0x134c4a642f98036 0x20a43c988148697)) (q (w 0x28344e043b3904a 0x32cc0e343bb8e6a 0x30c40a445599be 0x30e163881d08aa) (w 0x17cc0e3833b10dd 0x1b4422c8575067e 0x65c0b4894504ba 0x12e436186b309e2))))))) (q (q (q (q (q (q (w 0x14bc20387f288f7 0x12e440a85fb09a6 0x115423784650e6a 0x12e405d801b08f6) (w 0x2ec00d80c30e6a 0x6c1dd87350972 0x30e17c80bb05be 0x119406d825d02e5)) (q (w 0xbe405d82df0036 0x9743c340db8186 0xeca0b9c6e3032e 0x28c14a43b38e1e) (w 0x5cc1d98e0d1746 0x277a0b9c4b908ca 0x232c7068ba30146 0x13c440e429588ca))) (q (q (w 0x5cc48782950726 0x2ec06180db0972 0x103400640bb85f2 0x12e41b040c38806) (w 0x19244868c1481b7 0x1acc06d888f120e 0x5ce31085ed0b66 0xb7c11d826d120d)) (q (w 0x5ce31080db02e6 0xc65b8437017d 0x9d455f8a4e817f 0x2b2c1d382fa84db) (w 0x12e4136889d0232 0x32dc0b986b3017e 0x1e8c48340bf8006 0x15543814275911e)))) (q (q (q (w 0x1b84594868b03ca 0x34c4565850315aa 0x2274232811914c6 0x2fc13a84b904da) (w 0xc0b986b3196e 0x6c05d825d017f 0x119452c8ab282e7 0x28452c878083cb)) (q (w 0x7c20f2c46503ca 0x182455d41f18b66 0x23241a181f11206 0xc4478caf0006) (w 0x7c60b980bb0036 0xf7a136cc1d01b5 0x1b7418242758e72 0x12e438782751132))) (q (q (w 0x13c4182427588ca 0x32bc13a88d3102a 0xc00d80bb04da 0x5ce12e81f102e6) (w 0x232206dc73501b5 0xa842c780db04de 0x28c19040db8b02 0x36c0b9854510ea)) (q (w 0x794001801b0176 0x32bc20740bb8176 0x224c5a4821b0e72 0x2ec00188fd0036) (w 0x5ce3958ace81b7 0xe2206dc25d01b5 0x28c19d8ab30666 0xd6406d887903e3))))) (q (q (q (q (w 0xc47e84650036 0x2dbc43c421b8176 0x86c4668e0d01b6 0x2ec47e84650972) (w 0x1a5c6ae421b8006 0x36c43c813f1a06 0x23f425c801b0436 0x2b0c00dc0030176)) (q (w 0x28c34040bb8006 0xc37580bb10ea 0xc44780bd19e6 0x241c65b84fc8177) (w 0xc05d888f0112 0x2243878a508113 0xc447801b1ad6 0x2f628080898176))) (q (q (w 0x2f206dc7cd08b5 0x226001808903ae 0x5cc52840bd888a 0x22400d8003011e) (w 0xeec0b9408f817a 0xc4d380890e1e 0x23c05e82df0036 0x22423281f0811f)) (q (w 0x389205ec0bd011e 0x2f20b9c1610d9e 0x1e6044808f00f2 0x2fa044c5010175) (w 0x263c43a8a510e1e 0xc03c801b111e 0x2ee00184fe811f 0x206a05ec6b30485)))) (q (q (q (w 0x156405e89071b2e 0x2ec3c1813f036a 0x2242d48195011e 0x1e42a080030d66) (w 0xcdc2af40038036 0x1e60f280788037 0xa00dc1490035 0x1db43bb400380f2)) (q (w 0x2264d080c080f3 0x1d6c1068a950305 0x1540858061027a 0x15dc51a81a6811f) (w 0x1a3437286e7137e 0x1cc430e8aa705de 0x20c12340bb85aa 0x2f611a8161027a))) (q (q (w 0x17648f83f500b9 0x28ba05fc0ab13ad 0x110c2254195892a 0x1dc43941b5889a) (w 0x19ec71641d790e2 0x7c627c8d2c83cb 0x83600180770f79 0x86e39c88230889)) (q (w 0x15fa121c6bf11f1 0x86a136c5410bce 0x1dc6b4421b8232 0x199c37d426f98e2) (w 0x38a43da42758dee 0x211c3da429582c2 0xa562c0829510ba 0x11342288475099d)))))) (q (q (q (q (q (w 0x15c43742a18d76 0x1a5c69242ef8f9e 0x40c63d42f98d06 0xcce2ea82748643) (w 0x92a19dc0011119 0x8ec13f828d1342 0x28ec1398b0e86c3 0xbec17b81bb034e)) (q (w 0x3212139c2d517d2 0x1b540df43a78472 0x127460886f50767 0xece36b83b28777) (w 0xf7e55d8bd708b5 0x2d8a207cc4b1371 0x254a21bc42d09ce 0x110e0b08189009e))) (q (q (w 0x115603b800311b5 0x75e439800303ad 0x110624284410ddd 0x2a21cec3a10739) (w 0x9d2237c5d70c7a 0xc442a4844d090a 0x11ee148800e88eb 0x822241cba70875)) (q (w 0x177449f407980f2 0xd342b342098626 0x122464843138ad2 0x122e45286f0869b) (w 0x120a247c4bb0899 0x127c10444838d42 0x15dc0f486328413 0x1b4c53e44a18af6)))) (q (q (q (w 0xbdc4e682fc8963 0x164c5088c4c8987 0x3132264c6370b02 0x13262c984c90d72) (w 0x2842273c193008d 0xc3c35b85b5041a 0x122426d89b889fb 0x144c28881d50932)) (q (w 0x190227fc63f0c8a 0xe241c7839508ce 0x1b5425281908a07 0x22fc13a863f025e) (w 0x175c3568cef0bb2 0x1ccc44345438522 0x16bc2a187c68a93 0xde41be800f07ca))) (q (q (w 0x1f0c2c9805b01aa 0x1ecc281844b0d66 0xc2417f863709fa 0x1904638830d0616) (w 0x1ec41c4838f072a 0xa4413a40d584be 0x13f624284bb001e 0x27145f5810d1b1d)) (q (w 0x1f0c2eb84fd099e 0x1adc35984490f66 0xe241c783950c82 0x354242825f0f62) (w 0x83404e84ce8893 0xe241c7839518e2 0x150c3d944fd81aa 0xdf41f285810b6a))))) (q (q (q (q (w 0x1f0c007805b06f2 0x114427e8d590976 0xc34185830905fe 0x35412f87b10c82) (w 0xe541c4838f0892 0x11262da8a1081ab 0xdf206ac50301a9 0x1f1c2d7846700b6)) (q (w 0x1904185830901aa 0x1ec41c4838f072a 0x162c2a840d584be 0x97c3d8830b0002) (w 0xe5406a8c710f7a 0x114a06ac38f0712 0x1aec242849d191e 0x49c13f8a4c89fb))) (q (q (w 0x150e2eb8bc504ea 0x18dc508854f8f66 0x37bc18684fd0d76 0x132400087bd08c6) (w 0xc3c18480d510a2 0x1904638820d0f86 0x15461c4838f072a 0x13f42a885b50a9d)) (q (w 0x190418684631bde 0x43de86bb0f86 0xc3c184820d0992 0xe541c4838f18e2) (w 0x31322a7c0d510a2 0x112c24285430892 0x43de86bb0a9e 0x18dc10684c90f86)))) (q (q (q (w 0x31c41868309061e 0xe241c783950c82 0x1ba2224c0d510a2 0x43de830d0612) (w 0x1ef406a88510a06 0xe241c78c710002 0x11243d8859f072a 0xa4c0e989b881ab)) (q (w 0x11262528491050e 0x15fc2bb81610b81 0x10b42e184588993 0x1194401844c8a07) (w 0x12242488def0502 0x11ec4284543890a 0x119422586e90976 0xfd426a850a8a9f))) (q (q (w 0x1adc2a78def0aa3 0x150c53e86f5189a 0x1a7418683090daa 0x1f0c2ce80010f7a) (w 0xe241c78c71041a 0x21422a1c0d5072a 0x73c0d381451556 0x9a434c81bf0dce)) (q (w 0x19e42d486cb045e 0xd0c22b83070f8e 0x28442af87910152 0x27ec26d8e010d6e) (w 0x142c62685d50bba 0x29f437a86f1045a 0xbfc3d4830f0c6e 0x1ef434e830d0612)))))))) (q (q (q (q (q (q (w 0x8343e1859d0002 0xe241c78c710d86 0x3541fa8543072a 0x64426487c6845b) (w 0x175c31f85d90c0e 0x114c33d86b70f66 0x21441408a011006 0x121424c84fd093a)) (q (w 0xc3c31b83f5045a 0xc34185830905fe 0x43de869d06b2 0x31c410687c30b3a) (w 0x3541ca8389071e 0xa4445f422d8a86 0x1adc04e87b3001e 0x8343e1844b089a))) (q (q (w 0x37bc23286e910a2 0x43de830d045a 0xe3c63880d50b3a 0x8be18483950712) (w 0x121425d847b0de9 0x11943748851045e 0xc34184822d1bde 0x167400087bd0d3a)) (q (w 0xe3c638820d0f86 0x8b606a83950712 0x6042298d37099d 0x974555808717d6) (w 0x28442af81270482 0x17542eb8c4d0d6e 0x18dc007829104ea 0x1a741868309061e)))) (q (q (q (w 0x1f0c2ce80010f7a 0xe241c78c71041a 0x8b433a80d5072a 0x142c26f89f68303) (w 0x31c406a822f87ea 0x9a61ca8389071e 0x37bc140c465091d 0xc240c0880304d2)) (q (w 0x3542ce80010f7a 0xe541c4838f18e2 0x11941178dee8303 0xc240c088510dd2) (w 0x167400087bd061a 0xe241c78c7101aa 0x1aec0bd4181872a 0x141c1a08d5e82f7))) (q (q (w 0x4bc0ea84ff1372 0x12642a6863f0c8a 0x1adc6f787b307ea 0x1ea4226845308ca) (w 0x19c42a1869d05fe 0x8b437686d70ce6 0x5ec428820d0f86 0x43de8181090a)) (q (w 0xe3c63880d50b3a 0xc2418683950712 0x1ccc5a18420845f 0xb546f781190aa6) (w 0x2aac12e849d17d6 0x2144117809d001e 0x27ec0c0848502f6 0x43de822d0da6))))) (q (q (q (q (w 0xd64106859d0f86 0xe241868c7101aa 0x18dc1ca8309071e 0x1b9c42d8d7881ab) (w 0x18742d6868d0dca 0x117a0c0c72f1a1e 0x2902106c66b0ce6 0x1142116c6730cce)) (q (w 0x112445f422f8142 0x175c36989670c1e 0x27c02780bc84d3 0x23e447780bd8cda) (w 0x342183c6bf0d82 0xd2210c8d90946 0x3172224c1c70e5e 0x23ac28784d305b2))) (q (q (w 0x16dc0c6806f0892 0x2a74463842111ea 0x1d6c3fc84a301ee 0x20c33e815302ba) (w 0x91c12688f704fe 0x4f40278a9911b2 0x206436682351a7e 0x23bc6b288ed0b0a)) (q (w 0x140412e8873017a 0x2f609e866c80df 0x23da210c235049a 0xb1c21086b51276) (w 0x21cc1838d731032 0x1c3c475850104ba 0x108604f866c860f 0xc1e12e8873060e)))) (q (q (q (w 0x974439809f00dd 0xc1c47c806f8cda 0x11260518a84860f 0x1fe2210c421048d) (w 0x357446c800715be 0x23dc210827f046a 0x1d5c47a44579532 0x1fe414e88bf02ba)) (q (w 0x115c4638a9d0946 0x2a6447688f70da6 0x357446c8847009e 0x19b4210827f046a) (w 0x97443980bd11f2 0x1be03783070a02 0x2f63538a7f0481 0x9060798d7318f5))) (q (q (w 0x144a183c495125d 0x8c2210c3ed0932 0xf6403d4231805a 0xa621ecc1110102) (w 0xeac21142118422 0x12cc1ec800c88af 0x12dc42f43d9898a 0x123e2a0893488f7)) (q (w 0x1a2425d846108a5 0x5d411082eb0e7a 0x14d400282f3043e 0xbae23c80c8800b) (w 0x70c0a886b70009 0x27ea002c0e9004a 0x140412e8883027a 0xf9455a87e68387)))))) (q (q (q (q (q (w 0x142c6c8850f18aa 0x244c5c98bc50bae 0x27ec01080250282 0x118646b84df024e) (w 0x2e44a6815f1239 0x43439e80050532 0x1274404809d0016 0x119c46b8461090a)) (q (w 0x137c001892f1ad6 0x9041194005920e 0x144fd80290246 0x20a44838003125e) (w 0x2e0148122800b 0x14232811913f6 0x70c44e88f911d2 0x219c12f89b0800b))) (q (q (w 0x12746804029800a 0x1aec135882902bf 0x70c44e8aab1106 0x23a4001892f000a) (w 0x1114483802911f2 0xcb41174005800a 0x55619b81548053 0x284a0e1c09d0501)) (q (w 0xcbc3dc83810816 0x3040118308845f 0x30b2119c10f0386 0x17dc43042418e5e) (w 0x17bc2d9866484d7 0xe1c1c884ce8503 0xf541d5876488c3 0xcc469444c588e6)))) (q (q (q (w 0x104c20487648663 0xe2c25f80688827 0x12fe566871e80d3 0x1d9227fc1ed034d) (w 0x13fa283c4070822 0x9c433286630392 0x13c4069887889ff 0x12d4303892281a7)) (q (w 0x253443780d30442 0x21e4222880f09e2 0x2d1a069c1d71102 0x75c44088790e9e) (w 0x34e069873b10fe 0x176c66681ab19dd 0xe9c17a41ab8d3e 0xaa608682a8896b))) (q (q (w 0x18fa116c22d16d1 0x8445da454387ea 0x10345e3421195f6 0x84c56a87ac8a9f) (w 0x154e22288748427 0x12f22aacd4d0f9d 0x21fa2bac351082a 0x21c22c3c86f0b3a)) (q (w 0x11942d0c8730002 0x203c66888728b83 0x170e43a848507ca 0x172620c8d470f9d) (w 0x2ea42d18bb31095 0x1736437841d06a2 0x17466c0892915cd 0x21444f986470f71))))) (q (q (q (q (w 0x12f42c8884b0126 0xdbc1b885d110f2 0x2b8c0b0857c86e3 0xdbc1b88b8f116e) (w 0x11c4571436f8b02 0x108a1b8cb8f116e 0x58425689531b2a 0x360c65444719766)) (q (w 0x106405d8869101e 0x1604242847115ce 0x17341b886cd10ea 0xcbc63344718756) (w 0x1644425805b10a2 0xdbc1b8847110f2 0x160426285cd10e6 0x8a4439436f8756))) (q (q (w 0x12141f2836f1106 0x132c1c8847710ea 0x24a21b7c1d70756 0x8bc5c3447186a6) (w 0x2b9c5c7805b08ef 0xdbc28f8581082a 0x2e7459145d183ae 0x141c0c084af1106)) (q (w 0x168c2ce884b10fe 0x131424285d110de 0xdbc2ba81d71102 0x9c404982ba8303) (w 0x88417e8e0905f6 0x141c25788691096 0x2ea42d1859d10fe 0x148c0eb83ab10de)))) (w 0x6041b785250a3e 0x303 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(2,139649050722388),(3,1013420429225042077),(4,127008962576553),(5,972870439318847621),(6,119860593524869),(7,10470064156),(10,4685981960860726730799),(13,73753182891143744342892677),(14,1376296),(20,9002984002601856082053),(21,604184865318429938479321612437),(25,68009383128760124764127296),(26,9445881521099734040775),(28,132506252222621),(29,125909114552372),(30,628947897750361596845895303334),(31,3837314620635906121735),(32,9408979023553701093565),(33,313080715180081920597080500675855549800514),(34,1843241),(35,125906699329705),(38,65289853509024612403519621),(46,1080922741421121609),(47,123158187999285),(50,5111761501465224958596606862622853),(52,8301958159064376705157),(55,704577),(56,123152013983796),(58,572025879938302012),(59,16979255381),(60,262462633281657466569179332624),(65,77075994671426125643939976),(66,88521222651934),(68,7969714090555333836828),(69,131956832010345),(70,1148544910519271590),(71,815244451823886469),(73,1085493417432424617),(74,109964048269365),(75,1044962122311205033),(84,802216581217963559589350285382),(88,995348850271715360),(93,9408947495606926762177),(94,37782326446705681499455508),(95,1031441424804364421),(97,1085487370991116421),(98,727944410248868926824579923974),(103,123705863176220),(104,6678387956154769383516),(105,69521536531968039496376372),(106,1081457),(107,1139543209829376169),(108,102265387180181),(109,2393604139720036491444663941087236),(113,572025878461734974),(115,9076883578784056991945),(118,139650862661685),(119,633902376145346312360340152390),(120,1080990367291875392),(132,1153061709319626945),(141,117110069174324),(143,1031441426750709908),(144,1153027620096835729),(145,972870438983204997),(146,56631627399206),(149,64877494984771),(150,8560248631284561641617),(153,269902967459890680502558244892),(154,109962505297992),(165,626467786025566774630070681732),(170,567040919343837847599174451333),(171,2251617368972795316747496375877660),(172,1324083581899038726),(173,77380661330747888367894688),(175,563003285573984285),(180,572024228724351007),(181,77380661420846269798432936),(184,1135011022027219100),(185,127006345175209),(189,990909030104334517),(190,21104030009139818081447655068085469228),(191,4949472510447811748475113492250756),(192,66800973894557800116068404),(199,9445818456958035304617),(200,279808000370424893023302664236),(201,1107991623890280617),(202,563017030140862524),(203,4685936913317500559391),(204,1769972931565568044),(207,508963938873499696),(209,563003284902903825),(210,4353900032388126728239),(211,12483674284),(213,572019281996062765),(214,563007134804353069),(216,9445872508951535886524),(217,9445818463007429484711),(218,4949482416688356713115265617264808),(222,135255970693295),(223,309519165997544756919495245870),(225,123709353918621),(227,1085491218744918185),(233,38387896309805347112812591),(235,16980017204),(241,631425893486010170043717460149),(242,16443228326),(247,131957436235919),(248,9445881521098324664513),(250,9408699764637844086932),(251,8560329687829369372808),(256,1080943079768596521),(257,74357940935336641697374386),(260,4612208498112274735177),(262,8255103046),(264,1153027618217631889),(265,9445872508951535820977),(269,16980385985),(275,1144046260170244201),(276,572010485164728400),(278,4612172462718655832137),(279,41875550220003123930968776013656424581),(280,990910679572848773),(281,1013428677709635732),(288,77077913376038260135559344),(289,17046626390),(290,1004364845820747808),(291,103366241058964),(292,864776896872185889),(296,1035953271506542656),(298,1153054008711487648),(301,135252682432678),(305,9003074085041039229060),(308,2576175540341064609140986591330333),(309,77380144830927622167199917),(310,74357719596936201284042924),(311,1139530566720929996),(313,9445881511752878268576),(314,68726725247036),(317,9445881518899099820187),(320,77380144817418472820965545),(330,900819442618671176),(332,106115557081245),(333,1080990364875956252),(334,103915996954781),(336,5111721882547674288205326105936020),(340,1153061705292841117),(345,495452590638293065),(346,1035937878343753792),(347,1144040762612105321),(348,7969898772232433369169),(351,6678284360168126455881),(360,56631157776469),(363,9445881507353221144751),(366,1080989267780247616),(369,23386869877184989799806561759428164304694649651369),(372,572013784035156041),(373,14832582811),(375,810723254305456144),(380,972894631259168916),(383,1081411),(385,508960089374457885),(386,572019281996005463),(387,9372080965826292457557),(388,1613956),(389,1630340),(390,1728644),(391,1859716),(393,6612357717889013334045957464637512),(394,10597091255186772397815503801025967503148503646252),(396,1153061708514443436),(399,454914145738465353),(400,563003286043729937),(401,262473514794756239832910438404),(402,119860929085644),(403,73752777004220180550230217),(404,13355376725),(408,8449622214436684669076),(409,130300517253180),(412,954875284611965060),(413,105560096284736),(414,596757225156414554533470240937),(418,1144000075715584033),(421,122602459422793),(422,563013732344275035),(423,436899747228819487),(424,1035937877538447412),(425,13826064583),(426,15436677319),(427,15436726471),(429,7121168344774156394517),(430,574468258824028433212132106404),(431,495453140528324681),(432,73751153519556521301123133),(434,153825243944818340661019213899207897399302),(436,68009309341783829925920832),(437,131956832239721),(439,67708000314177845453463604),(440,9408866408819910844468),(441,4280131070491999150116),(449,9003042553245503996105),(450,15053020595190753755202),(452,1679492),(454,4612235521360380002349),(455,1695876),(457,4685981958111276752969),(458,1794180),(459,70126147164368727669645445),(460,74659729681894429093699748),(461,572017632124198943),(462,468425493705203782),(466,1085491218207908000),(467,132504104624305),(472,9003096605238333579428),(473,37783470270965980770877486),(477,20771540473460729793991271328740917277),(478,127006345150639),(480,5922750837791199965689772211765252),(485,38387453479846891496267846),(487,9445818439365111021737),(488,572019280922140745),(492,4482939943200919493154118489407621),(495,633902378359595112902865641542),(497,9445863504498644082848),(500,574473094970082794893888102536),(503,311994441502579288907440308268),(504,508960090515677213),(505,69826371084375),(510,564567459035597412695129981064),(511,6815166954715201037145109479039009),(519,1393940871913751135491817438233121715793543212),(521,8302016732799110881332),(528,563003284903239712),(533,130857387729065),(537,14631469267),(539,572013783632502857),(542,1080989265364328476),(543,50583239688212),(544,66801121486530832663060574),(545,127558852354212),(546,1843368),(547,125359158239381),(548,117110606307506),(550,990910679573102740),(554,139103254085719),(555,8855446083207178076304),(557,6308945990),(560,1135030266232430748),(566,4612109407376003186714),(567,53836269410296945255788731606604759089),(568,9408924972111030239432),(570,534854477731978009061391564837),(571,5111761501465225089229586915729544),(573,77380144799408472895103136),(575,4612172464368527114300),(576,14228807835),(577,563000536660934676),(579,563003285440184340),(581,4949474988140540958171542181544028),(583,1044962122512515238),(585,126457260343401),(589,35667481111223211886567503),(592,628947897750361596845895565510),(595,2150173130585465956269840052797468),(596,563013732344012859),(598,1148545463831855273),(600,572025879736918108),(602,9445818439365111021747),(606,1080990366486569012),(607,42540468498610616544782824195403022480),(608,9408852893622512984224),(609,9445602263833949544608),(610,1004424226965717044),(612,609139043659274608960014450886),(614,9408852910117267865652),(619,9113718510239037694120),(624,572024229798355023),(625,436893149621911583),(627,1108011415368016041),(634,633902378470275652120437309614),(635,572022031244599355),(638,64383048409795002721116253),(639,77380144830929270763659440),(640,1376321),(641,37783285817035493674246214),(643,8892344073304956895284),(644,7969898762334211547188),(646,531478088182808607),(651,53332153090079),(653,6308946002),(661,37783101295547712356819004),(662,131956697530473),(664,1153027620231053373),(666,12953575596),(671,69825498636373),(673,4169459615997977436233),(675,76775681952659249403863214),(676,77078060986019097074999465),(677,436899197472735261),(679,77380144830940816575373488),(680,4169401060405856100425),(681,98967321575476),(682,54406975107954825847275549),(685,1062977070777794724),(688,1071984270166614182),(690,35667407328750516205969490),(695,8855513643798457016494),(702,9408924972660920205478),(707,1080973873812152372),(710,9076834016644946051240),(720,116560312991796),(733,138554573168781),(735,1013427027099844741),(736,1013429225250422836),(737,1008927826593087540),(740,4888578234171637561527593620373533),(741,38387933203293494263472198),(742,5172569109242750860736733826064436),(743,127006345150633),(748,563013732343963701),(751,1013427027637182597),(752,68726255427661),(756,4169450606598088564753),(757,9335065917328211648672),(766,73752924623204367514050724),(767,896281203341713490),(769,1135039063399170220),(770,1135037413527748780),(775,38387896309805347112812623),(776,454910297112125460),(779,1031445275242733716),(780,13503584177088541343790),(792,1080995317645164718),(794,1144045712428351662),(800,981897982156275784),(805,103912372674652),(810,4612194981816908292169),(813,66498779238544706290983045),(822,1081430),(823,9445872508950931742894),(855,4058752127208774099017),(856,125357748715625),(877,572022030170824763),(884,972894631594852533),(892,563003285574426644),(894,105015844151468),(895,131955690741872),(900,125355600715806),(901,4685981958661636603942),(902,4612235521360380043309),(909,9408947495606255362220),(913,1153061708313116862),(930,1787965337157812228),(931,633899657538392573543294845096),(933,4280131071041755308100),(934,75564874335436931207626906),(936,7121298999746992775313),(937,972870438983205009),(938,9408852893623049855136),(940,309520072839564499570345607236),(941,99517480599709),(943,262474421489161483201370275844),(944,12483657775),(946,981897982156111924),(947,126459139391593),(948,563000536661114948),(949,3350823),(952,1783483730447679532),(953,1819512527466643500),(954,277332120402588641210264829996),(956,1085493418036633764),(957,14352044320389790793794),(958,14499618272979467206722),(962,1031430429688086685),(966,14315123807345938309124),(967,140204712902849),(968,3252549),(970,3252551),(971,1148545463832322223),(972,8412706195644597207197),(973,14942340130748496445506),(974,14610298737421724516418),(975,1153027620096778400),(976,3318097),(977,1148557008569901247),(978,37783433390990833404936269),(979,14905541226988472623148),(980,1081451),(981,139104395731089),(983,1148549312122781895),(985,15301902436),(986,13422854216),(987,1148544911525978281),(990,14228160596),(991,563017029469773901),(992,12885983296),(993,16912515196),(994,16107208816),(995,15436120166),(1001,9664757776),(1006,1112516666678870180),(1008,16980025501),(1010,9298059812248247607377),(1013,1148557009375518910),(1024,1040457419346706568),(1029,12147925076),(1030,1035951070872674400),(1033,17047388292),(1040,2535563671855448907461402672087084),(1045,8892362091552025682056),(1046,9408924968811891458255),(1047,60480052568102),(1048,1148550411634622633),(1049,15033466976),(1050,869291495843684413),(1051,8449622216635707965641),(1054,1085493419378811013),(1055,8117540287063797440645),(1056,140204713033921),(1057,1144040760464621673),(1058,990898033041580186),(1059,15369412741),(1064,12080676916),(1065,116561118134325),(1066,4685981954811332124701),(1070,126459139653737),(1086,9408924972660920434886),(1090,1153027619291512989),(1110,1144040764491153513),(1112,4645206653715735568190285802274876),(1114,1157565304919687264),(1115,1035953270701236276),(1117,4612194980715517452305),(1119,563017031214735420),(1121,954832946366963796),(1128,9445881489759290073248),(1137,9408924972108949561510),(1145,9408884439711766380710),(1163,1139534413736353968),(1168,572022030170808351),(1169,69827377872990),(1170,8892362091551220351172),(1172,1148550411634647238),(1177,37783101295547713161920529),(1178,1044962122311188646),(1179,99517413433477),(1181,572025880072405054),(1182,64877494984789),(1185,140200686117036),(1187,851250156950790173),(1188,77077323026176458423279776),(1189,1098984424098644125),(1190,56631157776457),(1194,8117549265122437005452),(1195,77380661402830222222934182),(1197,436895898468089885),(1199,572025879938170940),(1200,135802303979668),(1201,7969952822025367494789),(1202,9261238419633185661061),(1203,69827377856604),(1205,977380080823631924),(1207,1004367593928802374),(1208,1031441426616492201),(1209,2271904730338006202848682145497134),(1211,572025878662602781),(1213,1148557007965921461),(1214,1148541612990996637),(1215,119303454752840),(1216,508967237945262128),(1217,119303454769224),(1218,977386677893398592),(1219,73753182891143743537709225),(1220,572025880072536158),(1222,977386678698704960),(1224,119303454654494),(1226,990910679573217461),(1227,4280113054993776877613),(1229,1035953273654026336),(1230,572025879736934462),(1231,106113676853276),(1232,81919253839900),(1233,106115355779241),(1234,8560320698774204096645),(1235,9372085527155850346583),(1237,140204712665248),(1238,9445872508951536042172),(1239,139104663273524),(1242,572019281995890736),(1244,262470492037476332793191841836),(1245,9371648620261259255829),(1247,1085495069049110703),(1252,134153036538004),(1253,572007736318550042),(1254,105015844151461),(1257,139100368904340),(1258,8560104494653659848837),(1259,1031423832416747653),(1260,810736450055700532),(1261,954851638131720256),(1262,88517129191488),(1264,88521222914112),(1269,9408969986663605567636),(1270,8892375589154083643556),(1271,9371594577066536214561),(1272,9445818439365110866080),(1273,1148555359906676908),(1274,972883634532098184),(1275,1081374),(1277,17046732926),(1278,1153060605781213341),(1279,572025878662783005),(1280,563017031214342189),(1281,995364245313847356),(1282,869298093920936096),(1283,972865490979455109),(1284,8523251537251001966679),(1285,9445881522749001547998),(1287,4612194982366663966756),(1288,623995533130310267332200071364),(1291,139100905971886),(1292,1098977826827509908),(1293,11990861078954968186946),(1294,309520072839564499570345345060),(1295,17114325164),(1296,1148550409084018848),(1297,9408979020804318355649),(1298,572019281592836113),(1299,9224471042172615540923),(1300,1148555359906676926),(1301,563003285440069692),(1302,9408852893623519715476),(1303,68727664771132),(1304,77078319244940828349309135),(1307,9445818464106941382829),(1308,633901471333153050184327495884),(1309,140204578291884),(1310,4612235521361185349677),(1314,508960090515800137),(1315,972894628238917765),(1317,4612235521359776161861),(1318,134153036538020),(1321,1099004215777730733),(1322,4169432588350818664516),(1324,15369674949),(1326,7084401004151520624668),(1327,563013731270418492),(1328,563000536661000252),(1329,9445746396616023728321),(1331,9076901597031260020934),(1332,1040422781911285847),(1333,900782054391332945),(1334,436900846605959197),(1336,122602056810528),(1339,8560320698775009263749),(1340,572025877991792671),(1341,1026943871617933408),(1342,563017031214735452),(1345,1040437078246555688),(1347,64877495017559),(1348,463926292795432998),(1349,4868332964281059952614886513688712),(1351,9445881489759759859872),(1352,436900846605951005),(1354,53199193175658590463164552),(1355,936835043887792261),(1357,1013420428419661972),(1358,6678284360167790911561),(1359,7084252354570109820981),(1360,106115557138606),(1361,1153061708783009985),(1362,1153027620231053457),(1363,1148550411634352305),(1364,4686036009552672440351),(1365,1376309),(1366,9445818464106941358256),(1367,13825794191),(1368,123159597719648),(1371,572013783363952671),(1372,4353927054535982473286),(1373,495453140528324678),(1374,139104395731104),(1376,77380144857964065217847501),(1378,572024230469492830),(1379,508960090515644448),(1380,74355948470745069173530697),(1385,869298644079460476),(1386,139101174472878),(1388,70126147119322282880966792),(1389,4353927054535982620710),(1392,9003038032051945513128),(1393,1026919682362122292),(1394,1153061709319479477),(1395,1080962877890568244),(1396,314470321470415540720478142508),(1397,4353900032387120152614),(1398,972877036052947077),(1399,9408947495607329104049),(1400,1071984270167023791),(1403,9002983985007522218117),(1404,1148550409084117152),(1405,1153027619291398301),(1406,1153054008711315613),(1408,126455716839591),(1409,9076834016644946075816),(1410,972888031169323141),(1412,1085478024068276390),(1414,436896997979717663),(1416,14161526950),(1417,7859218307238809895077),(1418,73752444949306707704856724),(1419,73752444949314401467441285),(1420,1144039660952993897),(1421,1153054008711544992),(1422,1112507869511811205),(1424,8855301925678172479529),(1425,69827377725500),(1426,4353900032387388612646),(1427,121504558719036),(1430,69827377741886),(1431,572025877991768095),(1432,140200686010534),(1433,7821991501036213928009),(1435,77380661420846272550281435),(1436,103366240018453),(1437,562997787881611284),(1438,562996688168656916),(1439,16913170549),(1440,56630687973449),(1442,122604070346814),(1443,572025879736934494),(1445,8892344050210917433480),(1446,5192925804921273132636621099106478),(1449,1080989269927731296),(1451,140202833617053),(1452,9445746396616225054880),(1453,508966136420106257),(1454,9261364533069014925476),(1456,125355601207437),(1458,131956697014313),(1459,563003286043746333),(1462,8855301951524280041616),(1464,572010485164728352),(1467,15302557813),(1468,8486403092793753395252),(1469,990909029500223540),(1470,119990241451739539671891972),(1471,8412706206641055768744),(1472,8855473082259450224692),(1475,1044953874295750788),(1476,1098994319703179412),(1477,1098977826223325317),(1478,1139510222869659781),(1479,1080989266974941236),(1481,1144039663100477545),(1482,125357748199454),(1483,131956697792617),(1484,1080989269122424916),(1486,810733703222796349),(1487,138553766846531),(1488,959366238379032733),(1489,990910679572709508),(1491,68725651431484),(1492,1026930678283706420),(1493,1148550411634155656),(1495,1148550411634647206),(1496,77380587534779238151790760),(1502,1098981675319574661),(1504,14315051745353585434628),(1505,564567155771003225575670390932),(1506,4612172464368527310884),(1508,1080994217999442085),(1509,9408979020801700782261),(1513,123314603042287727034376258),(1520,1080994217999442092),(1521,4169450606599229276177),(1524,1153061707843117231),(1526,62870636594536924620849285),(1528,62871559003799854209179781),(1532,9482765981703913111733),(1533,563012082607079492),(1535,563003285440167968),(1536,138546250604604),(1537,572025879736918076),(1538,37783101295547713162223652),(1539,959382182841196677),(1543,563013731270271035),(1544,563013731270221853),(1546,9408979022453853921468),(1553,4353900032388327940143),(1556,869298644079050780),(1557,139101174407316),(1558,77380661380308928101482672),(1561,139101174407332),(1562,1153061705292939440),(1565,69826908086366),(1568,9445881516150925017278),(1569,134702322122836),(1570,72846340826363998915141768),(1571,508960090381090833),(1572,1613989),(1573,4612154448320548937801),(1575,631425591586592153365460287678),(1579,572022031244574779),(1580,5111771402567281864138860839272596),(1583,572025879535558743),(1584,2271899778577775274351287710793772),(1586,563003286044188704),(1587,8560325196876273451144),(1588,77078097884011393944461478),(1590,1148557009375109293),(1591,1148550411030372533),(1592,119860593524822),(1595,117110941851805),(1597,563003286043754525),(1599,4612194982366664065072),(1601,77078245480477032680317118),(1602,132504104681649),(1605,7822068058931142991945),(1606,9445602263833278390417),(1612,1130472233732112444),(1617,77078097884011393944461510),(1619,14966915271),(1620,436899747228549151),(1621,9445818464107209556049),(1628,332152148205239737023341769194789487059014),(1629,9408979022453182972082),(1630,972888032578633861),(1640,436899747228942367),(1646,633902378470266619079974944941),(1647,77380144799411771899814089),(1648,122603466055762),(1655,4280153591239049781284),(1656,563003285842878496),(1658,77378373745324965554774164),(1659,9003002018649834406021),(1660,972870438983278725),(1661,108314513285268),(1663,508960090515300369),(1664,436899747228540957),(1665,1013430876733325493),(1666,67),(1668,9408884439714182586569),(1671,9445881521099398504670),(1674,9445881516150522241214),(1677,77380661380308926490812592),(1682,9002984002601856114836),(1685,572025878663061566),(1686,1153061709118423233),(1690,1031445275242733749),(1691,1013427027099943048),(1693,9408852908469007302810),(1694,1153061706366836926),(1695,117110136447109),(1696,4169459613796873543697),(1701,1049465172316979241),(1702,563003284634443793),(1704,72846340934460285912645768),(1707,6161744002556537618502),(1710,117110136520868),(1712,139102516682933),(1713,125906229428372),(1714,125906229469332),(1715,8523301078498788278405),(1716,981901280825409620),(1717,1008923427472842921),(1719,1144046262788145329),(1720,463924093772177439),(1721,17046446175),(1722,127006345150630),(1723,4169401057655868620831),(1724,9408911461862038323398),(1728,127008962560169),(1729,79171347292193),(1730,123160269398222),(1733,77380587633871626241040558),(1734,959377232287137928),(1736,436900845800644625),(1737,1098977826827509893),(1739,69824827367455),(1742,77078245480485827631571026),(1744,1107991623152033961),(1745,4686022498754461417503),(1747,990910679572848788),(1748,9335097462319832539309),(1749,69824827506719),(1750,4612194980715517313041),(1751,64383048409795006278131837),(1753,4021858626415561875526),(1755,139644487041056),(1756,563003286044024861),(1757,508960090515283985),(1758,8560104498502420471974),(1761,1153045212618539184),(1762,9297861628024106696736),(1763,65289853518020809763569696),(1764,1031430430090764457),(1765,85771571437601),(1767,77077544414117043620905126),(1770,4612235521359776063533),(1773,604186074354943536044875022504),(1774,2576128491667288936085707345477676),(1775,1022438075987951764),(1776,53332622811168),(1777,17614238560735380151456110419145769004),(1780,8892402627796626940069),(1781,32038674249289998237229062),(1783,1008926177124515936),(1788,5192923329947888899567644306800796),(1790,17047535735),(1798,120960574890117),(1799,8117526774614708363397),(1800,1026937825176912004),(1801,9003096605238333579460),(1803,508950743257497668),(1804,118761551528117),(1806,9445881518900173848699),(1812,1044934630695026821),(1815,563013732344225877),(1816,9482774977906641600564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c11780ad1535 0x1d945738b8f095e 0xeac0c08401082a 0x149428f858103ae) (w 0x10042c340ad86de 0xeac25587650a0e 0xf5c2154181815a 0x168c42583ab0eca)) (q (w 0xdbe5d4835110de 0xe442e682291105 0xeac24283e506de 0xdbe439818110ea) (w 0xcac35b85411421 0x1724257c581171e 0x75c1d5848507ca 0x1fbc1b7818110ea))) (q (q (w 0x12f228fc0ad0966 0x12cc3f7851f0b92 0x60443a848507ca 0x12f20c0c36f015a) (w 0x6043b28403095e 0x75c1d580ad06de 0x606668880e815b 0x1d94200836f90ea)) (q (w 0x21cc1d5848507ca 0x12bc255836e895f 0xdbe24283e510e6 0x1682257c00110e5) (w 0x16821b7c0ad06de 0xeac3b284b38956 0x7fc207451f815a 0x19c436a86d703fa)))) (q (q (q (w 0x103e2eb8a7d0c8a 0x21ac207842b10ed 0xf5c1df83e510f6 0x147c22284090f9e) (w 0x220443f80ad090a 0xdbe1b7886f03ae 0x21d424283e50301 0x141a1b7c87306de)) (q (w 0xdbe1b780ad0966 0x170a204c7311a1d 0x3f4289436f86de 0x10ae39882a8881f) (w 0x1d920c0c4850301 0x21d429184ab1a7a 0xeac1f282d50302 0x2b4439800110e2))) (q (q (w 0xf5c70e44b390d2 0x12ac5ce87650dea 0x131424285230976 0x21cc00088710756) (w 0x75c440869d015a 0x21d2259c6cd0966 0x21cc1f284b30302 0x12ce25585068303)) (q (w 0x177432181fd1bb9 0x2e0460887cf158a 0x12cc3f7841310fe 0x8a443a84bb0956) (w 0x1b4c5918967036e 0x443881811106 0x2b41b7887910e6 0x21ac0eb88810d3a))))) (q (q (q (q (w 0x2b624283e510f6 0x2a20c0c5f11c25 0x175c2f4436f8f22 0x20dc20b88770f9e) (w 0x104e2c580ad07ca 0x84a20bc53d17f5 0x5c19142138e6e 0xc3200bc4390876)) (q (w 0x1404434432380a2 0x1bc40ab89228873 0x1b4c5968b2304ce 0x12ce0258bec82af) (w 0x12ee29b80ad0a65 0x197c33287310c69 0x109c26a8016898b 0x147e0508b16802f))) (q (q (w 0x2762207c3f7081d 0x148e43481150aaa 0x1d9226cc4d91371 0x69438a44b7896e) (w 0x26e414582cc834b 0x1c5c4c481db0db6 0xa2e3cd87890da6 0xbca092c1530249)) (q (w 0x1a7403a42cd8532 0x14963988c4080eb 0x1c846c581ed1415 0xf9c27141ed8dbe) (w 0x12de25584b687cf 0x28c4416882b09a1 0xdfc1ab83870722 0xed419c44e3882a)))) (q (q (q (w 0x1d2c3084027804e 0x96219cc3170bae 0xed636687270d22 0x155613881bb0df9) (w 0x19ec63445758306 0x10bc1b245878cfe 0x1b0c1214365885a 0x10e2b180428487)) (q (w 0x320a1a6c6a50699 0x29322e1c35307b6 0x15040a285590392 0x72412745c98d72) (w 0x51635c81450ab2 0x5244d2802b13ad 0xe3c25045cd8d72 0x150436785cd0616))) (q (q (w 0x10cc10144a1846a 0x17c41c8824f034e 0x26942ac83530056 0x98a101c6b90292) (w 0x15042e684a10bda 0x204a131c6b9046a 0x12862a082350b9a 0x93c301829f034d)) (q (w 0x15640158335028a 0x5244d282030aba 0x1b3c2bb8af10616 0xae35c82350a82) (w 0x287c2408a170e99 0x98c65d86df0c56 0x1ae411a85411b52 0x31242ac41458056)))))) (q (q (q (q (q (w 0x10cc1c586031422 0x15043678a3b0d32 0x18740a286b9046a 0x5162e484a10056) (w 0x24d418589a506a5 0x15040a281630c5a 0x187c1a9402b8056 0x157453b8308828b)) (q (w 0x17b46d787c28407 0x187421a80051892 0x8d41018149061a 0x155c01585410d72) (w 0x1ae42a082031892 0x52410142638056 0x1ae42a085770616 0x1f1219ac6cf0056))) (q (q (w 0x80c0a480d581aa 0x98c01585410d72 0x211c185402b866a 0x98e00088f48407) (w 0xcd601585a90a01 0x294a136c1bd04d9 0x10ce35c85351542 0x169411a80bf01a9)) (q (w 0xa8c13644818056 0x3545de82971542 0x169435c82350d9e 0x2262136c2030056) (w 0xcec445429784c2 0xac2c084810677 0x29406a402b84da 0xae19a802a814b)))) (q (q (q (w 0x206a100c2011641 0x96a136c7db01f6 0x29642ab425b943e 0x123423643358d6e) (w 0x2841c7446d8852 0x1adc19581808903 0x4ce13381328303 0x90468781df1475)) (q (w 0x14442448de283bf 0x7b2250cde10a1e 0xe7c6d941ed8e56 0x116a288c39d12ce) (w 0x76c4c445c99bba 0x1cb408445cd81c6 0xb5e39982d68213 0xe0a0c7c73b031d))) (q (q (w 0x1ae400d43838d6e 0xc9e23183268037 0x17620f8c6e503e1 0x16c42a745d18d52) (w 0x10ce16984328a9f 0x6c22e9c6a71c5d 0x34d45bf41b18e6e 0x126e364849a8bb3)) (q (w 0x55205dc6cd0175 0x155427f40a7814e 0x4ce2e2813282ab 0x78a27fc5c70ee9) (w 0x66c19e41e38b62 0x176e0958b7c867b 0x13220dac6b70369 0x14c11744c98d9e))))) (q (q (q (q (w 0x9a62c98268845f 0x36a237c63b08dd 0x30ec14540db8256 0x1f40f080728257) (w 0xa54437407d8102 0x23542c7891a83c3 0x2ea471487b28517 0x16642c08d8102c2)) (q (w 0x211c3e3429583c2 0x163c14a887910ba 0x2b641b8429583c2 0x22021b8c05b0b02) (w 0x1eca2f3c07714f2 0x2ea442e8443027a 0x7860f085990b02 0xa540f0800906a9))) (q (q (w 0x35445c7400984ba 0x5845c38e29005a 0x11a402d85810886 0x207c2c2881c83c3) (w 0x246c2c28910852b 0x29e427188ac86ab 0xdac003829506aa 0x9742c081e1116e)) (q (w 0x1114004846900b6 0x2142003c00100ee 0x3520f0c4bd107a 0x80e4238203038e) (w 0x220c0f083710885 0x1c101880f0bce 0x2412e858108d2 0x36f2003c001088a)))) (q (q (q (w 0x5cc16785351346 0x10cc456400982c2 0x7862c0800905aa 0x18dc2cc8c4906d1) (w 0x94416e88910886 0x5043e042038b02 0xdb45c343558886 0x22244c68033065e)) (q (w 0x224c31b858f06d2 0x1414101835501e2 0x1c22280010b02 0xc2c0058442800f) (w 0x11a454d836b07d2 0x160408c818f00b6 0x704221400b888a 0x9c4203833d034e))) (q (q (w 0x88417d82fd02aa 0x2c42e8b970e76 0x2e22285810232 0xce09d835d0125) (w 0xbf40aa84110a6a 0x46439d822105f6 0x3c600584450b02 0x3c40458541012d)) (q (w 0x25e00584450b02 0x63c02d846908ed 0x1114003800b012e 0x42c08077086a) (w 0x21942cf892a800f 0x24ac2c5891a8017 0x1cbc3728b36812f 0x5562b2898881e3))))))) (q (q (q (q (q (q (w 0x80e488859b10c9 0x1a3451d81dd0af1 0x163c3ff41dd8d96 0x1674412433d8fea) (w 0x3406a4355902a 0xda6015886e86bb 0xda42d1802b1095 0xdb603b88dc86d3)) (q (w 0x22321b8c53504b1 0x13fa1f4c88b000e 0x2ba40ed8639078a 0x104659689230a16) (w 0x11de3988943079d 0x237a271c09f048d 0x159647780770006 0x248a2f3c25d1125))) (q (q (w 0x248a1e3c3c70792 0x36321e1c3c50786 0x2c321e2c0570146 0x31922f4c3fb01fa) (w 0x1c47b45ed89ba 0x1d4a2f9c46511ce 0x268c0c245f9822e 0x24122fdc13f1b92)) (q (w 0x180649780070a7e 0x25a308c10d15f9 0x1604221828b13da 0x25c09c87c2812f) (w 0x12b4168891a812f 0x241441384df012e 0x18040008581000e 0x116426f8826812f)))) (q (q (q (w 0x164448d8929067e 0x25c432800b0406 0x109c36180010c02 0x8aa005c007120a) (w 0xbdc0dd84bf07c6 0x1f0a04bc2d505f6 0x2c62181bb9716 0x112434b8dc68407)) (q (w 0x2dc41384df01e6 0x464482800b11ce 0x239c4b187c285a3 0x16ac1ab43e38016) (w 0x2c4c220844c897f 0xa8c1f18697049a 0x209c26f80b505a2 0x239c6218203016e))) (q (q (w 0x80e08c89050016 0x117421280b11329 0x137c36182030fca 0x2dc08a8905104e) (w 0x2c47380f30232 0x8d457b87c28407 0xb46101800b1886 0xf8e28f869715ed)) (q (w 0xef44138d711235 0x28641258ad30a6a 0x23540058c43046a 0xb4616885f3120a) (w 0xb442338cbd0f85 0x80e00588e70406 0x30b2168c5011135 0x12ac68144418e62))))) (q (q (q (q (w 0x80c168451f8862 0x1aec05181bb11ee 0x239c00588f68377 0x36da0ddc1bb0407) (w 0xaac66e42d181e6 0x7de0b081f68557 0x17ce437805110a1 0x55a300c09d0181)) (q (w 0x1d230dc50f01f2 0x55a30fc5e3132e 0x272c2878b23019a 0x1732066c4dd0912) (w 0x3e428945cd89ba 0x158c1ac83508c43 0x11ec26684ba8c4f 0x28dc0ef44cd8e5e))) (q (q (w 0x187407887230a0e 0x17cc41541df8e5e 0x1c43945f390e2 0xd4445b86270be6) (w 0x16040ef835190f2 0x1c745ce8c9883bf 0x188c08789d9090a 0x170439784cd105a)) (q (w 0x17ce43a88810d3a 0x1322313c72f19bd 0xd9c29d8879067e 0x5b40b7854d06e6) (w 0xfd431f86450c0e 0x165c31b854510de 0x59c22288750d3e 0x14243f7416f8bae)))) (q (q (q (w 0x8145e287cf093a 0xd644b585d702da 0x59c222887502de 0x46c060416d8b2e) (w 0x2f8c3e782ef022a 0x165c438896b02da 0x21a40b3844510ea 0x5bc1ac85d704c2)) (q (w 0x22020b6c597095e 0x5b60b6816f83ae 0x1d921b9c77b1781 0x1a3c27d85a1064e) (w 0x7c4551871f0e46 0xc9e16a86cd0e66 0x13261c383910995 0x359a284c6a50e19))) (q (q (w 0x4cc37a453b8272 0x4ce369869d12ce 0x21d21d8c6b70761 0x2b8c2d04597808a) (w 0x3f42f6462f82ce 0x21cc44187cf101e 0x15c039807e8c67 0x18cc20c8115044a)) (q (w 0x165c36780e7137e 0x1504130886910e2 0x75c440862f0b4e 0x1cc57385a080e7) (w 0xda42d0407382ce 0x1ce0b3862f00e6 0x116c62f834909fd 0xb2c21787710e8a)))))) (q (q (q (q (q (w 0x5b4596851b0592 0x1374435887b10ee 0x114c242861a81cf 0x137443d851b084a) (w 0x21cc35b83370d3a 0xd2605081d71102 0x178c09486770a99 0x21dc57180e70a36)) (q (w 0x2144008880f0692 0x13740b3856305be 0x1a74441859710e6 0x1ce03981d71102) (w 0x1cc4348169101d 0x21cc0eb88810da6 0xaf407140739106 0x58443984dd1412))) (q (q (w 0x5bc44180731096 0x39e53c886881c7 0x13c050880f1a6e 0x75c2d0888110a2) (w 0x220c071887510e6 0x39a071c0731096 0x13c407888103ee 0x220c428887303ae)) (q (w 0x1cc42580e30b02 0x16a409d844280e7 0x2202071c5a9095a 0x85c3e781d71b5a) (w 0x2eac0c1887f03e6 0x1cc071887702c2 0x38c027885081c7 0x4e442840e390de)))) (q (q (q (w 0x329c39340e381c6 0x8e40d38dcf0c56 0x287c2e786910d2a 0x58403986cf01c6) (w 0x12b429d885081c7 0x58403980e30b5e 0x38c130884a81c7 0x10944b7872681cf)) (q (w 0x148c3f741298d1e 0x220403982730552 0x16ac437886903ae 0x21a439880bb15de) (w 0x5b443f861d01ce 0x38c42580730d9e 0x5a639981f081cf 0x1adc52c85fd0ec9))) (q (q (w 0x1cbc560876482df 0x289a1a4c61d01e2 0x2842221c1a71476 0xcac0da8557076e) (w 0x2b9c2d086b708ce 0x60422141b583ae 0x169c3cb85410d6e 0x5c36887be8303)) (q (w 0x116426984db0e4e 0x6044388427092a 0xd2419f88750252 0x34240da861d1252) (w 0x1b3c43d83590b4e 0x21cc36180e300e6 0x15040eb88810d3a 0x156200bc0e710ee))))) (q (q (q (q (w 0xf4c51d85f11bd2 0x24a423881630b86 0x15043678baf0b4a 0xfc1b2845e8253) (w 0xe1c1df8a110622 0x21ec6bc833f06a6 0x1504425807310d6 0x38c1b485a10d6e)) (q (w 0x21bc36181d710fe 0xf6c1da403f90e6 0x1adc094803f0ae6 0x21dc07183690b42) (w 0xd4c039801701ce 0x51c0b7403f802e 0x6063728a3b02df 0x5bc22184251b39))) (q (q (w 0x21440c086b710e6 0x1b3c01f857f02c6 0x38c00b83690b42 0x1cc07388770a82) (w 0x10c4239845282df 0xcdc0c0872702de 0x1adc03988510142 0x38c00b83690b42)) (q (w 0x1b3c01f857f02c6 0x5be07388770a82 0x1f3c07c8a970fdd 0x203c43a8d91158e) (w 0x134c1ea83e109f6 0x51c242848a8303 0x1a3c3688a3b08a6 0x1a7419b81810e4e)))) (q (q (q (w 0x5bc24088510d6e 0x21fc01f857f02c6 0x220403986cf0252 0x1adc437854103ae) (w 0x38c00b83690b42 0x21d201fc0e710ee 0x18fc1cb83f50b82 0x1adc2ab85d5076e)) (q (w 0x15c46ba4129866e 0x1a5c21887650252 0x187443f86070a82 0x21dc1b485a110de) (w 0x18a442880e301ce 0x4a600b8073007e 0x157c43a85d50a85 0x110c22881470b82))) (q (q (w 0x214405083370252 0x181c315861d10fe 0xda42d086b7007e 0x21dc2a0801710de) (w 0x5e071807301ce 0x38c00b82d50871 0x12541a7401780e6 0x75c003800b10ea)) (q (w 0x203a01fc80f10e6 0x75c440887314f2 0x3834242834e80e7 0x203c26f894d10de) (w 0x21cc00b887910a2 0x38e43a803f10e2 0x39e4d784b903d9 0x105a094cb7910e5)))))))) (q (q (q (q (q (q (q (w 0x25c41bc88770622 0x71c02d887f0826 0x119443c833f16f2 0xdcc252827482c7) (w 0x70c00c87ef173a 0x2fec2eb831119de 0x13bc27488770a7a 0xd64209880f12e2)) (q (w 0x140443c886b10f6 0x1a7400b887f10e6 0x38c26980e71102 0x21c403988830d9a) (w 0x46c2fc416f807e 0x280a08dc4650a02 0xecc0e1844b173a 0x21dc30683110d6e))) (q (q (w 0x35041b18645033e 0x21bc1fc82071176 0x21ac43f84bd02de 0x58c232869d10f2) (w 0x39c440850110e6 0x1cc44186cd09a6 0x38c08d87cf002e 0x113208dc03f10e2)) (q (w 0xd8c69d831101b2 0x14bc43783e50a0e 0xc6425b819d0c4e 0x1cbc0ef85f3099a) (w 0x119443981630236 0x220428280170a02 0x1b3407184d301ce 0xfc43880731106)))) (q (q (q (w 0x14040b1845a80e7 0x1cc43981d71102 0xfc438801701c6 0x21e4360845e80e7) (w 0x5c0398873084a 0xcb4056837881b3 0x2de419188511c1a 0x21cc00b80d9067e)) (q (w 0xfc438846500e6 0x21e4360850c807f 0x1cc4398425002e 0xfe407803f10ea) (w 0x1264285839f0de1 0x25ac177808880e7 0x143c07980fd01f2 0x2534437408989be))) (q (q (w 0x121424a887116f6 0x75c440801710f2 0xfd47188882815b 0x21a400b887905d2) (w 0x12cc42840d9807e 0x164425e884b0442 0x84406c80890002 0x3f407c87cf0fde)) (q (w 0x142c28783e501e6 0x21a400b8879015a 0x22643984df007e 0x203a056cb7908b5) (w 0x5c1a840898112 0x38e069888281b3 0xfc43480170d9a 0x39e044887510e6))))) (q (q (q (q (w 0x2cbc30f82c90b91 0x14f435781d91896 0x255a08dc69d1512 0x46c441816385aa) (w 0x1abc544860702a6 0x21bc5bc88770a7a 0x21ac43d85b70b66 0x86c440801710f2)) (q (w 0x203c07380d90e76 0xfc434808910ea 0x1c6c3398ce081b3 0x19942ea81c90de6) (w 0x7c461a850704fe 0x88406c80d31106 0x1a7400b88790d82 0x21a439d821b1102))) (q (q (w 0x22443a80e7007e 0x366044855281a7 0x2cc2069c87301a6 0x181c348856d02a6) (w 0xb543918d2d0252 0x21e436080d3097a 0x39e01f8869002e 0x2e044398b791575)) (q (w 0x5c43c80d3097a 0x134c05688728237 0x2b439980e6815b 0x22443a811b1106) (w 0x2b600b803f10d2 0x1ccc4be8211012d 0x12dc2058948812f 0x1ccc25d84fb0eca)))) (q (q (q (w 0x12f425740e788c6 0xdca08dc01701a6 0x1b4c5c083f30f4a 0x126c2a480191106) (w 0x2fec188844b19de 0x12f434e886b10f6 0x14f4439846306b2 0x22042eb801710f2)) (q (w 0x212c01f88690436 0x2b441b887702da 0x22443a811b10e2 0x38a00cc0d310fe) (w 0x21a46d08631064e 0x5c06984bd007e 0x6434b8873015a 0x21c40448875096e))) (q (q (w 0x6406c86890236 0x21c40448875096e 0x1ccc44140d98236 0x117426984f10a5e) (w 0x118c00c8425101e 0x364200811b10e2 0x21e43608873015a 0x21a40448875002e)) (q (w 0x268c2984019807e 0x34b436886e70dea 0x13c45a3412985aa 0x203c094888302db) (w 0x21cc43f85190a4e 0x1a7400b887901a6 0x22443a821b1102 0x64242803f10d2)))))) (q (q (q (q (q (w 0x6407380e28033 0xfc434808910ea 0x46c43880ad002e 0x111406c839110e6) (w 0x25ca00bc08910ea 0xb9c1404019878e 0xcc01383a9039a 0x8842f8813b0126)) (q (w 0xfac26d850a804f 0x6621680188067 0x18fc32181af00f1 0x20646b98a90807f) (w 0x22607c881880f3 0x24e1098ae11909 0x1ad415389170bd6 0x1ad404940ad8232))) (q (q (w 0xbf2049c221054e 0x2f2c05688eb05a2 0x1cdc153809305ea 0x3664d68bb081a7) (w 0x1cdc06c848501a5 0x29b446c40d3854e 0x3cc6b980d31ad6 0xbd417e87f91796)) (q (w 0x2b404988eb13fa 0x23aa056c2a70e6e 0x34e36988d9032a 0x5a071c8470cd9) (w 0xe9c58140e795f2 0x2a8400b411b85f6 0x5be15380168253 0x31c20c0c3a11495)))) (q (q (q (w 0x14cc29b84ab080e 0x1254614419588f6 0x125c473419f8fee 0x67e0cf849d035f) (w 0x69a0dac00306d9 0xc46341c784ee 0x7362e58ac48393 0xf8a0ebc9eb002d)) (q (w 0x2d635d80b9016a 0xbf20ecc2351ab9 0x19720efc2a70126 0x2dc20f6c6650a8e) (w 0x23920cfc2a5033e 0x91a103c00300ee 0xa9c60a897b1792 0x137c63d892a8427))) (q (q (w 0x201407988f5040e 0x239213bc903021a 0x201437f80f918ca 0xa060288b050182) (w 0xa04233893d11c9 0x137c361892b01aa 0x240c46988f5040e 0x241b5427784ee)) (q (w 0x24aa140c5810a5a 0x9dc4124207840e 0x8be2da822e84ef 0x1c47285df01a9) (w 0xb46469827711ea 0x1812173c4b50e8d 0xa4403a42ef876e 0x1b0c36088ee864f))))) (q (q (q (q (w 0xd4610e826a8693 0xd9647c800711d1 0xdb63fc80070fed 0xe5e63880071ad1) (w 0xe7e27382570bf5 0xe86168818f0889 0xb4c64285f71699 0xe9e1c382cf0a6a)) (q (w 0xea6477800711bd 0x1cec08c846508f5 0x2aa446b43b385a2 0xede15e82d5102a) (w 0x1cec0f88d150c81 0x2c746ed817e83e3 0x23520bfc67b0d0e 0xede361821b076e))) (q (q (w 0x1ed46538a6719ed 0x1944218817f0236 0x14cc320864d0cae 0x10d44bf8a630a72) (w 0x8744f882550a0a 0x1b4c501873b05f6 0x9fc1db81f111ae 0x231c1d981191636)) (q (w 0x235434e82d10e76 0x231a0bfc21b0742 0xe840bf88c5000e 0x231c680881482ff) (w 0x1ed20f8c7f5092e 0x11ac000849319f2 0x8760868435118e 0x1cc20880eb08d9)))) (q (q (q (w 0x139459686db0a1e 0x1a844b381b70da6 0x7c2075c4950d7e 0x231a0dbc8c9043a) (w 0xf0c27f421d8002 0x24ec491850b0596 0xa14147881509ca 0x12543588369145e)) (q (w 0x1cc446b86d30d7e 0x43455e88d515fa 0x6dc2b188c903e2 0x7c6168817f043a) (w 0x16040f8813503ed 0x4d60bf81b7043a 0x116c039801908b9 0x231c6b985cd18be))) (q (q (w 0x1a742b188cf113e 0x1b4c35f817f1192 0xb4455e88d511ae 0x2ea00cc2d10e62) (w 0x2c8c46b41b784e6 0x1fd413f849d036e 0x235400c8afd1636 0x5fc46482d1157a)) (q (w 0x7244bb88d48033 0x7c608687f5102a 0x149446a84d30641 0x7c446b82d50fd6) (w 0x4543ea810d0fea 0x5fc46482d10032 0x231a00cc135118a 0x23240e488d502be))))))) (q (q (q (q (q (q (w 0x231408687f5102a 0x235c4a387f482bf 0x8d457c8c770892 0x235446288c9002e) (w 0x10bc3af41c9957a 0x35cc22d845d03e3 0x233c3da8011118e 0x57c55581c8843b)) (q (w 0x7260bf82d1026a 0x95616a873105f5 0x2c8c24c84890439 0xbcc13f88d70d82) (w 0x23545108221119a 0x17444dc421d957a 0xaf46d1881484e7 0x288446b86d3043a))) (q (q (w 0x57c55e88d50392 0x4d400c88cd0d82 0x660bf88c905a2 0x36209acc77002d) (w 0x36639b80d7054e 0x57e16482cb1371 0x1aec22782310619 0x259c03984108393)) (q (w 0x2c8c1498287019a 0x33624e86d30d3a 0x2c8a10ec14309c5 0x2e1a143cb2d106a) (w 0x2a8409e82f3016e 0x16c0ae818d04a6 0xa4e11085b71612 0x27dc00784951a01)))) (q (q (q (w 0x1fda190c66d0f7a 0x143c1b4c495093a 0x35cc11a84490743 0x30c33043b38e1e) (w 0x301c1778431076f 0x19b407180d30bb2 0x67c24285d881c7 0x6f4071419f96e2)) (q (w 0x964550823504ae 0xb9442380d309ae 0xbc40cf82ed0cda 0x4341d9827f0546) (w 0x1fe2069c23501e6 0x38e152881916ce 0x372c1e283691645 0x9fc15280e3033e))) (q (q (w 0x372a071c70f1ae6 0x14d41d982f3044a 0x112419084e30286 0x23c40ab4143846a) (w 0x16ac1bd833f08b6 0x5340b2840d00a2 0x6740d084cb06e2 0x2d8407082eb08f2)) (q (w 0x33ec33d8247090a 0x1e144a5809b0f32 0x38c22481430196 0x1a746b9829301a6) (w 0x5fc16882df0376 0x1c3c00b82350032 0x236c4cd800080a3 0xbbc0de83b681a7))))) (q (q (q (q (w 0xbc41768aa10862 0x135c6038cbd1b26 0x25fc35d84490bb2 0x211c53d800111b6) (w 0x8d414988eb1066 0x640bf82d100a2 0x2a9c5804051802e 0x236a071c2f5079e)) (q (w 0x316447581438002 0x1a3c23e80af016e 0x2fa40b58aa3101a 0xa9455081930c4a) (w 0x2be46378b3101c6 0x241c36682d5116a 0x31641d04157846a 0x3cc0dd80af016e))) (q (q (w 0x2a8c269868f08fa 0x1cc457c8c6f02d6 0xa8c29a82a5046a 0x59655081e902ba) (w 0x1eec3be85e50331 0x15a42b583c90c32 0x1bd460886710daa 0x37f434e849d04ea)) (q (w 0x210c4978809123a 0x5740b289271182 0x2a8429a81cf077a 0x9fc0ab823502a6) (w 0x20a20b2c2a3054a 0x202424e88f91a02 0xa940b28b31125e 0x2c620abc157046a)))) (q (q (q (w 0x29320b2c43303c2 0x5ae47480050d76 0x1604456839f1085 0x5cc0158b18833f) (w 0x23e20b2c165033e 0x55c0b581650002 0x2cc20b2c2d102fe 0x59416a873101c6)) (q (w 0x5fc168805102ae 0xe9a028c017046a 0xb54206826b0b56 0x38c6b08df881c7) (w 0xbd406e814d0bea 0x24c06c8bbd0362 0xa9c6198c2b03be 0x14439b86b501ae))) (q (q (w 0x5fc1688017046a 0x24e55580518032 0x16dc0f6805b03ed 0x14d464285f50126) (w 0xb3c16887370032 0x115447540d785a6 0x1441e78aaa81b3 0x35e06b82d10e6e)) (q (w 0x2c2206ec1b511d9 0x35c56a809302ba 0x5f200cc2d10032 0xf5c20e40938932) (w 0x38e2eb822c81af 0x25a06bc3af01ad 0x1dc3fc40978226 0xb6c1de41138fee)))))) (q (q (q (q (q (w 0x59616983bc82af 0x28720b5c2d50555 0x3820bec5d70d4a 0x1be4005419f85d6) (w 0x135454341b180ee 0x7b624e86fa83c3 0x7de2eb86a50eb1 0x205a112ca0104e5)) (q (w 0xc52116c0770006 0x11d40be4257932e 0xc92135c5d708fe 0x2e22139c40b0802) (w 0xa4e41f80ab0462 0xa9e44580771119 0xce4507827f1671 0x165418b86ab0a56))) (q (q (w 0xb3e205835c8557 0x1e32169c21f1919 0x1b140aa42e58ef6 0xbbe1968c6682ab) (w 0x2a2152c2a5002d 0x5a054c5d70bba 0x13f400b42f19c32 0xc5e5de8016862b)) (q (w 0x3ae24a80eb1645 0x2d7204dc09b002d 0xabc00b43218cfa 0x4de09b8016855f) (w 0x5a126c24d002d 0x92c00b4339926e 0xa8e15180168497 0x5a051c0a3002d)))) (q (q (q (w 0x91c00b424f849e 0x27e04f8016848f 0x5a055c0ab002d 0x1aec00b433f8d6a) (w 0xe8635c801686bb 0x5a09ec13d002d 0x8ec15d4235846a 0x8de11b80168577)) (q (w 0x5a14fc29f002d 0x52400b413f827e 0xe9e4b280168293 0x5420a7c23b029d) (w 0xac400b41518476 0xebe4e980168563 0x5a1d9c9f5002d 0x297400b43b7949a))) (q (q (w 0xa7614e8016877f 0x5a1e3c6e9002d 0x285c00b43c99432 0xf86572801687b7) (w 0x5c21f1caf7002d 0x2e3400b41718476 0xfce621801687d7 0x5a205cc2b002d)) (q (w 0x272400b440d98da 0x104e5d080168823 0x5a20bcbc3002d 0x34d400b4433997a) (w 0x112e5fc80168873 0x5a226ccf5002d 0x202c00b444f9a06 0x117e4ea801688ab))))) (q (q (q (q (w 0x5a236cdaf002d 0x211400b44719aba 0x11d6603801688e7 0x5a23ccd65002d) (w 0x35ac00b447b9ac6 0x11fe576801688fb 0x5a245ca9d002d 0x383c00b44ab9a7e)) (q (w 0x12be7088016895b 0x5a259c847002d 0x1f8400b42bf857e 0x12de5168016896b) (w 0x5a068c0d1002d 0x64c00b415b82b6 0x12e63c280168327 0x5a25dc7b7002d))) (q (q (w 0x1d5400b4047808e 0x132e4688016897b 0x5a1d2c3a5002d 0x258400b41f583ea) (w 0x13563ad8016899b 0x52a1ccc399002d 0x112400b414b8476 0x78e0f180168893)) (q (w 0x5a11dc23b134d 0x5cc00b44d78bb2 0x6e00d801682e7 0x5a273c66f002d) (w 0xd8400b408f811e 0xa86150801686c3 0x5a0bdc17b002d 0x29400b40098012)))) (q (q (q (w 0x2fe05f8016814b 0x5a015c02b002d 0xf1400b44fd8a3e 0x6ee0dd8016878b) (w 0x5a271c4e3002d 0x76400b44ff9716 0xe7e1cf801683b3 0x5a0efc1df002d)) (q (w 0xa0400b40ad815a 0x87610e80168503 0x5a05ac0b5002d 0x84c00b41c98392) (w 0xa4e14980168427 0x90a00bc2ab002d 0x11a155c3490976 0x16bc00444bb8c96))) (q (q (w 0x12c4476450791de 0xc4a25dc8f50976 0x1e54283853d0c12 0x183c00b879d118e) (w 0x11c47682810bae 0x123424f836d054a 0x23d436984bb0946 0x12f41d282ab06ca)) (q (w 0x80c46c88a711e2 0xaae22281190436 0x183c2e981d30449 0x120a112c6d30bae) (w 0xdb413f84a30122 0x23d439d80391636 0x229c47885e1044a 0x46410d820311b2))))))))) (q (q (q (q (q (q (q (q (w 0x5fa01cc3650486 0xe601c85990b26 0x63c4f880270a69 0x19b2013c4450e76) (w 0x63e2228469045e 0x206427984eb02bd 0x20044778b47133a 0x824336804f0282)) (q (w 0x18dc500818f118e 0x1b4c22288a711e2 0x23b410d820306ca 0x236435082ab0072) (w 0x23d42d9802682bf 0x46401c88ed02be 0xaea013c2ab088a 0x1e7c17d817105c6))) (q (q (w 0x130416a86cd1442 0xaac013873316ae 0x9e22281190436 0x65415e8b4511f1) (w 0x46423282fb1442 0x1cec01384450442 0x23e201cc21b11ee 0xe447a415f9646)) (q (w 0x5c608c83a48073 0x119405081230889 0x23ac16f89dd004e 0x100416741238cda) (w 0x26e418e81f6831f 0x6562eb85d31042 0x8ca0fbc1f502e5 0xb4444c420988ca)))) (q (q (q (w 0x8be242895e844b 0x222a119cc4700a1 0x353411982ab84c2 0x39a119c3690fee) (w 0x1dc00542cf822a 0x67e0cf80e88017 0x2d620b5c72d02d5 0xb8e1c3839109a2)) (q (w 0x10d424a802711d5 0xcc416b8c708627 0xb5e05184fd08ca 0xa940b78a590541) (w 0xa86051812905ae 0xbe469280bf0619 0xa8605186b70542 0x23d41fa80890a25))) (q (q (w 0x231c6a687d9059e 0x23ac24e82a108ce 0x5bc16b87f911ee 0x1adc2088129054a) (w 0x35343fc40898146 0xa86446810d13ba 0xb3e05186b70821 0x121424e844f11d5)) (q (w 0x1fe413f808902be 0x2260b788f7054a 0x22434b80bf0cd9 0x1f62044c88d059e) (w 0x3cc08a851307ee 0xe2c20e807c817f 0x26403089550722 0x12cc33640998216))))) (q (q (q (q (w 0xb3e535851282bf 0x22216bc7010c05 0x26c06042f980de 0x1f643fc8057063b) (w 0x3fc07d80f71306 0x371202bc8c701e6 0x1fac26980f3021a 0x48c3988525036e)) (q (w 0x97c42b41b785aa 0x29c409143318b6e 0x1b941a88c708717 0x346c1c58d2d0632) (w 0x127446380510662 0xbb402088f70542 0x23d436681230e62 0x1f6408687f901e6))) (q (q (w 0xb9a020c88d022a 0x6dc02082a1879e 0x23d439882d50d9a 0x288408d4041911a) (w 0xb5436681b70082 0x10647a888d0e62 0x47a08dc29103d9 0x72c017411f813a)) (q (w 0x2aaa0a3c1470abe 0xb5c12741b792e2 0x51c0db81490036 0xe1c240830b0c2e) (w 0xde434986970d6e 0xc8c23383810b62 0xe042d383570656 0xc8c233832b06f2)))) (q (q (q (w 0x51e1d584ce8037 0xdf41d683d30649 0xcac35b85b5130e 0xc8c218869308ce) (w 0x6de55581498036 0x240c48382011369 0x22720e5c85911fa 0x72c289822913de)) (q (w 0xf9400181470972 0x1d0a0e5c2f9090a 0x22400181470972 0x169c0e5871d0a02) (w 0x10141e983d506fa 0xeac192840307ae 0x9cc0a481b70872 0x1a5c21883230036))) (q (q (w 0x119c19586890d1e 0x119c01480d48037 0xdda044c01b0d6e 0x97444641478616) (w 0x133c02d814a8293 0xc2c1ca830f06fa 0x16c40a383ab082a 0x47c1c180290112)) (q (w 0x1adc233801b078e 0xccc2ad401b8656 0x22634e86f08053 0x1c7a08fca1f0e3d) (w 0x2ae422c41479286 0x52e26d860b068e 0x124a066c4dd0199 0x34520dbc7670036)))))) (q (q (q (q (q (w 0x139449041cb8e5e 0x80601b8dea83db 0x12a400a860f0329 0x1aac2eb86d3147a) (w 0xcfc0b7824a802b 0x93e09e8246832b 0x369a139c06f1119 0x1c1a16bc1d90146)) (q (w 0x962173c70517c2 0xb146ee42ed8aea 0x26745a387a509ee 0xb163698a3d0c12) (w 0xf0c30984ed0795 0x11e023801c85f3 0xc8e25083e709b1 0x6be1b481af100d))) (q (q (w 0x23e2192c5d10ee5 0x15ea195c8e900ee 0x2ffa198c5790f5e 0x19cc04441038206) (w 0x1dc3ec43338ed2 0x3f43ec43518fae 0x23dc102893286ef 0x28c23e8213003a)) (q (w 0x23b42c9863706ba 0x256c46c420582be 0x1fe43ec83fb040a 0x4644ee810d022a) (w 0x223447c804101e6 0x236409a87f8840b 0x344109c313093a 0x26ac33688f7013e)))) (q (q (q (w 0x57c47680410246 0x12c40284383911a 0x57c47682bf0626 0x23e41028382870f) (w 0x2c8c13f8410840b 0xe1c46c80a306ba 0x84e10982df040a 0x1fe46b98dbb0fb1)) (q (w 0xe0e387810d022a 0x1e446383c511b1 0x1f641c1870f10aa 0x2b447a8819144a) (w 0xb7c102821311ee 0x1e425a87f880f3 0x1e6091821311ee 0x72056c0c306f1))) (q (q (w 0xa941234213831a 0x4fe09f801c8707 0x1421c1c09b0705 0xa8c10e43878b46) (w 0xe2e07589f6843b 0x3cc08a8c8b0a25 0x77e39b81de8757 0xe2e4fd838b0f79)) (q (w 0xbf417b82371399 0x8de08683830972 0xe0e33e86910495 0x237447281af01a1) (w 0x34440e43ad91b6 0x6bc1ac8d01044a 0x45a98b97087a 0x145a1d6c2df075a))))) (q (q (q (q (w 0x12542a688170cee 0x49c06885930bae 0x93c3d940d180f2 0xf1646e80010a5a) (w 0x1e42c980d10285 0x239415f827681a3 0x39c1e280d11206 0x112412384b7021a)) (q (w 0xe8434d81950376 0x11da068c0790496 0x89400e8143826e 0xb7c00082bf0b36) (w 0x3cc654881684ef 0x1e413b88e501ce 0x1ff4680881c84ef 0x6ec03c81af04ee))) (q (q (w 0x40a18a7a84ef 0x1e413b890311b6 0x50c31b83ac8287 0x91c25b807901a2) (w 0xe840ca81bb0892 0x205a068c2350496 0x6ea0a1c8db09be 0xe841d642778816)) (q (w 0x1e411a84110892 0x1aa13bc2770dd6 0x945b083b905a6 0x11340ce847301c2) (w 0x43412382370986 0x8dc068873c846f 0x35213bc40b04ee 0x8d425c42d3849e)))) (q (q (q (w 0x8dc08c8521082e 0xeb601080d4846f 0x91c16982370766 0xeb4060423784ee) (w 0x9dc08c8247075b 0x1f41c880c68767 0x14a40d3822b04fa 0xdc417b82f3140a)) (q (w 0x2e406a821d0a6a 0xe845b082350232 0xe0c26683b30822 0xb4c11b8277048e) (w 0x8761c58832818f 0x34468280b905e2 0x8406381df0376 0xd742084021848e))) (q (q (w 0x8601080c108d6 0x43eb823313b5 0x874127801d0d62 0x112412581bb0742) (w 0x341416f8235032a 0x8408a810d01e6 0x143a010c07901a2 0x18dc02840d1835e)) (q (w 0x5c4063802106b2 0x167c0004021818e 0x1fec07a87da818f 0xeea07acdcb1036) (w 0x1a7424e82750066 0x13b41e18cb88067 0x20341cf899a82e3 0x4a40b280010b02))))))) (q (q (q (q (q (q (w 0x8d4010807911b6 0x21741ac8050832b 0x160414080090c6e 0x23a436681928013) (w 0x11e400480011646 0x5bc0dd827f00f2 0x39c47440098042 0x23940288b230756)) (q (w 0x1fdc09481cf0066 0xda403c827f1a0a 0x84152816f0376 0x406383868067) (w 0xda4004801d0066 0x6ec1528079032a 0x3672004c02102de 0x1436886cd037a))) (q (q (w 0x8d45918ba70dea 0xdbc3ce40338d3a 0x5f40a583f50686 0x135c3ff88050fea) (w 0x121424e84990912 0x9fc6828c010066 0xa8c29a8435054a 0x1e436181d9024e)) (q (w 0x6dc0b781bb0d3a 0x24094816508fa 0x1c20c9c2350042 0x764093827f02fa) (w 0x4a40b2847d036e 0x64c48182350012 0x1c6010816f0376 0x2cc4588846d120d)))) (q (q (q (w 0xa8c29a816f0376 0x49411a80210012 0x76425788fb005a 0x59447e834308fa) (w 0x8d401080090252 0x1e4038863700a2 0x2dc0e4403b8076 0x1ffc174800501ce)) (q (w 0xec0198485093a 0x1e4038863700a2 0x5bc0dd82a504fe 0xa8c29a81d9086a) (w 0x84004812902ca 0x132c0ad4009846a 0x2d469b40338e66 0x2408c83a501aa))) (q (q (w 0xec0b688168077 0x1c010816f0376 0x239447480790012 0x594019803b11be) (w 0x4640038129074a 0x1e401082350012 0x862c880008013 0x2019c58b0001)) (q (w 0x2cf43fd403b856e 0x2404d80870362 0x1e400384270016 0x11a41fe853880e3) (w 0x24038845480f3 0x1c604e82088013 0x39e148849d04e9 0x72092cd910f91))))) (q (q (q (q (w 0x3644466415b8312 0x4a20b6c81f0fbe 0x1a4455582f502ca 0x59655386cb0e3e) (w 0x2ab42208d3d1bdd 0xb5438f86e5154e 0x5be398861d0d96 0x1cc430e82d502c9)) (q (w 0x315a0b2c16f0b5a 0x574176416f84ce 0xfac18b801f07b6 0x7e09e8235067e) (w 0x8d412c815d0539 0x184024807a8313 0x2c0c12c81e713ee 0xabc14e8a1f0312))) (q (q (w 0x20620c9c6cd046a 0x205c14a81958002 0x64c12584490742 0x1fa404d87cb046a) (w 0x3cc08280ff020e 0x6de19b88b08327 0x6741578067033d 0x1fdc00087f8833f)) (q (w 0x3dc0ca8816837b 0x11c426a8581037a 0x66c10b8137031a 0xc7a0c6c055046a) (w 0x20744c888170946 0x12cc23f84ab0376 0x3dc40c89f7003e 0x7e0c986cd01e6)))) (q (q (q (w 0x6563f4808f13ed 0x23e047836d0ff5 0xe3c1118aaf1695 0x6f602a80d51066) (w 0x7c0de84ab011d 0x8d40c68a1f04b2 0x3d200fc1930d9a 0x20c129818906da)) (q (w 0x4f4255804f09c6 0x27da041c6cd046a 0x20e04187d301f6 0x20c08080f70f95) (w 0x1c40b401f803e 0x440b40839032 0x11fc40e84650b12 0x1f2c40c89f70966))) (q (q (w 0x40407b881b103e 0x7c00e819301e6 0x3d6222881a811f 0x3c18481c30f79) (w 0x11fc05a87d68313 0x6364d080c10312 0x1c3ec847f0cd9 0x1cbc0d9418d831a)) (q (w 0x23d430282590b1a 0x19542de8069143e 0x19b446c88ed033e 0x23bc3ec815f00ae) (w 0x11a405986cd046a 0x11941b684b50376 0x7c07a80fb031a 0x15e04780f30326)))))) (q (q (q (q (q (w 0xce446e8a1f1591 0x1c4bf81890966 0xdb436682350752 0x3ec0c6805708ca) (w 0x64c00f808f01ea 0x2a542c6405781e6 0x12450f8b0304b2 0x20cc04d8061033e)) (q (w 0x8d402b87fb0fb6 0x23c07a80fb0d9a 0x7e0798193003e 0x69c28a852104f5) (w 0xeb4012841701c2 0x35426a829d0672 0x3cc11a809b02ae 0x9600f802b0d9a))) (q (q (w 0xe0c064819d023d 0x135414e8b6101c2 0x1b3411a809b02ae 0x1874078872f0056) (w 0x9600f80f3004a 0x19fc185845f09fd 0x58441888e30b5a 0x15c05281f480af)) (q (w 0x9600f802502e6 0x3ec1b684650319 0x15e01280f301ee 0x1f2c40b846508fd) (w 0x20644fb8101000e 0x9402b80f30fd2 0x313c16c82ea804b 0x13245b08d8501c2)))) (q (q (q (w 0x104c26a8383082e 0x26c0ab81f7053a 0x3cc16f8235096a 0x7e012801f0056) (w 0x15e08280ff0fd1 0x15c40d80f70ff5 0x27da00fc01f004a 0x9604f800f01ee)) (q (w 0x11941b680f70105 0x40402487ca80d3 0x1f22047c7e913ee 0x3dc07d800f0092) (w 0x9407980c1011e 0x1c3eb402580d2 0x1c0c440698fb2 0x296259806f011f))) (q (q (w 0x20a047c08f0cd9 0x12405a806901f6 0x12601280cb011e 0x20e0038a79102d) (w 0x255420d839100f9 0x1a424288f500c2 0x3ec2cc848b002a 0x206447688d91306)) (q (w 0x23c1b2808311e2 0x1414682801f0486 0x32c05284b50376 0x3cc02480c108ca) (w 0x27da00ac0250136 0x9b2012c83301fe 0x2cb40dd40499b06 0x23ac06c84f1058e))))) (q (q (q (q (w 0x5400f80ff120e 0x764624846c80d3 0x428d8817084a 0x8b40ca81bb0e12) (w 0x206c40c81051ae6 0x12cc02480691052 0x5400f8235004a 0x1f0c001866c802b)) (q (w 0x1262db801c804b 0x1f0c1ca802504dd 0x1f02012c38f0712 0x10540c7406984ba) (w 0x23e59d800a80fb 0x126a052c35b0011 0xd7414940f58b06 0x3ee632800a81ef))) (q (q (w 0x84207fc01b03c5 0x8d41b841018222 0x5ce2e383ee82bf 0xd8208fc6cd023d) (w 0x1a7c30f41898512 0x63e2e38972831b 0xdca0c9c5c518c1 0x1841ec41958602)) (q (w 0x52e364814a833b 0x9a20cfc6cb0661 0x1b140e641bd8d7e 0x7361a382f88393) (w 0xe0a0efc5dd08dd 0x1a4433e83c9038e 0x78e10a801c838f 0x720f3c2170039)))) (q (q (q (w 0x4e400e41f58432 0x4de09b801c8273 0x720fbc20b0039 0x88400e4209843e) (w 0x8462d9801c8417 0x7210ac5a90039 0x16b400e42178b6a 0x8762d7801c8433)) (q (w 0x7210fc2230039 0x83c00e417582ea 0x15602a801c841f 0x7202cc0590039) (w 0x13c00e405b80b6 0x12e025801c809f 0x7209ec13d0039 0x58400e415d82ba))) (q (q (w 0x4ee09d801c82c3 0x720a0c1410039 0x5dc00e405380a6 0x5e60bc801c82ef) (w 0x720c2c1850039 0x62c00e41838306 0x760c3801c8317 0x53a0a6c1670299)) (q (w 0x1b14162414f82ce 0x5c6361817082cf 0x61e1d0813f0ab9 0x15ea110c20b0315) (w 0x243e0422382c2 0x8b612f822b84c2 0x8ce02480591889 0x69635f86150349)))))))) (q (q (q (q (q (q (w 0x2244444801b1115 0x16c024837c846f 0x84435b855c8487 0x43429a82cc849f) (w 0x3c0ae806904cf 0x20cc3e9813b0206 0x8cc109818b07ca 0x61c02d837b124a)) (q (w 0x16142c787b30f6a 0xc3c18480250b02 0x40e3de80d50616 0x12134c25d026d) (w 0x20cc17481210e62 0x119433687b5083e 0xe3c1c480d508ce 0x2a243364121886a))) (q (q (w 0x484121826d8f6a 0x70413487c1098a 0xc2406a819b038a 0x54c1c7830b0f66) (w 0x4862b1817502f2 0x5441e3846704d9 0xc343d983090242 0x119c1be412182a6)) (q (w 0x4840b087c68383 0x28ec08f41c58276 0x15b400286070e62 0x3c14886c100ea) (w 0x175412e87c104ce 0x19b419a81870686 0x5743e381210b1e 0x35401281c502c2)))) (q (q (q (w 0x5d40a98435061e 0x5dc0bc81c10f6a 0x328a08fc3090616 0xd3c4fb41218d96) (w 0xf1c0a7824282ef 0x19b20a7c01b08ce 0x1ecc2c281798002 0x1f0410581028383)) (q (w 0x19b4000859104ba 0xc34185814f0f7a 0x19b20e2c0d50612 0x7140e0813f0042) (w 0xc34184814f0f7a 0xc3c18581210f8e 0x61c3d9402181aa 0x5e42c085850b22))) (q (q (w 0xc2c09087c70612 0x51a0a7c0d5061e 0x19f42f8864f0c8e 0x156c3ee837b0f82) (w 0x1ecc02d825d0aba 0xc242c085850b22 0xc3c18581210f8e 0x5e40a7802101aa)) (q (w 0xf1c12f82428043 0x35401087bd08ce 0x86185830d0612 0x1a4366873102c5) (w 0xacc544860702a6 0x843da80d50cda 0x1f040bb866c8243 0xc2409083150012))))) (q (q (q (q (w 0x4864198025061a 0xbec0a3c2710575 0x70c08c873b05fa 0x58e13a8024829f) (w 0xbcc07082790191 0x114c242816304fe 0x46c007809d021a 0x154035814f1066)) (q (w 0x9743e0820b0316 0x17542f7830d072a 0x93c2ab811f0276 0xc2406a86b70422) (w 0x9434e86eb061e 0x48443e87c680d7 0x386185830f01aa 0x114c33684850451))) (q (q (w 0x19b208dc3090cf6 0x46c2bb860718be 0x94185830d061e 0x181c159866c8237) (w 0x1d208fc7c70f66 0x17541a685d104ae 0x28e439f820b0cbe 0x14f427081a5023e)) (q (w 0x3c04e811b0f8e 0x3844fd86d31a9a 0x1bac06a87a905fe 0x1ecc2cc80250d3a) (w 0x14141c4841f00d6 0x1f4c1fb8359071e 0x27ec174866c823f 0x1ecc28287c70242)))) (q (q (q (w 0x544109412180d6 0x46c1f2808100ce 0x27fc007809d0216 0x47c4fd821f00aa) (w 0x354090821901c2 0x94282806b0f66 0x1ae2338242801f 0x1a606a820b00d1)) (q (w 0x9416a8b2f13f5 0xbec33689f7057a 0x9743e081190e76 0x1ed4007883300d2) (w 0xc2406a830b00d6 0x8d4224400f84be 0x12140bb883280d3 0xc34228817b08ca))) (q (q (w 0x2405187c10cda 0x3e184800f06ba 0x27ec336810716e1 0x35411980210fa6) (w 0x8618587c10612 0x1ed2035c211030d 0x1ef44198021057e 0x1ecc0128009001e)) (q (w 0x354184830f00d6 0xe541c4800f072e 0xe5c4194021871e 0x3c3de8021092a) (w 0xe3c1ca8389004a 0x1b3c11140218456 0x82c08187c7004b 0x42c0825d0f82)))))) (q (q (q (q (q (w 0x3c3de830f0cda 0x354116830b0042 0x18741858576801f 0x864fd830f01aa) (w 0x82035c15d0531 0x157a010c0d50432 0x1b2c01040e18d6e 0x6541e0402193f6)) (q (w 0x41e12e889a8207 0x56a085c05b0315 0x4e429a411b80b6 0x69a08fc15b1aea) (w 0x62a090c1f5041e 0xcbc032414f82c2 0x119c17740658282 0x16c024837e82c7))) (q (q (w 0x5e60b08b3082ef 0x6fa0bdc3530049 0x61e1938b230922 0x1fd20d2c04f0b7d) (w 0x16fc01181c30bb6 0x24843b8800f0022 0x2bac5a0402389e2 0x7060b08a68837f)) (q (w 0x7020e1c4f104be 0x69400741c589e2 0x7046b9881b034b 0xd544088001102e) (w 0x1c3c12e825f0386 0xa440c341c38c6e 0x1cf4080816c830f 0x61c01187ff11fa)))) (q (q (q (w 0x245468286bf0e1e 0xb2c1e8800111be 0x224c3698a010592 0x13c44668b2d058e) (w 0x159448d86370116 0x2312011c1c3103e 0x248c1c988d50006 0x20520b6c0330c12)) (q (w 0x18240b684f106be 0x60a011c0230b16 0x48c446416d8272 0x2784060418784ba) (w 0x97c04e805b04ba 0x1b940578c588387 0x2e1a10fc67d0d1e 0x88e02d816382c6))) (q (q (w 0x5f2114c13d03b1 0x2d4c47d822b824e 0x36448289030036 0xde42b78a28845b) (w 0x1b4211819b0702 0x87c23083b91b0a 0x3834196802f022a 0xb54558800f0182)) (q (w 0x2414148805b045a 0x1b600487fb01b2 0x5440d38239023d 0x62c0ad81e303ee) (w 0x58a060c21d02c2 0x2d1c481811f8092 0x8b6523800e82a3 0x27e04f813d048d))))) (q (q (q (q (w 0x25fc111c0490445 0x762119c8db1192 0x8e647d825d027e 0x9941b381211955) (w 0x3143038ae90062 0x1b4c54482b30a12 0x175411c80318686 0x1cfc46d828d00ea)) (q (w 0xe143b5870f05be 0xd0c28881cd086e 0x59c48182610466 0x1a7436188ff1156) (w 0x36448285630002 0x17540188192818b 0x31425389671baa 0x10dc28883850ed6))) (q (q (w 0x158c36982330686 0xb7c39f81cd0002 0x22ac0b389030e1e 0x241434e88ff0d86) (w 0x206a018c26101b2 0x59e4a680c589e2 0x16c40d84f102a1 0x158c0b388c912fe)) (q (w 0x364482800111b6 0xc4447800904be 0x241406281548063 0x6c46d842701b2) (w 0x158c4cd858f1192 0x4fc23d40318062 0x5460a0800e818b 0xc447e81c51035)))) (q (q (q (w 0x59e027800e8063 0x244478a791035 0xc412f80d9120a 0x23240b085868063) (w 0x266c2cc8b530b36 0x236c1d0800111f6 0x241c11a80690496 0x23c3fd41938062)) (q (w 0x21c051809b11b6 0x86402a814e811f 0x20bc48187db11fa 0x7540e881fb03f2) (w 0x31447d82e103e6 0x54047819304fe 0x28e130881b0586 0x53e0b082190315))) (w 0x28e447825d0145 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(2,139649050722388),(3,15100207189),(4,1581108),(5,8322211925),(6,119860593524869),(7,132),(10,4362502177),(11,4612194980716322824244),(12,1144053406525947976),(13,15369674953),(14,8560081975006121230376),(15,140192095043617),(16,127002452410408),(17,900789752046477365),(18,1044962122311188520),(19,123709286785110),(20,70126147029229946415054908),(21,15504023604),(24,123153825923159),(25,62129319895125),(26,9445881521099734040775),(28,123708011053142),(29,9371981927318366642261),(30,628947897750361596845895303334),(31,18777576767993061740090821619862536208),(32,140195249438784),(33,20937612818534210775861838628795260994),(34,1843241),(35,125906698272808),(36,132506789158952),(37,79723788017704),(38,65289853509024612403519621),(39,9195003944),(40,106110388863028),(41,110510113595432),(42,9731907624),(43,85768417058849),(44,110510650499112),(45,13490004008),(46,1080922741421121609),(47,123158187999285),(50,5111761501465224981105808101122088),(52,14295728180),(53,869298643139797032),(54,42374010698611497303038455555698720808),(55,704577),(56,15101239453),(57,4612235521360111845453),(58,69827377856572),(59,16979255381),(60,633894217187804427017308602504),(62,123709689569481),(65,8301989666117678456897),(66,88521222651934),(68,68727664902236),(69,131956832010345),(70,1148544910519271590),(71,1008888236590424116),(73,2576175538225075449395465035399212),(74,109964048269365),(75,9408947495056700874909),(76,594278926820349149864434663557),(77,10537312308),(79,103363018915880),(81,1008911876090421295),(82,869283245211688981),(83,69218862224589580804358277),(84,6571810230749138825169523169632326),(85,117107988668468),(86,596752993362621062023832731781),(88,995348850271715360),(90,117107183362100),(93,1148550411701772481),(94,37782326446705681499455508),(95,7121168345324382240841),(96,69823878703372083495608360),(97,1085487370991116421),(98,125904013918248),(99,62128246136873),(102,2576175536713696768897454237450269),(103,123705863176220),(104,9298113862039033856032),(105,8486529217780964393047),(106,1966212),(107,8855513638850856026253),(108,16980377696),(109,292188005336918517022053703684),(110,16980410468),(112,8707894651364685938852),(113,4612194980716792684617),(115,563009333559205917),(117,4686035998007666163743),(118,139650862661685),(119,633902376145346312360340152390),(120,1148550411634614491),(122,508963389520404559),(123,990910679572586548),(125,436900846740611104),(127,9408979020804116783156),(128,140750441652369),(129,218510937856471028699534156627964352636444137264316420),(131,138551351017525),(132,140204712779969),(133,1044945626281066536),(137,139102449270812),(141,1044945625609961512),(143,72846267106949945160171560),(144,132503634845736),(145,12952797270),(146,47153420064164611965050908),(148,106115557081140),(149,21104030026468258290026874974685863966),(150,8560248631284561641617),(153,314474552304838721562902642716),(154,117110941655092),(155,95118829191208),(156,95118829854760),(157,125905692565544),(158,90718635196456),(159,125905154768936),(160,125905155432488),(161,1008922871139590228),(162,1085498917339594951),(163,9298019304593834606645),(164,12885606453),(165,4169432591650964299855),(166,1026915284114505769),(167,1085494515601571880),(168,15369281576),(170,38388006931717495716503634),(171,140203236147375),(172,1324083581899038726),(173,1044926384022028328),(174,11745419304),(175,1107991622749306932),(176,15503515688),(177,8560325196877078798472),(178,9408924972110694588512),(179,1122344),(180,140202833830081),(181,1148557009576534189),(182,6494033127949890265128),(183,572022031244566587),(184,332152148205239739744199671614797137911878),(185,38085258954455229361668140),(186,97317987590184),(187,8892303535410215698472),(188,1148544911525953576),(189,8560329705973794537512),(190,4612194982366663901220),(191,123708011053128),(192,563017031415865413),(193,792724804889280552),(194,1044931881714614312),(195,6443155509),(196,9002812817429047550013),(197,1044931881714384936),(198,4686036001857030864941),(199,277332120254960645426268094510),(200,279808000370424893023302664236),(202,262470492258846274375459053572),(203,4685936913317500559391),(204,1769972931565568044),(206,547233879785268492816664821893),(207,9408884439714182529190),(209,563003284902903825),(210,123709353893928),(211,12483674284),(213,572019281996062765),(214,563007134804353069),(215,1135023664799686749),(216,53332153114644),(217,9445818463007429484711),(218,139103522553943),(219,4645206653714554904503728015835196),(221,16912449588),(222,38388006967747942472499229),(223,35667149065317487515058214),(224,1040401339219894312),(225,7969952817074611683381),(227,138000387440692),(228,4685981958661636603974),(229,1148550411231813822),(233,38387896309805347112812591),(235,9408969986661927780404),(236,14295531572),(238,77078282337941882249027756),(239,802222928558244474498472001585),(240,64877696344151),(241,106114751766568),(242,16443228326),(243,97318390079528),(246,572022030372134943),(247,131957436235919),(248,262474421489161487049996951556),(250,132503030833192),(251,106114751782952),(256,32039153918680209994088487),(257,16913170556),(258,69275004436532),(259,131949717749847),(260,106114751537192),(261,132504104607784),(262,8255103046),(263,132503030849576),(264,132506789388328),(265,1044931881580167208),(266,128108608659496),(267,128108474212392),(268,132506789404712),(269,16980385985),(270,128108608430120),(271,631425591623454111916837052572),(272,8892375584755567099944),(273,8892366590203850727464),(274,131948912115776),(275,1144046260170244201),(276,117106914263080),(277,6087988556406960463932),(278,118761551298696),(279,995365345026801724),(280,990910679572848773),(282,1466420),(283,864746109674258496),(285,9372085527150213128245),(288,77077913376038260135559344),(289,8892303531561723658280),(290,1004364845820747808),(292,864776896872185889),(293,1098981675118002228),(294,1098976176620339252),(296,1035953271506542656),(298,1148550409084076192),(299,10597091255186772397815503801025967503148705071150),(301,1148553157460459686),(305,131948912377941),(307,869291496784101533),(309,534854477731978015660810477628),(313,1572950),(314,68726725247036),(320,1080989267847356468),(323,58337164770965571198763100),(325,1135033563357347945),(330,126459138875422),(331,131954281152553),(332,106115557081245),(333,1080990364875956252),(334,103915527053364),(335,139100906020916),(336,77380329338914499267641532),(337,106115557072948),(339,139102449565760),(340,1153061705292841117),(341,116561118134313),(344,139100905906228),(345,495452590638293065),(346,1035937878343753792),(348,7969898772232433369169),(351,4612140935321771122740),(359,7379206589574202179616),(360,131954348261448),(363,120960776314932),(366,1080989267780247616),(369,633901470742758149637293736092),(370,2150183033198864486649485104529412),(371,633901773896676373164203671724),(372,572013784035156041),(385,508960089374457885),(386,572019281996005463),(387,9372080965826292457557),(389,1630340),(393,869263453801070677),(396,1153061708514443436),(398,972865490979455028),(400,1130533264211607716),(401,170158797698995302372518127502883069100063),(402,122106119953543011462660140),(404,13355376725),(405,139654957006974),(409,563009333223923780),(413,116561118298176),(414,1035937875927834652),(415,16980549684),(418,1144000075715584033),(420,1884279),(421,122602459422793),(422,563009333828001883),(423,436899747228819487),(424,139102449172496),(425,13826064583),(427,15436726471),(430,16443416628),(431,495453140528324681),(434,139653077958782),(437,131956832239721),(443,648571678426931231),(454,4612235521360380002349),(459,1013429777154556108),(460,74659729681894429093560372),(461,572017632124198943),(462,468425493705203782),(464,16443547700),(467,9261238419633185267764),(468,126458938425446),(471,139098758217780),(472,8892393620049025999012),(474,1148548761762906278),(475,134153036398644),(478,127006345150639),(479,7084401000295847854108),(484,1098976177224319028),(493,139100905914420),(495,633902378359595112902865641542),(496,1153061709319479348),(497,9002983983357046595636),(500,123709286776896),(504,508960090515677213),(505,134698496589876),(511,6815166954715201037145109479039009),(516,9408965510005369061569),(518,1148557009375043636),(519,436899746289016849),(521,959364588843016244),(528,563003284903239712),(533,1148550409084076189),(537,972888031169126452),(539,572013783632502857),(543,50583239688212),(544,77077913376038258994585776),(545,77078024051996352979517612),(547,125359158239381),(549,9482765981703913111604),(554,9999908916),(555,8855446083207178076304),(557,6308945990),(560,1135030266232430748),(570,959382182840803380),(579,563003285440184340),(583,1044962122512515238),(598,8117526774614707970100),(601,15369019444),(607,1085495617126998215),(618,95668518756404),(627,9445872508950931685428),(634,633902378470275652120437309614),(641,37783285817035493674246214),(666,12953575596),(671,69825498636373),(677,436899197472735261),(679,9445818459157327061168),(680,4169401060405856100425),(682,12819341489),(685,1062977070777794724),(688,1071984270166614182),(690,16980426854),(702,9408924972660920205478),(733,138554573168781),(737,9408965512752067567806),(744,68726724976693),(749,14647246270964299276292),(755,126456722931765),(756,508960090045538321),(758,4686035998007800537120),(767,896281203341713490),(768,972894628239089800),(775,38387896309805347112812623),(776,140753663172765),(780,13503584177088541343790),(784,436899746758778909),(813,66498779238544706290983045),(822,1081430),(877,572022030170824763),(901,4685981958661636603942),(936,7121298999746992775313),(943,262474421489161483201370275844),(944,12483657775),(949,3350823),(952,1783483730447679532),(956,1085493418036633764),(958,14499618272979467206722),(967,140204712902849),(968,3252549),(973,14942340130748496445506),(974,14610298737421724516418),(976,3318097),(977,1148557008569901247),(979,14905541226988472623148),(981,139104395731089),(986,13422854216),(990,14228160596),(992,12885983296),(995,15436120166),(1054,1085493419378811013),(1056,140204713033921),(1065,116561118134325),(1066,4685981954811332124701),(1070,126459139653737),(1090,1153027619291512989),(1110,1144040764491153513),(1114,1157565304919687264),(1117,4612194980715517452305),(1119,563017031214735420),(1121,954832946366963796),(1145,9408884439711766380710),(1169,69827377872990),(1172,1148550411634647238),(1190,56631157776457),(1211,572025878662602781),(1215,119303454752840),(1216,508967237945262128),(1218,977386677893398592),(1229,1035953273654026336),(1231,106113676853276),(1237,140204712665248),(1244,262470492037476332793191841836),(1245,9371648620261259255829),(1264,88521222914112),(1273,1148555359906676908),(1279,572025878662783005),(1283,972865490979455109),(1293,11990861078954968186946),(1295,17114325164),(1297,9408979020804318355649),(1301,563003285440069692),(1307,9445818464106941382829),(1309,140204578291884),(1314,508960090515800137),(1322,4169432588350818664516),(1327,563013731270418492),(1328,563000536661000252),(1334,436900846605959197),(1342,563017031214735452),(1345,1040437078246555688),(1348,463926292795432998),(1349,4868332964281059952614886513688712),(1351,9445881489759759859872),(1352,436900846605951005),(1359,7084252354570109820981),(1362,1153027620231053457),(1371,572013783363952671),(1373,495453140528324678),(1376,77380144857964065217847501),(1378,572024230469492830),(1379,508960090515644448),(1380,74355948470745069173530697),(1389,4353927054535982620710),(1396,314470321470415540720478142508),(1405,1153027619291398301),(1410,972888031169323141),(1416,14161526950),(1418,73752444949306707704856724),(1426,4353900032387388612646),(1427,121504558719036),(1430,69827377741886),(1432,140200686010534),(1433,7821991501036213928009),(1439,16913170549),(1440,56630687973449),(1443,572025879736934494),(1453,508966136420106257),(1458,131956697014313),(1459,563003286043746333),(1462,8855301951524280041616),(1467,15302557813),(1475,1044953874295750788),(1481,1144039663100477545),(1482,125357748199454),(1484,1080989269122424916),(1487,138553766846531),(1489,990910679572709508),(1495,1148550411634647206),(1513,123314603042287727034376258),(1524,1153061707843117231),(1528,62871559003799854209179781),(1533,563012082607079492),(1537,572025879736918076),(1538,37783101295547713162223652),(1543,563013731270271035),(1553,4353900032388327940143),(1572,1613989),(1573,4612154448320548937801),(1583,572025879535558743),(1587,8560325196876273451144),(1597,563003286043754525),(1599,4612194982366664065072),(1656,563003285842878496),(1663,508960090515300369),(1666,67),(1671,9445881521099398504670),(1677,77380661380308926490812592),(1685,572025878663061566),(1701,1049465172316979241),(1702,563003284634443793),(1704,72846340934460285912645768),(1707,6161744002556537618502),(1719,1144046262788145329),(1720,463924093772177439),(1721,17046446175),(1722,127006345150630),(1723,4169401057655868620831),(1736,436900845800644625),(1739,69824827367455),(1749,69824827506719),(1755,139644487041056),(1756,563003286044024861),(1761,1153045212618539184),(1767,77077544414117043620905126),(1775,1022438075987951764),(1776,53332622811168),(1798,120960574890117),(1803,508950743257497668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x49c0c9c4a30179 0x2963fd80a504fe 0x64e14880910325 0x2423381c300d9) (w 0x70e12f800880db 0x2dc10f41c58146 0x82c38f888505f6 0x181c3068903116a)) (q (w 0xbea0e6c6cd039e 0x221410988db014a 0x16c00d820b0542 0x266c4648903116a) (w 0x23f42c0858f0b16 0x29600482d50d9a 0x16c233811f00d9 0x1b41af88c880db))) (q (q (w 0x29400088db039a 0x36448288fd05aa 0x28c0e78031120e 0x13c0b640a5838a) (w 0x1a5c221800f03c6 0x5e40b086830d2a 0x28c0e280a502db 0x28e0188907039e)) (q (w 0x373c2bc821d0b85 0x68431586910d2a 0x5b40bc81610336 0x97c052c2d50d96) (w 0x5b60048031120e 0x2aec26986070769 0x66e464834308b6 0x66a0d0c34b0769)))) (q (q (q (w 0xc448382d500da 0x236c0e1816d11fa 0x8820cdc1530002 0x162c464890300b6) (w 0x54c0cd85810b1e 0x66e0e1816d11fa 0x84c3fd81270325 0x6c10588db0552)) (q (w 0x162c4cd8903116a 0x241c06c89050b02 0x5b447e80090062 0x236a0c9c1c300b6) (w 0x23240c9800100da 0x70c0b68031120e 0x66c36181be80db 0x23f403683430b1e))) (q (q (w 0x17e02f806d82da 0x54c0b08b2511f9 0xe74607416d8d86 0x1eec0d4877d0332) (w 0xf340d08619143e 0x2d044a68607085a 0x64e34e83431576 0x53c2be804f0615)) (q (w 0x5b40c988fd0432 0x36448288ff1156 0x18dc036888f0146 0x58a051c031120e) (w 0x25fc02d8049029e 0x446d80a31192 0x5460a882128147 0x266c2c788c900b6))))) (q (q (q (q (w 0x58e2c0816111fa 0x16040b181670315 0x12cc06940a38146 0x584007825d0452) (w 0x96a069c06d111e 0xc448381638d9a 0x28c0fa812101a6 0x1b444782610063)) (q (w 0x58410a848e8147 0x17c04780c481a7 0x1b4447826111f6 0x7640c4822a80bf) (w 0x236c12e835d046a 0x240c02f85930002 0x2414036888f0146 0x15540c2405f81b2))) (q (q (w 0x4bc2a6406d84b2 0x57a047c6a90bc6 0x28e151812902ba 0x3660ba81630241) (w 0x222a094c1370309 0x7d4332412f8436 0x2b020afc2110be2 0x28dc0ee416d8b4a)) (q (w 0xbf20bac61d0482 0x3400741858232 0xedc09b8534801b 0x64e10580a305ea) (w 0x66609d85f10761 0x7cc03f80d700f5 0x1ee30381ef1302 0x3a03fc137076d)))) (q (q (q (w 0x233a06bc23507c6 0xac403f405d80ba 0x17c475407f867e 0x1fc02382e68337) (w 0xb3c47a41a187c2 0x205a0d4c001092a 0x231447288d91aee 0xcfc0d041a98352)) (q (w 0x403741a18dbe 0x2cc05780d6837f 0x97406bc3a1018a 0x6d20dfc1bf10ba) (w 0x35c11a8a1f1592 0x25320dac40d0d9a 0x231446f88d90286 0xcea0dfc1bf038b))) (q (q (w 0x6fc44488930b1e 0x73612e83e8837f 0x73e0df800700dd 0xfa20d0c72b0341) (w 0x22fa0e8c1bf039e 0xd0c06b88dd041a 0x68447388df11ca 0x23640df888b04ba)) (q (w 0x95a0eac1d1118a 0x14f42eb860d0a06 0x7761a182b301ea 0x9fc0ee804711b9) (w 0x2cfc47381d50506 0x1b0446c825d0342 0x238445188df11ca 0x22c0e888c51116)))))) (q (q (q (q (q (w 0x9740da41d1837e 0x13bc02141b591b2 0x2534625804389d2 0x1c3c06b88dd0a7a) (w 0x6d4473825d1146 0x23642c78637102e 0x7440e788c511be 0x2a3a0dac1bf07d2)) (q (w 0xaa4156810d03c6 0x43450341bf8e5a 0x1fe424b8620839f 0x59c0078819039e) (w 0x231c47a83f5036a 0x4475808b0002 0x84a0e8c46b0116 0xa4405e812702ce))) (q (q (w 0xaa424a833d0122 0x2c398820b0062 0x18dc02080010b02 0x7140da82df03a2) (w 0x7dc51d83de8063 0x1b3416a82fb03c6 0x163c1a187330232 0x9c00388c5004e)) (q (w 0xc60da80310752 0x5c30388410375 0x11c0a988ed15b6 0x1b3411a80a31662) (w 0x23d447788c70002 0xc41a4808b0002 0xe640c94017836a 0x160442e813f0742)))) (q (q (q (w 0x18dc39880410002 0x6d401882df002e 0x54c54488dc802f 0x8d40518b31008e) (w 0x231446f88d90d9a 0x5e0da8031002e 0x17542ad81410f81 0x125451582750622)) (q (w 0xc411e81b08063 0x223c2c082510406 0xfa419d82a7111a 0x1de2018c85304ba) (w 0x13e41cb854f01b2 0x57c50f83190396 0xcea048c4150e5e 0x43c18e40a380de))) (q (q (w 0x1b40ae829c81b3 0x8d410b813f008e 0x28e00080a280db 0x43e24a8a5f090d) (w 0x11c062827f010e 0x11e447889b04a2 0x1dc2b2858b11e9 0xdac366806c818b)) (q (w 0x2984188802880db 0x1b414d84a3051a 0xdac09f80c50406 0x28c2c08031002e) (w 0x1b62c288ec8053 0x4f426a820f0425 0xc400b805b001e 0x57e01480a30b02))))) (q (q (q (q (w 0x1dc2b280ff00d9 0xa541a7806e80db 0x1b406b899b035e 0xc400b802902be) (w 0xa9c02340298146 0x28c35080310052 0x23d404888ec8053 0x1c1d4858b0b0a)) (q (w 0xa600b80a30052 0x378467880110329 0x239c0a187bd17f6 0x14f40a58015075e) (w 0xd6404d80d711ba 0x23844458031002e 0x237c472858b11b2 0x362023c02911b6))) (q (q (w 0x5c023846900b6 0xc406b40478062 0x1de082854a80db 0x1d8c08180110f79) (w 0x52c18180770f36 0x1b45bb88dd0a7a 0x5c1ac88db020a 0x228c470888b0062)) (q (w 0x237c472858b11b2 0x1b601480470fee 0x3d436a84a50329 0x24609e87bc80ef) (w 0x26e12985550305 0x181c38f851d0e4d 0x26c12c81530ad2 0x115404f843303ae)))) (q (q (q (w 0x237429e80910f7a 0x11a4366823501ae 0xc400b805b00da 0x237c472858b0d82) (w 0x342023c0470052 0x1b646c88db0286 0x1cbc234803502ed 0x71c14f806d082a)) (q (w 0x48422a809f09aa 0x24410987bd041e 0xc402d86cd002a 0x11c02480291116) (w 0x7a40c54029802e 0x1e8c27a871f03ee 0x23aa018c72d0dbe 0x1d82023c8fd0066))) (q (q (w 0x54c100813b02c6 0x17542b485670ab6 0x10a40c080890322 0xa3c18886730cee) (w 0x43c21f8487050a 0x1b635086c1092a 0x62a044c2090ea1 0x82402c808900d6)) (q (w 0x194043806c80b3 0x16c018800f0406 0xb440238d050d9a 0x23bc47883590052) (w 0x1ae00b82170002 0x26ac26980f314d9 0x1b60df878f0226 0x9d4339823f0875))))))) (q (q (q (q (q (q (w 0xc4c53e85d7180a 0x80a043c0010d42 0x1ac476808700da 0xa416880470002) (w 0x319a023c01706b2 0x19619780650166 0xdac062805b0f8e 0xb4402385810b16)) (q (w 0x11e00b83590052 0x11c035c007004d 0x11e01480090052 0x1f5c46c85e9102d) (w 0x5c1ac82d100b2 0xa416a804711b6 0xc4032800e80b3 0xa4366821700b6))) (q (q (w 0x8245f84031802e 0x205c1ba85e90fae 0x16408681cf11b2 0x16c46d835905a2) (w 0xa4023800f002e 0x11740f081f080b3 0x1e3c26983f108b6 0x175c07340658d82)) (q (w 0x236403288e700db 0x4402c87f711c2 0xd6401482d1001e 0xc446e88df002e) (w 0xd5a02cc04711b6 0x11a408c807905c6 0x1b3404b873300b6 0x164097816900fa)))) (q (q (q (w 0xa402382df0062 0xc60148009002e 0x84c62480b70485 0xb5417d804900b6) (w 0x346c1ab820b0e62 0x82c39880170092 0xcea00bc0290062 0x97444488990b3a)) (q (w 0x6e450f88f28053 0x87402d811b0316 0x5c014803182c2 0x11e5418bae8053) (w 0xb640b38121029d 0x8640b085611aea 0x11c44840598c3a 0xcec01888890b32))) (q (q (w 0xa600b802904ba 0x2c4434a816b0885 0x5840bc8be903ca 0x5c101872d05aa) (w 0x38c46340478052 0x160410a800111da 0x1a540b0819e80cb 0x194131407982f2)) (q (w 0xa400b80790b02 0x14c0f1818a80cb 0x158431580210886 0x5e40f28b110d2a) (w 0x19410e82d502c2 0xa400b870f092a 0x160419480248043 0x23ac0bc80010d2a))))) (q (q (q (q (w 0x11c01480170042 0x1b4426984088043 0x80c24a86f10a16 0x197451183e50baa) (w 0x187410c81650882 0x5c010820b0e62 0xa403580290d42 0x175418883328043)) (q (w 0x4fc1d085590aba 0x232012c2150a82 0x11e11a816100fe 0x2e52032c00b04e5) (w 0x23b2035c001069e 0x9403588c7057e 0xc400b8021092a 0x2222012c065002e))) (q (q (w 0xac0188891057e 0x8400b8065004a 0x8d40bc40258336 0x5c010802500cb) (w 0x1c03783e8804b 0x5c0108065004a 0x5c05280288043 0x150410a819e804b)) (q (w 0x94023402982c2 0x7c0d44047802e 0xc40328b991116 0x236c01280170056) (w 0x7e010804711ce 0x1f5c0f380550305 0x4dc01888c51176 0x239c46e888b143e)))) (q (q (q (w 0x58401580651aea 0x9400b82350342 0x7e00f802111ca 0xb6450f81210251) (w 0x86411a81611aea 0x7e00b8025003e 0x98400f402184be 0x31c3878204804b)) (q (w 0xc600f802104c2 0x16445b2802b1231 0x8401888f50002 0x11400f402b803e) (w 0x10bc039875e8063 0x117422d80110ce6 0x11e47087bd03c2 0xac00f80090555))) (q (q (w 0x1cc430840218042 0x226a015c8930ffe 0x984020406585aa 0x40108637003e) (w 0x224c12f805080d7 0x18dc00f85a30b22 0x137c2ff40518042 0x223c44888111252)) (q (w 0x7c2cd85810176 0x18dc02084270d86 0x1ac01280510042 0x2444840218062) (w 0x3c40b6800c8063 0x222a006c61d0e5e 0x7c01080250386 0x860888a8a803f)))))) (q (q (q (q (q (w 0x84a012c141014d 0x14602982170282 0x2a7a029c0a1001d 0x15c124406b8512) (w 0x1e609d821280af 0x1ffa03ec10d05e5 0x50400e407f813a 0x21e18388e8803b)) (q (w 0x2040ae86530441 0x196c030804b0532 0x12e10581110202 0x18657d81e30a69) (w 0x5ea03cc21700f1 0x58401e85790c5a 0x2062a082150d9e 0xf40fb805101a9))) (q (q (w 0x1b3c0b0821d0a82 0x58410a8578807b 0xa3c1c640518a82 0x1b4c62f81ed15d2) (w 0x182c50d408d8d52 0x24632286430152 0x180204bc20b0855 0xe4401040a388ce)) (q (w 0x9e40d380c903d6 0x154104808900ce 0x1cf403082f68043 0x76108801c80c3) (w 0xbc0b083370b71 0x4e403181830426 0x18e0f380550142 0x13423084bf0259)))) (q (q (q (w 0x10642338e0d065a 0x19e2dd80e0809b 0x22608b80550459 0x72c3118a37143d) (w 0x29e1ff850a8143 0x246a028c6cf00a1 0xc3fc40a98aca 0x3bc4a640b3900e)) (q (w 0x12242a840b78686 0x77c0d683248177 0x24417287911846 0xd9c009879d0f36) (w 0x24610d888c8027 0x15a2062c12f11cd 0x23da063c5670402 0x10447c40918122))) (q (q (w 0xd8c1d182748083 0xe6a064c3ed0932 0x24447540d189ca 0x31606288da81ab) (w 0x237206bc0191119 0x2c46240d981a6 0x7c19540e1918e 0x3be00f88e881c7)) (q (w 0xe647580391119 0x3a013c0271119 0x12402d8d51065a 0x109c0aa40f188c6) (w 0xd4a07fc00101eb 0x51c0c24103907a 0x82c39d80711b86 0x43e0ba8d0e820b))))) (q (q (q (q (w 0x446336804f140d 0x43a089c2891805 0x2c9a087c40709f6 0x56c4f0823100d6) (w 0x1f0444d804f045a 0x11940018161034a 0x226208bc21900be 0x17c08b8119834a)) (q (w 0x5840b38220822f 0x45c47283e90432 0x61c02f800704ba 0x48611d8202822f) (w 0x2042094c1a505b9 0x79458a412d834a 0x2bc5b6832d025f 0x8b40c581b90f82))) (q (q (w 0x5840d280890236 0x46e10e805b08ca 0x97431b805f0046 0x48209bc117030e) (w 0x44e0c3870f0226 0x8c090c05b0181 0x4dc46e811307d2 0x61c02f8007022e)) (q (w 0x1640788b928227 0x140b3815a81e3 0x45e10c816100b2 0x176a078c0f10251) (w 0xd042778e170636 0x174431f877102e6 0xfe45ad81fd03fe 0x226c3e888890bae)))) (q (q (q (w 0x22408d8891112a 0x4b423286c3034a 0xc08b811901e2 0x44c00380ef04ba) (w 0x32044c18700be 0x202006c72f021e 0x41444e40298052 0xa410a8199001a)) (q (w 0x17c001813704ba 0x360c380890036 0x1441ee81030f79 0xa46b7810a8103) (w 0x58402883dd0102 0x7c10a854501b2 0x17c0038089001a 0x2841ab400d830e))) (q (q (w 0x1054024872f06fe 0x224a014c05b08ca 0x341d4825d034a 0x492006c18700be) (w 0x267c086811509be 0x22608680a28103 0x142c24280990f81 0x2b1c3e8805700aa)) (q (w 0x20441fa84df0bd2 0x227444480591132 0x158c006825d0a0a 0x45c052806080af) (w 0x3421a8505021a 0x16602b80030ac6 0x2bea050c0a51011 0xa640fb80a50e7a)))))))) (q (q (q (q (q (q (q (w 0x1414086811700b2 0xc21a8563001a 0xd146db405980ae 0x164050849d014a) (w 0x15e2b1800d00ae 0x2bc50f8c49025d 0x62c0ad822d0372 0x16c233889d1506)) (q (w 0x6c02d80c1043a 0x226a02bc25d00ae 0xc02b892f014a 0x29447c405784ba) (w 0x15e12e8057111a 0x15c02cc4dd0381 0x482050c563001a 0x2e411040a38036))) (q (q (w 0xdda052c1610432 0x23d439e8ac70202 0x1fe40868111014a 0x231c40c8d7312ee) (w 0x1c3c2b1800d0a0a 0x974050888d00ae 0x13c33640a58dd6 0x28444682190442)) (q (w 0x39206cc16104ba 0xab43ec80e90042 0x3cc07e809d098e 0x23d442a8ac70166) (w 0x23dc40c8d7301b2 0x158c0068505118e 0x28444680570e1e 0x223405180a504ba)))) (q (q (q (w 0x3b2010c25d0142 0x1640064057803e 0x52401080570ac6 0x80c12e82a680af) (w 0x34c0a280508143 0xf2028cb93044e 0x16c01ec0c10442 0x40b0858100a2)) (q (w 0x8400f88e911f2 0x158c006805900ae 0x7c0b0803c80a3 0xf610e805b0042) (w 0x1fe202cc10d0221 0x35cc23580591522 0x14446c803d1032 0x158c006850500ae))) (q (q (w 0x179c010c021003e 0x224c6b88810807b 0x59c11640518042 0x2534135804280af) (w 0x14f46258d05015e 0x5040db404380ae 0x10c44887c1015e 0x4b402b89e100d6)) (q (w 0x2224028819b08ca 0x843518893056a 0x10e001810704ba 0x121404e8e0d1745) (w 0x137c63d850f0fe2 0x8b407980031136 0x4c403b405188ce 0x2fec0be88bf04ea))))) (q (q (q (q (w 0x1ac44c85d70a7a 0x66c4f08029019e 0x8dc116881100a2 0x225444e889b04a2) (w 0xc21a80211126 0x16c00d846706b2 0x1f7a00dc25d0086 0xa646687ff1a9a)) (q (w 0x1fd440a84df18f5 0x2a940798029016e 0xb5404b873104aa 0x2532014c20b0042) (w 0x6c0d2819b1ae6 0xa446b8021123a 0xa600d81a50336 0x3e448480250ffd))) (q (q (w 0x17a456380db0fbe 0x44010881f09be 0x17401088cd1232 0xed2008c00f02ce) (w 0x134c33b86071aae 0xd0c4a68b411576 0x10e0ce8098804b 0x8240218b670fe9)) (q (w 0x234c26f85e90faa 0xb540d28025102a 0x46008800f02ce 0x39c13f80611011) (w 0x10842ee80c901e6 0xfd40a58a550026 0x235c49683430176 0xa402e8011123a)))) (q (q (q (w 0x10d401083491a0a 0x6c0d2819b0006 0x82c0b381508023 0x442c0885d0116) (w 0x92008c01b0042 0x2a449788d500ca 0x841a480110516 0x4600d82df0006)) (q (w 0x118428983570571 0x3c1968e0d090a 0x66c02d80890042 0x119c02b80f3034a) (w 0x4600d80110006 0x4e26380990cd9 0x10a00dc0110291 0x377c03340258412))) (q (q (w 0xa60a08337005e 0x308c2e8808f0645 0x23b429e8c7f0bae 0x103c0d184850052) (w 0x206401287d901fa 0x14c0d288f11a0a 0xfd431b81670cda 0x162c1a48123118e)) (q (w 0x23bc00d82df0082 0x9637580210022 0xcdc19084d313e5 0x2914031807b0282) (w 0x1f6447685d5017e 0x353403680e7093a 0x19b40d280250ff2 0xfd431b88f902ce)))))) (q (q (q (q (q (w 0xb7c0208123118e 0x8400888ef0036 0x1e3c0798244804b 0x231c01288f71356) (w 0xb7c020812311f2 0xde2012c0110036 0x1182014c35708ae 0x15c08a80290212)) (q (w 0x119c044832d1c1a 0x19b40b38637004a 0x6c16f81a50082 0x46010801111f2) (w 0x4b200dc2e90129 0x66c12e8889156e 0x6e008803d0036 0x31ec3f880510109))) (q (q (w 0x3cc02d825d09ba 0x2262012c46700ae 0x4b42788b47023e 0x66c006805b08ce) (w 0x6c0108011004a 0x7940b8401b84ba 0xa640c7815d0682 0xa1c17984850912)) (q (w 0x1ffc01189190416 0x27fc039808100fe 0x34ac49182bd03b6 0x13743698d050d46) (w 0x1f7a011c021119a 0x137401080551b22 0x22c105881f02a2 0x2334011858110ba)))) (q (q (q (w 0x743da40238042 0x57404688cb0172 0xa1c40a82990912 0x1fd4086807d00ae) (w 0x34ac15e89ff00e6 0xb4410586d31a0a 0xba426e86a3060a 0x47c168401d8046)) (q (w 0x3cc63d87ff060a 0x119c02d808900ae 0x66c26e801d06b2 0x841a4801b034a) (w 0xc083801b8022 0x23542338222803b 0x1374182892b05d2 0x2a400e81a50336))) (q (q (w 0x4401080030036 0x19b4242804a8037 0x1f6447a8209050e 0x20646b98d91168e) (w 0x231c4ff87f9021a 0x8447780110e1e 0x6c12e888d0246 0x2244ff87f8803b)) (q (w 0x2234091801d00b6 0x7600d801104ba 0x4c47a88550ff1 0x36443ec87ab00aa) (w 0x24406a88191ae6 0x1c3c463825d111a 0x7400d88f70022 0x19b40588e0c8027))))) (q (q (q (q (w 0x4546b987d907f6 0x97444680d501ae 0xd64233805701e6 0x6c00e88f70026) (w 0x23a2008c0110e1e 0xa4405e40138076 0x99c09389bb1012 0x82c0ae80790426)) (q (w 0x21c12e889d0442 0x16c2c088ad125a 0x400580330336 0x38c1b2891d0026) (w 0x84008801711d2 0x6e29f88de8027 0x137444580f50675 0x44010801b04ba))) (q (q (w 0x7340cd401d8026 0x440508011003a 0x8400d800c803b 0x11a006c0130022) (w 0x137400880210692 0x3fc00680130d46 0x6e006801309ba 0x1c0068b330025)) (q (w 0x8e008801b0336 0x8c0bf88c30609 0x3400e80130022 0x3600d819b000e) (w 0x137418282e90031 0x80c054800b018a 0x4c00e82df001a 0x360108011002e)))) (q (q (q (w 0x23e468280eb1031 0x5c12e80270336 0x84006801111b2 0x1eac6c883508027) (w 0x6e15388f501ae 0xdc0ac876b17a5 0x1c2c068803f0db2 0x182467f8ac50392)) (q (w 0x20646b981ed0036 0x5c47c83491a0a 0x80c01088ef11e2 0x44006825d01aa) (w 0x162c00c401b8026 0x974153801b0b1e 0x3447780130406 0x97c0108011002e))) (q (q (w 0xacc21b8ae8801b 0x4e00680cc8023 0x5e00680091119 0x92a00cc00d0499) (w 0x34055401b801a 0x86006833e803b 0x8d2011c00d06b9 0x341d34025801a)) (q (w 0xbe00683be8053 0xf6a019c00d0791 0x341f14037801a 0xf600683f28077) (w 0x10ca01fc00d0825 0x342254043801a 0x12e0068474808f 0x12ca028c00d0959))))))) (q (q (q (q (q (q (w 0x342734055801a 0x166006813280af 0x6ea02ec00d03b1 0x341404061801a) (w 0x19600680b480c7 0x1152033c00d0269 0x3407b406b801a 0x26006800880db)) (q (w 0x5203bc00d0279 0x3416b4015801a 0x1a6006806880f3 0x8a203dc00d013d) (w 0x34018407d801a 0xc600f88f8801b 0x222a02ac055001d 0x1dc00c407f8012))) (q (q (w 0x76011801d0103 0x1ef2042c00904e5 0x94035801900ee 0x184010800b0006) (w 0x1240854021810a 0x232c043c15d041e 0x15401282e9007e 0x1e84053850e8113)) (q (w 0x1cc3d380930022 0xb042e38613031a 0x161429e8b2d1246 0x4634e86d309ba) (w 0x542f6808911b9 0x3414008890f0ffa 0x4602a84dd1b72 0x237a044c07d001d)))) (q (q (q (w 0x540e084dd01f6 0x46008808909ba 0x1f4024805b170d 0x419d8889130a) (w 0x154448858505d2 0x540e08892802b 0x8426e80111132 0x7040544011810a)) (q (w 0x2140018060802b 0x4400582ab0043 0x37c036408b810a 0x6cc588406d960a) (w 0x38340288d4b0baa 0x5341de8075005a 0x174019803f04fe 0x164242802500d2))) (q (q (w 0x248c15e81db0fe2 0x22640298b2d0026 0x13746828261112a 0x1bac39f80850022) (w 0x154011870f0116 0x22442cd833a807f 0x4401f826100aa 0xfe019814c8023)) (q (w 0x2442008c0090021 0x52028c05501ba 0x222c1308059860a 0x21426e800b0042) (w 0x365c40e40758022 0x36aa045c0551122 0x26e4095818d0cee 0x300c1a686db00e6))))) (q (q (q (q (w 0x2cb449181db0b8e 0x1b1c5cf85930c1e 0x1a9436986eb09ba 0x22c039c0550bae) (w 0x1d603a8011010a 0x242c03380130ff9 0x1cc02a82df115e 0x8403a8011010a)) (q (w 0x13740e180588027 0x8603a8011010a 0x15446e80630001 0x4c010863700e6) (w 0x17c042801100ea 0x1544764011810a 0x1e4146822e8027 0x3423280710ffa))) (q (q (w 0x1c46e80510d3a 0x4e02a80130022 0x44282806f0071 0xfa403e87c08043) (w 0x204201cc0110012 0x243f840518012 0x15401f801880b3 0x4402280888033)) (q (w 0xdc223801a807f 0xf4030873500ae 0x8200dc0550016 0x6c01bc0110106) (w 0x11a402d8d51010e 0x4402280210092 0x5200dc03f004a 0x38440b84f1032e)))) (q (q (q (w 0x4402280210016 0x2e01f801b006e 0x4400580450071 0x1e40c4822e8017) (w 0x1a7c1038465004a 0x1c47280230026 0x4e00580210022 0x2c00980091131)) (q (w 0x4e03b809a8017 0x223403381bd0ff1 0x2c47888a7004e 0x1bc28280d511da) (w 0x3a00ac0550022 0x94022806b0102 0x540088007007a 0x8646181c08037))) (q (q (w 0x31a013c06900fd 0x182429e81ab02de 0x74c60188e1008a 0x6c46e85d70da6) (w 0x18dc01f8b990d8e 0x5400880070016 0x841d4400b80aa 0x1c022803f0016)) (q (w 0x19b2003c0150022 0x1c0188025003a 0x7c45680008017 0x158c005808901de) (w 0x7a000c00700aa 0x2e003891d0112 0x3c027801300f5 0x9400581611aea)))))) (q (q (q (q (w 0x1402e40018002 0x2e00388e9000b 0xd2007c00701dd 0xe042b9804d008e) (w 0x37c06180ad023a 0x10c70680290862 0x231c12c84670096 0xb40328a1f11ea)) (q (w 0x1a402e80190066 0x94011800900a6 0x1b2008c0010d9a 0x984000401388ce) (w 0x4740268224802b 0x2614444803b0026 0x1a40088003002a 0x14c01180090032))) (q (q (w 0x4012800b001e 0x12005c001008a 0x2b240154005800e 0x9c01782db02ae) (w 0x1b3401280cb00ce 0x162007c055001a 0x14426f800f16ce 0x66c020800300c2)) (q (w 0x1c0058015000a 0xa5a002c00701de 0x11400280010012 0x167c00040058002) (w 0x5f4093805c8017 0x14005802704fe 0x18402a8015001a 0x5407780170006)))) (w 0x2272001c435000e 0x7c003800104c2 0x90006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h44 h60 h64 h75 h76 h81 h91 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1199,Z2042,Z2802⟩,⟨⟨Z405,Z4048,Z405,Z405⟩,Z1503,(R u101 Z2320 101),(R u121 Z2933 121)⟩,⟨⟨Z791,Z4136,Z791,Z791⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2433 u79 79) u107 107),Z3204⟩,⟨Z1031,Z1870,Z2647,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1226,Z2060,Z2839⟩,⟨⟨(R u76 Z500 76),Z4080,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1536,Z2347,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4155,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1734,Z2473,Z3260⟩,⟨(R u85 Z1066 85),(R u37 Z1910 37),Z2666,Z3668⟩⟩,⟨⟨⟨Z154,Z4005,Z154,Z154⟩,(R Z1313 u154 154),Z2150,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4101,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,Z1557,Z2371,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z925,Z1770,(R u121 Z2516 121),(R Z3315 u124 124)⟩,⟨(R u85 Z1107 85),(R u37 Z1959 37),(R Z2699 u124 124),Z3854⟩⟩,⟨⟨⟨Z284,Z4029,Z284,Z284⟩,(R u60 (R u28 Z1412 28) 60),(R (R (R Z2195 u11 11) u44 44) u171 171),Z2909⟩,⟨⟨Z718,Z4118,Z718,Z718⟩,(R (R Z1630 u64 64) u160 160),Z2390,(R u121 Z3137 121)⟩,⟨(R u91 Z971 91),Z1831,Z2593,Z3493⟩,⟨(R u85 Z1158 85),(R u101 Z1999 101),Z2770,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1203,Z2046,Z2811⟩,⟨⟨Z466,Z4067,Z466,Z466⟩,Z1513,Z2332,(R u121 Z2937 121)⟩,⟨⟨(R Z798 u12 12),Z4141,(R Z798 u12 12),(R Z798 u12 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2444,Z3208⟩,⟨(R Z1039 u92 92),(R u101 Z1890 101),Z2651,Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3980 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1230,(R u57 Z2070 57),Z2849⟩,⟨⟨Z504,(R Z4084 u107 107),Z504,Z504⟩,Z1540,Z2353,(R u57 Z2953 57)⟩,⟨⟨Z896,Z4161,Z896,Z896⟩,Z1750,Z2478,Z3292⟩,⟨Z1076,(R u101 Z1932 101),Z2677,Z3694⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4015,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1336 u92 92),Z2162,Z2889⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z4105,(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,Z1569,Z2375,(R u57 Z3013 57)⟩,⟨Z929,Z1783,Z2560,Z3327⟩,⟨(R u85 Z1111 85),(R u37 Z1970 37),(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨Z291,Z4035,Z291,Z291⟩,(R u21 Z1452 21),(R u76 Z2267 76),(R u57 Z2917 57)⟩,⟨⟨Z723,Z4123,Z723,Z723⟩,Z1640,Z2395,Z3155⟩,⟨(R u28 Z991 28),(R (R Z1844 u44 44) u164 164),(R Z2616 u179 179),Z3503⟩,⟨(R u85 Z1168 85),Z2017,Z2777,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3966 u79 79),Z35,Z35⟩,Z1216,Z2051,Z2815⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,Z1519,Z2339,(R u121 Z2941 121)⟩,⟨⟨Z817,Z4146,Z817,Z817⟩,Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3231⟩,⟨(R u21 Z1045 21),(R u101 Z1895 101),(R u60 Z2656 60),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3989,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1245 57),(R u121 Z2096 121),Z2855⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4088,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1544,Z2361,(R u121 Z2977 121)⟩,⟨Z903,Z1755,Z2483,Z3299⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),Z2685,Z3756⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4021,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1340 u92 92),Z2167,Z2901⟩,⟨⟨Z683,Z4109,Z683,Z683⟩,Z1583,Z2380,Z3105⟩,⟨(R Z934 u81 81),Z1797,(R Z2567 u178 178),Z3390⟩,⟨(R u21 Z1130 21),(R Z1983 u167 167),(R u101 (R u85 Z2745 85) 101),Z3903⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4039,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1475 85),(R Z2299 u173 173),(R u57 Z2923 57)⟩,⟨⟨(R (R Z745 u11 11) u143 143),(R Z4127 u107 107),(R (R Z745 u11 11) u143 143),(R (R Z745 u11 11) u143 143)⟩,Z1648,Z2401,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u28 Z1007 28),Z1855,Z2627,Z3521⟩,⟨Z1180,Z2025,Z2792,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3971 u79 79) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1221,Z2056,Z2830⟩,⟨⟨(R u76 Z496 76),Z4075,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1529,Z2343,(R u121 Z2945 121)⟩,⟨⟨(R u76 Z822 76),Z4150,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1727,Z2465,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u60 Z2661 60),Z3661⟩⟩,⟨⟨⟨Z141,(R Z3997 u107 107),Z141,Z141⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2138 u44 44) u170 170),Z2862⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z4094,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,Z1550,Z2367,(R u121 Z2981 121)⟩,⟨Z921,Z1760,Z2487,Z3306⟩,⟨(R u85 Z1103 85),(R u101 Z1940 101),(R Z2694 u124 124),Z3816⟩⟩,⟨⟨⟨Z186,Z4025,Z186,Z186⟩,(R (R u91 Z1389 91) u92 92),(R (R Z2191 u44 44) u171 171),Z2905⟩,⟨⟨Z698,(R Z4114 u107 107),Z698,Z698⟩,(R u91 Z1592 91),Z2386,(R u57 Z3117 57)⟩,⟨(R Z957 u27 27),Z1818,Z2589,Z3420⟩,⟨(R u21 Z1142 21),(R u101 Z1988 101),Z2765,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R Z376 u136 136),Z4043,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z781,(R Z4132 u107 107),Z781,Z781⟩,Z1656,Z2411,(R Z3183 u190 190)⟩,⟨Z1019,Z1866,Z2642,Z3559⟩,⟨Z1190,Z2030,Z2796,(R Z3951 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1200,Z2043,Z2803⟩,⟨⟨(R u1 Z414 1),Z4049,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1504,Z2325,(R u121 Z2934 121)⟩,⟨⟨Z792,Z4137,Z792,Z792⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2434 u79 79) u107 107),Z3205⟩,⟨(R Z1036 u92 92),(R u37 Z1880 37),Z2648,Z3599⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1227,Z2061,Z2840⟩,⟨⟨(R u76 Z501 76),Z4081,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1537,Z2348,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4158,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1735,Z2475,Z3261⟩,⟨(R u85 Z1068 85),(R u37 Z1911 37),(R u60 Z2667 60),Z3670⟩⟩,⟨⟨⟨Z157,Z4006,Z157,Z157⟩,Z1320,Z2152,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z630,Z4102,Z630,Z630⟩,Z1561,Z2372,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z926,Z1773,(R Z2537 u81 81),(R Z3316 u124 124)⟩,⟨(R u85 Z1108 85),(R u37 Z1960 37),Z2700,Z3866⟩⟩,⟨⟨⟨Z285,Z4030,Z285,Z285⟩,(R u28 (R (R Z1415 u12 12) u27 27) 28),Z2260,Z2910⟩,⟨⟨Z719,Z4119,Z719,Z719⟩,Z1634,Z2391,(R u121 Z3138 121)⟩,⟨(R u91 Z980 91),(R (R Z1839 u44 44) u164 164),Z2594,Z3495⟩,⟨(R u85 Z1159 85),(R u101 Z2000 101),Z2771,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3961 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1213,Z2048,Z2812⟩,⟨⟨Z469,Z4068,Z469,Z469⟩,Z1515,Z2333,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z814 76),Z4142,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3209⟩,⟨(R Z1040 u92 92),(R u101 Z1891 101),(R u60 Z2652 60),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1231,(R u57 Z2074 57),Z2850⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,Z1541,Z2356,(R u57 Z2954 57)⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1752,Z2480,Z3293⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),Z2679,Z3742⟩⟩,⟨⟨⟨Z179,Z4017,Z179,Z179⟩,(R Z1337 u92 92),Z2164,Z2893⟩,⟨⟨Z671,Z4106,Z671,Z671⟩,Z1573,Z2376,(R u121 Z3036 121)⟩,⟨(R Z930 u81 81),Z1785,(R Z2562 u178 178),Z3328⟩,⟨(R u85 Z1112 85),(R u37 Z1971 37),(R u37 (R u21 Z2720 21) 37),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4036,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1456 21),(R (R Z2270 u107 107) u124 124),(R u57 Z2919 57)⟩,⟨⟨Z727,(R Z4124 u107 107),Z727,Z727⟩,Z1641,Z2398,Z3158⟩,⟨(R u28 Z994 28),Z1845,(R Z2618 u179 179),Z3506⟩,⟨(R u85 Z1169 85),Z2019,Z2778,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3968 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1217,Z2052,Z2823⟩,⟨⟨Z479,Z4072,Z479,Z479⟩,Z1520,Z2340,(R u121 Z2942 121)⟩,⟨⟨Z819,Z4147,Z819,Z819⟩,Z1723,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u21 Z1048 21),(R u101 Z1896 101),(R u60 Z2658 60),Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3990,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1256 u27 27),(R (R Z2112 u73 73) u107 107),Z2856⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z4090,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,Z1545,Z2362,(R u121 Z2978 121)⟩,⟨Z904,Z1756,Z2484,Z3300⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),Z2686,Z3769⟩⟩,⟨⟨⟨Z183,Z4022,Z183,Z183⟩,(R u91 (R u75 Z1384 75) 91),Z2168,Z2902⟩,⟨⟨Z684,Z4110,Z684,Z684⟩,(R u91 Z1584 91),Z2382,(R u57 Z3106 57)⟩,⟨Z936,(R (R Z1813 u67 67) u107 107),Z2579,Z3412⟩,⟨(R u21 Z1131 21),(R u101 Z1985 101),(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R Z4040 u107 107),(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,(R u85 Z1478 85),(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨⟨Z777,(R Z4128 u107 107),Z777,Z777⟩,(R Z1653 u92 92),Z2402,(R (R Z3180 u64 64) u190 190)⟩,⟨(R Z1012 u148 148),Z1857,Z2630,Z3524⟩,⟨Z1182,Z2026,Z2793,Z3948⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R Z3972 u79 79),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1222,Z2057,Z2832⟩,⟨⟨(R u76 Z497 76),Z4077,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1530,Z2344,Z2946⟩,⟨⟨Z823,Z4152,Z823,Z823⟩,Z1728,Z2470,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),(R u60 Z2662 60),Z3663⟩⟩,⟨⟨⟨Z147,Z3999,Z147,Z147⟩,Z1288,(R (R Z2140 u44 44) u170 170),Z2872⟩,⟨⟨(R u76 Z602 76),Z4096,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1551,Z2368,(R u121 Z2982 121)⟩,⟨Z922,Z1761,Z2488,Z3310⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),(R Z2695 u124 124),Z3820⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4026,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u28 Z1405 28),(R (R (R Z2192 u11 11) u44 44) u171 171),Z2906⟩,⟨⟨Z709,Z4115,Z709,Z709⟩,(R u91 Z1597 91),Z2387,(R u57 Z3118 57)⟩,⟨(R Z962 u27 27),Z1819,Z2590,Z3471⟩,⟨(R u21 Z1144 21),(R u101 Z1995 101),Z2766,Z3909⟩⟩,⟨⟨⟨Z400,Z4044,Z400,Z400⟩,(R u85 Z1493 85),(R u101 Z2313 101),(R u121 Z2930 121)⟩,⟨⟨Z785,Z4133,Z785,Z785⟩,(R Z1657 u92 92),Z2416,(R (R Z3184 u64 64) u190 190)⟩,⟨Z1021,Z1867,Z2644,Z3560⟩,⟨Z1191,Z2031,Z2797,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3957,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1201,Z2044,Z2804⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z4065,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,Z1507,Z2329,(R u121 Z2935 121)⟩,⟨⟨Z793,Z4139,Z793,Z793⟩,(R u37 (R u1 Z1677 1) 37),Z2435,Z3206⟩,⟨(R Z1037 u92 92),(R u37 (R Z1888 u5 5) 37),(R u60 Z2649 60),Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3977 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1228,Z2064,Z2841⟩,⟨⟨Z502,Z4082,Z502,Z502⟩,Z1538,Z2349,(R u57 Z2951 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4159,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1737,Z2476,Z3262⟩,⟨(R u85 Z1073 85),(R u37 Z1912 37),Z2674,Z3689⟩⟩,⟨⟨⟨Z160,Z4009,Z160,Z160⟩,Z1332,Z2154,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z4103,(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,Z1562,Z2373,(R u57 Z3010 57)⟩,⟨Z927,Z1774,Z2541,Z3321⟩,⟨(R u85 Z1109 85),(R u37 Z1961 37),(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨Z286,Z4032,Z286,Z286⟩,Z1447,(R u76 Z2262 76),Z2911⟩,⟨⟨Z720,Z4120,Z720,Z720⟩,Z1635,Z2392,(R u121 Z3143 121)⟩,⟨(R (R Z985 u67 67) u81 81),(R (R Z1842 u44 44) u164 164),Z2600,Z3496⟩,⟨(R u85 Z1166 85),Z2011,Z2773,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3963 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1214,Z2049,Z2813⟩,⟨⟨Z476,(R Z4069 u107 107),Z476,Z476⟩,Z1516,Z2335,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z815 76),Z4143,(R u76 Z815 76),(R u76 Z815 76)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2457 u44 44) u176 176),Z3210⟩,⟨(R Z1041 u92 92),(R u101 Z1892 101),Z2654,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1232,(R u57 Z2076 57),Z2851⟩,⟨⟨(R Z510 u73 73),Z4086,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1542,Z2358,(R u57 Z2955 57)⟩,⟨⟨Z899,Z4164,Z899,Z899⟩,Z1753,Z2481,Z3294⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),Z2680,Z3746⟩⟩,⟨⟨⟨Z180,Z4019,Z180,Z180⟩,(R Z1338 u92 92),Z2165,Z2895⟩,⟨⟨Z674,Z4107,Z674,Z674⟩,(R Z1574 u27 27),Z2377,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z932 u81 81),Z1787,(R Z2563 u178 178),Z3353⟩,⟨Z1128,(R u37 Z1972 37),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4037,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1458 21),(R u37 Z2278 37),(R u57 Z2921 57)⟩,⟨⟨Z728,(R Z4125 u107 107),Z728,Z728⟩,Z1646,Z2399,Z3166⟩,⟨(R u28 Z1000 28),Z1848,(R Z2619 u179 179),Z3517⟩,⟨(R u85 Z1170 85),Z2022,Z2790,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3969 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1219,Z2054,Z2824⟩,⟨⟨(R Z480 u12 12),Z4073,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1521,Z2341,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z820 76),Z4148,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1724,Z2462,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 Z1052 21),(R u101 Z1898 101),Z2659,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3993,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2117,Z2858⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4092,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,Z1546,Z2365,(R u121 Z2979 121)⟩,⟨Z908,Z1757,Z2485,Z3304⟩,⟨(R u21 Z1084 21),(R u101 Z1938 101),Z2689,Z3773⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4023,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u91 (R u75 Z1386 75) 91),Z2169,Z2903⟩,⟨⟨Z686,Z4112,Z686,Z686⟩,(R u91 Z1586 91),Z2383,(R u57 Z3111 57)⟩,⟨Z942,(R (R Z1815 u67 67) u107 107),Z2586,Z3415⟩,⟨(R u21 Z1133 21),(R u101 Z1986 101),Z2753,Z3906⟩⟩,⟨⟨⟨Z353,Z4041,Z353,Z353⟩,(R u85 Z1481 85),(R u101 Z2307 101),(R u57 Z2925 57)⟩,⟨⟨Z779,(R Z4129 u107 107),Z779,Z779⟩,(R Z1654 u92 92),Z2406,(R (R Z3181 u64 64) u190 190)⟩,⟨Z1016,Z1861,Z2639,Z3525⟩,⟨Z1188,Z2028,Z2794,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3973 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,Z2058,Z2837⟩,⟨⟨(R u76 Z498 76),Z4078,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1532,Z2345,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z827 u79 79),Z4153,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1729,Z2471,Z3258⟩,⟨(R u85 Z1062 85),(R u37 Z1907 37),(R u60 Z2664 60),Z3665⟩⟩,⟨⟨⟨Z148,Z4001,Z148,Z148⟩,(R u28 Z1300 28),(R (R Z2141 u44 44) u170 170),Z2875⟩,⟨⟨(R u76 Z604 76),Z4099,(R u76 Z604 76),(R u76 Z604 76)⟩,Z1553,Z2369,Z2999⟩,⟨Z923,Z1763,(R u57 Z2490 57),(R Z3311 u124 124)⟩,⟨(R u85 Z1105 85),Z1957,(R Z2697 u124 124),Z3823⟩⟩,⟨⟨⟨Z247,Z4027,Z247,Z247⟩,(R u60 (R u28 Z1407 28) 60),(R (R (R Z2193 u11 11) u44 44) u171 171),Z2907⟩,⟨⟨Z710,Z4116,Z710,Z710⟩,(R Z1603 u79 79),Z2388,Z3129⟩,⟨(R u91 Z967 91),Z1822,Z2591,Z3475⟩,⟨(R u85 Z1156 85),(R u101 Z1996 101),Z2767,Z3910⟩⟩,⟨⟨⟨Z401,Z4045,Z401,Z401⟩,Z1496,(R u101 Z2316 101),(R u121 Z2931 121)⟩,⟨⟨Z786,Z4134,Z786,Z786⟩,(R Z1658 u92 92),(R (R Z2430 u79 79) u107 107),Z3199⟩,⟨Z1022,Z1868,Z2645,Z3561⟩,⟨Z1192,Z2033,Z2798,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3959,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1202,Z2045,Z2806⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,Z1510,Z2330,(R u121 Z2936 121)⟩,⟨⟨Z797,Z4140,Z797,Z797⟩,(R u37 (R u1 Z1678 1) 37),Z2439,Z3207⟩,⟨Z1038,(R u101 Z1889 101),Z2650,Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3979 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1229,(R u57 Z2067 57),Z2842⟩,⟨⟨Z503,(R Z4083 u107 107),Z503,Z503⟩,Z1539,Z2351,(R u57 Z2952 57)⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,Z1749,Z2477,Z3263⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),Z2676,Z3690⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4013,(R Z165 u12 12),(R Z165 u12 12)⟩,(R Z1335 u92 92),Z2161,Z2888⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R Z4104 u107 107),(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,Z1563,Z2374,(R u57 Z3011 57)⟩,⟨Z928,Z1782,Z2547,Z3322⟩,⟨(R u85 Z1110 85),(R u37 Z1969 37),(R u37 (R u21 Z2716 21) 37),Z3871⟩⟩,⟨⟨⟨Z287,Z4033,Z287,Z287⟩,(R u21 Z1449 21),(R u76 Z2264 76),(R u57 Z2915 57)⟩,⟨⟨Z722,Z4122,Z722,Z722⟩,Z1636,Z2394,(R u121 Z3144 121)⟩,⟨Z989,(R (R Z1843 u44 44) u164 164),(R Z2615 u179 179),Z3501⟩,⟨(R u85 Z1167 85),Z2016,Z2776,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R Z3964 u79 79),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1215,Z2050,Z2814⟩,⟨⟨Z477,Z4070,Z477,Z477⟩,Z1518,Z2336,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z816 76),Z4144,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3211⟩,⟨(R u21 Z1044 21),(R u101 Z1894 101),(R u60 Z2655 60),Z3633⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,Z1235,(R u57 Z2080 57),Z2852⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4087,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1543,Z2359,(R u57 Z2956 57)⟩,⟨⟨Z901,Z4167,Z901,Z901⟩,Z1754,Z2482,Z3298⟩,⟨(R u21 Z1080 21),(R u101 Z1935 101),Z2683,Z3752⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4020,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1339,Z2166,Z2899⟩,⟨⟨Z678,Z4108,Z678,Z678⟩,(R u91 Z1580 91),Z2379,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z933 u81 81),Z1788,(R Z2565 u178 178),Z3380⟩,⟨Z1129,(R u37 Z1974 37),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨Z305,Z4038,Z305,Z305⟩,(R u21 Z1462 21),(R u37 Z2290 37),(R u57 Z2922 57)⟩,⟨⟨Z739,(R Z4126 u107 107),Z739,Z739⟩,Z1647,Z2400,Z3178⟩,⟨(R u28 Z1006 28),Z1849,Z2626,Z3519⟩,⟨(R u85 Z1171 85),Z2023,Z2791,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3970 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1220,Z2055,Z2829⟩,⟨⟨(R Z481 u12 12),Z4074,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1527,Z2342,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z821 76),Z4149,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1726,Z2463,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 Z1057 21),(R u101 Z1901 101),Z2660,Z3647⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3995,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1268 121),Z2135,Z2859⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z4093,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,Z1547,Z2366,(R u121 Z2980 121)⟩,⟨Z920,Z1758,Z2486,Z3305⟩,⟨(R u21 Z1085 21),(R u101 Z1939 101),Z2692,Z3810⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4024 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u91 (R u75 Z1387 75) 91),Z2181,Z2904⟩,⟨⟨Z687,Z4113,Z687,Z687⟩,Z1588,Z2385,(R u57 Z3112 57)⟩,⟨Z943,(R (R Z1817 u67 67) u107 107),Z2588,Z3418⟩,⟨(R u21 Z1140 21),(R u101 Z1987 101),Z2764,Z3907⟩⟩,⟨⟨⟨(R Z374 u136 136),Z4042,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1482 85),(R u101 Z2310 101),(R u57 Z2926 57)⟩,⟨⟨Z780,(R Z4131 u107 107),Z780,Z780⟩,(R Z1655 u92 92),Z2408,(R (R Z3182 u64 64) u190 190)⟩,⟨Z1018,Z1865,Z2641,Z3545⟩,⟨Z1189,Z2029,Z2795,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z3974 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1225,Z2059,Z2838⟩,⟨⟨(R u76 Z499 76),Z4079,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1533,Z2346,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4154,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1732,Z2472,Z3259⟩,⟨(R u85 Z1064 85),(R u37 Z1908 37),(R u60 Z2665 60),Z3666⟩⟩,⟨⟨⟨Z151,Z4003,Z151,Z151⟩,Z1305,(R (R Z2143 u44 44) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u76 Z609 76),Z4100,(R u76 Z609 76),(R u76 Z609 76)⟩,Z1556,Z2370,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z924,Z1765,Z2511,(R Z3313 u124 124)⟩,⟨(R u85 Z1106 85),Z1958,(R Z2698 u124 124),Z3825⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4028,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u60 (R u28 Z1409 28) 60),(R (R (R Z2194 u11 11) u44 44) u171 171),Z2908⟩,⟨⟨Z713,Z4117,Z713,Z713⟩,Z1606,Z2389,(R u121 Z3132 121)⟩,⟨Z969,Z1825,Z2592,Z3491⟩,⟨(R u85 Z1157 85),(R u101 Z1998 101),Z2768,Z3911⟩⟩,⟨⟨⟨Z404,Z4046,Z404,Z404⟩,Z1500,(R u101 Z2317 101),(R u121 Z2932 121)⟩,⟨⟨Z787,Z4135,Z787,Z787⟩,Z1659,(R (R Z2431 u79 79) u107 107),Z3200⟩,⟨Z1028,Z1869,Z2646,Z3587⟩,⟨Z1198,Z2034,Z2801,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
