import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15302156388) (lf 286725) (lf 286725)) (lf 16174686377) (lf 6376087635) (lf 14020088513050138345532)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 12685107381) (lf 9003074085041039229124) (lf 3227941)) (node (node (lf 1368227) (lf 139654083887216) (lf 1368227) (lf 1368227)) (lf 118210990497927) (lf 9150666052579048063144) (lf 3408225)) (node (lf 792726454291169416) (lf 14966972615) (lf 13577312605488242360368) (lf 13422362640))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 33538930286629) (lf 68725987057693) (lf 69827243663455)) (node (node (lf 1220755) (lf 13422559304) (lf 1220755) (lf 1220755)) (lf 12819325111) (lf 131407143297191) (lf 3457327)) (node (lf 125906229469349) (lf 128107132035269) (lf 62129722662989) (lf 3506535)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 1666398938913718322) (lf 548892))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 11437260579666835947558) (lf 69825364418639) (lf 141304359002353)) (node (node (lf 14429905047) (lf 138552827412566) (lf 14429905047) (lf 14429905047)) (lf 565315) (lf 57731273269289) (lf 3277117)) (node (lf 56628540203047) (lf 1925327) (lf 8855504637150434525356) (lf 3473779)) (node (lf 15906218125) (lf 14832787605) (lf 16980549861) (lf 12080021534))) (node (node (node (lf 110512261111943) (lf 12214599734) (lf 110512261111943) (lf 110512261111943)) (lf 1531963) (lf 106993846205060452603936802) (lf 3326211)) (node (node (lf 15944730714125) (lf 15435915366) (lf 15944730714125) (lf 15944730714125)) (lf 125907571875973) (lf 132506789404873) (lf 3359055)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 140203907735759) (lf 3473789)) (node (lf 16040452263) (lf 12617996332616565440534) (lf 8389615707) (lf 11275624488)))) (node (node (node (node (lf 1204357) (lf 1925155) (lf 1204357) (lf 1204357)) (lf 3959857203) (lf 16846135515) (lf 139105067180221)) (node (node (lf 10134659219) (lf 1925187) (lf 10134659219) (lf 10134659219)) (lf 16980091061) (lf 9003074083391570215076) (lf 3309863)) (node (lf 29140078370853) (lf 127007486173319) (lf 9150666052578913616040) (lf 3514795)) (node (lf 1044931881915957384) (lf 14966972559) (lf 141303419363537) (lf 15435874320))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 11363446580124630417428) (lf 16980353229) (lf 1720444884831944766)) (node (node (lf 1482901) (lf 15772221512) (lf 1482901) (lf 1482901)) (lf 17114325167) (lf 1071984270166769830) (lf 3424565)) (node (lf 125905692565637) (lf 936859236700815496) (lf 68726792429645) (lf 3342701)) (node (lf 7315267629) (lf 114912791199944) (lf 2007219) (lf 786460))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 105015642841255) (lf 140202699612375) (lf 17249067249)) (node (node (lf 1237141) (lf 876640) (lf 1237141) (lf 1237141)) (lf 1614019) (lf 66527500738633) (lf 3227973)) (node (lf 88859811120685952352403462) (lf 1679437) (lf 69826572574823) (lf 3408249)) (node (lf 4228259887) (lf 134155184259268) (lf 16443547829) (lf 13422362654))) (node (node (node (lf 13490266249) (lf 15772074038) (lf 13490266249) (lf 13490266249)) (lf 12685107379) (lf 59930162520101) (lf 3514795)) (node (node (lf 10478164998020038606868) (lf 138553901154406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 15369543813) (lf 128108608430249) (lf 3408215)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 140203773452463) (lf 3383707)) (node (lf 1450033) (lf 122060220809414) (lf 8255135803) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 12148170899) (lf 14967070875) (lf 139104127525053)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 1564735) (lf 13208364209916567371814) (lf 3522857)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 876643) (lf 3391845)) (node (lf 1433773) (lf 62128917192783) (lf 9445818464107209818288) (lf 16912449552))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 134702859460773) (lf 53332690034719) (lf 140204578824415)) (node (node (lf 30238650327047) (lf 139651399532616) (lf 30238650327047) (lf 30238650327047)) (lf 1564861) (lf 66527500755045) (lf 3359031)) (node (lf 8412526037914533249156) (lf 647235) (lf 139104396091621) (lf 3342703)) (node (lf 90673421238059478307602444) (lf 6107586579) (lf 1859795) (lf 1925148))) (node (node (node (lf 13355901063) (lf 131953475846196) (lf 13355901063) (lf 13355901063)) (lf 100617260679318) (lf 139652943790286) (lf 17249018097)) (node (node (lf 10067542152) (lf 16912449632) (lf 10067542152) (lf 10067542152)) (lf 1613893) (lf 66528037642281) (lf 3211591)) (node (lf 100616656707719) (lf 5436448781) (lf 69826572574767) (lf 3506553)) (node (lf 7449468967) (lf 1098999269451923604) (lf 206716307046456) (lf 15435874334))) (node (node (node (lf 42333143965709) (lf 139650191573046) (lf 42333143965709) (lf 42333143965709)) (lf 33539064504349) (lf 107598382910851810972958756) (lf 3522835)) (node (node (lf 10551960982613777399822) (lf 16643981419) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 56630687899719) (lf 136904835899593) (lf 3178841)) (node (lf 89464347826477860678582280) (lf 7449747535) (lf 8855513644349823500462) (lf 3506559)) (node (lf 62125695639569) (lf 999917328870719638) (lf 17114816731) (lf 1597603)))) (node (node (node (node (lf 873787397950718084) (lf 16912769148) (lf 873787397950718084) (lf 873787397950718084)) (lf 1482805) (lf 53332555816989) (lf 9445872513899808129212)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 34638307647519) (lf 13208364209366475784230) (lf 3260715)) (node (lf 99517413531813) (lf 4899512329) (lf 1925347) (lf 3359079)) (node (lf 1433763) (lf 62127843418129) (lf 1007699) (lf 1335324))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 1098977826827436180) (lf 53332689936415) (lf 1153061709118554302)) (node (node (lf 12282159251) (lf 14362173526) (lf 12282159251) (lf 12282159251)) (lf 2105533) (lf 62129454243913) (lf 3506487)) (node (lf 56628003282983) (lf 1794253) (lf 139104396091565) (lf 3457393)) (node (lf 12684992677) (lf 1728659) (lf 16980582645) (lf 17046683676))) (node (node (node (lf 22541129293831) (lf 12214362166) (lf 22541129293831) (lf 22541129293831)) (lf 66524279136309) (lf 6510321745) (lf 3227907)) (node (node (lf 12483518610) (lf 131956697071716) (lf 12483518610) (lf 12483518610)) (lf 13758963909) (lf 136904835916005) (lf 3244363)) (node (lf 127005875364007) (lf 14027432133) (lf 110621361578709332567638062) (lf 3375485)) (node (lf 11879702695) (lf 5839151127) (lf 16712106216) (lf 16643981342))) (node (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 68723570810925) (lf 125909316706469) (lf 3359007)) (node (node (lf 319523) (lf 17046683755) (lf 319523) (lf 319523)) (lf 118211393167559) (lf 136905372803241) (lf 3178845)) (node (lf 128104447402149) (lf 14027448519) (lf 62129856946281) (lf 1335312)) (node (lf 16174686383) (lf 8120967241) (lf 68726792364093) (lf 14362632278))))) (node (node (node (node (node (lf 286727) (lf 15435874339) (lf 286727) (lf 286727)) (lf 1080961229026328744) (lf 104576584825608357357961242) (lf 1711436585126035516)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 16980091067) (lf 9003074085041039229092) (lf 3309861)) (node (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (lf 127007083520135) (lf 8855486620552901755048) (lf 3440993)) (node (lf 1044931881915957412) (lf 16040714439) (lf 13577312604388730732592) (lf 14362001424))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 31339638464533) (lf 68725718491165) (lf 69827243663423)) (node (node (lf 12147925139) (lf 125357748158536) (lf 12147925139) (lf 12147925139)) (lf 17114325179) (lf 1071984270166999238) (lf 3178801)) (node (lf 125905424130181) (lf 114912455598217) (lf 62129722662957) (lf 3539303)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 2056437) (lf 1597468))) (node (node (node (lf 79187223900077411688054791) (lf 109963242962996) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11437260579666835947542) (lf 69825364418591) (lf 17249067261)) (node (node (lf 118209782145171) (lf 139652339056726) (lf 118209782145171) (lf 118209782145171)) (lf 581699) (lf 66528037642341) (lf 3350935)) (node (lf 56628540137479) (lf 1794243) (lf 9298240007368015970476) (lf 3539315)) (node (lf 8707709976289488437388) (lf 16443482309) (lf 2072821) (lf 12214255646))) (node (node (node (lf 11342520453) (lf 125356540198966) (lf 11342520453) (lf 11342520453)) (lf 4228358203) (lf 15504023779) (lf 3350935)) (node (node (lf 33537051025429) (lf 15772467302) (lf 33537051025429) (lf 33537051025429)) (lf 15369609413) (lf 132506789404841) (lf 3178833)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 140203907735727) (lf 3506557)) (node (lf 16040583343) (lf 122609976631447) (lf 8389615675) (lf 12080021539)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 3557187603) (lf 14832853147) (lf 141304224653533)) (node (node (lf 10403094675) (lf 1597547) (lf 10403094675) (lf 10403094675)) (lf 16980091053) (lf 9003074085041038983332) (lf 3375401)) (node (lf 55528357437477) (lf 127008023044231) (lf 1925227) (lf 3539297)) (node (lf 1044931881915941000) (lf 16040714383) (lf 9445818464107210014928) (lf 1925136))) (node (node (node (lf 10000375941) (lf 11275075624) (lf 10000375941) (lf 10000375941)) (lf 11363464594523139899412) (lf 138553297944780) (lf 1720444884026638398)) (node (node (lf 12147925125) (lf 131954818023496) (lf 12147925125) (lf 12147925125)) (lf 140200551866551) (lf 1071983720075411622) (lf 3473717)) (node (lf 125906229436549) (lf 1044945627757707400) (lf 68726792429613) (lf 3211631)) (node (lf 4094009381) (lf 131955422773452) (lf 2056419) (lf 15301640220))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 105015642742935) (lf 140202699579599) (lf 141304224751857)) (node (node (lf 10134659209) (lf 1925216) (lf 10134659209) (lf 10134659209)) (lf 1630403) (lf 66527500738601) (lf 3293509)) (node (lf 100617059377319) (lf 5436448837) (lf 62129856897103) (lf 3424633)) (node (lf 7449485359) (lf 120960373522580) (lf 2007221) (lf 14362001438))) (node (node (node (lf 900812293645844612) (lf 131953610063926) (lf 900812293645844612) (lf 900812293645844612)) (lf 12685107355) (lf 59930162274341) (lf 3547567)) (node (node (lf 10478164998020038557708) (lf 139653412798566) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 8412634141899923931268) (lf 136905372803301) (lf 3424599)) (node (lf 89464347826477860678582308) (lf 1695823) (lf 140203773255855) (lf 3408255)) (node (lf 62125695688745) (lf 122060220809366) (lf 17114833147) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 16643981347) (lf 1597575) (lf 1597575)) (lf 12550856883) (lf 14698569883) (lf 9445872513900345131228)) (node (node (lf 12013756563) (lf 16643981379) (lf 12013756563) (lf 12013756563)) (lf 34638576148511) (lf 108202919607636519910162470) (lf 3162411)) (node (lf 55528894341157) (lf 1646665) (lf 1007723) (lf 3424613)) (node (lf 1417379) (lf 53331750412305) (lf 9445818464106941382832) (lf 17046683664))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 846776247694688404) (lf 69825498701911) (lf 140204578693311)) (node (node (lf 47832447049751) (lf 14362083414) (lf 47832447049751) (lf 47832447049751)) (lf 1564849) (lf 57731273498697) (lf 3408183)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 132507057823949) (lf 3375473)) (node (lf 11879686309) (lf 12470404365078690807826) (lf 1859763) (lf 16107044892))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (lf 104465886920854) (lf 139652943757518) (lf 1157564759124410608)) (node (node (lf 17044376608787) (lf 17046683744) (lf 17044376608787) (lf 17044376608787)) (lf 55530505183301) (lf 62129453998121) (lf 3227975)) (node (lf 127005875314855) (lf 7315497029) (lf 69826438291535) (lf 3539321)) (node (lf 4228243471) (lf 134155184144532) (lf 140754200461544) (lf 876574))) (node (node (node (lf 13691363460) (lf 13422362691) (lf 13691363460) (lf 13691363460)) (lf 68723570860085) (lf 13134550210374361710628) (lf 3277079)) (node (node (lf 10551960982613777367054) (lf 16644923512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 56630687948871) (lf 136904835899561) (lf 3211609)) (node (lf 89464347826477860678565896) (lf 6375989319) (lf 9372026984762365821102) (lf 3539327)) (node (lf 11216124826914795126800) (lf 6510272585) (lf 17114816699) (lf 13422362659)))) (node (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (lf 33538930286643) (lf 68725718605853) (lf 9335178535360133824700)) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (lf 69823216672815) (lf 131407277777095) (lf 3309867)) (node (lf 95119098552453) (lf 128106595147973) (lf 2056427) (lf 3408231)) (node (lf 1532079) (lf 62128917192777) (lf 1007667) (lf 11274616860))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 1098981675319459988) (lf 69825498701855) (lf 1153061709118423230)) (node (node (lf 14429642899) (lf 15772336214) (lf 14429642899) (lf 14429642899)) (lf 2105521) (lf 62129454243881) (lf 3522871)) (node (lf 30239321546759) (lf 1925325) (lf 132507057627309) (lf 3482023)) (node (lf 11611185293) (lf 14698602707) (lf 16712114405) (lf 286750))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (lf 66524279136297) (lf 1585320401457348688) (lf 3252619)) (node (node (lf 14631002258) (lf 136354743648356) (lf 14631002258) (lf 14631002258)) (lf 125907840344261) (lf 128108608659657) (lf 3260747)) (node (lf 127005875298439) (lf 14832771277) (lf 140203907735783) (lf 3391869)) (node (lf 12819243183) (lf 6376054855) (lf 17181909224) (lf 16912449566))) (node (node (node (lf 43432789811215) (lf 786499) (lf 43432789811215) (lf 43432789811215)) (lf 68723570810909) (lf 130307766132901) (lf 3490079)) (node (node (lf 417827) (lf 17047576702) (lf 417827) (lf 417827)) (lf 127007486189767) (lf 132506789159081) (lf 3211615)) (node (lf 128104984289447) (lf 14966989007) (lf 62129856946225) (lf 11274616848)) (node (lf 11879686313) (lf 189122443133000) (lf 1711436586065690716) (lf 786467))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466419) (lf 14967087323) (lf 141304224768221)) (node (node (lf 5570207763) (lf 15436636262) (lf 5570207763) (lf 5570207763)) (lf 139100906021045) (lf 8707908163813707907236) (lf 3211559)) (node (node (lf 1859747) (lf 139654620758136) (lf 1859747) (lf 1859747)) (lf 127008023109831) (lf 9150634525732254580904) (lf 3473761)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 132507192107217) (lf 786448))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 11363464596172608782372) (lf 12839366271999406604316) (lf 1720444884832075870)) (node (node (lf 12147925125) (lf 126457259802696) (lf 12147925125) (lf 12147925125)) (lf 12819292335) (lf 1071984270166999206) (lf 3375413)) (node (lf 99517413499013) (lf 128106595131529) (lf 68727060930637) (lf 3178861)) (node (lf 3288703013) (lf 132505178595529) (lf 2007267) (lf 13422362652))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 11437233557518980268054) (lf 69825364353055) (lf 141304358969585)) (node (node (lf 118209782145159) (lf 15301640288) (lf 118209782145159) (lf 118209782145159)) (lf 680003) (lf 62129454227529) (lf 3547567)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 9298226494919463764140) (lf 3252619)) (node (lf 1433647) (lf 14832672917) (lf 16980549813) (lf 548894))) (node (node (node (lf 13490004101) (lf 126456051843126) (lf 13490004101) (lf 13490004101)) (lf 94905178124558541550665754) (lf 8634112179769926238370) (lf 3416479)) (node (node (lf 51131384569883) (lf 131956831289446) (lf 51131384569883) (lf 51131384569883)) (lf 13758931077) (lf 136904835915977) (lf 3277139)) (node (lf 8486322024707295297670) (lf 14832738445) (lf 132507191861423) (lf 3539325)) (node (lf 16040452239) (lf 118211661586583) (lf 8523833435) (lf 12080930868)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 12282405043) (lf 14967070931) (lf 141304224522429)) (node (node (lf 12013707411) (lf 1925315) (lf 12013707411) (lf 12013707411)) (lf 139100905971885) (lf 1892455) (lf 3408169)) (node (lf 29139809902597) (lf 7896134315035445444742) (lf 893035) (lf 3309923)) (node (lf 385059) (lf 8781650092566125265038) (lf 9445818464107210014896) (lf 16107044880))) (node (node (node (lf 11074117765) (lf 125355600674856) (lf 11074117765) (lf 11074117765)) (lf 11363464596172608667668) (lf 1826911) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 140200551833775) (lf 1908841) (lf 3506485)) (node (lf 6641602578041397330052) (lf 1044949476249747592) (lf 110016824881924623630434348) (lf 3244399)) (node (lf 7315234853) (lf 1728595) (lf 2056403) (lf 15435874332))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 104465887019174) (lf 122610177982670) (lf 17249050873)) (node (node (lf 1237129) (lf 16107044960) (lf 1237129) (lf 1237129)) (lf 1728707) (lf 57731139051561) (lf 3342661)) (node (lf 96218610196615) (lf 6241787981) (lf 62129856897071) (lf 3449251)) (node (lf 4228243495) (lf 134155184259220) (lf 2039929) (lf 786462))) (node (node (node (lf 15944059559941) (lf 136351656640566) (lf 15944059559941) (lf 15944059559941)) (lf 9224227824150620029082) (lf 13134568226422340206660) (lf 3383707)) (node (node (lf 34636696870935) (lf 16107044971) (lf 34636696870935) (lf 34636696870935)) (lf 1630279) (lf 132506789388489) (lf 3473751)) (node (lf 89464347790445215167578120) (lf 5436465223) (lf 9372026984762366017742) (lf 3441023)) (node (lf 62125695672361) (lf 118211594469526) (lf 16980599003) (lf 1597475)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 12282388627) (lf 9224371956933029675162) (lf 9445872513900345131196)) (node (node (lf 14161240211) (lf 16644595832) (lf 14161240211) (lf 14161240211)) (lf 69823216705591) (lf 13208337187768711561254) (lf 3195179)) (node (lf 55528894275589) (lf 4899528773) (lf 1941739) (lf 3457381)) (node (lf 1532077) (lf 62128917192781) (lf 9445818463007429755056) (lf 245788))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1098981675319574692) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 47832446984199) (lf 125358687682646) (lf 47832446984199) (lf 47832446984199)) (lf 2105535) (lf 57731273498665) (lf 3424567)) (node (lf 1368103) (lf 1695949) (lf 132507057823917) (lf 3408241)) (node (lf 11879686285) (lf 1761491) (lf 1728691) (lf 16643981340))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 855784546461073558) (lf 6510338141) (lf 3162371)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 55530236715013) (lf 66527500509225) (lf 3162443)) (node (lf 127004935774343) (lf 5167947789) (lf 69826438291503) (lf 3187075)) (node (lf 7449600047) (lf 1761367) (lf 140754200461544) (lf 1925150))) (node (node (node (lf 13691617421) (lf 13423370312) (lf 13691617421) (lf 13691617421)) (lf 68723570860061) (lf 13134568224772871192612) (lf 3490077)) (node (node (lf 1335331) (lf 16912449643) (lf 1335331) (lf 1335331)) (lf 56630687883271) (lf 128108474212521) (lf 3391835)) (node (lf 97318121824421) (lf 7449731143) (lf 9372022478413690945710) (lf 245776)) (node (lf 11879702697) (lf 8120967255) (lf 9372081034554964132026) (lf 13423108168)))) (node (node (node (node (lf 1409359877) (lf 17046986878) (lf 1409359877) (lf 1409359877)) (lf 31339638579237) (lf 68725987057741) (lf 9445872510601273245884)) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (lf 69823216672799) (lf 131407277777063) (lf 3326251)) (node (lf 125905692598437) (lf 110514274869385) (lf 1941613) (lf 3424615)) (node (lf 1925295) (lf 53331750363153) (lf 811091) (lf 12080021532))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 1499191) (lf 69825364451415) (lf 1153061708313116862)) (node (node (lf 12282159239) (lf 131955757547606) (lf 12282159239) (lf 12282159239)) (lf 140750240579760) (lf 66527500755017) (lf 3326265)) (node (lf 56628540153895) (lf 1695939) (lf 139104127590605) (lf 3359091)) (node (lf 15906218149) (lf 14430134419) (lf 2040053) (lf 1335326))) (node (node (node (lf 11342520455) (lf 109963377180726) (lf 11342520455) (lf 11342520455)) (lf 66524279119913) (lf 1859683) (lf 3260675)) (node (node (lf 14631256219) (lf 138553766936676) (lf 14631256219) (lf 14631256219)) (lf 15369576645) (lf 128108608659625) (lf 3293515)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 132507192058063) (lf 3416479)) (node (lf 16040468655) (lf 5839052823) (lf 2056315) (lf 17046683678))) (node (node (node (lf 13825597574) (lf 1597536) (lf 13825597574) (lf 13825597574)) (lf 68723570745373) (lf 128108474179749) (lf 3522847)) (node (node (lf 811043) (lf 136355548954736) (lf 811043) (lf 811043)) (lf 113812943986823) (lf 136904835670185) (lf 3318163)) (node (lf 128104984289445) (lf 16040730831) (lf 13577312605488510992464) (lf 12080021520)) (node (lf 132503030833321) (lf 1794139) (lf 1711436586065690684) (lf 1335392))))) (node (node (node (node (node (lf 1106053) (lf 876579) (lf 1106053) (lf 1106053)) (lf 3691421747) (lf 14832853203) (lf 141304224768189)) (node (node (lf 82814444134824463330082835) (lf 876611) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685058221) (lf 9003056068993060733092) (lf 3227943)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 118211393151111) (lf 9150666052579047833768) (lf 3490145)) (node (lf 1044928033423917192) (lf 16040845519) (lf 132507192107185) (lf 15301640208))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 11363464596172608782356) (lf 16980353243) (lf 1720444884832075838)) (node (node (lf 1220741) (lf 13422649416) (lf 1220741) (lf 1220741)) (lf 17114325175) (lf 1044962122311188646) (lf 3391797)) (node (lf 125906229502117) (lf 1044949476249747652) (lf 68727060930605) (lf 3309933)) (node (lf 4094042157) (lf 132505178579145) (lf 2007251) (lf 14362001436))) (node (node (node (lf 11208302727) (lf 12080382004) (lf 11208302727) (lf 11208302727)) (lf 11437260579116744491030) (lf 105784551419033653416149022) (lf 17249067257)) (node (node (lf 963870385950048390) (lf 15435874400) (lf 963870385950048390) (lf 963870385950048390)) (lf 811075) (lf 62129454227497) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1957999) (lf 3375481)) (node (lf 3288719399) (lf 16443285653) (lf 2007269) (lf 1597470))) (node (node (node (lf 110512261111941) (lf 12214689846) (lf 110512261111941) (lf 110512261111941)) (lf 12819341499) (lf 1876069) (lf 3482023)) (node (node (lf 51131384569877) (lf 136354877866086) (lf 51131384569877) (lf 51131384569877)) (lf 125907840311429) (lf 136904835915945) (lf 3359063)) (node (lf 1384489) (lf 15906480269) (lf 140203773452495) (lf 3359103)) (node (lf 8781505959783715618958) (lf 122609976533143) (lf 8523833403) (lf 12214255651)))) (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 12550840499) (lf 16846151899) (lf 139104664527037)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 1135011022429913260) (lf 13208364209916567371846) (lf 3457321)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 909419) (lf 3375461)) (node (lf 10994736881380318609442) (lf 1712209) (lf 8892402629997261095088) (lf 16643981328))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 103915996995749) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 30238650327059) (lf 138551887888456) (lf 30238650327059) (lf 30238650327059)) (lf 1144019321196298414) (lf 62129454243941) (lf 3522869)) (node (lf 8412490009117514285188) (lf 1044949476249731208) (lf 110016824868412175078228012) (lf 3285391)) (node (lf 7315365933) (lf 6107619411) (lf 2056371) (lf 876572))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 104465887019158) (lf 139652943790294) (lf 17249050865)) (node (node (lf 1220745) (lf 16643981408) (lf 1220745) (lf 1220745)) (lf 1859779) (lf 66528037642313) (lf 3162439)) (node (lf 127005338443943) (lf 7315529805) (lf 69826572574799) (lf 3473785)) (node (lf 3154436111) (lf 134154513055892) (lf 8121032761) (lf 15301640222))) (node (node (node (lf 24740957921293) (lf 138550679928886) (lf 24740957921293) (lf 24740957921293)) (lf 1548349) (lf 13134568226422340206628) (lf 3522823)) (node (node (lf 10551960982613777399830) (lf 16108052592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 56630151028807) (lf 132506789388457) (lf 3490135)) (node (lf 89464347826474012186542088) (lf 6376005711) (lf 9372026984762366017710) (lf 3473791)) (node (lf 62125695672337) (lf 122060220711062) (lf 16980598971) (lf 1335363)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 6863008549520194945170) (lf 1810525) (lf 9445872513900345000124)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823216705567) (lf 13208364209916567142438) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 40136939708425) (lf 1958123) (lf 3539301)) (node (lf 1925293) (lf 53331750395921) (lf 1007715) (lf 286748))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (lf 1098981675319574676) (lf 69825498701903) (lf 1153061709118554334)) (node (node (lf 10256777031044682629126) (lf 126458199326806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1548465) (lf 66528037642343) (lf 3473719)) (node (lf 30239724216359) (lf 1679555) (lf 139104396091597) (lf 3441009)) (node (lf 15906250925) (lf 1794259) (lf 1126034062429536434) (lf 16912449564))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 31339772813353) (lf 53332690051153) (lf 3187075)) (node (node (lf 50029859676187) (lf 15772450916) (lf 50029859676187) (lf 50029859676187)) (lf 11953832472922519257092) (lf 132506789404901) (lf 3195211)) (node (lf 100617059360903) (lf 7315628109) (lf 110620845065368920025317422) (lf 3219847)) (node (lf 91277957943850287122137102) (lf 5839151175) (lf 17181909236) (lf 16107044894))) (node (node (node (lf 17043571204103) (lf 14362001475) (lf 17043571204103) (lf 17043571204103)) (lf 33538661785629) (lf 13134568226422339960868) (lf 3522845)) (node (node (lf 303139) (lf 16913358972) (lf 303139) (lf 303139)) (lf 98530627489893313900199942) (lf 136905372803273) (lf 3490139)) (node (lf 92919941079177) (lf 100949364644900102929432590) (lf 1974385) (lf 286736)) (node (lf 132503030849705) (lf 8120885321) (lf 2072701) (lf 14362001443)))) (node (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 33538661834773) (lf 53332555702301) (lf 2089087)) (node (node (lf 12147925139) (lf 117661166649416) (lf 12147925139) (lf 12147925139)) (lf 69823216607263) (lf 128108608413863) (lf 3522861)) (node (lf 99517145063557) (lf 128106595147913) (lf 68727060930661) (lf 3457383)) (node (lf 1532067) (lf 62127843385361) (lf 811059) (lf 12214255644))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 34638441930791) (lf 69825364451359) (lf 1148555359906676926)) (node (node (lf 14429642887) (lf 136353804124246) (lf 14429642887) (lf 14429642887)) (lf 1597507) (lf 66527500754985) (lf 3391803)) (node (lf 56627600613383) (lf 1794255) (lf 139104127590573) (lf 3391859)) (node (lf 15906349229) (lf 14698569875) (lf 16712114357) (lf 11274616862))) (node (node (node (lf 13490004103) (lf 117659958689846) (lf 13490004103) (lf 13490004103)) (lf 1405189058262892584) (lf 6913040483) (lf 3293443)) (node (node (lf 119859250946194) (lf 139653278580836) (lf 119859250946194) (lf 119859250946194)) (lf 13490495621) (lf 136905372803303) (lf 3342667)) (node (lf 8486322024707362447522) (lf 14832738501) (lf 132507192058031) (lf 3441021)) (node (lf 12819226791) (lf 52232641372183) (lf 8523849851) (lf 11274616867))) (node (node (node (lf 13825851535) (lf 15301640259) (lf 13825851535) (lf 13825851535)) (lf 11658900734477227884572) (lf 130307497435301) (lf 3178789)) (node (node (lf 1351843) (lf 138554572243056) (lf 1351843) (lf 1351843)) (lf 127008023060679) (lf 9150666052579048063176) (lf 3375457)) (node (lf 128104447385737) (lf 14027448463) (lf 13577312605488510992432) (lf 1597456)) (node (lf 16174686381) (lf 6376104027) (lf 1711436586065559612) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242642f83f510c1 0x8ce11985a90475 0x18a211dc20d049d 0x243614e890b8bbe) (w 0x243e15182a90341 0x1c422ccc5990c51 0x244639a87118eba 0x186630e85a30c31)) (q (w 0x1b9a30ec44b07d1 0x167c12246e78ed2 0x1da43584913892a 0x245e21d890c922b) (w 0x1c0448cc75d0eb5 0x12142d2848a9237 0xa6c09b8240890b 0x19fc34b8117031e))) (q (q (w 0x195432c86570cb6 0x16cc252448b800a 0x195e2a486268cab 0xbaa33fc5ad0c6d) (w 0xf241e685310062 0xedc2e185ed0c26 0x247e04580d8923b 0x2486314859b0485)) (q (w 0xf2e1e985a70795 0x184c1e9c5ad0799 0x81c12149238b86 0x184a493c0b3124b) (w 0x1d9a494c5c30bd6 0x24b63ac892b8ed2 0x110c497c5ff0c52 0xb7c1e749318bbe)))) (q (q (q (w 0x168c49ac0ab1267 0x246439a49378b5a 0x24ee2be85fb1273 0x123a49ec6431251) (w 0x1da43a3493f88be 0x190c30b49418ece 0x2a41e649438bd6 0x191c3268906928b)) (q (w 0x25263ab86d6928f 0x252e14485c51285 0x25363b387690dfd 0x1cf6336873d0b41) (w 0x1602354c74d0d51 0x190c482494f896e 0x1a924a3c9471206 0x254e1208951922a))) (q (q (w 0x12024aac4fd0bb5 0x13d424049578a62 0x256e12c822892b3 0xbfc4aec153094d) (w 0x258617f84a692bf 0x116c383c7090e0d 0x116a4b2c77112c7 0xbfc1f649678e02)) (q (w 0x25ae16c83c892d3 0x25124b6c5eb0c29 0x12c446249458b96 0x25c63b4875892df) (w 0x6824b9c0a90f39 0x73c120497583f6 0x1ac412041d383a6 0x256e103895a92ef))))) (q (q (q (q (w 0x210a4bcc0a9103d 0x1da4399497b8152 0x21524bfc71912fb 0x116a4c0c5bf0b72) (w 0x13f42ec4983885a 0x19a63348674930b 0x214233ac0a910ad 0x1bf436e49878152)) (q (w 0x26260c783330d36 0x624c5c2010579 0x170c30b498d8602 0x2646148824e931f) (w 0x264e2e282890c2d 0x1a760c786630d39 0x254e12c895312b5 0x2656353875d0e91))) (q (q (w 0x254a4cbc3b50799 0x5441294953840e 0x46448782bc9333 0x854127499b8512) (w 0x267e2cf8472933b 0x24324d0c5ef0341 0x8da4a6c45b129a 0xd6419649a3841a)) (q (w 0x6cc0d049a58656 0x26a63ae86a6934f 0x225640a88950031 0x11424d5c30107d9) (w 0x52c12949ad8822 0x26c615581a0935f 0x62a4c6c2cb1319 0x4040c349b38402)))) (q (q (q (w 0x147430c49b581fe 0x26e63a6874a936f 0x1c3c4ddc7690e31 0x26fe2f28628937b) (w 0x12524e0c5b504a1 0x81412849c3937a 0x1a6e34d818e938b 0x189c4bec97d0ecd)) (q (w 0x13a40aa8188938f 0x1744333874e9393 0xe0c2ba46678e72 0x27361b0858a9397) (w 0x62a4e7c5a90c25 0x6224e8c1fb0232 0x31c0d0804f03ea 0x27444da8091041e))) (q (q (w 0x1ef43e3801893a3 0x274e21080ea8f8f 0x40408182510fd1 0x2f405c801893ab) (w 0x13ec100818893af 0x22744eb887093b3 0xc1417d889e93af 0x1aa6354875e93b7)) (q (w 0x17fa4eec74d0ebd 0x10842ff46a98d52 0x278620485b693bf 0x17624f1c9170f95) (w 0x105c2ff49e58b7a 0x27a617483ce93cf 0x1f22497c5df125d 0x27ae3368767122e)))))) (q (q (q (q (q (w 0x27924f6c09901a1 0xb7424349ef893e 0x1084354822493e3 0x252439546a984f6) (w 0x27ce2ab872b8666 0x18da375c74d0dd5 0x1d3435a49f58bd6 0x18a412086b58eda)) (q (w 0x1a5c3a2865893ef 0x6f42a149f9800a 0x6824fdc481090e 0x8e24fec285051a) (w 0xba44fd4125824a 0x27fe103822493f7 0x1202500c59708dd 0x81c1204a038a7a))) (q (q (w 0x281e0878472940b 0x16da330c6630cc1 0x1c2437746638426 0x2826087816a8ddf) (w 0x84c0d04a0b898e 0x283e2ef85fa941b 0x27da508c5df0bfd 0x177c21d89f7853a)) (q (w 0x43c26684729427 0x218c28f886a942b 0xde429d8346942f 0x286616585930b1a) (w 0x15142c981b70b15 0x17cc0d04a1b8b16 0x196c32c8004943b 0x196e33689768cb3)))) (q (q (q (w 0xaf24bbc5bb0901 0x162a50fc1df03b2 0xd742a2458b8752 0x22aa510c58d0b26) (w 0x1cc2511c8a30a3e 0x28341274a258d3a 0x8d2506c10102b2 0x19ac3484a27841a)) (q (w 0x28a633586ba8d23 0x20d2515c14f0341 0x28b641686510a3e 0x63a335c66b0d5d) (w 0x1a5c0c746af93f2 0x27e62cf82408d2f 0x2362517c59708d9 0x1b641994a31899a))) (q (q (w 0x28ce14081a08db3 0x1c1439cc73b0e71 0x28de388868c946b 0x8da51cc02f046d) (w 0xe843c04a3b8372 0x166c3144a3d8736 0x1a3e39d868e947f 0x2872520c2a70c71)) (q (w 0x84c1364a1d8a36 0x29162f586389487 0xf32523c2070489 0x121a524c099082e) (w 0xa743eb4a4b85d2 0x293e14e8930949b 0x5ba528c5a9049d 0x912529c10f099a))))) (q (q (q (q (w 0xfaa336c66d0d62 0x17fa358c0ad085a 0x295e1138a558b36 0x199633286a70eb6) (w 0x20ea353c2e90795 0x16da3adc8290866 0x89a52cc3b9042a 0x1ab452b4a5b8b36)) (q (w 0x1da43454a578ec6 0x297e28f85fa94bb 0x284a530c3b507d5 0x9e42fe4a63840e) (w 0x252437d4a658a4e 0x16fc2ec46fb8666 0x299e1438a329293 0x15fa534c159046e))) (q (q (w 0xf2a535c62512fa 0xed41e74a6d85a2 0x29c63b4870e94df 0x8a4539c59f08dd) (w 0x164c1ae858c94eb 0x8dc0928a3294ef 0x271e4e3857e824b 0x2622519c5490c49)) (q (w 0x1d9a53cc0d501ae 0x25f42c0476794e2 0x1db253dc62514e3 0x118c2534a7d8e9a) (w 0x2a062b481a094ff 0x17f4541c9dd0e25 0x5b6348816c950b 0x289e1068a39144d)))) (q (q (q (w 0x30c51cc3bd07d9 0xa2447b8a66950f 0x25c64b887189513 0x654107812f0469) (w 0x14402982509517 0x2a3e1c18572951b 0x2a462a985551311 0x1cda549c4e50bb1)) (q (w 0x1c742bf8a958e9a 0x2a660ef8160952f 0x2a6e2da89c1049e 0x2a6254bca970921) (w 0xfb4128824f151a 0x147c54b4a998182 0x243254bc45f0a92 0x166c1234a9d8886))) (q (q (w 0x1cec3b686b70c5a 0x2a7e38e871f0e9a 0x91a550c597091d 0x1244362859f0d76) (w 0x110c54e8a9f0ee6 0x1c4a35dc29d0166 0x2a0c23747138e9a 0x1806295810b0c02)) (q (w 0x1c7254fc51d0c29 0x177c53d4a7d94fa 0x1c7e39d871e94f7 0x9f43004aa3892a) (w 0x2a9606089d48c03 0x297438c4a999532 0x21c412b88568e33 0x2a9e03c8a7894bb))))))) (q (q (q (q (q (q (w 0x34c03b80790d5d 0x2aa607780f301aa 0x932555c51f0bf9 0x2ab61538639093a) (w 0x2abe1f6849f04a1 0xf2a38ac73b0e29 0x16ec2ec4ab1882e 0x93255ac4d91567)) (q (w 0x27743a54ab782b2 0x2ae6176849493bb 0x93255dc2a10341 0xb442394abd854e) (w 0x135425f88a4957f 0x92c027815c9583 0x14c430a4ac383be 0x23cc12d8868958b))) (q (q (w 0x76e0ed89a6958f 0xf3a4d3c049094d 0x24e42c14ac98152 0x16cc11a49398bf6) (w 0x2b362418acb8b4a 0x2b3e2d285b30471 0x2b462e583b51591 0x120eec1dd0c71)) (q (w 0x1bc53c46618cc2 0x24e2569c0e901d6 0x168c52049398bbe 0x134426588d89483) (w 0x2b5e0ad825095ab 0x15f256cc5bf0bad 0x7c43c94adb8e6a 0x152435d4add9202)))) (q (q (q (w 0x21ac05987d68d77 0x26c615689b095bf 0x2b862e4812b0471 0x932571c5470c71) (w 0x77c1284ae583c2 0x1242573c20d0476 0xc0c1964ae988be 0x28ee51d823895d7)) (q (w 0x31a3a5ca950e95 0x94a54ac009000e 0x15fa576c1350522 0xa441264aef8a92) (w 0x2bce4d8823a95e3 0x8d257ac45f0929 0x6f430c4af7824e 0x2bee153823a95f3))) (q (q (w 0x4ba57eca1d0c71 0x2bfe11c83cf05ba 0x2c063c881f111fd 0x18aa581c04f0499) (w 0x1d3438e4b0594fa 0x1d3611e8aa48e3b 0x2a9614582830341 0x2c1e0c8819b051d)) (q (w 0xf3a584c4630945 0x1b1433e4b0b8052 0x214c12d883c8cfb 0x97412b886c961b) (w 0x189a586cb0d161f 0x158c50e4b118bbe 0x22aa589c63d0c76 0x21ba58ac4d509a2))))) (q (q (q (q (w 0x31a58bc7db0166 0x242a58cc20d0422 0x4045614b1b8886 0x58e08081629587) (w 0x85a0afc10102bd 0x146c2fa42178206 0x15d628b85748beb 0xc422b6c5170ad9)) (q (w 0x145c2b843118596 0x15be28b856e8ae3 0x1192187c2cb061d 0xb2c1864465859e) (w 0xbae16482ea861b 0x5920aec10102b9 0x4040b041658202 0x15ce28b857282c3))) (q (q (w 0x150a2a0c5150a81 0x14542a245438a2a 0x4be07f812e8a8b 0x4c2096c0ff0259) (w 0x3fc099413181fe 0x272e28b89ca8267 0x2a3a0edc0ff03b5 0x14342974a8f8a2e)) (q (w 0x14b6286852c8a5f 0x5220a2c0f90289 0x3e40a3414981f2 0xece16283b2828f) (w 0x156217bc2c305ed 0xb0416b45598a1e 0x155e287855685af 0x45a230c51108c1)))) (q (q (q (w 0x1844e4411781ee 0x275e40e89d69393 0x292a4f8c5c713e1 0x172c5644a4b8b8e) (w 0x28660cb8a189593 0x2a5a545c19f1515 0xd0c48e4a97895e 0x27ee2e389fa923b)) (q (w 0x2a42092c00b0249 0x3fc4cd4a918a1e 0x2a6611e8a989337 0x12245c0f70915) (w 0x1974002465f8cbe 0x10e3378042800b 0x63a043c671010d 0x1a540c7465d8d26))) (q (q (w 0x63e34c818e8cdf 0x75a0d8c69f0361 0x1afc13241d78d42 0x19c636a833284cb) (w 0xcca349c6d70665 0x1b7419946958db6 0xcce36f83328d33 0xeca1bbc6e106ed)) (q (w 0x1bd420143b38dca 0x100e37b84028d3f 0x1682230c70d08c1 0x1d0c2d046a18e7e) (w 0x16863a085a08d7f 0xdda33cc7690cf1 0x1d7413243778ed2 0x1a7e3ae869e84cb)))))) (q (q (q (q (q (w 0x75a350c75d0d41 0x1c2433d41d78e76 0x100e38484028cf7 0x10a33bc6c50ced) (w 0x1b1404340438d8a 0x6c636281b0810f 0x1972362c7550d9d 0x1d54338465d8eaa)) (q (w 0x19be3ab866e8ce3 0x1a02349c7570d25 0x1d1434346818e8a 0x1b263a286c88d0f) (w 0x12367c7450da5 0x1cbc0c740058e5e 0x1a563978694831f 0x197a365c6fd0d95))) (q (q (w 0x1bf434c465f8dfa 0x1af636186bc8d33 0x62361c88d0031 0xb3400c433d867a) (w 0xb261648018859b 0x62369c7ed0031 0xafc00c46d59116 0xb2e1658018857f)) (q (w 0x62167c2cf0031 0xd0c00c4337866e 0x1b5e41280188687 0x6236dc8810031) (w 0x226400c46dd90ea 0x1b8644e80188dbf 0x62372c8910031 0x216c00c46f590f2)))) (q (q (q (w 0x1bf644280188def 0x62384c87d0031 0x1dfc00c470d9082 0x663d180188e5f) (w 0xd1a00bc017068d 0x341a3473b8fe2 0x4e0098346801b 0x1b0a1a3c80d0e75)) (q (w 0x41423246c3901a 0x1b4e07a86d288cb 0xafa36ac80b0da9 0x41416742bf8fde) (w 0x1cee2df8a26859f 0x1b5a230c0fd08c1 0x200436d46d78fc2 0x1b763fa86dc8db7))) (q (q (w 0x1b8236fc8190dbd 0x204437246e1903a 0x1bd63fc86f48dcb 0x1bf237bc7e90ded) (w 0x1ff438446fd900a 0x1c363f2870c8e13 0x62397c7790e5d 0x283412940198f32)) (q (w 0x1d0619c891c8e7f 0x29d23a1c20d13a1 0x43c23b4745821e 0x43c4cf82248eab) (w 0x135426588a28eaf 0x82c10486ae8ebb 0x8b4113810d0ed3 0x28ec013812e8ef3))))) (q (q (q (q (w 0x1c443ab477f8472 0x5c44a47579352 0x1e8e479800d0026 0x1fa605e80b90591) (w 0x1fb605e80b91129 0x19ac3898a730449 0x147c2fe87650ebe 0x90a3f8c10f098e)) (q (w 0x2a7412c87731452 0x20360598207053a 0x185a412ca9501a1 0x216e2a08841837e) (w 0x3bc55580e50bf5 0x1dcc3b5867d1232 0x177c221829d153a 0x6cc09948758a3e))) (q (q (w 0x13a44e48879830e 0x964493487d82aa 0x26541134881853a 0x221612c82070ba2) (w 0x1b5a445c9b1049d 0x1632446c0a1014e 0xcaa448c4e30ab6 0x2e405e87e90596)) (q (w 0x227608f82389133 0x247642884c31091 0x265646f84c31201 0x267e45884c911bd) (w 0x274626184cf1145 0x283625884c311c9 0x289e4e081510599 0xb2242dc85b0c25)))) (q (q (q (w 0x29d61e589450772 0x2c761e4836110b5 0x2c7e42184c91091 0x1ec0778aa701e5) (w 0x2e436b4aa781e6 0x1d2c2c14b21817a 0x14d40a78a1c8e97 0x156c4488639094a)) (q (w 0x1292591c4ef08c6 0x1c542374b2582a6 0x1fc411285970d56 0x2c9e28f810f098e) (w 0x2c9a594c2d107a1 0x189a3f8c7f10b36 0x16ac2ee84ab0a8e 0x83c0178234964f))) (q (q (w 0x165c2fd4a8b9516 0x2cae388891908de 0xd8c596c1bd0a81 0x185c0db89a0965f) (w 0x16f42eb49a18c32 0x2cce2f5863a9663 0x2a2e1078a8b046d 0xcca59ac42f137d)) (q (w 0x15f259bc391072a 0x16b41f64b398a42 0x2cf609e8ae89677 0x2cfe07c80f702d5) (w 0x14ba5a0c2ff0955 0x236a297c6990e4e 0x26da393c4d1098e 0x14744b64b43882e)))))))) (q (q (q (q (q (q (q (w 0x2d1e1b18540968b 0x2ba25a4c4490f45 0xcc1754b4b8a92 0x2d3e09e8494969b) (w 0x2d4614e843b0c55 0x18725a9c2fd0651 0x10a44b54b5585f2 0x2d5e05583cc92d7)) (q (w 0x9125acc59b0481 0x4c3704b5b8276 0x2cca5aec8fb001a 0x15242474b5f8c86) (w 0xa5c3144b6188be 0x3f423787fe96c7 0xbfc3d64b6581ee 0x24ac4904b678f4a))) (q (q (w 0x2da638586ff1452 0x21fc44b851f08d9 0x23d25b5c2c1058e 0x2db628685130bfa) (w 0x17fa5b7c5df1555 0xcba5b8c2750bc6 0x172c49a4b7385be 0x2dd6202842a926b)) (q (w 0x2dde0e481cb0c4d 0x14e45bcc64312d9 0x71c5ac8b7696f7 0x19743514b598392) (w 0x19c437141f383e6 0xbfc1f443a38746 0x14b60d4852c8cbb 0x1a8e16b86610d99)))) (q (q (q (w 0x27d2366c2c10046 0x144423746e38c82 0x2dfe0e4824096fb 0x2e0607c80f702dd) (w 0x2ba201fc03f0929 0x1d3a5c1c1cb038e 0xa244d14b858e2a 0xf401f4b878b8a)) (q (w 0x2e261a582d6807f 0x11b25c5c55b0b25 0xa244b64b8d88be 0x14b434e8728971f) (w 0x143c31247298a1a 0x156c31e4b918a26 0x2e5617f84a29727 0xfa5cbc55b09c2))) (q (q (w 0x11742374b9988be 0x2df62868b7c9737 0xb225ceca2f0bf9 0x14e40974b9f8066) (w 0x2e8e010816e9743 0x3400b80130db5 0x2e9e1da8968974b 0x2a2614488191511)) (q (w 0x18a25d4c55b0951 0x3fc5cf4bab8522 0xbb421683ee973f 0x179c3134bad815a) (w 0x2ec61af842a975f 0x1c7c3a74bb3879e 0xa3429c896c976b 0x5c1654bb78b8a))))) (q (q (q (q (w 0x2eee18d83ce9773 0x18e22abc7310aad 0x5642524731921e 0x4c37a4bbd8abe) (w 0x2efe45d8017001a 0x8440518a3b15fd 0xfb257fc9350b96 0xca25e0c301018a)) (q (w 0x1143d183a705b2 0x2d541f483ed0892 0x3ca5e1c301076a 0x243c5894bc58cf6) (w 0x1c640b84bc78c92 0x7e44878afc82e3 0x5ba38cc64903fe 0x117c09e8473146e))) (q (q (w 0x17ec541846c946f 0x125257ec5290696 0x117c25a8b3d06ea 0x156c53b4bc9827a) (w 0x19242ad871909c2 0x19761da865c9797 0xaf25e6c2ed07dd 0xcb25e7c26f0522)) (q (w 0x18b25e8c4e105fe 0xe9c3d1462d8a8e 0x26ec55c4bd3874a 0xf3c1af82ea9573) (w 0x240518bd5879a 0x2f662f7861497af 0x2f6e3ed843b120d 0x27f45eec5390c29)))) (q (q (q (w 0x18cc2db4bdf8342 0x2f860098b9e8c67 0xf3c1af800d05d5 0x28a43914be3879a) (w 0x1b625f3c24117cb 0x1a2a217c437085e 0x5c5ae465b8cb6 0x5c424a4b5d91f6)) (q (w 0x5c625a845f027a 0x18fa518c4d31461 0x7e40d04be98706 0x18dc47d4beb83fe) (w 0x3fc11a4bed8a36 0x145c5f64bef8206 0x2ede5db890e97db 0xaf25f8c5af0471))) (q (q (w 0x15a431e4bf397d6 0x2fd61438a67121e 0x2ee25fbc30b07d9 0x1b925dcc2f90602) (w 0x2fe647780170026 0x116a5fdc0a30595 0x2ff62c18a35946a 0xfba5ffc3b51269)) (q (w 0x7840ae4c0185fe 0x5c2601c4a70946 0x26941d5417183d2 0xdec1964c05865a) (w 0x119628c8464980f 0x30261968029064d 0x2a6a605c0a3079d 0xf9611e83e513aa)))))) (q (q (q (q (q (w 0x15fa54dc1e30ae1 0x1ce42378ae902d2 0x303e1de82cc981b 0x18e2608c5df0c49) (w 0x10a44944c138ac6 0x19142e94c158a6e 0x2fce5458bf28c8b 0x28960a08a250ab1)) (q (w 0xb4e169852908d9 0x91260bc04105ed 0xdb42474c198286 0x52c126436d86e2) (w 0x307622483e89837 0x307e2ad84e10945 0xc3a4f7c9ef0949 0xf9c1864c218706))) (q (q (w 0x1742611c0510702 0x2a411b4c258962 0x30a616e812e984f 0x13dc615c6510bb5) (w 0x15242ef893a985b 0x15242ef8a6a985f 0x21d6059887494d7 0x271a618c5bd079d)) (q (w 0x2a1a4e3c51f0bbe 0x14c43094c3385fe 0x3045578a98986b 0x160261cc829186f) (w 0x14d44874c3b8e72 0x30fe2ad8718987b 0x269a620c049061d 0x14cc2ca49a7808e)))) (q (q (q (w 0x3116335822a9887 0x20ec623c6470bad 0x312e48d845a9893 0x177c13d83a10bfe) (w 0x1e6c3bd8839106a 0x311c32686511076 0x94402380d0989b 0x1e6c2108838989f)) (q (w 0x175c3268c4d18a3 0x1b5a626c5bd1056 0x10ec6244c538176 0x31342de882b0f7e) (w 0xe844b28b509893 0x19342eb49658a92 0x31561fa8828989b 0x2f041f6888d1775))) (q (q (w 0xfe441488270182 0x3041f54bbb87ea 0x31661da8c5498af 0xfd461c4bbb9776) (w 0x2eee5dd85a70b52 0x30e641684c31069 0x2a9415e858716f1 0x1b5a2c3ca450ac6)) (q (w 0x223410a83cf05be 0x209c0608bc1049e 0x316e1fa83f91052 0x315262ec15704a5) (w 0x316c2d4824f0182 0x24ba62fcc5918b7 0x1652497c42104f6 0xe3c1d088350a72))))) (q (q (q (q (w 0x88c1aa80ea98c3 0x11b423789890442 0x20b426185510a9e 0x147429c853f106a) (w 0x17742cb85e70c2a 0x24ac3158629166a 0x1c0437f86770e22 0x208c3ef845b0e16)) (q (w 0x24bc41c81a31062 0x20bc38e8b4a8443 0x4d40ad876d0986 0x9443148835105a) (w 0x16bc2ee85390a7e 0x185c30c80c9111a 0x31841108417079a 0x10ec49788390b86))) (q (q (w 0xa8415381a11076 0xa4415882b3054a 0x2eec3f0883318be 0x1e6c3bd87bf18b2) (w 0x312441b82591042 0xad462d42219056 0x9644108c590442 0x8864158c49106e)) (q (w 0x14c0f084a102c1 0x12863218a4486ab 0x20e43bdc5b91899 0x3044e083ec9697) (w 0x126e24d85709777 0xb32624c3a10b05 0x13c45594c5b80be 0x31861c0830e98bf)))) (q (q (q (w 0x123a631c3ed07d6 0x18aa177c54b05de 0x12f44174c658a92 0x10ec3df4c67904e) (w 0x31ae1fa883698d3 0x34405f88290ef6 0xcc41582eb00be 0x31be1fc883698db)) (q (w 0xb7423e882713ca 0x25145cf842918da 0x8cc2da82111592 0x172c054882b046e) (w 0x207c1448221103e 0x11f40974c6d8442 0xfcc4154c718066 0xfb402480d098e7))) (q (q (w 0x31cc4148c75817e 0x209c11c82110dae 0x2a416e82e908fa 0x207c56489e50b96) (w 0x2fc0684c778442 0x31ee541860298f3 0x2a42da82b9046d 0x11e40974c7d8b96)) (q (w 0x11e611c8a3b0b6e 0x31fe05f83f71051 0x31fc1f58c731051 0x2b2409782dd104e) (w 0x3152639c221103e 0x31fe02f80d1017e 0x49c6394c8185d6 0x8ca639c221103e))))))) (q (q (q (q (q (q (w 0x32046398c838572 0x2a423c82110dae 0x1024202882b0b96 0x31b4564835f0856) (w 0x88440f8c7d128a 0x31ce0198c8288f3 0x2cdc2728c2f105d 0x12b441a82eb145a)) (q (w 0x194463b86bd1076 0x20dc12f8c4713ca 0x10ac1fe8c7308f2 0x31f4564894506be) (w 0x20c4411879b0842 0x207c2e580a91056 0x97e63688390442 0x172c12f85d718dd))) (q (q (w 0x11e64158221103e 0x24d457f8c7f0dad 0x20dc41580a90fc2 0x207c2e5825f0bae) (w 0x11e623c88270442 0x11e235ec2df1851 0x97c2eb883718b2 0x20ac110881f0b96)) (q (w 0x97e1b385428443 0x11e611c8a3b025d 0x8da516c5e70c51 0x137c2ea4b378b96) (w 0x27be4f784a28bab 0x2b92614c4630905 0xed41f64ae583c6 0x2ac05186d698b3)))) (q (q (q (w 0x834581823a98db 0x31de5db858698df 0x27ba63ec04f02c1 0xaf24f7c4d908c6) (w 0x25f42be4c7f836e 0xf224bec5491466 0xb741e44c81876a 0x321653e86269907)) (q (w 0x11ba643c0c518b1 0x902644c45f095e 0x1d1a645c0f901f6 0xc41e64c8d922a) (w 0x32462de8c8f8792 0x8cc11b8211173d 0x325604582be9927 0x226a64bc3f310e5))) (q (q (w 0x324464a4c998c8e 0x102c20985bd079a 0x32762a389ee9937 0x18f264fc64d112d) (w 0x29c64a4ca18ac6 0x298404782be992b 0xf2c439887705be 0x102c64a83f907ea)) (q (w 0x326c449887b0822 0x17445c2846c9937 0xb1c16084c31947 0xbec2514ca58a3e) (w 0x11ca654c567194f 0x4841194cab8996 0x32be2ad8636995b 0x32c600b800d057d))))) (q (q (q (q (w 0x2b2206fc26b01bd 0x8dc6498cb38b6a 0x37e2e58c9501be 0x24c11b826b01b9) (w 0x24e64a85cb01be 0x12fc43f810f146d 0xc7c1b18883090a 0xfb400b82ff063a)) (q (w 0x964160888916aa 0x2ee41f640df80ae 0x10ec49788970852 0x4b406f889b053a) (w 0x21cc43b80691046 0x34443d83f907ea 0x1e8406e81950f8a 0x25400488890fde))) (q (q (w 0x325406d883f011e 0x37e42c8c9b0126 0xb1c160810f1955 0xbfc2318c0284d7) (w 0x132c439888310fe 0x208c25684d5097e 0x32d63a485d09957 0x4b265bc5df0d42)) (q (w 0x23c06d4cb9837a 0xfe443d4cbb81a2 0x32fe03480d0997b 0x9ac0478cc19046) (w 0xb7416f887f057e 0x24c41f8cbd10e6 0x1d243888c950796 0x9ae0348cba811f)))) (q (q (q (w 0x32ee16382c3169d 0x23e06f8c9b011d 0x32ac264826b10e5 0xf342e3887f1936) (w 0x174406f8c95076a 0xfd443d408f811e 0x23c655c87701bf 0x964049883e811f)) (q (w 0x23e64d8859011e 0xcaa049c2dd079d 0xa2c30a4cc385fe 0x331629f85c10bd6) (w 0x281a663c4e51105 0x1c5a664c2c70582 0xe041f64ccb8cd6 0xe042284ccd87d6))) (q (q (w 0x224a668c3ed199f 0xf3a669c08f0ef6 0xf3266ac3cd06be 0x25406d4bb39766) (w 0x2562de8c951766 0xfaa64ac3050c39 0x326c04a4cd78896 0x23e669808f1126)) (q (w 0x174a04ac4c11975 0x16fc11b45d38c8e 0x334e2a3848e9937 0x15245198a7d091d) (w 0x33662ef82c70586 0x208c5b589bd1975 0xfa402883ea937b 0x13f44de888e99b7)))))) (q (q (q (q (q (w 0x104406d49bd89ee 0x3c1da8cdb19bb 0xd842a04cdf811e 0xc1e18383ee99c3) (w 0x1ae2671c3b519b5 0xe1c2b94ce58cf6 0xdec1dd801299cf 0xcb44d283ed07de)) (q (w 0xfb2674c047009e 0x139464b4ceb809e 0x21dc43d89e519db 0x2a6c31d4cef99be) (w 0x12b42ed4a9b8c6e 0x12b427889bc99e3 0x33ce16e8480937b 0x1bb438f8cf11975))) (q (q (w 0xb0c162843507c2 0x25544114cf18166 0x337c43b87c519e2 0x21ec677888310b2) (w 0x21ec66f8877192e 0x28cc2ef8c9e8f8b 0x16f44c24c9f8866 0x33d61f9887319e3)) (q (w 0x12ec64f8a7d1975 0x208c64c8651111e 0x220c43d87c519ea 0x216466f887719de) (w 0x326602e81888f8b 0xf2c2da860d046d 0x337e0548c9f9592 0x1f14677c3f51125)))) (q (q (q (w 0x24e2e3809299eb 0xed44b5c5c312d5 0xc0466e83ee99ef 0x89a66ec0bf001e) (w 0x33744394cf984f6 0x33d443b889307f2 0x3262047c7c5011e 0x102c1e647c58402)) (q (w 0x21da135c26b0826 0xc0c195441387ea 0x30d62e08c3499bb 0x2ed62e88bb5091d) (w 0x90a67ac5ad19b5 0x89a672c0ef19ca 0x96467c4cfb840e 0x23c43d4cfd840e))) (q (q (w 0x33fe1008594811f 0x2a4680c2dd0795 0x8441de80969a07 0xf32682c0bb013e) (w 0x1a41974d078772 0x17bc5f54d0989f6 0x32c60098cb09a17 0x32c25ecc53117b1)) (q (w 0x1d1c2e84cb19112 0xc1a687c9bb1a1b 0xee40494307817e 0x2b162e08ac49a23) (w 0x344e1bd837d0c79 0x32de16382c5196d 0xca268ac29d0485 0xbfc2544d1780ca))))) (q (q (q (q (w 0x21cc04a88829a33 0x336a04ac4f709be 0x28415f4d1b8776 0x26f64de8cc69a3b) (w 0x21ea663c4e70bb1 0x33644414d1f992e 0x193444b84ad19da 0x2cc4323889b0866)) (q (w 0x34862de85d910f6 0x129a691c3bd12d1 0x139417f8c0319d2 0x34760538d1c99d3) (w 0x1c7c24784ad0bb1 0x226c2ef85490b42 0xb1c16282c30c8e 0x16f442c82071662))) (q (q (w 0x2daa2d0c77b112e 0x1c3c2ec8ab5095a 0x191c44d85df0e7a 0x225c59882c7058a) (w 0x16f43bd85a11106 0x26f22d0c859040e 0x2cc442c89490c9a 0x31ea4dec5a1107e)) (q (w 0x183444b8b6b0a3e 0xbac0038c9304de 0x2b24054841706be 0x21cc26283b5128a) (w 0x21dc598887f137a 0x168441f85bf1a42 0xba463a82be937b 0xed456480a91a0a)))) (q (q (q (w 0x20fc6908877011e 0x1dfa2d0c9bd0b42 0x30b444749bd80d2 0x2b6441f4b6b8b42) (w 0x25438d8711142a 0x13e4275882310fe 0xb1c16086510bb6 0x21cc2d0888f10b2)) (q (w 0xe942c9409596d6 0x16541be858c8b43 0x13b416e8326942b 0x14125b5c2f9074a) (w 0xbec1964c7582ce 0x17c1bd83289a43 0xcf4692c0bf07de 0xbe405380a1078a))) (q (q (w 0x34a602f833c9a4f 0xafa695c2f907d9 0x34ac696c0bf0176 0xed469383cf05be) (w 0xfe41fa887310ee 0x170c21384291962 0x254449887b0fde 0x26ec65d8cc09a4f)) (q (w 0x220c25885d10e8e 0x21fc16f8d2d12d2 0x21cc42c8093079e 0xfd443b83b507f2) (w 0x32ee04a889310f6 0xc0444284ad0655 0xafc3d0827b00be 0x29c05083c5107e))))))))) (q (q (q (q (q (q (q (q (w 0x225c42c80990152 0x21dc1fc88731a4e 0x254449887b07ea 0x25c18082be8f43) (w 0x33060478d2d07da 0x2bd424781131449 0x1a844dd84730bc6 0x32dc3a487470e22)) (q (w 0xcc416184b10ba2 0xb0444387eb058a 0x2544498ca5058e 0x330a160c859040e) (w 0x194160888309c2 0x329441f888f1982 0x21fc2d485cb0786 0xed43d080931976))) (q (q (w 0xfe41fa887310ee 0x225c04a889310f6 0x29c4f442c19a4e 0x17403182be8663) (w 0x23c68284128787 0x23e04a889310f6 0x8e408f8d2d0825 0x1e8604a889310f6)) (q (w 0x37e04a80df1125 0x1014443c30f07d1 0x27a666a842b067e 0x604533814f0b6a) (w 0x2e7c6498bff056e 0x21dc56880bf1a5a 0x22243f787a101be 0xf0c2e580a91a4e)))) (q (q (q (w 0x208c12c883f011e 0x25444982c104b6 0x23c1e180d110b2 0x964411883f0152) (w 0x25444982c104b6 0x16a4660408f90b2 0x23c1e583cd05be 0x192431c408f876a)) (q (w 0xb0665e889281bf 0x26ac15f43c3812a 0x23c05380a11a5a 0x104c1da83c310e6) (w 0x23e04a889310f6 0x265a04ac5c3132d 0xb7464043c38152 0x2a1c694832a8827))) (q (q (w 0x22243f78bb91962 0x1a454c47a1811e 0x854050809690b3 0xfac5e08411057e) (w 0x23c06087a10776 0x47444584508f43 0xcd444487ef1532 0x23c06083eb0672)) (q (w 0x121415f8215077a 0xcac1ae830105fe 0x1e863d0808f065e 0x8541de89691531) (w 0x1e84034805f057e 0xfaa3d0c08f0182 0x29c0684a258776 0x1e8465bc065194b))))) (q (q (q (q (w 0xb023d0c08f0182 0x1e863d088731566 0x120265dc21504a1 0x169c2d884871972) (w 0x1e863d08caa997b 0x224a660c0a11a21 0x313a3d0c7a11566 0x347c43b4c4f817a)) (q (w 0x347e61883b51a23 0x14c693c2b504a5 0x34ae05e8c871a53 0x28405382bf1a22) (w 0x13c404785d71a3e 0xb043d0c7a10b76 0x2f0405382be8583 0x21cc1da8cc1079e))) (q (q (w 0x224c655808f0582 0x2a3a160c5c70f42 0x16f462347a18c8e 0x337c664883e9957) (w 0x261444b87111046 0x2d8464b8cd90e36 0x16f42eb887f0586 0x32ac44d8433095a)) (q (w 0x220a160c2c113ca 0x33bc4f282c119da 0x225e03489d88583 0x325e1f98c2d10e5) (w 0x224a66cc4df1855 0xb0444783f5192e 0x3442d488588583 0x2f044b48d1d079e)))) (q (q (q (w 0x3041fc8873076a 0x21661608877011e 0x94a676c2a708a1 0x19442814cef854e) (w 0xf3c6958d1c9a23 0x23c2de8b31076a 0xb0443b88591126 0x21660a982508583)) (q (w 0x347e05485cb0471 0x21ea695c5a712d1 0xc406842c18582 0x1245dd4d2d8052) (w 0x34740684d2f808e 0xed41f68bc1063a 0xfe443b88730182 0xb04047887b07ea))) (q (q (w 0x34ce19c84509a63 0x34d6543831b13c9 0x34d415f83b51781 0x224c16080c11a5a) (w 0x226a15fc08f1a62 0x1c3c4dd8b61188e 0x220c054883f1992 0x21fc3f4882301a2)) (q (w 0x2614256832509ca 0x16f44f282dd05be 0xafc43b8c97111e 0x224c16087ef0586) (w 0xafe43d808f1a62 0xfb45988d291a39 0x34c444980c1076a 0x21cc1f98877011e)))))) (q (q (q (q (q (w 0x32c2160c87b057e 0xb044cb8cd5080a 0xed41f583ed0702 0xfcc43b80c10b7a) (w 0x224c43d82bf10e6 0x1aa15fc08f1a62 0x34b40688d2f063a 0x20fe0548b868583)) (q (w 0x8e243fcc7f12d9 0x220e2e48121013e 0x4b24dec9bd01a1 0xc2c60741bb8376) (w 0x8d2607c3ef07d6 0x25d211ac121041e 0x16e42ec497583ea 0xd5c1ff833298ff))) (q (q (w 0x325e019812c86af 0xbba658c46312b9 0x133c47242ef8972 0x99c0d04cc9897a) (w 0x99e30b8613037e 0x2fe6477800d17f1 0x17f4010866106ad 0xd5e11285ff044e)) (q (w 0x89a68ec04b00f9 0x171c20947698ed2 0x30761dd8c1c8827 0x177c4efc27b13bd) (w 0x34c60528a3a9a53 0x12fc47282ff14fd 0x29fe2568b1515aa 0x180a658c4dd1961)))) (q (q (q (w 0x26a413c8225035a 0xae44d14d359232 0x3e43dd8a130fce 0x177c3cb86a90fc6) (w 0x1f8c2df80f701f6 0x205c2ef87970d52 0x191c326881b0ff6 0x93269bc0f701f6)) (q (w 0x3d410685cb14d2 0x2945704a699012 0x2f405c86d31a73 0x16fc6264d3b841a) (w 0x3e417884949a7b 0x147c2374d3f81fa 0x350e3238ad89a83 0x1dbc519843b0f75))) (q (q (w 0x3e42a484910e3e 0x34442eb4d4581fa 0x203c27c84eb09ee 0x177c2df84ad1a8a) (w 0x200c3fd8d3d102e 0x16fc2ec8d431036 0x1e5c21085fa9a23 0x147c5b287150ec2)) (q (w 0x137c26c880f0ffe 0x1fec6888949095a 0x205c6a1881b0bbe 0x2a0c2fd4d119a7a) (w 0x2a0e3ff851f16ca 0xa845338af70341 0x2a0c69d823b15ce 0x202407a87970842))))) (q (q (q (q (w 0x2bde2e585df041a 0x26f269dc0c107d9 0x30427685cb0152 0xfd41fc87f70fe6) (w 0x204c1068af7101e 0x1b4a57bc4ad1a22 0x15242484d3d80be 0x1fea6a2c8031a87)) (q (w 0x2ac44e4af795ee 0x26c4126489d8b96 0x3d411c8a3b02f2 0x2c0a6a3c20d1012) (w 0x2a451d8af31362 0x172c106880901ea 0x28ec05c8af29607 0x3d458186d30146))) (q (q (w 0x2bdc40d820d1012 0x37c28040a38b96 0x34440928a6915ca 0x28ec4d88ae11a8e) (w 0x3d410685cb0156 0x2bdc40d89371012 0x29a428240df8146 0x3d451d8ae11362)) (q (w 0x351c688820d1012 0x206c2e580a30156 0x205a051c0df15ee 0x2cfa051c0a3107e) (w 0x1d3c2e840df83e2 0x2e436941258d1e 0x52c5334a69817a 0x47c0318233030e)))) (q (q (q (w 0x202407a8a69014a 0x299c11940a38146 0x28c573880901ea 0x2bcc08c8aba95e7) (w 0x8ec573880901ea 0x2943694abb8146 0x54455d8af3813e 0x28e10680a304a2)) (q (w 0x1fea55dcb2b0e91 0x2c0e3fb8af787ea 0x2b9c68888130182 0x564152824c9a8f) (w 0x352e1da80929a93 0x200a6a6c5df1035 0x3e417682ff15ea 0x1b4c61981609a9f))) (q (q (w 0x304032805f04a2 0x28e6a380a3041a 0x28c06080a901a1 0x30ce1fc87fa8147) (w 0x204c0518d478fe6 0x34444098b031a22 0x4842988c288147 0x132425e87ff1006)) (q (w 0x203a6a8c4ad0b8a 0x34fc2a487f309ee 0x12b407e80f90922 0x35562da82389aa7) (w 0x324a646cc8d0ba1 0x53c0aa89fd15e6 0x27f62318187090e 0x2bce00980170da5))))))) (q (q (q (q (q (q (w 0x35444074d57801a 0x13543ef4d51899e 0x53c0c14d519aa2 0x48411a81a112ea) (w 0x134425b87df1006 0x3d4298853f101e 0x12b414485c51012 0x356e2e285d69ab3)) (q (w 0x13dc4018d3f0fe5 0x156c5224d5d89be 0x2b141008bf29abf 0x202407a8289057a) (w 0x2d545794bf38b8a 0xed467b8bff084e 0xfe43fb87f30786 0x1fec2e2880907ea))) (q (q (w 0x2fc05d86d295e7 0x1fcc5d38d6197fe 0x358e1fa83f90fee 0x35963fd8d5b1026) (w 0x3d45f98d0b0579 0x32fa5f9c2891012 0x1f7c1fc87f30152 0x342e05187e704b6)) (q (w 0x342c3fb8d610fe5 0x1fec6b0c3f507f2 0x11ca6b3cd5b1026 0x24c16887ff0962) (w 0x1fcc05483b515a2 0x1c441fa83f90fee 0xa446b38c8b0d66 0x1f9c07e80f717e6)))) (q (q (q (w 0x356c40987fb0146 0x200a5f9cd651006 0x203c2e884b71ac6 0x356c40987fb17e6) (w 0x1a409089fc9acb 0x1fcc3ef88030ffe 0x354426884b70986 0x171440480f5095a)) (q (w 0x2fcc4078d5b1026 0x7a414482bc93fb 0x322c1488691167e 0x1f9c6b287531452) (w 0x1eea59fc9fd0146 0x28c3f38d51853a 0x11bc28e8b8e9acf 0x1c442e280fd01ee))) (q (q (w 0x359c40d89fd0e92 0x28a405187e71916 0x25d24fecd650ea6 0x1ffc14482bd046a) (w 0xa4459f87df13fa 0x35943a98a291916 0x1f9c2e2880901ea 0x15245a842358146)) (q (w 0x2bcc6b1881b1006 0x2fcc4078a290ee6 0x356c40987bb0ff6 0x91a4fec0a30fce) (w 0x342c40d80ad053a 0x1fec07d80f915e6 0x356c40982350f76 0x8d64fe80a30fce))))) (q (q (q (q (w 0x27f628e826f0c35 0x2b3609084f51599 0x204a579c3bd0da5 0x118c5ca4b3f8c9a) (w 0xece34a83b2971f 0x1dda34acd511915 0x2fce0f485810742 0x1fcc3ff8d591599)) (q (w 0x134426784c30fbe 0x193c326880f1026 0x2b3611a85c50512 0x1d243ff871108e5) (w 0x2b442e882d105ba 0xfe412d87f70fe6 0x3dc326881307ea 0x1fec05187e701fa))) (q (q (w 0x324a051cacd046a 0x2a4068860d017e 0x1fcc56880690786 0x17141fa83f90fee) (w 0x1fec05187df046a 0x2b3658284908147 0x28e11a80a3167d 0x350a11ac6471035)) (q (w 0x1892582c0fd01f2 0x1fea59fc5df0866 0x342e68888131ac6 0x4a619cc331025) (w 0x2aec2e84d43870e 0x2e145b24d598a3e 0xee457f4d5b8ba2 0x1ffc28f8b6495ff)))) (q (q (q (w 0x19242ad8a209ac7 0x359e034818a9acb 0x204c1da80931a8d 0x204c58180a91a22) (w 0x30943ff4b039a22 0x204c68588031606 0x35844094d699a22 0x35863fd8d691a22)) (q (w 0x177c2f0872b0ab1 0x14a440387eb031a 0x1d243888b650a3e 0x12441ba80a3102e) (w 0x35843a389bb092a 0x2c0c3ff84b101fa 0x34444098d0b1006 0xeb456440a381f2))) (q (q (w 0x11cc16880a30d42 0x12c46b087490e22 0x342c4018b030ffe 0x3dc07d8d111026) (w 0x9ec3cb40a381fa 0x3ec04c822b031b 0x1cae05187e301ee 0x11cc237852905ad)) (q (w 0x607e80f70002 0x12b426589e51025 0x28c0c687e28fd7 0x204c12c87e6900f) (w 0xf3416f85bd14d2 0x279c05187e30796 0x1cac48c806901a2 0x3dc05187e3044a)))))) (q (q (q (q (q (w 0x2afa581c0fb1352 0x9744098c310fd6 0x201c1128b030fbe 0x3ec3f980930ffe) (w 0x28c3f180fd01ee 0x1fae4d4872b0e22 0x24642de89e70799 0x204a403c9a90e56)) (q (w 0xeb43f5880707ee 0x63407d80fd0d42 0x8923f5c0a30fc6 0x147c407418d831a) (w 0x2242403c7ff16ca 0x6324f3cb23187a 0x1f8c07b80fb0b9e 0x15842d045cf8146))) (q (q (w 0x173c67888128b43 0x2afe2de85d28b9f 0x120429a86490e61 0x156c2e382dd08c6) (w 0x134440187ff101e 0x2afc40984bf0996 0x202407a85cf0fbe 0x12b42ef881b0bba)) (q (w 0x30fc32489e68b9f 0x200c3ef880f0ffe 0x12f426a84cf0992 0x174a398c80901ea) (w 0x1cc440985bd095a 0x177c40d85cf0fe6 0x177c655881a8b9f 0x3ec07b818c8ba7)))) (q (q (q (w 0x1cc64d480a30fc6 0x684031811b0315 0x5440a589750da6 0x93c12982150426) (w 0x279e153880901ea 0x19242d083110655 0x358c1fb880f0fe6 0x62c0a980330246)) (q (w 0x18c05e83d50312 0xd255fc9e714d2 0xba4091848504be 0x8040fd880f1ac6) (w 0x279c5348063157e 0x9643ef87e70e56 0x28c3f1873104ba 0x173c2ef881b0bee))) (q (q (w 0x1fac2e988130e22 0x13d4403425f9352 0x1f7c1fb87f309f6 0x28c3f1873104ba) (w 0x174c40987110b9e 0x97e12f89a90fd6 0x121632284ad1ab9 0x1f9a2e7c4d10ba1)) (q (w 0x354c11a45d3848a 0xf3211ac4e51006 0x2a0c39e8417075a 0x191c395881b0bbe) (w 0x358c38b870f0cd6 0x1fcc69f880309b2 0x3ec59889e5046a 0x16f412f871b01fa))))) (q (q (q (q (w 0x30aa11acaf71026 0x206c66c88031aa6 0x1c6c11a880f090a 0x2bdc40985bd04be) (w 0x8d425689e4846b 0x26da11acaf71026 0x264536425f84de 0x19163838720890b)) (q (w 0x8d611a877b102d 0x32d206fc0df0eed 0x158c55247eb9352 0x8d41fa8812900f) (w 0x28436942358ff6 0x1282534c0a7136f 0x151c40d8a6d854e 0x3f407c8491160a))) (q (q (w 0x33465d86d2957f 0x54c0c48c9900c6 0x176a57bc20109c6 0x2a6227cc65109f2) (w 0x2cc2581c5a70b52 0x13646a24c2b8ca2 0x1aac4dd87151ac6 0x203c07e80f90d4a)) (q (w 0xfb261ec4ad1856 0x1f9c06082c18582 0x2a0c27987df04ae 0x34dc1e783cd082e) (w 0x206c2ef8c3d0e56 0x1dec40b85d7188e 0x203c05187e3095a 0x1fdc2de83b51856)))) (q (q (q (w 0x355a395c9e5046a 0x3042e94a839012 0x9bc5a145d3815a 0x1c1c1158b6508b6) (w 0x1c6c390866b0e22 0x1f8c07b80fb0e46 0x54c5dd4c3d8146 0x30f455f8d4f1006)) (q (w 0xe84068809908ce 0x30403487fb0eee 0x257a3bbc2350fee 0x2f3c315495f88c6) (w 0x1ccc3b7822b17e6 0x1c8c4dd871f0cd6 0x257c4018abf0a92 0x3dc07d87770ffe))) (q (q (w 0x1eec21d80d10132 0x279c40d80690ff6 0x1f7c11a87f70182 0x1f8c12c87e704ba) (w 0x2afe39588130146 0x12dc3ff895f1005 0x1f7c3f38abf0986 0x28c3f1825d04b2)) (q (w 0x1cac40982350fee 0x2afe032832a92bf 0x2ec6914bcf85c2 0x26941dd8d4297e7) (w 0x2fc4d3896907de 0x128c5e78bf30da6 0x1fdc404846305fe 0x26ec5824c3d846a)))))))) (q (q (q (q (q (q (q (w 0x174460e87471036 0xcb44d2837b0026 0x2fc180805f07de 0x12dc11a87f71012) (w 0x1cac4098c3d1006 0x12dc6878b049977 0x204a582c72b1026 0xfb2685c72b1a1e)) (q (w 0x12541768bcf15e6 0x12dc07e80f91a16 0x200c65d872b1026 0x8d43fb895f187a) (w 0x1adc1768aa295e7 0x1f9c3698245179e 0x2bcc05680c10176 0x30f440184b71976))) (q (q (w 0x1fdc07e80fb01f2 0x257c3958813046a 0x1f7c3488b809547 0x174402b80690ea6) (w 0x27d42258a83134a 0x2ba46a78547183a 0x2a8c3ff84c301f2 0x2c1440d872b1026)) (q (w 0x2bce11a87f712be 0x8945b2826f1689 0x1c8c38d866b0e22 0x3ec582881b15e6) (w 0x170c05187e301ee 0x2a8c3ff84c312be 0x1f7a579c72b1026 0x3e402b806902de)))) (q (q (q (w 0x3e42e94b4581ee 0x174e11a87f701f6 0xfbc1dd837b1505 0xcb44d285d312d2) (w 0xbfc5148691168a 0x34f25a2c2350fee 0x11cc168832b00ca 0xbfc5f98b450e2e)) (q (w 0x1ffc2618af31006 0x3f407b895f1546 0x1cac40982350fee 0x1cac2e8881292bf) (w 0x1cac40984cf0ea6 0x2bce3958c329547 0xc1432a82a50ae5 0x54c5dd825104a6))) (q (q (w 0x2bcc3f94b458182 0x15d24afc80f12be 0x2d962c6859506fa 0xa9415081a10a72) (w 0x2a925e7c80901ea 0x2f3c15e82530296 0x279c1008af7179f 0x9643ef87e70182)) (q (w 0x1f8c40480f504ba 0x204c11a87f70146 0x279c5e74c338e56 0x279e40480f50402) (w 0x2e04114805713d9 0x17443a986910cd6 0x200c4f387df097e 0x28c3f180f701f6))))) (q (q (q (q (w 0x1cac409895f1866 0xed416083ce93cf 0xb0611a87f70132 0x13543ff8c3d0fe5) (w 0x2f3e39588130996 0x8a44d487490ba2 0x279c57b87df0582 0x1cac40980f701f6)) (q (w 0x30cc2e180a30fc6 0x354440d42c192be 0x1cac646881293cf 0xa446af89e695ef) (w 0x2f3c57b8c8b13cf 0xb043f3895f1866 0xfb41c0801695ef 0x335421386d3181e))) (q (q (w 0x17403183b5079a 0x279c4a9809901a2 0x3d407c8af70fbe 0x28c3f180f71012) (w 0x1cac40982350fee 0xb043f3895f0b86 0x3440348d4693cf 0x2bde39588130132)) (q (w 0x1eec14e85871035 0x3e457b89530522 0x1f8c07b880901ea 0x170c39588130146) (w 0x161e16087e712be 0x2a94541853716f1 0x2ccc2b185610892 0x1fdc40480f5148a)))) (q (q (q (w 0xa446a8881b046a 0x30f66468a0495ef 0x161c3ef84bf15ee 0xb043f389e71006) (w 0x1f8c395881301f2 0x257c61985c30146 0x161e1da89328583 0x1fdc3fd83f90fe6)) (q (w 0x26a41148099046a 0x1f8c07d872b1026 0x1acc499c0f70146 0x2fc05d85d30da6) (w 0x170c4af8c330582 0x204a160c2350fee 0x1f7a4afc72b1ab6 0x2a8c3f984e901be))) (q (q (w 0x19ac34782c1095a 0x13a46a340df8d56 0x1cac409825d0fbe 0x2a7a4f3c0a30fc6) (w 0x136c4b4895f0b5a 0x170c1378af30fe6 0x1fdc07b80fb044a 0x12b405187e3046a)) (q (w 0x37a54fc2c113ce 0x203c54f82c113ce 0x1acc2e1893281bf 0x2fc05d85d30da6) (w 0x279c11a87f701be 0x112c54140df8582 0x25b431b83630892 0x124413785470c2e)))))) (q (q (q (q (q (w 0x1d1c33589bb044a 0x3dc07d80f90ea6 0x12b405187e301fa 0x17ac11a87f70582) (w 0x204c16084ad0ba2 0x200c582881b0e56 0x37e2e1880f01be 0x1fcc27a87770ffd)) (q (w 0x12b412e87df07f2 0x37c12c87e70582 0x28c3f1872b1026 0x298421687fb101e) (w 0x37c12c87e70182 0x1cac40982350fee 0x204a06fc0a30fc6 0xbda3bbc72b07f2))) (q (q (w 0x124439283750d8a 0x11cc1a9852d092a 0x1ffc4af880302d6 0x13ec27684e10fbe) (w 0x1c444dd87770fe6 0x1d4c3a487470d22 0x3dc00180f90ba2 0x1cac409823501fa)) (q (w 0x37c2bb82c1095a 0xfe43f9452d902e 0x1f7c3bbc4fb0e4b 0x28c3f1852d04ba) (w 0x37c160872b1026 0x2e9a06fc7fb102e 0x1fdc1fc87f30ba6 0xb063958813046a)))) (q (q (q (w 0x1e5a296c0a71765 0x1f8c07b80fb0d52 0x19ac0c649338146 0xfb417684990e46) (w 0x3dc07d80f90ba6 0x1f8c11a87f701fa 0x1c6453b495f8146 0x2a0c24a8547095a)) (q (w 0xfb422482ed12be 0x3d407c8b5507d6 0xed43f980fd1012 0x174c38d82350fee) (w 0x1cc435982c11006 0x1cac40980df07f2 0x1fec06f89331a9a 0x34401789b681fb))) (q (q (w 0x13ec0348bc10316 0x1fec1fc87f3076a 0x1f7c3f382010182 0x1f8c07e825d04b2) (w 0x204c11a87f70146 0x29a406840fd8e56 0x9743ef80691782 0xed412c87e70182)) (q (w 0x1cac40982350fee 0x1c94404c0a30fc6 0x1742392c72b1026 0x1d241608803096e) (w 0x203c39287310d66 0x1cac40980df01fa 0x202458240df8ff6 0x2d141fc88030fe6))))) (q (q (q (q (w 0x1fdc32787fb101e 0x37c3958813046a 0x29f451940fd8c3e 0x1fcc40489328583) (w 0x205c2ef87fb07f2 0x3f6395881301fa 0xdd417b86c50d8d 0x12c45748af50002)) (q (w 0x204c11a800301f2 0x171c1e640018e56 0x2a0c0608ccc8007 0xed41e68cd5084e) (w 0xdd62e182350fee 0x28436981511a4d 0x1fdc1ba80c1014e 0x194a1bac0df046a))) (q (q (w 0x204c30f80df0eee 0x3f43fd83750e56 0x3e46a8895281fb 0x204c07e87e701ee) (w 0xdd605187e30e56 0x2e9c3ff80011005 0x1fdc1da83130126 0x245434a4001846a)) (q (w 0x204c07e87e704b2 0x194e05187e30e56 0x38c21d829d19c9 0x3443cb87bb015a) (w 0x8941fc87f300d2 0xdd404c86530d4a 0x3f43f382590ff6 0x28c3f180f701f6)))) (q (q (q (w 0x93a07ec72b1026 0x206c0608375854e 0x8d43fb85b501fa 0x1a560318ca48ca7) (w 0x2a0c10a8151066e 0x1124225824f04a6 0x194c06083eb0c5e 0x37c11a87f701ea)) (q (w 0x37a07ac0fd1036 0x37e07e881b0c86 0x1fcc000830114d1 0x91405683f907da) (w 0x1aac48a89bb0e2a 0x96407d80f90d4a 0x3d43f380a30fc6 0x1fdc1da872b1026))) (q (q (w 0x606f8817046a 0x3d43f382590319 0x28c3f180fb01ee 0x205c39588130002) (w 0x1a92000c7fb01be 0x2f3c40140df8cda 0x1cac40984ad097e 0x34207ac0010fbe)) (q (w 0x2e0402b8a290ba6 0x19ac11480990d22 0x1f7c12e85d10ea6 0x3ec39588130002) (w 0x3d407b80a30fc6 0x28e16384608003 0x331207ac5bd132d 0x19046af40f78c86))))))) (q (q (q (q (q (q (w 0x3ee2e583c281f3 0x2ba207ec4b115e9 0x12c45cc418d8962 0xb1e1da8cd6846b) (w 0x2d5a1e1c5c117b1 0x139463f44618b96 0x194e21387408ba7 0x2f5a336c4af16c1)) (q (w 0x5457f46c78b96 0x1c962688a7e8da7 0x21f2395c6431335 0x2a453a4731800e) (w 0x14be286852e8e83 0x31ca3bbc34d15f9 0x19245db47978062 0x1f7e2e58cde8f77))) (q (q (w 0x28da3f1c5c517bd 0x192463b47e7896a 0x113c19f84528fe7 0x114e1088882889f) (w 0x1b1a3fbc4b51679 0x18439846c78772 0x1fee19d8bca8e63 0x23523f9c5c50fe5)) (q (w 0x28e23ffc4bf0996 0x275451348038112 0x281a404ca8707da 0x5c5f0480f88be) (w 0x205e5608c669027 0x98c040803f0d5d 0x5ac11482250392 0x1a443358a05048a)))) (q (q (q (w 0x409e82071452 0x5ac0d382248d5f 0x81c348866b0d5e 0x196c0b546af827a) (w 0x4f425a8b8303aa 0x20432f465b8fee 0x11cc1228023007e 0x26a438889150452)) (q (w 0x23c103868d0d16 0x12d4087845f047a 0x8a2011c001027a 0x81c33586af003a) (w 0xb5a040c23d011e 0x11bc00f831706a6 0x5bc040871708e6 0x125434d86cb0046))) (q (q (w 0x196c22f813d096a 0x1fdc287810f040e 0xec435f40238002 0x1b2416b43b18bd2) (w 0x196e1a985e98db2 0x8c32d83b10d45 0x11bc18b83530352 0x23c040871708e6)) (q (w 0x1fdc2878bc9047a 0x12540b7803b02d6 0x422f813d096a 0x1a5c29185588077) (w 0xc5e000872d0a1e 0x11ca1d8c1150451 0x12422acc2291996 0x72c0e4865b93f2))))) (q (q (q (q (w 0xcc23e82ea8393 0x2b24351ccd50397 0xb32357c0a90b96 0x16d4013877f00ba) (w 0xbc424746bf81fe 0x231c3fb882a8d93 0x235c5d2472d90c2 0x8cc0198ad09037)) (q (w 0x2fc05d86e090fb 0x6cc15782bc9107 0x1740978191032a 0xe044d649339a5e) (w 0x34141de83ed07d6 0x220c06889330dc2 0x20ea43ec23310fa 0xfd448249338996))) (q (q (w 0x21f446185a90bae 0x2fea43ecb3711a6 0x265e1e6895f8156 0xa1c533890f1941) (w 0x2a42e584789337 0x299c0a789e8935b 0xadc1a28a950302 0x172c64780d11766)) (q (w 0x83403180070016 0x2a408f82330512 0x227644e85b5126a 0xf424dbc36500e9) (w 0xcdc1a182c90856 0x10ec21a88c293ab 0x1f2c21987dc93cf 0x108452749e793ce)))) (q (q (q (w 0x236426488aa93d3 0x1afc4ea49d193a2 0x1afe07f80a90b96 0x1e924fcc4210f69) (w 0x5340c04a078842 0x28065008aaa944f 0x11da51bc4530d8d 0x2334506851f18f6)) (q (w 0x293c469899b17ea 0x2e420288b310c2 0x23445d988cf1a0a 0xb444aa826b137a) (w 0x41c13782890572 0xf3c46286c7082e 0x114c3a08d1f046e 0x172c00782110772))) (q (q (w 0x1f343fe88cb0152 0x8fc5534453913a 0x180c1ed834d03de 0x2ba42be857f0ba2) (w 0x1cd43a48761091e 0x1c4438a867d1376 0x117c64487170e1e 0x233446388c50a3e)) (q (w 0x158c2b481070242 0x79c0c084ad0a8e 0xac415b88d10312 0x232c137828914ce) (w 0x266e00087fd1192 0xbcc1cc81ef1311 0x123c2be857f16e2 0x1c5438d87350ec2)))))) (q (q (q (q (q (w 0x147c1fe84751656 0x151c4688bb308be 0x1cac0e288c7119a 0x105c4e489d903ce) (w 0x684256890f05a2 0xf3c4a286af12ea 0x83c3a181070232 0x8dc11988c50b6a)) (q (w 0x172c15f899b195a 0x1ea43fe88c91196 0x12c05687cd0f0a 0x22cc05e8861009e) (w 0x2a402e80d1017e 0x444e84530e12 0x11cc3b3862a83df 0x231c466845f0a92))) (q (q (w 0x12b416889c913b2 0x41c1e786af12ea 0x23142da820f0e86 0x172c65682370466) (w 0x110c02787fd1196 0x234c14e80bf1166 0x2f443087cd03de 0x1c24054805d01a2)) (q (w 0x23321ccc89d08a6 0xfdc43a88a113b2 0x23440c08121118a 0x234c1cc8289056e) (w 0x13c3e687a903de 0x2f443080bf1166 0x1c24054805d01a2 0x2cc20f7c89d08a6)))) (q (q (q (w 0x261435743998572 0x326c11985b50e86 0x2fc0f788cf0732 0x114c384805d01a2) (w 0x227405485cb1196 0x2d4428f894683df 0x151c388892b08e2 0x116c0f387010dfe)) (q (w 0x21d443e43fd856a 0xaf430a890f1206 0x239c1d0845f07fa 0x13a421a854111fa) (w 0x1f6445f89d9095a 0x1d0c4ba81a10f1e 0x1ed405f804b009e 0x34447988db10da))) (q (q (w 0xb2420b8069130a 0xf3c4a282eb05a2 0x83c083811919aa 0x8cc2d785b50422) (w 0x32b411b8bef1346 0x32221fec0a90b96 0x239c28f845398f6 0x11c627d84e911fa)) (q (w 0x22b41da83f3117d 0x1ed421084710d5e 0x9bc1cc88db1206 0x7bc1fe81070512) (w 0x1afa238c121113a 0xa2444e81891932 0x1a436344758242 0xadc090818908ea))))) (w 0x8eb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,35),(1,125908847050900),(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,80273342496796),(17,7261357684282907819923501408944169),(29,487333532955966191557898434356806246760452),(31,13208337187768711176199),(33,130868802688602808906743815),(64,4828598637445691263816346489817705039756820489),(67,130869245464505973024653331),(71,1491011),(73,125908175888532),(74,139102986625172),(81,222108194734179),(111,11400340069371561164822),(122,136903963369620),(123,140204712960173),(124,1148557009375518910),(125,14765711541),(126,13208413748962578186278),(139,10773348923201055662084),(146,163285597749304),(150,810742502202318980),(151,1026915284316102788),(152,1026919682362613892),(153,1026919682631049348),(162,10846928735012546469894),(163,10847144907794660253702),(164,10847144912193109417990),(174,819750800968704134),(175,1035927981531660455),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(182,130870057112246264401264648),(184,438261907473437279668800921608),(198,13208413752811003355174),(199,14794766160564486242338),(216,130870204740245898366582796),(221,810740302977540228),(228,7261870192367526539034915118637094),(229,1049450876786745509),(233,11437233557518980341775),(235,128452426897000134244352014),(237,1053947328648847525),(238,9445881521095975510191),(247,12148088928),(249,277330607474187983474303189008),(267,837769598330101906),(272,11274756136),(281,103366241058964),(282,13208413748962577801223),(285,104465887043734),(303,1153060607592603709),(306,126035017979635242799349786),(307,5192923331761572821935160869372066),(309,1098988821339660436),(351,67),(352,13245334269153927553118),(355,140202162643094),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(361,107599010100150317097787465),(363,1459208065542299652),(373,1026932878649892996),(375,13208377720165357969481),(379,12027664488512367419398),(387,122060220784775),(390,963883583378350214),(391,1035941177416278150),(392,1035945575865442438),(395,980486596373007170792585642030),(408,134155788238981),(409,15053020595190753755202),(411,923326993851793540),(414,932334193106534532),(417,986377388634980484),(419,119860593524899),(426,131404995559591),(427,2329623706497693630171575685149001110909241566817459257350),(438,13208337187768711651407),(442,140200014921878),(443,124825649582289029129879566),(460,2039997),(465,2271892346101135253292025345753104),(472,93091014604860055328292869),(473,262470492332655769768214151186),(481,9445872508951535780027),(485,14765555860),(489,138005085651092),(498,69521167678161807717236870),(510,6936791016164937367649),(513,129661795582611912733114394),(521,125908847091913),(535,119688342092277903713206338),(551,17047478486),(553,309519165960709828213360525348),(560,120960373399685),(562,15436906723),(568,1049438230322389112),(570,8560140530047950045349),(572,73752887527039391577047172),(578,14764515349),(581,231981141728482844655400983932343267865469223761395716),(589,8855513643798457016494),(592,140204713033918),(636,16712081577),(662,1135041261147406469),(663,307042076661112988414421516332),(672,1080994217999302828),(673,1135039063399170220),(674,1135037413527748780),(683,15053047628335000698926),(684,2109620692288900960889202582781972),(694,1144046262788341966),(695,1144046262788341934),(696,1080995317645164718),(697,1144046262788145326),(698,1144045712428351662),(707,1098996520068481157),(709,633898146676459638311108575432),(716,1720444882952806462),(720,77380661380308926490812592),(743,1693419987928547369),(745,139104932913353),(746,1153058410181042407),(756,262470492037476336092465086468),(762,1144052860663316666),(768,2535603289261842429467073706270749),(780,1153060608667254972),(782,1148536116574019782),(790,14094388902452215398462),(793,77078024029476705575362738),(802,2941281),(809,1153060609002791112),(810,1071984270166614182),(811,14093884496544566927422),(812,14647012050793696116740),(813,7261870194180952373618037546737702),(814,127008492937417),(815,14942159955973048942596),(816,15089733908562725355524),(817,9224471039422762541239),(818,126035128795207673676472340),(819,202868016349240),(820,3514653),(821,3547445),(822,13208440776058035019846),(823,14499618255385133416482),(824,14352044320389790793794),(826,139647976980532),(827,3547421),(828,3383583),(829,3514655),(830,3547423),(831,1153061708313116883),(832,3252517),(835,3252519),(839,3481897),(840,3547433),(841,14499618272979467206722),(842,11342626949),(843,14610298719827390726178),(844,14942340130748496445506),(845,14905446625006743552034),(846,15089914065743839068194),(847,126035018123768025208995866),(848,1878068121400131634),(849,73753072125096614440509588),(851,125908846542981),(852,309521885637763895933809229853),(856,118211593625623),(858,3137847),(861,2576175538829575279709225532833823),(862,905331838540906661),(865,129202415255684),(866,3187015),(867,125357748822163),(868,108202919607636519910301769),(869,3318085),(870,22972247214591635890520070),(871,3252551),(873,110513066672275),(874,80273342496875),(875,756685010740740136),(876,14610298737421724516418),(877,1026900988382969956),(878,900800198816596040),(879,1134987379439861884),(880,1143994578694602878),(881,1148557009375576286),(882,1080944183911415920),(883,3383639),(885,3449175),(887,3514711),(890,963850593599782998),(891,819735405523927094),(893,12950091770787864870978),(894,1035908187637710950),(899,3514721),(900,80273342496864),(902,810728206269186100),(904,3416421),(905,3449189),(906,3481957),(908,9408924975959656243362),(910,3449191),(911,3481959),(914,8855405520568055570473),(915,1117018059497611305),(916,2515296122367639808584604935618594),(918,108207347177530716070912096),(919,80273342496784),(920,8523422693281852891271),(924,3481969),(925,1121499673590669445),(926,1860053722890649650),(927,8634116662475879710870),(928,990891434696556676),(929,579426063979117330642798567560),(930,7221300422609028972431230869250068),(933,13909353997715502661680),(934,14429905059),(938,107598382910851808959569961),(939,1032473428561865710277509947433),(941,9371909852130196578344),(942,1026930674324283433),(948,3434459051264638490172088500874360307222364164),(955,37783433336941040001228877),(956,3434459051264638490172088500874364156452700166),(957,2072825),(959,73752887527039391577047177),(971,141300466098309),(976,9482747982151360766126),(977,1117012568181407864),(989,77078356138430072796651682),(994,1085495064887869575),(995,80273342496798),(1007,141304224317621),(1009,5192923331761462141452026243301538),(1011,255046175978743031858834210824),(1012,887309742778802308),(1013,169882667515960),(1014,1116993323036344440),(1016,37783101282014371540017193),(1017,9408979020804452163746),(1019,13208364209366676987945),(1021,9408924972109419585698),(1023,1035953266741813289),(1025,118210788761747),(1027,77078356138432824461467810),(1028,64987068539191157731655734),(1030,38388007003766291043885087),(1031,107598235332395619655786537),(1033,8634058124478226407589),(1035,1035937876733272169),(1037,1026940575633997924),(1042,963870385748639877),(1055,16980041909),(1056,77380587633871627382128813),(1068,1040432131183288470),(1069,633901773896676373164203933900),(1082,314474553079768619039257255965),(1084,574473093641759578005508784260),(1086,77380624428249792914817150),(1087,77380661434358717948068013),(1088,93696437038111870624899103),(1089,1144032512986611838),(1090,4464580473187998277652),(1091,69521425950599287018160262),(1093,77077654900915705845399702),(1094,92368977051688),(1096,77380661380311127124476073),(1098,1116972980930379896),(1099,132504641413286),(1100,70125113953013925757911172),(1102,12148088965),(1156,117659958976566),(1157,1720444885033271358),(1158,14093884498192558907423),(1159,1148546560659128482),(1160,3023205),(1161,7261870192367526602085860060217366),(1162,3383607),(1163,14093884498192760234015),(1164,3416445),(1165,3121505),(1166,8855464075059792781364),(1167,12483518613),(1168,945879886450947030959788580886),(1169,1153060608667254932),(1170,11437260579666835972118),(1171,93694961032856553415680031),(1172,1153061709319864540),(1173,3383679),(1174,3137917),(1175,38388006895683748747452445),(1176,38388006873161902319960095),(1177,9371702663459204046949),(1178,115462211281029),(1179,138002199650437),(1180,314474553079800153584981114928),(1181,309521886228302930912586989648),(1182,140204713017564),(1183,13208364209916567396422),(1184,3137913),(1185,1148557009576755388),(1186,14765670581),(1187,141295700902008),(1188,16712007861),(1189,140204712886453),(1190,314474552489441286233616998431),(1191,111225640025578959729721392),(1192,2548021),(1193,36572293687334791633207316),(1194,140754200109225),(1195,76473561187228334476247236),(1196,73753182891143743537709225),(1197,11363739315200122454036),(1198,8560329705973257527465),(1199,896315842521899142),(1200,8560329705974398525606),(1201,1932097572764876880),(1202,2576145825246059586599375216042001),(1203,1873550777609060432),(1204,1040449725517078678),(1205,139102315454665),(1206,9445881522748867313852),(1207,1026887242541228128),(1208,3121511),(1209,9999646748),(1210,1053944579265732770),(1211,9187541525778134745284),(1212,92368976379944),(1213,109961162588212),(1214,314473646385435442613838397520),(1215,3023207),(1216,136905640345652),(1217,1585389670891225168),(1218,136905573867689),(1219,131951395471412),(1220,2150158270771006118241827568320546),(1221,1153054008510218409),(1222,7933005284632488460420),(1223,1153060609606779068),(1224,100617260548159),(1225,1153060609606779061),(1226,9372026978707803414633),(1227,73752592509750147162587270),(1228,855784545856962695),(1230,104465886789779),(1231,9371972920119112179817),(1232,5192923329947815094563755007525026),(1233,1098981675453816980),(1234,1044947826982305928),(1235,1044962122310688903),(1236,3416373),(1237,968389382095683719),(1238,1026920232789540996),(1239,855784546259771542),(1240,9408893424920318804130),(1241,1085495064887853192),(1242,127554691555464),(1243,14832468109),(1244,3449209),(1245,3383655),(1247,1720444882952871998),(1248,116010759012502),(1249,13171443699621292458022),(1250,100616455241779),(1251,314474553079809160784839688240),(1252,1040442026653720711),(1253,1144045712428294318),(1254,77380144857964063808397509),(1255,9445872513899808129203),(1256,1080989268317249641),(1257,85838345315539249942134796),(1258,623995532023190326400120832132),(1259,1143997327339405366),(1260,1085478022457639048),(1261,1040445326731427912),(1262,3121529),(1263,14020088513049399828509),(1264,9003029042996780351666),(1265,115460311551686512535584823),(1266,2040040),(1267,139652338819167),(1268,314474552489409743442361442333),(1269,124828970144865824771997751),(1270,10067443733),(1271,136905171460325),(1272,1044961022799585444),(1273,2271904730338006202848682145497134),(1274,1153061709319880926),(1275,314473645684224953690660061215),(1276,1116961435118477405),(1277,623994323983129723818510745733),(1278,9335178535359059173437),(1279,11363464596172743024676),(1280,7708197100478707265419444872511524),(1281,76473561146694288360972484),(1282,11437260579666835972134),(1283,900788651461156936),(1284,732891939054749636707565772838),(1285,732894659137843769623208861734),(1286,1080990362527146085),(1287,1711437685778645084),(1288,1711437685778513980),(1289,314474552489270129104798400543),(1290,9445818463007429746864),(1291,8855464076159572877366),(1292,633898146676441616215547707565),(1293,5192920853161189796119410466488524),(1294,1148555905367113890),(1295,140750106255527),(1296,5192920853161189796119410466226348),(1297,8855464086055177527368),(1298,122060489285782),(1299,6494042136800291520647),(1300,3547447),(1301,70730683680981960566825122),(1302,1720444882952634427),(1303,13134635782615975370820),(1304,1080989261941514281),(1305,14093884496544566927454),(1306,1661881595122647120),(1307,109963310866579),(1309,1098977826827509908),(1310,109958746873937),(1311,1720444882952634419),(1312,1153061708783009975),(1313,9224227824150620070042),(1314,1153061709319880894),(1315,11437233557519181594646),(1316,134154512211989),(1317,1044961022799282309),(1318,1080933737073991735),(1319,38388006873161902185701407),(1320,134702926586006),(1321,732891031327367257607480066056),(1322,1711436584052031539),(1323,129359674799147903906914324),(1324,1126034062429315219),(1325,11363748325148357730324),(1326,9371765743541136334889),(1327,14020088513050473963612),(1328,14899929238),(1329,314474552489270129104999727135),(1330,14020088513050473570349),(1331,1053946228801650850),(1333,314474553079800153585719427120),(1334,140204713033911),(1335,134154848600212),(1336,14130714927699528908848),(1337,13134568226422339821604),(1339,9445818464106941358256),(1340,17613853160286055090968586459025743899),(1341,314474553079809160784370073648),(1344,77077839598069161934553250),(1346,1607853794636169276),(1348,103915996954748),(1349,9003038032051945513128),(1350,109413689344135),(1351,1144046262788087982),(1352,2576140873485644109582156943425570),(1353,136905574113481),(1354,117659959222405),(1355,38388006967746293204910118),(1356,8486470663287281696936),(1357,77380661420845722727334094),(1358,14093884498192089145375),(1360,13208422760010325221446),(1362,1139539361270186146),(1363,3189150858733424164177580376735060671508693009),(1364,3189150858733221330172583010611119795462086660),(1365,14020088513050473963580),(1366,77380661420841874503426226),(1367,70428452356703584127434902),(1368,13154549853),(1369,16712007909),(1370,16711999717),(1371,1040435979809603759),(1372,15237906878391454023718),(1373,113945870671143168243367972),(1374,140200014921894),(1375,1044945627757707397),(1376,1035937873579024425),(1377,105014636109975),(1378,9445872513900143747260),(1379,1117021912418426921),(1380,14094467253),(1381,124807187701924),(1382,314470019275912684102266372134),(1383,124806717800596),(1384,14430011573),(1385,25942836127355921462632720756362311845709443399697),(1386,1080989263015518249),(1387,1040432131183132807),(1388,17181909173),(1389,15348200036564627947600),(1390,1144046255203557417),(1391,1080963973643952151),(1392,1031423832416747653),(1393,1153061709118161007),(1394,131403921899695),(1395,100617462079638),(1396,13208364209916567396390),(1397,8560329696077853819015),(1398,100615380787239),(1399,111225861386506744800010288),(1400,100617260679231),(1404,9445872497403912102053),(1405,140200014946454),(1408,1135039055814598697),(1409,1103508366972870824),(1411,138551150149807),(1412,1071984270167023814),(1413,1098993767732551813),(1414,1116992775226073129),(1415,1116992766971650089),(1416,1720444885033402430),(1417,77380661380303427791585442),(1418,1080973869852729385),(1419,1135007169977704471),(1420,963869838073323654),(1421,14093884498192089202719),(1422,5192923331761572848966106965835986),(1423,8412616116501197168692),(1424,824251100920053800),(1425,5192928280801167231442936556495010),(1426,8781695141208057634985),(1427,115461677079162465094197310),(1428,1098999269451530309),(1429,126035128867289459990429732),(1430,1080994217999302821),(1431,1080994217999442085),(1432,2097401),(1433,1153061709319749822),(1434,1720444883154198590),(1435,103366241173652),(1436,111225344864159682825683021),(1437,138003139313814),(1439,14093884498193632993367),(1440,8781690634858913144998),(1441,1153060605445120093),(1443,1080994217999442092),(1444,77078171589914098054824056),(1445,136900472963112),(1446,1026932878649893029),(1447,108202698242201285109932073),(1448,14093884489946423025695),(1449,7674777890300112208007),(1450,1148536116574019785),(1452,115463853326510728799461423),(1453,93693817303195486557224967),(1454,1144034165945630846),(1455,140204712902846),(1457,14093884496543291498527),(1458,633902075796053850299794063534),(1459,968383328137314332),(1460,106692389477358200485765142),(1461,1085493418707771593),(1462,208924121587772),(1463,14020097521898996146236),(1464,1711436584052023325),(1465,1044949476249239685),(1466,138553432187084),(1467,1720444884831576111),(1468,1148557009576886460),(1469,9408979022454189424813),(1470,1603340298196131876),(1471,93693817303195487094300710),(1474,3088741),(1475,139100503318676),(1476,1459210814321369092),(1477,77380661380308928101482672),(1478,13134568226422474448964),(1479,8781695141208259223753),(1480,210015244607582),(1481,9445881516150925017278),(1482,8781695141208057897161),(1483,9408924972110828986569),(1485,13135104156977221902372),(1486,940942028867007175288410374204),(1487,108312969494662),(1488,76473450488747290592059524),(1489,732891937394475107831146151941),(1491,127008023060630),(1492,9408924972660920205478),(1493,1720480069539807326),(1494,118203875909655),(1495,1720444884026376251),(1496,138553297944773),(1497,1135041261147406484),(1498,36574064795469741308821560),(1500,579421832775745762476176982148),(1501,118210789040294),(1502,8892375605650314944687),(1503,981902380337037398),(1504,968389382095954055),(1505,77078171670978891011383416),(1506,15827729787694709129230),(1507,9408924973759827640482),(1508,13208332683068297371689),(1510,122060220317767),(1512,8892371093253386739848),(1513,9150670547930928717944),(1514,9003038044147445563524),(1517,1144052852139499615),(1518,77380587633871627650302125),(1521,604185469744410227750362218644),(1522,2941239),(1523,13245041498890372005926),(1524,9408965499558397796542),(1525,1085496165540438178),(1526,140753260757118),(1528,1130537659036631188),(1529,127008023060627),(1531,1040449725516660871),(1532,1080983771162443888),(1534,279807093712985205293581991984),(1535,118210990350469),(1536,1040453574143320214),(1537,70126220951332925597876358),(1538,8855482103757322895496),(1539,8560293666731079549064),(1540,1044949476249747589),(1541,1098993770954137747),(1542,578539513939224389471367449420518606520361),(1543,8523395679379461947524),(1544,1720444885033402462),(1545,9445881521099398168751),(1546,1153061709319905485),(1547,12027664488512367419431),(1548,93695551301644764265496583),(1549,855784546461147305),(1550,140202431144134),(1551,9408924972110828871878),(1552,1076486768202145926),(1553,122608969900183),(1554,1693419987257827384),(1555,134153036538034),(1556,9003074085041173471396),(1557,2040049),(1558,16712081609),(1559,314474553079800153585719410768),(1560,136903292125332),(1562,9445872513900143747292),(1563,8597151127729539006632),(1564,8855464068462723014696),(1565,15680241429891131244592),(1566,36573843245363831035568166),(1567,9408924973760431661218),(1568,1035941177416278153),(1569,77380144830940816776732848),(1570,15975150612950527803412),(1571,17114800372),(1572,111225344855152483302244369),(1573,1715924790651093072),(1574,16980582644),(1575,100617260531847),(1576,1134999471584419880),(1577,7932856639454627004456),(1578,963862687354986536),(1579,122060220809399),(1580,14430027926),(1581,7785431311700773118084),(1582,855784546259615879),(1583,16711983305),(1584,1035950523265114246),(1585,8486470663288422318214),(1586,14093884491596093440062),(1588,756674562896945192),(1589,1116985073074888744),(1590,815243901531111464),(1591,104465887043719),(1592,1049447026616762533),(1594,9150634525732254580777),(1596,118207433212039),(1598,1035923583082487959),(1600,134155184300228),(1601,1099004217925451977),(1602,1616862093402554430),(1603,118210789040263),(1604,13134590746619634556964),(1606,170982179143736),(1607,134155184259205),(1608,136903963328645),(1609,9002898420463094104198),(1610,1148544913002610895),(1611,887308094182588581),(1612,1044931881915957383),(1613,1121499673456427156),(1614,136904701681775),(1615,9482765998746007675028),(1616,9445881516150320775343),(1617,36573991008492346958970936),(1618,10067443845),(1619,8781695141208057831625),(1620,9408884439714182586569),(1621,2089209),(1623,9445881521099398504670),(1624,1040457421293019305),(1625,13154820275),(1626,228706539601976),(1627,13490110597),(1628,1067452079008948356),(1630,70126147096801536703266948),(1631,110512261218452),(1632,15369576595),(1633,8560329699926145007752),(1635,136905574113449),(1636,1080990362527146057),(1637,2924853),(1638,118211594543254),(1639,139652943790279),(1640,9371950412022553395350),(1641,13208945174268498165830),(1642,134154513129620),(1644,16712081639),(1645,122060220809351),(1646,8560329692229227577479),(1648,1080994217999245484),(1649,14899929223),(1650,232751467802138580158089740310),(1651,1144046262788284590),(1652,616564870247980526487073112232),(1653,968389381894496391),(1654,1004422577497039031),(1655,140200014823574),(1656,16711753897),(1657,9003074085041039229129),(1658,138003609215111),(1659,139102650998985),(1660,93091900048575593386844180),(1661,11363464596172743024660),(1662,93091900341310668878880788),(1663,9445818463007429755049),(1664,125908846977172),(1665,125908846977205),(1666,118209647952019),(1667,134155183751315),(1668,1085481872896065705),(1670,226507516346424),(1671,197370458210360),(1673,1153061706366836926),(1674,93696436745360302324047894),(1675,936859236700815493),(1676,8781695141207319584934),(1677,122060489285767),(1678,13825663119),(1679,12148162724),(1680,8560329696078257004680),(1682,7933032307332180639879),(1683,141299526451350),(1684,14020097521897922011165),(1685,1103508916728832150),(1686,13221675141),(1687,118209782030471),(1688,1098977826827509893),(1689,139652943691981),(1690,126035128795205474451865645),(1692,125906229543045),(1693,118211594469559),(1696,107599010140684363213062180),(1700,127005875388591),(1701,125908511432852),(1706,1098994319703179412),(1708,309521583996821001808432791588),(1714,5172638443557390542735124527972524),(1715,1044945626281091236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc357c3111809 0x7840a78bb31442 0x6841dc86c70176 0x13c2ed88f3112a) (w 0x11d40bb80d10572 0x3fc0908471056e 0xa2414380a90b96 0x22740f783fd0502)) (q (w 0x25d451381a088e3 0x2ecc4ea834500ba 0x1afe08185b50422 0xa2414084710472) (w 0x2a42e583fd050e 0x1afa1fec1ef113a 0x8e414382890502 0x227405485cb0466))) (q (q (w 0x1afe16689d488e3 0x7840a78a210d5d 0x2ecc1a2833f0342 0x1afc1dc86c70176) (w 0x172c14482810572 0x46409080ff113a 0x344027817902ea 0x5d6054847102ee)) (q (w 0x8dc6498ad11631 0x5dc068804f02ea 0x5d623880a90b96 0x1e0c1d0851f185d) (w 0x22d445e88c1116e 0xaf4487887d07ea 0x147c5958ada8d5f 0xfd445e87830742)))) (q (q (q (w 0x1d9e1fa88c08e57 0x1d9c39583f51169 0x1abc15a81e70a8e 0x6843a189c9095a) (w 0x7bc5d9834512ea 0x105c1078119020e 0x48417589d9128a 0x2fc025817519aa)) (q (w 0xf3c164805d01a2 0x227411b82110b6a 0x172c054847101fe 0x25943c146af87fa) (w 0x22f43e588b71186 0xaec4e483f51212 0x1abc5bc861513ce 0x27640688541017e))) (q (q (w 0xb24175841700ba 0x84466a83cf128a 0x8dc4d185af0b6a 0x7bc44e80a90b96) (w 0x46409080ff07fa 0x79a357c17508e2 0x23040d0872b0a8e 0x1cae1fa88b51176)) (q (w 0xfd43d384211181 0xfe444f47438e56 0x276443ec3f50ecf 0x7bc05f804b0e86) (w 0xa0408c810701fe 0x4841fe8289056e 0x5fc06882b1095a 0x11c40ba86af08ea))))) (q (q (q (q (w 0x1f439547438152 0x2ec5d989d9067e 0x1afc20b83b90d8e 0x34415887430e82) (w 0xadc23a84ad02fe 0x5d435782890502 0x3fc08381210232 0x22740f783fd08e2)) (q (w 0x2a020bac0a90b96 0x22aa0f7c4ab0a2e 0x1cba1fec3a1073a 0x1e2c009800d002e) (w 0x71c0e8858088e3 0x11d63888744838f 0x1abe022804907dd 0x243435fc9410ba1))) (q (q (w 0x18aa3a1c2590e57 0x148c4c4489d94e2 0x4239846f06a6 0x179421e86249283) (w 0x10f4220898892cb 0x16c41e8443d8002 0x4554499b8b4a 0x27560008a78937b)) (q (w 0x2a42513c00115a5 0x43bc4a398002 0x1600080048ef3 0x1962330c0010cc1) (w 0x432f46598002 0x1a6e000869a8cbf 0x1a72534c001154d 0x434b469d8002)))) (q (q (q (w 0x19be000866e8d2f 0x26220c7c001031d 0x40f949898002 0x1b3600086cc83e7) (w 0x1da2394c0010e51 0x41ab47698002 0xd5e202844c8003 0x51a538c2df0655)) (q (w 0x1142344c65f0d12 0x136c5c74a75880a 0x29f62138cd094f3 0x129253fc65504a1) (w 0x2a06231815309ba 0x2a0e45a810f1051 0x1e42543c4fd1acd 0x2b32548c8af073a))) (q (q (w 0x2a7e22f8549095e 0x1a0e08b865f0d05 0x51634b86870289 0x1c22551c4330c55) (w 0x232c00b800d0026 0x8a60878228954f 0xca2403c8070941 0x14a44c44aa986b6)) (q (w 0x9c0c14ad38bc2 0x16bc4e74adb8312 0x28ae0808a2a939f 0x16d4579c0c1049d) (w 0x2bde0608a6095eb 0x2bf6607830f07dd 0x89411380210d05 0x18941b7857c8043)))))) (q (q (q (q (q (w 0x1ce43a3892b0a9e 0xc2c253436f8e9e 0x26c431f468382aa 0x2c160e0807495ff) (w 0xf2a58ccbed0019 0x20ca59ec2df014e 0x18525a2c8ef0402 0x2d5e28a851b0b82)) (q (w 0x14542e384db19e5 0x170c30a4b618a32 0xc325c0c5150a36 0x135c2524b838092) (w 0x129402984a2971f 0x2e9606082509733 0x9641038c8d0485 0x2f43614bb790d2))) (q (q (w 0x16e430a4bcb8172 0x2f3e09e8a048b73 0xd0419d85170b15 0x12fc5a2458b8a2a) (w 0x177c32b4b45896e 0xb742e384808caf 0x271a5ebc5190a2a 0x146c2dc4bd98a92)) (q (w 0x13ac2ed45b98a2a 0x2f5c2c54bdf8ca2 0x2f861fc88f28b17 0xd141a0833b154e) (w 0x2f7c2c584ed1152 0x4940b9458b8576 0x21a43a1884e97db 0x2fd6126886897df)))) (q (q (q (w 0x221a5fdc135027a 0x125a443cce3076a 0x30411d4bcd979a 0x6740cb8202980b) (w 0x26222c5c8d70b16 0x191c31c4c338a4e 0x31ce05086c298cf 0x18e263bc3f51195)) (q (w 0x31ee28d85170566 0x31ea63fc1610499 0x25145f74c7b8576 0x23dc215843b15ee) (w 0xadc5c087d508a2 0xd141a0833b0576 0x12d45c0c3b511f6 0x2efc4198c7b0b16))) (q (q (w 0x2fbe19d8341068a 0x2fea645c2ed0cd9 0x2fbc4654bfb841a 0xa540d7802297df) (w 0x26a41038bcf044a 0x11bc34589bb122a 0x117c087868d0e22 0x19342dc41af896a)) (q (w 0x1a2e13d87b08b73 0x32b613785b911ee 0x31f61268c7d049d 0x21a46568225040a) (w 0x67434689a9035e 0x31ec47d848d0566 0x20cc0878bef11e6 0x304129468d8b16))))) (q (q (q (q (w 0x4d409e8869195b 0x7a4087868d02d6 0x20cc2c584b50566 0xcec1a08345177e) (w 0x4f45fd88688d1b 0x23bc54b88f697f7 0x32ee56c86510c9a 0x1a344274bfb97f6)) (q (w 0x20cc15981e917f6 0x23cc63d88fb0b16 0x14c0b0468d97de 0x30457a825307da) (w 0x20cc0ce825710d2 0x31bc1068c7e998b 0x33145fd884e98df 0x2efc5f788f30d1a))) (q (q (w 0xd141a0833b03d2 0x162c419848d0566 0x32ea346cc7b11f6 0x12346378869027a) (w 0x23ec419819d0566 0x2fbe0f4858b18f6 0x23cc5fdcc770d19 0x10cc5354bef97de)) (q (w 0x19444778aa70a3e 0x31fe1a283410676 0x32ee3bd85d711ee 0x32ea0b6c05b02d9) (w 0x2fec4798c7d0b52 0x1234159819d03d2 0x1a3463d88fb096a 0x5aa346c58b1066)))) (q (q (q (w 0x4f412b8bfb835e 0x213c087868d10d2 0x162c25a81e917de 0x162e63d88fb1066) (w 0x232a346c2b70c29 0x13d45eb4bef8742 0x4d412c8bf49977 0x26ec4dc8ae90ba2)) (q (w 0x2fbc4a787330e6e 0x17142e0884f1036 0xd141a0833b0b52 0x145428d81e90d1a) (w 0xd141a084710566 0x2d1447b85490676 0x23ec2c5820111de 0x16e2346c2bb18f6))) (q (q (w 0x23dc34688f3056e 0x6ac131869c8b73 0x11bc55582ef0666 0x24644dd83ff05a6) (w 0x1ccc61781cd0e22 0x2a5c5ec851f0e6a 0x206c53d858108be 0x22a425684f3073e)) (q (w 0xd0419d89550bb6 0x1524444850b068a 0xfd445d42d38bbe 0x23cc5a28aa71702) (w 0x23bc63d88fb05a6 0xd141a084710402 0x16e40f4858b0676 0x138410142d38576))))))) (q (q (q (q (q (q (w 0x325c240420389d2 0x2f2c4ce439f8906 0x13944f244718d86 0x232c1fa88f30b17) (w 0xc3445d82d311c6 0x2cc45f045b98682 0xbfc45482bb1196 0x16e616988e30b72)) (q (w 0x22a4346c3f31195 0x16e418583031176 0x23ca2dcc2d311c6 0x80c251473798ee) (w 0x145c0cb868d1152 0xb4c4718519033a 0x13c0ae42038b72 0xfb40bd80c10d1b))) (q (q (w 0x22ec1da84ab0946 0x14640ce85170406 0x5ee2dc82d311c6 0x80e05d80a101a1) (w 0x22e018808b0595 0x2c92169c20d1359 0x9022dcc5190a2e 0x1d1c514892b147e)) (q (w 0x27041f5481b8ea6 0x29ee0538c729113 0x80c0548c790d85 0x235c5eb88a8952f) (w 0x932592c4b1097a 0x43c5fd4b458b52 0x2ff25c0c4b5027a 0x2b644274bcb8842)))) (q (q (q (w 0xed449a8a9697af 0x57c0298c86952f 0x14c675415f82c2 0x2f86029830e97b3) (w 0x17f25f7c54d1311 0x17c3614bf58bbe 0x31ce1f988a897f7 0x3ea63bc4210f61)) (q (w 0x1e2c0f88939082e 0x213c34587f08f17 0x12b463988bb0f16 0x1dec47b851f13ca) (w 0xf22345c8a90736 0x1a2c47d4c7985d6 0x20cc4778b310c8e 0x279427384e509be))) (q (q (w 0x32240b484908d17 0x1db441987110e3a 0x31cc59f84fd0ed6 0x117c4f284ad18fe) (w 0x194447785490a3e 0x221a63dc64711f6 0x22a41cd897d085a 0x238c4f284ad0682)) (q (w 0x303263fc51f0bbe 0x1d7c3b089bb0e26 0x17ea606c45f0eb2 0x13f44198c0d18ee) (w 0x12b463d88bb18fe 0x152428f85df13ca 0x191c47d865111de 0x1a2c2eb8c0d91c6))))) (q (q (q (q (w 0x232c2de877b11ee 0x235c2dd85d68d17 0x11444434c778d16 0xfcc45d83450682) (w 0x22a463b86471196 0x1a2c46b84d909e2 0x95c5eb468b93ca 0x319c32382a710d2)) (q (w 0x20cc28b851b11f6 0x2bda5ebc9e509ce 0x213c12b886908a2 0xd0463988bb0f16) (w 0xe6c41984ad068a 0x139445484e71196 0x147c3458bd70c3e 0x235c598864d11ee))) (q (q (w 0x279426f88ef09b2 0xd141a0845089cf 0x22ec4438b310c8e 0x235c27888a907e6) (w 0x232c4f28341181a 0x139c598864d11ee 0x1a2e21583c889cf 0x8923c5c2d11561)) (q (w 0x1341874bd7821e 0x117c0878d40809b 0x319e0838488981b 0x1892639c02f0259) (w 0x3f221bc4370aa6 0x235a2a9c13f05ea 0x4ec32c4b6196c2 0xffc2fd4c778d2e)))) (q (q (q (w 0x9cc2fe43ff8bc2 0x31fe4c48c7b8bc6 0xc3264bc1a71311 0x177c5194cc580a2) (w 0x337e35f890a99af 0x146428a85c10911 0x1a16337868499d7 0x14942fd834d0af9)) (q (w 0x1d3c39c87491232 0x33ce3428146869b 0xe20b80990005 0xf2a5b0cb611151) (w 0xa743ea4d0b8052 0x1242688c0ad0486 0x15245198d238b2e 0x1cde27387369a6f))) (q (q (w 0x34f60e681d50921 0x80c5e080a70d85 0x22a403483b501a2 0xbfc0b04d3f87f2) (w 0xfe41f68bd91152 0x6740608af504a6 0x22ec46584e711e6 0xf9c2554d418e6e)) (q (w 0x23ec09e863f11c6 0x2b43468d11048a 0x14640ce85170a36 0x2fea688c8691066) (w 0x22a45ff8a970da6 0x232c27388f307f2 0x22a254bc7371176 0x43c46b83f91a96)))))) (q (q (q (q (q (w 0x2643a9866b044a 0x213c10388850ba2 0x23cc6a08869152e 0x22ec14888cb09ce) (w 0x213a5fdc8330e6e 0x2fec12e8ac7180a 0x22ec27388f31066 0x5d4563c2910e6e)) (q (w 0x19ac4f6822697f7 0x18c4f6c5d10ea6 0x93c0a8820508e2 0x22ec14880c104a6) (w 0x2fec4278ac70e6e 0x602602c4e711e6 0x914361813500c6 0x5ec05680bf0176))) (q (q (w 0x35161fc88a89a87 0x41c6a18d47997e 0x1d4c514866b044a 0x81c44285d10132) (w 0x22ec4658c0510d2 0x2fec4278ac70e6e 0x11c2602c4e711e6 0x30412981510d2a)) (q (w 0x213c602825910d2 0x23cc1488ac717f6 0x11c639b88bb09ce 0x351234ac175152d) (w 0x4d447184ab05fe 0x1d4c5148a05179e 0x232c28c85170ba2 0x23cc12e87371176)))) (q (q (q (w 0xad45ab4a9789ce 0x89408788d70562 0x1d1c335892b147e 0x337c2e888f70ea6) (w 0x21a46a082a711f6 0x20cc12e8471152e 0x139c4798695109e 0x139c69f88f2952f)) (q (w 0x2646a34ac79196 0x232c5638869110a 0x1a5442787371176 0x2a5e54b84e711e6) (w 0x2eda563c2590ba1 0x22ec54b80ad0182 0x1a5442784710e6e 0x238a238c4e711e6))) (q (q (w 0x145c09a813d1682 0x33b41294a978a32 0x2d061a2834115ee 0x43c22f808102dd) (w 0x2d5e04988d70103 0x235c47b82dd19d5 0x4b43d8810f04f6 0x65c04c80a712b6)) (q (w 0x20cc42784e711e6 0x1a4433589bb16ae 0x21a43a98747152e 0x238c0af8b410ba2) (w 0x6741fc88a912d2 0x97423888cb0a16 0x139c4798695109e 0x1cdc45d8833076a))))) (q (q (q (q (w 0x90c1488d10833b 0x32340608869015a 0x6740608869040e 0x1cdc45d883304ba) (w 0x139c4798695109e 0x32fc4d58a7a833b 0x22ec4658d45076a 0x67427388f30e6e)) (q (w 0xfe416f88a8833b 0x9ec47b85c3079e 0x1b0c1da8a7b0f62 0x213c0ce80bf0176) (w 0x139c47984710d2a 0x67639b88bb1196 0x10b428b851b0c7d 0x17042414471833a))) (q (q (w 0x146e09a8a048a17 0x10b439b8a611175 0xad42384695833a 0x1b0c21d88fb1632) (w 0x1a5405f80bb0faa 0x1cdc45d819d085a 0x232c1a283410676 0x133c2c788ee833b)) (q (w 0x2d821a2c8a90752 0x2c9447184cb09aa 0x67425684e711e6 0x31e06380d088e3) (w 0x62c0998a7b0012 0x65c0348cbb1392 0x2c9447185b902f6 0x67425684e711e6)))) (q (q (q (w 0xd14238883302ea 0x14541a0833b0a2e 0x12b427388f302f6 0x5dc101417b833a) (w 0x171c2408483173e 0x129445484c911ae 0x20cc0bd8683172a 0x12b459288e308e2)) (q (w 0x146427388f3033a 0x23b20bdc5170a2a 0x63c36041978afa 0x5a4574418f84fe) (w 0x9fe02f86de833b 0xcee17981391311 0xd0669b8aed18c9 0xd162ee8bab049d))) (q (q (w 0xa8415281010341 0x11c60bd824f04a2 0x2ea2273c01d1745 0x179c5b1451589c2) (w 0x146614a8a2c8a2f 0x43c10381090915 0x69e0d3816a8917 0x163e26b855b1611)) (q (w 0x3c2051c0a30e79 0x8ca078c1cd039e 0xb40dd41cf9512 0xa9c5af402d8912) (w 0x16e632188d28377 0x1a5608181010499 0x1b0608482770459 0x2e3a361c55b0c71)))))))) (q (q (q (q (q (q (q (w 0x18ea39bc4630ab6 0x4f424b473d854e 0x1f5605e87088f63 0x28a419c4430f99) (w 0x1b7a051c6210a92 0x16ac2404621817a 0x21a626b8480909f 0x21a2454c53f0259)) (q (w 0x5ec487486988c6 0x6860bd81a09177 0x1cfa465c17b13f5 0x5ec510473f82f6) (w 0x238e0bd8a6691af 0x76a477c17b1435 0x5ec4d841db82f6 0x23de0bd8aa491e7))) (q (q (w 0x32445c17b1115 0x5ec4d0400d82f6 0x4e0bd801291f7 0x1c6200bc17b002d) (w 0x5ec3f1471982f6 0x243e0bd8be28fc7 0x1fca4d0c17b178d 0x5ec5f547f382f6)) (q (w 0x1eee0bd87ba9363 0x2ee24e4c17b187d 0x5ec13349fb82f6 0x286e0bd8ce884cf) (w 0x204a4bac17b12e9 0x5ec6b2481382f6 0x28b60bd8afe9443 0x201a515c17b1455)))) (q (q (q (w 0x2e43ea417b82f6 0x201e006870c8fab 0x17f2533cabd0ded 0x5c36f4a7b8b36) (w 0x5c00986fc9513 0x13a41934a97801a 0x2bb632488cc954b 0x201a043c0d3010d)) (q (w 0x120a403c0170026 0x2bfe277811d0a6a 0x299a58cc2b90c75 0x40c00580110202) (w 0xa9c5894a67802a 0x3400b86d69627 0x2d0622f846e964b 0x2a225abc59b0449))) (q (q (w 0x17fa544c00d0026 0x117c2394b5796ae 0x2d8e03286d696c3 0x266223bc51f08ed) (w 0x7f40d04999817a 0x35c1994b8f83ee 0x2e8e1c18636972b 0x2ccc52283870899)) (q (w 0x2ea627d832a948b 0xeaa310c62110dd 0x2eae195832909f6 0x2162043c20b010d) (w 0x4c5924bb7842a 0x2ee615081a0964b 0x25725e3c54d0b01 0x1c324aec8590b66))))) (q (q (q (q (w 0x2e1c4684be38112 0xa945dc4beb90c2 0x53402e81809773 0x6242778132829b) (w 0x6b41124bfb8302 0x30fe1488998980b 0x257265dc5510afd 0x1704427495d89c6)) (q (w 0x213e61a84ef0a62 0x1292674c3a50ae9 0x10d43ec4a8f951e 0x83451d847099d7) (w 0x1c7c3b88d3699db 0x622376c6ed0dde 0x327442546ef9706 0x12925c1ca330c4a))) (q (q (w 0x15942c84c9d8abe 0x2a862a48aa09a23 0x297a69fc2ed07c1 0x17436f4a2f945e) (w 0x16fc4c24d4180c6 0x35160d2857e9a87 0x351e2a681410921 0x622619c5251865)) (q (w 0x165c4a0487990f2 0x353e1d0878e9a9b 0x1bba6a8c9bb127d 0x84c32a8383171e) (w 0x1bbe0a9885912ba 0xcac19783790621 0x25762a384a890b3 0xb2a5c7cc8515d1)))) (q (q (q (w 0x7640b24a8d951a 0x355e2a789889aa7 0x2b8a559c4f31565 0xe9c2ca4d5b943a) (w 0x2e405e86dc9abb 0x3fc08081829abf 0x358e4968a5e9ac3 0x3424aec2ed12b9)) (q (w 0x24ac1a04d6580ae 0x2cc4364d679376 0x6ec4824d698fb2 0x35b64dd803a9ad7) (w 0x218a245c10d0915 0x35b26b7c85d09e2 0x11bc38b870f0d22 0x35b6103845f021e))) (q (q (w 0x18ec07bc0f71175 0x18e41c38b329ae3 0x13c42ed4b338bd6 0x51c08986849ae7) (w 0x93450f8c7c828f 0x35d636087788d0b 0x35de116825f0e89 0x22ea6bcc1e10ae1)) (q (w 0x2bc451f4d7b8a72 0x6e40964af1840a 0x3e46bd896c9afb 0x36062ae85929aff) (w 0x18a42a8854f1a99 0x121a6a6c5170c56 0x22a62e084811152 0x156c07c8d7b0b19)))))) (q (q (q (q (q (w 0x131447e4d839392 0x13c2534d8591b6 0x204c1d285949b0f 0x12042f689b105b6) (w 0x132c46248138906 0x9741104d899056 0x30e656a8c389b17 0x363646684d11055)) (q (w 0x6226c7c2130499 0x204a4bac9b512ea 0x170456283c30b56 0x24cc46f48138a62) (w 0x12862b484a09267 0x364646684c31189 0x26d63fa80691369 0x364e42484cb103d))) (q (q (w 0x36565dc80b90e7d 0x365e41784d111c9 0x28ae0348a2b12e9 0x34de4dd892b1a6d) (w 0x1c60758071144d 0x360a513ca8f094d 0x22ec2504a8f89c2 0x204a250c8f70516)) (q (w 0x2284462881389da 0x4c36e4d99919a 0x23526cdc017001a 0x26c26cec8d9096e) (w 0x96467d43c38786 0x280e16d8a029b3f 0x6826c0c3a51b01 0x13844564da18a72)))) (q (q (q (w 0x15746534da389be 0x7660ec858c994f 0x7625a0c4b51681 0x17c02a41d983c2) (w 0x30a626b8c289b4b 0x355a6d3c915124d 0x16ac1cf4d578aa2 0x1ad46324da98c26)) (q (w 0x2cc43046b5979e 0x2fbe2a58bee9b57 0x2c126d6c1090449 0x83469c436786ce) (w 0x203e25a880e960b 0x1ca2653c4e1194d 0x12dc57747298352 0x2e0612b8b8095df))) (q (q (w 0x21a606c4af1819 0x19246c140878136 0x360e00a8d949a73 0x265a515c4e91455) (w 0x95c01149978b96 0x202611e88088047 0x30ca0d7c257035d 0x143c5f74c338a1a)) (q (w 0x7260a081c897df 0x35b21a2c5af0689 0x138c3774d6d896a 0xee087803a8ddf) (w 0x122a161c2c30675 0x2df44a0433b84ae 0x250612b8bce8917 0x1ad201dc2570075))))) (q (q (q (q (w 0x17bc6d046b584ae 0x164a5e7c6170c32 0x22c26cac3a50aca 0x13c446f4da1930a) (w 0x1a3c01d4daf9162 0xf7424a4db19376 0x1bbc1c18cc49b67 0x255a377ca811962)) (q (w 0x7ec2a0495789da 0x17141428a8a9503 0x32c63ae8826850b 0x1ffc41684b1105d) (w 0x20ac25f88c6998b 0x12dc25f88349b6b 0x32c4264882c9b6f 0x12fc4754cb18eba))) (q (q (w 0x16cc1274db99076 0x30a40dc839e9b77 0xc0c1654c2988c6 0x237c25888ea9b7b) (w 0x2124258884a9b7f 0x25be4b788c69b83 0x200640084b11009 0x370e26484b11149)) (q (w 0x370c45184bd11a9 0x20742ad84a49b87 0x36726e2c101020a 0x12dc4254a0d941a) (w 0x12dc4524d9d90a2 0x1c446bb4dc79156 0x11d26bbc10f1352 0xe40a444759352)))) (q (q (q (w 0x37262f686128293 0x372e21384291649 0x250a6e6c2a71665 0xbc1e54dcf8942) (w 0x17ac42089289ba3 0x132c23a48418b86 0x118c26d89f09ba7 0x2b6c0de81329bab)) (q (w 0x10a43d141838306 0x25ac3d14adb884e 0x292a6ebc5ad0bda 0xf226ecc4630246) (w 0x9dc34d4ddb86c2 0x2ccc56d4ddd84e2 0x4c00b82c89bbf 0x378617482e3068e))) (q (q (w 0x28c445584c71145 0x378e14889269463 0x379619a83390899 0x379e2138429100d) (w 0x37a614d81371409 0x1525dbc0b9176d 0xc2618484ab0716 0xe2e05080a70e11)) (q (w 0x2d6a6f5c1f10f09 0x22043e640b5816a 0x233c12c886096b7 0x43c5398bd69bdb) (w 0x184c462851d14e7 0x2645944def986a 0x170c6bb87571653 0x2314087846e9be3))))))) (q (q (q (q (q (q (w 0x8b26f9c51d0a62 0x43c242c757090a 0x37d641588c51b12 0x1cfa2abc69d0aad) (w 0x27432f4df79772 0x2d6c4304df98136 0x37e66fc8ddc96b7 0x8a26fdc20717ad)) (q (w 0x339435980e31352 0x81c10c8b0d124e 0x13a40c54dfd8166 0xf326ffc83700d2) (w 0xac462e4e018142 0xadc6884c5d91ee 0x4ba701c8f70c22 0x16d43f189350322))) (q (q (w 0x8cc11b82850b5e 0x170c0ba82891026 0xec604e83b0850b 0x3794522842710b5) (w 0x17ac2e181bb054e 0x8b410586cc8fc7 0x381e1db83c89c0b 0x1b92704c5c3084e)) (q (w 0x27401d4e0b8142 0x26a4347871f0452 0x95c10386b30d6e 0x35fe2508d7e9c1b) (w 0xaf2707c37b0b21 0x367a6bdcb791af6 0x5ea708c26f0132 0x8046bd817b8562)))) (q (q (q (w 0x247c1e64e138b86 0x170c2f683b7082a 0x14c426b8c28923f 0x38562da824c9853) (w 0xaba594cb290ea9 0x88270bc191032a 0x332c6444e1984ae 0x19ac27382289997)) (q (w 0x35b45a087170d22 0x4f410384b5021e 0x213c2f68de09adb 0x2cb430a484f986a) (w 0x2182596c2330b5e 0x16b46f74e1b9b9a 0x1d4c33585c31be2 0x1d526f7c7490e22))) (q (q (w 0x14741e88df185a2 0x9bc30b86190b5a 0x1c446bb80991bde 0x37e26f7c5c30e92) (w 0x81c6f4895b016a 0x38761fb88a09bd3 0x81c11289511101 0x387e1d28e1c92a3)) (q (w 0x2542701c7fd1c06 0x233c430829d1bfa 0x8a24a8c443021e 0xa443164dfd81c6) (w 0x329c4d886850b22 0x16ac2d785dd0bde 0x329c463462d8c2a 0x14746f98b4108ba))))) (q (q (q (q (w 0x22841d2862d021e 0x1d1c388892b07ee 0x110c6c487fd0e92 0x233c6c587cd12a2) (w 0x18b6423882b118a 0x2a9c2b28e1f0b21 0x38724a8c4270852 0xa2c2988da909da)) (q (w 0xa0c47b89b112a2 0x254629887fd0b86 0x233c4a883f71b31 0x254623385770ffa) (w 0xf426ccc3870b21 0x3442639c48918e6 0x344614188f71362 0x1eec2138b33154d))) (q (q (w 0x37ce60a87fd1296 0x1ff405482851c39 0x2b142d78c26850b 0x384a70fc5c30512) (w 0x13ec6ca4e138ffa 0x228429b8aa71b2b 0x113c1fb8923123e 0x8041ea819b1c26)) (q (w 0x2f3e47b8bce923f 0xe2c05381330299 0x2f3c0c88201123e 0x5d446785c30ffa) (w 0xfdc6ca88a0829b 0x10a42138aa70402 0xcb44e58592923f 0x13ec03483a51b02)))) (q (q (q (w 0x23dc6bd83f71142 0x2a9c3fe85c3123e 0x247e1008429084e 0xbec03483a50659) (w 0x12b4264896f1142 0x10a45534d7b918a 0x22ec5224d95884e 0xf5442d88410672)) (q (w 0x234c2f587fd0b86 0x73e05481ce9c27 0x2a065bc8a810579 0xfdc70482dd1141) (w 0x3654494853d154e 0x1ff407b8b3311a6 0xe2c1e64e2191a6 0x18f41c481e69c47))) (q (q (w 0xe2647b82b70ad6 0x16422b5ccc91b8d 0xd1c1664cc98aea 0x1a4409e80809b8f) (w 0x1b361fb86cc8103 0x9bc5eb822d0106 0x11bc1a9851d16f2 0x117c0878553101e)) (q (w 0x1d2438887530cd6 0x20e2e887471376 0x38726f9cdf3108d 0x2df40404e1d87ea) (w 0x20fc4304e25821e 0x38a659e82d29c4f 0x20e4638d8b0105 0x38742e18a8f1be6)))))) (q (q (q (q (q (w 0x3624462882b0ffa 0x96c7138846951f 0x5a40c64df39b16 0x296436b41699682) (w 0x36062708d8094b3 0x36543d48e030c59 0x174414288471bde 0x362441585cd0b86)) (q (w 0xfd454788d3118a 0xa161fa882b1be6 0xa142e68e1f12a1 0x5240b5428587ea) (w 0x2bbc2a481688293 0x1d1c4dd87490e22 0x35da0b4c74f0e72 0x1c442e18d8b1652))) (q (q (w 0x2b7462487928c5b 0x32cc61349519202 0x2ca628e8480951f 0x34da659c13d1a6d) (w 0x20c4234d77826a 0x20ac3fe82890942 0xfd46c685c3118a 0xfd44698e21050a)) (q (w 0x28cc55b88c68107 0x148c430843d1772 0x8142cd82070412 0x1d5c5eb8a7306a6) (w 0x7143fe88c910f6 0xb74639443d8e22 0x36a42d585ad0a0e 0x1234577851d0c26)))) (q (q (q (w 0x3752639c5cd0b86 0x36a670e8b3d025a 0x36a44638deb18e5 0x23143a7873918e7) (w 0x19ac3a3892b087a 0x362c2e887490ea6 0x1ff447b8289108e 0x233413780830516)) (q (w 0xfd441582851b1a 0x27409f86609b53 0x424360816b0136 0x16041a783330a5e) (w 0x1a442a48aef12ca 0x1d1c49587530cd6 0xd3e2e8874f0e72 0x118c1cf84db1c39))) (q (q (w 0x37ac1a7452f8b86 0xdac2978def918e 0x23146d48d950c22 0x1d1c335892b087a) (w 0x362c2e887530e92 0xa2447b87a9108e 0x232443d85f70516 0x23346c6882b0ffa)) (q (w 0x20c137828507ea 0x1f346f18b328107 0x1d4c5148dcd10c2 0x36541428d8d0ba2) (w 0x170c46985eb0c2e 0x73a21ec3f50106 0x6440de88470bee 0x25b41b182850a82))))) (q (q (q (q (w 0x20c2e185eb0c2e 0x234c21e8e2107ea 0x96c70d41cf87ea 0x17ac30b8d95039e) (w 0xfd441585c311a6 0x309c42341cf8106 0x14742d685af0c5a 0x20ac2e186190c2e)) (q (w 0x23142e887490106 0x10f614283f51b1a 0x8b4290820b0d99 0x19ac5398bd70eae) (w 0x282c01c87490e22 0x17443a9869102e6 0x32ec6fc420b821e 0x2594245452f8e8a))) (q (q (w 0x18462a4845f0272 0xbec1268291164d 0x16bc30888c71c3a 0x2184297851d0c2a) (w 0xe41058de904e2 0x170c5058173026a 0x1a4451488c910f6 0x1d2438887530cd6)) (q (w 0x1d3c39c87471256 0x37ac087836b0ba2 0x2a45968c268a5f 0x365429788470b86) (w 0x20ac462843d0852 0x20c14288cd1b1a 0x31ca21ec3f5039e 0x233441586190a7e)))) (q (q (q (w 0x73c041828507ea 0xbec55f88a88a5f 0x118c70e82dd09b6 0x14bc6ca836b1bde) (w 0x8642e8874f0e72 0x20ac464887b0bee 0xa141fa88cd1b1a 0x2b220e7c467039e)) (q (w 0x16bc2da861508fe 0x170c0548c270466 0x20c21e81cf108e 0x37cc1fa87a907ea) (w 0x193c041c3f51056 0x2f5c7028756839f 0xbcc49f4285821e 0x2e4447c42fb8a96))) (q (q (w 0x340c59e88a8887b 0x193c41a447f85ba 0x40444b87f48a5f 0x152e1d0872e8a7f) (w 0x225a308c0a70e19 0x29c705462d8296 0x1cbe05086e08d9b 0x25b61e587e901a1)) (q (w 0xcba539c64f19fd 0x2afe16e806909ea 0x65e286850f032d 0x280a593c09b1109) (w 0x29c3704b2d8b62 0x32ee27a89f098e7 0x330416e8dbd0655 0x380267fcdd900d2))))))))) (q (q (q (q (q (q (q (q (w 0xd642404d8d8772 0x3fc67f4da986ba 0x2cb44b54cff9baa 0xcac1bc83110026) (w 0x170c0348abf1c12 0x12dc3d9496b85ba 0x10a41d44b2d8f5a 0x29cc2c6837d109e)) (q (w 0x36f629882010c9e 0x378e42584bd1085 0x363e4ba82a11b1d 0x1af26f7c81b0ba1) (w 0x2a468f87df1476 0x32f23efc20d0b86 0xfd44154df3814e 0x211c3ef88609c03))) (q (q (w 0xa123efcd8b04b6 0xb0c4238baf04c6 0x25942918521107e 0x5a4336872d15d2) (w 0x232418985b90a92 0x1d4c3358749119a 0x1d1c4dd85531256 0x387404187df0ba2)) (q (w 0x38040e78db707ea 0x28ca0b4c3f5118a 0x1604220836d0b2e 0x1d1c49589bb069e) (w 0x15242e8874f0e72 0x21ec2fb834f9bd6 0x16e43d484671192 0x11061fa8d03108e)))) (q (q (q (w 0x16e4547834f108d 0x232443d85c30bee 0x110430687a907ea 0x1f7c0b4846705ba) (w 0x20c7008db71c3a 0x5a61fa81cf119a 0x73e1978049064d 0x5a61fa8169118d)) (q (w 0x1734327891f0299 0x26641c5414d87ea 0x2184632896d0522 0x384c3e688810886) (w 0x23340ba88470ffa 0x1d4c51483f5029a 0x2d6a1a7c7471256 0x3192220c7fd12da))) (q (q (w 0x22042218861187e 0x16e4220838b0f9a 0x1d1c514892b069e 0x23340ba88470ea6) (w 0x6021a7c3f5029a 0xacc15882b515f2 0xe2c0a889991772 0x174412c886112da)) (q (w 0x211c3fe8b3d069e 0xd3e03483f502ea 0xa4409a83891501 0x21841038243048a) (w 0x122a1c4c7fd1b9a 0xbd40e681450226 0x2ba44b28c650a2e 0x152422188810cda))))) (q (q (q (q (w 0x1c443a98a2908be 0x1d1c49589bb0e92 0x37346d58388839b 0x1d4c51481cd11a6) (w 0x231446481670ba2 0x306a1c4c36b119a 0x11062da88f70562 0x15041b381bd0069)) (q (w 0xf3c2d684410c2a 0x2f405c870905be 0x1ff403485c301a2 0x1541bf83288883) (w 0xe2c064815105fa 0x9644308441078a 0x211c2e187cd0712 0x3654214806902ea))) (q (q (w 0xbd432f437f87ea 0xf840d180870d36 0x6843918297053e 0x52c5748a9f0dda) (w 0xeb4126826d026a 0x6c16f83cf0b6a 0x2f405c82b50e12 0x232413580d1015a)) (q (w 0x1a40ba88470ffa 0x2662043c4430a92 0x2184043838b056a 0x1f340e685d104b2) (w 0xdfc2dc860d0c0a 0x38741a78d9506d6 0x211c0a688cd0f52 0x23244b788c502ea)))) (q (q (q (w 0x5a40b383f50b86 0xf6c6324087857e 0x7364dd892b0cda 0x9b61d283a70019) (w 0x1f3217ac4f512d5 0xbd470e434f853a 0x21e043816907aa 0x21e04383f5118d)) (q (w 0x5a61c58d070e11 0x5a40ad80bd1a4d 0x19ac6fa8de910c2 0x1d4c3a48b3d1452) (w 0x362c08785d11c3a 0x232443d80870b86 0x20c3d4882b118a 0x16d44a242f587ea))) (q (q (w 0xbd44238289184e 0x37e217ac3f50b86 0x2bc411480e301e2 0x82c0b981350072) (w 0x21843c281f11416 0x232443d84431102 0x1a44514810f07ea 0x24ac3a9866b0cfa)) (q (w 0x362c3e685d10e8e 0x20c32788cd1056 0x2cc68a403987ea 0x17443a98a290f9a) (w 0x309c5f5820504b6 0x183401c88470152 0x170c2fb87a905ea 0x20c1fa882b118a)))))) (q (q (q (q (q (w 0xe61fa80830b72 0xa4412c8c8d124d 0x1f343f18a4510c2 0x234c2dc8e13084e) (w 0x5d4423814d07aa 0x290a078c3f50072 0x17bc141814d8542 0x22020b9c15312ea)) (q (w 0x5cc4308ded191a 0x1f34398838b04d6 0x3c470e84e900d2 0x17342e18175108e) (w 0xe601c83f5010e 0x2a9c2c485851b91 0x5544d2832d0952 0x365459e81690606))) (q (q (w 0x12b42e18d7b00d2 0x13244508d911b12 0x21c1fa8039118a 0x3c62a3889c8073) (w 0x120423f860b0105 0x33fc23185c305ba 0x387401c808709b6 0x233c1f988ac8073)) (q (w 0x8a46fc8bd68107 0x5a61f98842810f 0x35320b9c0390105 0x33545a6420b937e) (w 0x8cc64d85b51592 0x31c468f426b8152 0x18344a283cb0b6a 0x170c054826b051a)))) (q (q (q (w 0x1dec0b942839292 0xbd6060896882e7 0x2ef42518a190341 0x18e42d585f10be6) (w 0xa9c324855b1392 0xbfc27484a686ff 0x23b41cd81968713 0x11062d48c4687b7)) (q (w 0x11fe45c80c106ea 0xbd445383f91191 0x11fc478448b876a 0x22e443388e10916) (w 0x18bc1f5447f91f2 0x25544c285a714a2 0x122c5818c468917 0x94a245c0c1091a))) (q (q (w 0xb1c31783ed17c2 0x122c57b83b51662 0x1b52163c0c1091a 0x122e1278215196e) (w 0x229c1da8bc1054e 0x30416388f107f2 0x11fc47c88671172 0x11fe4ee85d0858f)) (q (w 0x1eba163c2c71191 0xc419545418842 0x229c65f80691012 0x12b425f84bd1062) (w 0x143c24c849105da 0x18aa018c0c10a22 0x94c4448291085a 0x127c245830e8933))))) (q (q (q (q (w 0xfac1f68bd90702 0x93c2d485b50bb2 0xed4557448b8182 0x14442568acd11c2) (w 0x4d406089e50a1e 0x92624582490522 0x127c4708c850925 0xbb42d385d9095a)) (q (w 0x92421683ef07d6 0x304288850f0a26 0x9262458291026a 0x24642fd85411191) (w 0x23d412484990ed6 0x143c289850d0ef6 0x25a445342498182 0x174425f84d511c2))) (q (q (w 0x10b45c8876d1372 0x12fc5da448b87d6 0x362c1da848a8927 0x59c12488f10182) (w 0xfe45d388a68917 0x1c7401888e11192 0xa4409a86270eda 0x144c106823b04a2)) (q (w 0x92447880c10a1e 0x29c5e086d48063 0x229c65f83b50142 0x122c41888c907f2) (w 0x23c40608031109a 0x2c22018c8670492 0x169c1f442498aba 0x143660482c88917)))) (q (q (q (w 0xc645c8031058d 0x31da163c43908b5 0x3541324439826e 0xf2c6f983c884cb) (w 0xa6c0a08b8e8a23 0x128c029815c8a27 0x336c1874541894a 0x40c08285b68aa7)) (q (w 0x14e414586188b0b 0x16e601c87f88b13 0x22d22f9c3830b21 0x17ee41488bf0996) (w 0x18161f485b10955 0x253a305c13d1879 0x18660f8874f0e72 0xfbc1f6840d08a1))) (q (q (w 0x298420289fa8c5f 0xc1425146d59006 0x30c164472d8ace 0x147c0104731818a) (w 0x67423747af8a4e 0x1dac3b687110e3a 0x117c66b854914d6 0x101c215419d8a3e)) (q (w 0x101e2e583cb079e 0x1cde2c780530e6d 0x33523efc2791b59 0x25a426c5a90b6a) (w 0x219e1de82150186 0xfa2440c5b507d1 0x6248fc2cb059a 0xe5459c494f8842))))))) (q (q (q (q (q (q (w 0x25d613d87f092cb 0x12aa4dfc4d9090d 0x108449c40f181e2 0x282e10989b09273) (w 0x30ca50cc6510bad 0x2dc42ff8a438bc2 0x178c5214a458842 0x16c4633822c8bc7)) (q (w 0x14746808c830132 0x171c2ff85fd082e 0x4142534a4385ba 0x29463fc82ff0202) (w 0x2fcc1938bd90a19 0xe4422450d85fe 0x121c65c897694d7 0x3582275c4eb0b76))) (q (q (w 0x1b3c34b49778402 0x6a40b54a8185ee 0x1d4c348810b1682 0x1bf2557c7490e22) (w 0x14fc51588110a92 0x4400580150326 0x12aa566c313033e 0x1612578c1050202)) (q (w 0x189a57cc3b50b86 0x2ce62ef8b098d7e 0x2be25a6cde105d5 0x1bec2234af98bd6) (w 0x1bee17f8af0888f 0x2bc61e584170c05 0x2d6e07f81031a3d 0x30457b8c6107d9)))) (q (q (q (w 0x11ac5784b8f876a 0x3354175446b85a2 0x12f44f887f495e3 0x2e4608280ff095a) (w 0x2ed6224844b068d 0x9121b9c3731311 0x196408b8143046a 0x202c3f786970d02)) (q (w 0x12345c88800822f 0x3fc27689f0846b 0x33e400c4681820a 0x2dc404d81168fdf) (w 0x10846cf89ff1a6a 0x246410383b104f6 0x5404c87ee822f 0x26d23f7c0110016))) (q (q (w 0x62400c31309fa 0x20446a387fd022e 0x117c71287e10a7e 0x543fa8d4b0db6) (w 0x8d412c80110016 0x1fbc388866b1452 0x1f845668b50822f 0xa7421d881b027a)) (q (w 0x17443de87471256 0x1fd411a8af9103a 0xe437a87fd07f2 0x964008800b002a) (w 0x19ac4dd81168fdf 0x17443a987490e8e 0x96410383f9046a 0x45e3fe87ef1032))))) (q (q (q (q (w 0x1fbe3fc83f50ff9 0x103c4434117822e 0x16143bd85f5067e 0xfcc37a85bd076a) (w 0x4400580150626 0x284c3de480b833e 0x1b5c09e8e19040e 0x54008800b1002)) (q (w 0x20743fe880b0fea 0x1dec40c47bd891a 0x45c40a8cab0f7a 0x1fe41f987fc822f) (w 0x12d40ce47bd8e9a 0x204436d88191017 0x30b462f877b0dae 0x110c3de87f51002))) (q (q (w 0x1fe4533881d0f8e 0x4400586f70e9a 0x7a44e347bd802a 0x2b3440886db0302) (w 0x362c29f8cbb00d2 0xa443e3844319be 0x41408080ff0d2a 0xe440c8a67103a)) (q (w 0x4437b874d0ff2 0x8d4189800b002a 0x5400587bd112a 0xfdc36e42358022) (w 0x1fe43de8895046a 0x5408b86f70e9a 0x1f9208bc0110016 0x3fc08181171a3e)))) (q (q (q (w 0xe43a686f48207 0x8d608186fc822f 0x1a560818ab51009 0x17d419c840918f1) (w 0x8d22c2c585188e 0x8d6008800b002a 0x249214ac295175d 0x1dec2c245f584b2)) (q (w 0x1bd42de83b50d2a 0xc4c1fc83f3102a 0x67c008800b002a 0x12943d085da8b0b) (w 0x40c40284e5094e 0x1a560cc81050202 0x9643f8827b0f31 0x1c3436b86db0dee))) (q (q (w 0x2b445158dd505ea 0x40c37a8805076a 0x15dc34a889507ea 0x4400580150326) (w 0x16143fa819f01fe 0x2ed467341939032 0x201416c86fb0cba 0x541fa81030dea)) (q (w 0x6660cc80110016 0x64c0cc86951029 0x64e2c287f50aee 0x16143fa85770d29) (w 0x1bec1c3865c833f 0x38244028cf7068e 0xe40cc86f50206 0x15dc0c9819f112a)))))) (q (q (q (q (q (w 0x1fd4008800b002a 0x305c24741938b0a 0x362c3f841998922 0x1a946d886aa833f) (w 0xa7435a4585840e 0x64e0c987fc8d2b 0x64c1a1833d08a1 0x7842b946fb8c3e)) (q (w 0x32ca3ccc4a70946 0x1bec48f47a18976 0x172c1e446fb8326 0x1f1e69d86f68f7b) (w 0x2b44386480184b2 0xb3416588009033 0x253c36f48018326 0xb244008818923f))) (q (q (w 0x32ac3d148018326 0xcdc1a1833d1002 0x200637d86e10326 0x1bee37d8cab0dc1) (w 0x105c1e485c3123d 0x247e4b187509033 0x2a9c40c854b085a 0xb341a18337067a)) (q (w 0xc9a2a5c1930592 0x174425688198756 0x15dc1fc8d9b0a96 0x2a9c40082cb0592) (w 0x64c1a18337067a 0xb2c1f486fb112a 0x290a2a5c193059a 0x26400c827b14b6)))) (q (q (q (w 0x26455846fb8126 0x147c0878dd31656 0x19ac48c86fb0db6 0x13442e787530e92) (w 0x1bee0c982cd0592 0xcdc1a185f70855 0xb2416685bd0792 0x1dec36f48018326)) (q (w 0x97437d48019002 0x200444a80390dbe 0xcdc19e854b177e 0xd0c6cd81930686) (w 0x1bee0c98337067a 0x16f444a83f5154d 0x2efc16682c90792 0xcdc19e83430a96))) (q (q (w 0xe421548018326 0x15dc40c84fd112a 0x152c5df82cb0592 0xcdc19e83431b36) (w 0x200437d86d70326 0xb341648ac88df7 0x1bee37d870d0326 0xcf42a583f3177d)) (q (w 0x1bec0c98343066e 0xcdc19e8343154e 0x16f4345454b8326 0x128c0a985088d17) (w 0x9f42fe45098956 0xf3a37dc69d1866 0xcc41674801814e 0x16941f58cdb0176))))) (q (q (q (q (w 0x13c55e43318b62 0x319240cc20d15f6 0x2f437a49259256 0x2a459b494f8172) (w 0x25466168950936b 0x8cc66a81cb1861 0x81c2ac41cb8b7e 0x29545eb49c790e2)) (q (w 0x2d5a4f8c9a91232 0x8da515c9a91232 0x181e2e285af0c0e 0x4846a1828904d5) (w 0x113c1c641218b7a 0x15bc06888830096 0xc6c19284270026 0x324c42685d30642))) (q (q (w 0x6f451d82830c36 0xcc23e8191051a 0x192c4a48c9f18e2 0x16f40908b310c0e) (w 0x11dc48889508097 0x240446988df0a3e 0x12b427b82d108fa 0x16d42ec8ac90396)) (q (w 0x241c2de8107136a 0x12e1cc883b0096 0x4862de8af11591 0x215c33a81750095) (w 0x106c21189888097 0x922135c27504fa 0x6f45b24249860a 0xf3a13ac1910366)))) (q (q (q (w 0x12c48242838d46 0xa3609e8a468097 0x32f218dc0331ba1 0xfcc6d7438d85ba) (w 0x21c45dd88c28837 0xbb409a813d0586 0x14945f7848f0922 0x180c5b885970bc2)) (q (w 0x1c6c33587650bfe 0x108413d8a2b045a 0x29c09687b90346 0x41c44d88f90132) (w 0xb0e41d84bb0432 0xed46a5828313c9 0xfcc45844238b7a 0x119c20d89e489ef))) (q (q (w 0x240416184231186 0x2ad44758b310ca2 0x230a161c77b120e 0x94c0af841b87e6) (w 0x175c4f28daf056a 0x64470c8a5d13ae 0x4b42338ab50586 0x234c41d85bd0262)) (q (w 0x5b46d7415f8432 0x4d422d851f0e16 0x2b7412683a117fa 0x12b432882b51202) (w 0x2cc44f38a950f26 0x105c2da83b513ca 0xcc18d83cf01a2 0x234c0af80a7004e)))))))) (q (q (q (q (q (q (q (w 0x16f4083877b120e 0xe34049415f9076 0xb0e1ad83aa82db 0x106a0afc15f1209) (w 0x36840bc8d270182 0xe362de85d713ca 0x8ac211c27b0f71 0xed420d456f8132)) (q (w 0x13f406488b10506 0x174e46989e50b7a 0x2412303c9630d59 0x147c665464b93ca) (w 0xabc15e89470ade 0x4cc0c881950372 0x192c279817d11be 0x81c2e980d1014e))) (q (q (w 0x864083838d10e2 0x234c2de8cc711d6 0x13e4480890502be 0x27920bec15f120a) (w 0x24140af817d02fe 0x5f62cd8aaa82bf 0x12a0bfc3b51861 0x84c0d0404b82be)) (q (w 0x12b42e8415f88e2 0x1b8402f83010656 0x352c01782dd1982 0x11c61fc88d2871b) (w 0x12c1c684f39162 0x15be5e08870871b 0x19d4660895b0dc2 0x2641da804b020e)))) (q (q (q (w 0x241a2e9cd4b005e 0x1b543dc842904f6 0x21c45e086e10112 0xed440e822d12b6) (w 0x19ac2e9464b8132 0x15ba1c6c38d0ea6 0x330433a86e104b2 0xbc1c68d4b076a)) (q (w 0x36f21c6c04b1a96 0x11c4025456f89de 0x22c21c6c38d1162 0xe046f0447187f2) (w 0xed460783ed080a 0x128c1c383e88ba7 0xe0c1c383ee8d47 0x1e4e6c38c028dab))) (q (q (w 0x17443a484231455 0xf3c42b85c3120e 0xcc017841715a2 0xed408388830636) (w 0x30443844239266 0x108e41d842304b6 0x96c4758d650fcd 0x2f54168887112d2)) (q (w 0x172c33a8ad105a6 0xed408381310432 0xe34211883b11be 0x1014667489b8096) (w 0xed418d83ed07d6 0x12c1c684231136 0xce422883ea8847 0xed465f82eb066a))))) (q (q (q (q (w 0x226e01988830066 0xed41f6830b0e5d 0x19d44e285589223 0xfb41768495026a) (w 0x108c44d8099076a 0x117c239870f1376 0x237c168810711d6 0x19d444d4951871a)) (q (w 0x271a4e2c38d0846 0x41c475895108be 0x226c04c82d111be 0x36fc4e2838d0846) (w 0x108c44d80331222 0x16424a8c04b071a 0xbac15a84ff06b2 0x2f044cc81511932))) (q (q (w 0x202405089cb0dc2 0x21c40c881b3037a 0x244410c82590266 0xcc1da85cd138a) (w 0x12c1c684231136 0x117c2ac480992a2 0xcc44188089137 0x1014044899a9013)) (q (w 0x5dc5ae86e10712 0xe941d38027008a 0xbfc32e83270656 0x267c4ca8dbf174e) (w 0x172c6054389895a 0x4cc0d981889223 0x6ce09a86e11222 0x1b2c5158ddd0f71)))) (q (q (q (w 0xc6c16b8857082e 0x7440d9801b023e 0x11bc24a893f06a6 0x1d1c38889bb08e6) (w 0x382448385d10e92 0xe9c4758b5d08be 0xbb417c82ff0602 0x13ec034832b065e)) (q (w 0x237c1da810711f2 0xe3421188090712 0x241a0d9c3130096 0xf3c20b85c31ab2) (w 0x41c017831b03a3 0xf3a16bc901076a 0x1e6437085a51006 0x2a94195837b00c2))) (q (q (w 0xed417f865d09d2 0x24040e883ca86a7 0x17445c28c8883a3 0x11ce48089070a3e) (w 0x1d4c335864b0ce9 0x11cc2e183c90ba2 0xb5c1a988eb03a2 0x237c1da81070366)) (q (w 0xe3421188090712 0x6ce02584f30096 0x74612c8ad110ad 0xc6c1e58bc10e5d) (w 0x11441fc84051162 0x2bdc0608ccd11a6 0x6cc0e88871076a 0x24420d9c04b1012)))))) (q (q (q (q (q (w 0x149c30141d18772 0xfd446942d784fa 0x12e0d988c30096 0x1d244f8878b0ead) (w 0x20ec46f89330ba2 0xd4e087889a8367 0xe262dd8463137d 0x19ac3b0817d0455)) (q (w 0x147c64487170e2a 0xe3616f880082fb 0x2a6458182150dc2 0x108e1da8bc105ea) (w 0x1a465f820318e5 0xed45e080c10846 0x11ce03489b28847 0x9ec0d944f389f6))) (q (q (w 0x215c2e189070f72 0x29c49a83cf0126 0x26ac37041b385be 0x149e1da88830406) (w 0x237c087812502dd 0x1b843698cc110ae 0x4f4293805700be 0x220c4b488eb1b72)) (q (w 0x13cc41d825b0366 0x230c1da842310e2 0x24141fc83f51162 0x270a092c04b1856) (w 0x12d422f880f027a 0x6cc16a85848367 0x35720d9c20717ae 0x13bc2ca42d58a76)))) (q (q (q (w 0x2ec1f644238a66 0xcd419f842a89e7 0x27ec17c800c8a4f 0xdec1ad88068c97) (w 0x25cc1e64675880a 0x212a397c4170842 0x358c486478b833a 0x2ec38647998bbe)) (q (w 0x2da422d4801817e 0x20261888aa89007 0x313207bc0f71665 0x28ca44dc8551302) (w 0x1b3c349842f0bca 0x10ec3e0442f8da2 0x28a438e865a8bcb 0x2bbc0d28c888cb7))) (q (q (w 0x2e0c42446938a46 0x1bfc48c892b14be 0xc2c64346cf8e02 0x1e2c6958a928da3) (w 0x131c44d87c10876 0x317c4248c2d10a2 0x105c59e478b9086 0x1f0441e843b0f32)) (q (w 0x207a488c8010182 0x2124488878b19e2 0x30b4428889b18be 0x1b3c22d478b9086) (w 0x1e743be84210742 0x1b3a3cec89b0bbe 0x1e72367c89b0bbe 0x21443c588450866))))) (q (q (q (q (w 0x2e323c5c843185a 0x282c15e479d895e 0x254665588529267 0x25ce42484f11085) (w 0x189c3b9865b0ed9 0x215c3c588528cb7 0x1b3c22d498192a2 0x215c2de83b50e5e)) (q (w 0x17944c0839b1136 0x1b3e4a8885710a6 0x212c1f9819d12e5 0x5a20cec4331136) (w 0x16f42ec819d09ca 0x254442b86cf108a 0x30ac428416990a6 0x21220b4c85302d2))) (q (q (w 0x12ec263884b156a 0x12b42ed865110a2 0x1e2a0b4c85302d2 0x214c55a884b0972) (w 0x212a0cec95110ae 0x131425788430b16 0x676429819d1092 0x662367c5bd198d)) (q (w 0x26ec4958199885e 0x1e2e4f28852885f 0x210c1cd85e512f9 0x1b3c425878b09fa) (w 0x215c2ef88490a3e 0x207c429889b12a2 0x214c559819d02d2 0x21420cec169103e)))) (q (q (q (w 0x5a440f819d09f2 0x310a0b4c84710a6 0x23dc1e1419d874e 0x103c2db43c383f2) (w 0x236044808d07d6 0x10242e980910b6d 0xed404683cd079e 0x21a2046c4630b8e)) (q (w 0x201c27ccde10a66 0x3764386808d0492 0x118c40f88510d06 0x210c6f184d5099e) (w 0x174e2e384ad0fca 0x197417f8675064d 0x1845f183ee8bcb 0xc9c195867500ce))) (q (q (w 0x330405383428d07 0x2dac3f283a7100e 0x352c20986830602 0x12fc40f8abf05ba) (w 0x104c2f2884b1b3a 0x174e25685d305ba 0x20022f2c06917a1 0x179433a8683967a)) (q (w 0x37046c9865d12d2 0xed42e98b1f123a 0x236004808c8ba7 0x194a2f2c3f9108d) (w 0x346c187478b8c9e 0x171c1754807983a 0x24761da83e890d3 0xe324a8c1231975))))))) (q (q (q (q (w 0xfbc2458801076a 0x25ce1bc8a6b0cea 0x379c4b985e51085 0x26063248cae92e7) (w 0x1cde2c787370619 0x2eaa4cac35b0855 0x1974421499b80a6 0x211c1fa83f9108a)) (q (w 0xcfc161499f8cea 0x207c58684929357 0x18dc0b28547112e 0x1f944d086490322) (w 0x2532249c84b0b9a 0x124c42b87e58876 0x1f046a5884908be 0x20f44258801014e))) (q (q (w 0x298418082ed15ee 0x267c33a8417071e 0x265442a89ab0812 0xe34400440992e6) (w 0xed420483ef0916 0xfd41fc88451086 0x1872204c8470cea 0xdf41bc84938cfe)) (q (w 0x253620481688ceb 0x25ce1e588690799 0x116a4cfcbef091d 0x4f46f749ab8742) (w 0x1a0c1f649b3961a 0x30624dfc3b5129a 0x23dc409403f807e 0x193c1e149c38c9e)))) (q (q (q (w 0x186c15c86128787 0x271e3218d70938b 0x123a07bc64301ed 0x784253448f85da) (w 0x15cc17f846309b6 0x17c19444a78ada 0x275e6a887468adb 0x29aa4fdc06518b5)) (q (w 0x17dc44d8853076a 0x29ac40083ec9417 0x17dc44d88531416 0x19416f83289417) (w 0x214c53589bf1416 0x1c324dfc5f71136 0x379c59e80950142 0x29ac4df82f90602))) (w 0x226e2fb889b10a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,284377893859581741964303672503540174671538277199265798),(1,125908175003669),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(16,419244492735331102007930362238493387800582),(17,886396201694690895436865437737),(22,604186074244249544311061151885),(24,7181353014),(28,16979533911),(29,7261835529744121302002566739337220),(31,7261870192367526728186649626689543),(33,130868802688602808906743815),(37,17047003262),(38,1035941177416278159),(56,386578382959305066761281567924922548912145),(64,71951726636971403119225102427339792425),(65,136352864600151),(67,419245490366227132103114929496340761387014),(69,7342691439533838475398),(70,8523427206779433664659),(71,1491011),(73,125908175888532),(74,139102986625172),(81,8377635460247446709232008524611634),(90,93694961005834405560000519),(99,7896026200053528985734),(111,11400340069371561164822),(120,314458461742156200117205365360407328833584),(122,136903963369620),(123,1148557008570015906),(124,1148557009375518910),(125,14765711541),(126,13208413748962578186278),(129,1335399),(139,76471310333123285599944825),(144,75264044932174162739495044),(146,139654150996065),(150,810742502202318980),(151,1026915284316102788),(152,1026919682362613892),(153,1026919682631049348),(162,262460819745340580137078677510),(163,17614340000011127101951973209923690502),(164,402943173672859391873706630938115130556425),(166,1126003273486491802),(174,819750800968704134),(175,824254400864469142),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(180,12080578612),(182,70126147051756743531069572),(184,438261907473437279668800921608),(185,16980181079),(186,1482921),(189,1148557009375174818),(190,309519165776233357734404456468),(191,136903627669652),(193,71637415128336662732808358),(198,13208413752811003355174),(199,37480611392548597035008028),(201,1335409),(203,1657456611449176144),(204,2341921085449123768912464039332733233478656735290516373570),(206,77380144830940816575373488),(207,415985636596371757652783833129),(208,102266259734690),(211,732891937579010106412285345828),(215,89767428043307229095829545),(216,130870204740245898366582796),(217,2089338275129536722866165940396073),(221,140204712902839),(227,13577312602188096593959),(228,886458763716739079472035536943),(229,75264229399614900305043604),(230,124826276857168574034927678),(231,1044949476249731207),(232,13154820243),(233,11437233557518980341775),(235,128452426897000134244352014),(236,9445818463007429484711),(237,105015844151461),(238,9445881521095975510191),(247,631419243840446821342454792354),(249,33853833920188962826453008),(257,14429610120),(261,4259926916113631044250770283098939186424872991),(267,837769598330101906),(272,11274756136),(276,93091014604860055328464916),(281,103366241058964),(282,1884323),(285,104465887043734),(292,8892375605650516533455),(303,1153060607592603709),(306,1032478867289171909012273487901),(307,633901773896676362166604251298),(309,309517049787010571166800003101),(310,1085487370991116421),(314,77380624486820780614983845),(319,9298064316948259307644),(321,9003060562145582555284),(322,567642165411583761957972186745389946576902),(326,93695551301644764466978838),(330,1720444884026351671),(351,67),(352,13245334269153927553118),(353,131956228104398),(355,12986944727638283509791),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(361,1026921332502495364),(362,77380144830927622167199917),(363,14020088508101261893661),(373,1026932878649892996),(375,13208377720165357969481),(378,1040449725517078711),(379,12027664488512367419398),(381,108203030288100962368938063),(387,122060220784775),(388,69823804943402543954854023),(390,963883583378350214),(391,1035941177416278150),(392,1035945575865442438),(395,980486596373007170792585642030),(397,14765301893),(408,125909316911319),(409,15053020595190753755202),(411,923326993851793540),(413,421971238626495623837783361260723659489286),(414,932334193106534532),(416,7748766888976957276835357435682910),(417,986377388634980484),(418,14094442976435948740702),(419,119860593524899),(422,113945870734198511432958029),(423,69825431330871),(425,2109625644955752467121274060349460),(426,131404995559591),(427,122610379309262),(435,1941645),(438,13208337187768711651407),(439,113945944521174806136946767),(441,2150170653798176453410861072367660),(442,140200014921878),(443,124825649582289029129879566),(447,9408924972660920082594),(452,1121523316177797284),(453,10000318560),(454,134154513096837),(460,2039997),(463,604186074354943536044875022504),(465,2271892346101135253292025345753104),(472,93091014604860055328366597),(473,262470492332655769768214151186),(481,1139543212245262498),(485,14765555860),(489,138005085651092),(493,13577884560991651110985),(498,69521167678161807717236870),(510,1080973868241920017),(511,1711436585126060123),(513,129661795582611912733114394),(515,1135019269438218388),(516,995410428694569012),(521,125908847091913),(525,1144031961552789577),(529,77380144817418472820965545),(535,309054892152831567086397611950091439056867654382452802),(539,14093884496543895789647),(540,2150098843603716459575852614696964),(542,210023767433310),(544,17114800307),(547,2150173131189928875084353894891550),(551,17047478486),(553,309519165960709828213360525348),(560,120960373399685),(562,15436906723),(565,114853413662641073013882917),(568,1144024264971591777),(569,1085495067035377828),(570,1032474637598514405937420509204),(571,107599010140684363212816420),(572,73752887527039391577047172),(575,209465086115896),(578,69292256807171717672991369741520412708),(581,134705074331846),(583,13208765033582005379170),(585,77380661366792630587482310),(588,115460348697398782632910958),(589,8855513643798457016494),(592,1148557008704086178),(595,76775645059170552631640265),(627,89464347826474012186419205),(629,616566985794377865346520776836),(633,118211594469523),(635,1144024264971395159),(636,73753367367593330296340685),(644,5030631864864080937448332884230327),(645,9335115478367811158180),(646,574474001627545014367587459234),(648,73753035317187854990737576),(649,314473646274736963223181254703),(650,9408924972109151125670),(651,1720444882952609823),(652,1720444882952609847),(653,11437733460926311882805),(659,16913244367),(662,1135041261147406469),(663,1157564203730337832),(671,132502493880392),(672,71939646596776408078729384),(673,1135039063399170220),(674,1135037413527748780),(677,80273342496881),(681,69521425950599287018160327),(683,277332120402588641210264829996),(684,2109620692288900960889202582781972),(693,1080990367828877417),(694,936859236700815495),(695,1139543212245450921),(696,1080995317645164718),(697,1144046262788145326),(698,1144045712428351662),(706,93393320049403090404974596),(707,1098996520068481157),(708,1153060609002799277),(709,16711999689),(711,1148550411634647238),(716,1720444882952806462),(720,77380661380308926490812592),(732,139102583545977),(743,1693419987928547369),(745,968372884052189236),(746,1153058410181042407),(753,37783470270965980770877486),(754,98964167270452),(756,262470492037476336092465086468),(761,77380144848943670346965168),(762,11437526295343385714710),(765,9150611998933997396054),(768,2535603289261842429467073706270749),(770,8781690632659889864870),(771,1391665617480417360),(773,299612925378680540035212025897),(776,810729856341950516),(780,933443363796679683054061821969),(782,1148536116574019782),(784,9297839136966555172918),(790,1085478023397236905),(791,1144032516678140054),(793,77078024029476705575362738),(802,2941281),(805,8043748802220925706402),(809,1153060609002791112),(810,1071984270166614182),(811,14093884498193834369086),(812,1787965337157812228),(813,2576168110282645202702860428959782),(814,127008492937417),(815,1823994134176776196),(816,1842008532686258180),(817,9224471039422762541239),(818,126035128795207673676472340),(819,202868016349240),(820,3514653),(821,3547445),(822,13208440776058035019846),(823,1769972931565568044),(824,14352044320389790793794),(826,9445881505704490705103),(827,3547421),(828,3383583),(829,3514655),(830,3547423),(831,1153061708313116883),(832,132506520723619),(833,8117535776865086791732),(834,77379738813397469150724264),(835,3252519),(836,252559716987521837668862312452),(837,9298280529317691228356),(838,819750800968704151),(839,3481897),(840,3547433),(841,911231467998003576728762228781),(842,314470925933343350887830331423),(843,1783483730447679532),(844,14942340130748496445506),(845,1819512527466643500),(846,1842030525603495980),(847,126035018123768025208995866),(848,1878068121400131634),(849,70126220951342273326080198),(851,125908846542981),(852,309521885637763895933809229853),(855,122060220211335),(856,118211593625623),(858,314470925933343354736255344681),(861,2576175538829575279709225532833823),(862,905331838540906661),(863,210564597743672),(864,93089354384378223936118804),(865,9445881521099398504638),(866,3187015),(867,125357748822163),(868,108202919607636519910301769),(869,3318085),(870,131951395651696),(871,16711999657),(872,127008022913159),(873,110513066672275),(874,131406069620886),(875,756685010740740136),(876,14610298737421724516418),(877,1026900988382969956),(878,900800198816596040),(879,1134987379439861884),(880,1143994578694602878),(881,1148557009375576286),(882,1080944183911415920),(883,3383639),(885,3449175),(886,103670075013913113367658534),(887,596756922851208703378894168226),(890,963850593599782998),(891,819735405523927094),(893,4561019643068894426825963467554573223954071581),(894,1035908187637710950),(899,3514721),(900,80273342496864),(902,810728206269186100),(904,3416421),(905,3449189),(906,3481957),(908,1148550412103983266),(910,3449191),(911,3481959),(914,8855405520568055570473),(915,1117018059497611305),(916,37480832969660160073408558),(917,314474553374930038865850195999),(918,9408884439714182652111),(919,9002956932617996050484),(920,7932987261437885997188),(923,77077913371533560258347208),(924,3481969),(925,1121499673590669445),(926,1153061709118423223),(927,1040435979809554582),(928,990891434696556676),(929,314474553374930038865783070751),(930,7221300422609028972431230869250068),(933,13909353997715502661680),(934,14429905059),(938,107598382910851808959569961),(939,1032473428561865710277509947433),(941,9371909852130196578344),(942,1026930674324283433),(947,963880279541030998),(948,419245489656327940694835022079388746301444),(955,37783433336941040001228877),(956,419245489656327940694835022079390155702278),(957,2072825),(959,73752887527039391577047177),(965,139104395944136),(969,70126220951332925597876375),(971,141300466098309),(972,314474553079768622890031177759),(974,13134590746619634556996),(976,124826276857168573564903465),(977,1117012568181407864),(983,3434484920534732819563188177372518783377358854),(984,108202919607636518030991401),(989,9408979020801566482594),(990,120960373522613),(994,1085495064887869575),(995,64987511328590275713990710),(1002,100615448461408),(1007,93091900048575593386975273),(1009,77380661434356521475162295),(1010,38388006895682650443800607),(1011,255046175978743031858834210824),(1012,887309742778802308),(1013,169882667515960),(1014,1116993323036344440),(1015,14362632313),(1016,37783101282014371540017193),(1017,1148557009375109282),(1019,13208364209366676987945),(1021,9408924972109419585698),(1023,1035953266741813289),(1024,968372886065676340),(1025,2576106208444534829790038315163670),(1027,77077507502626044510847176),(1028,4665501443022380666878840074731654),(1029,38388006967746293205286953),(1030,38388007003766291043885087),(1031,13134545706772720951337),(1033,77380587593330981982404770),(1035,1035937876733272169),(1036,140200014946439),(1037,113945944395045975534002214),(1042,963870385748639877),(1049,69825431593047),(1055,16980041909),(1056,1153061709319733421),(1062,13758783636),(1063,77380587593330983257620649),(1068,70126184003803232857030790),(1069,633901773896676373164203933900),(1075,968374535534575763),(1076,1103494072315191428),(1082,314474553079768619039257255965),(1084,70126110063686956488917124),(1086,117661166936161),(1087,77380661434358717948068013),(1088,122060220711091),(1089,1144032512986611838),(1090,4464580473187998277652),(1091,1035949974515990728),(1092,999917327058518166),(1093,9408663734191759048854),(1094,92368977051688),(1096,77380661380311127124476073),(1098,1116972980930379896),(1099,132504641413286),(1100,70125113953013925757911172),(1101,139101711269940),(1102,314470926191642825358326612016),(1108,626467786025566774630070681732),(1117,140200551743650),(1125,76171182117838041390874757),(1131,633901471333153050184327233708),(1137,103915996954786),(1143,633901471333153050184327495884),(1145,1148522920622260386),(1147,139100905914530),(1149,633901773675207329297907171490),(1156,117659958976566),(1157,1720444885033271358),(1158,14093884498192558907423),(1159,73752887693690172526362772),(1160,35727079596754003848508386162405810228),(1161,7261870192367526602085860060217366),(1162,3383607),(1163,14093884498192760234015),(1164,3416445),(1165,3121505),(1166,14899929286),(1167,1697910392141611088),(1168,945879886450947030959788580886),(1169,1153060608667254932),(1170,15237582624166085640254),(1171,93694961032856553415680031),(1172,1153061709319864540),(1173,3383679),(1174,3137917),(1175,38388006895683748747452445),(1176,38388006873161902319960095),(1177,77380144641767090760868002),(1178,115462211281029),(1179,138002199650437),(1180,2576175538829722858170914072559645),(1181,309521886228302930912586989648),(1182,140204713017564),(1183,13208364209916567396422),(1184,11437445230550093045801),(1185,1148557009576755388),(1186,14765670581),(1187,141295700902008),(1188,16712007861),(1189,140204712886453),(1190,121510062096436),(1191,963870935705747542),(1192,1031448572972048517),(1193,36572293687334791633207316),(1194,140754200109225),(1195,76473561187226685007274180),(1196,73753182891143743537709225),(1197,11363739315200122454036),(1198,1044962118283944007),(1199,896315842521899142),(1200,8560329705974398525606),(1201,1932097572764876880),(1202,111225344864159682825822285),(1203,1873550777609060432),(1204,1040449725517078678),(1205,76473118415829319271653545),(1206,8117391640234386587780),(1207,1035953266741813344),(1208,3121511),(1209,8117513260517559533700),(1210,37783101282012172315336733),(1211,132506721788067),(1212,92368976379944),(1213,109961162588212),(1214,314473646385435442613838397520),(1215,3023207),(1216,1148555360108077278),(1217,1585389670891225168),(1218,136905573867689),(1219,131951395471412),(1220,262470492037476332793191841836),(1221,1153054008510218409),(1222,7933005284632488460420),(1223,1153060609606779068),(1224,100617260548159),(1225,1153060609606779061),(1226,138553297944785),(1227,8117513257767505510534),(1228,104465886945415),(1229,510092958818850935424494403719),(1230,104465886789779),(1231,487303126885849985666127053347903408390188),(1232,1148550411030200482),(1233,1098981675453816980),(1234,1044947826982305928),(1235,1044962122310688903),(1236,3416373),(1237,12987016787982040137745),(1238,1026920232789540996),(1239,855784546259771542),(1240,132503634845858),(1241,337590351573623264592898765115572001103913),(1242,12617949362),(1243,14832468109),(1244,3449209),(1245,3383655),(1246,389300641935207681905832873525591345864708),(1248,116010759012502),(1249,9335137994714801094818),(1250,1139548161054703836),(1251,9408979025751919280290),(1252,1148550411634221218),(1253,1144045712428294318),(1254,77380144857964063808397509),(1255,1153060608667254963),(1256,1080989268317249641),(1257,85838345315539249942134796),(1258,2150128559605231334346751075393563),(1259,13909340484717530357830),(1260,1085478022457639048),(1261,1040445326731427912),(1262,3121529),(1263,14020088513049399828509),(1264,9003029042996780351666),(1265,115460311551686512535584823),(1266,2040040),(1267,139652338819167),(1268,314474552489409743442361442333),(1269,124828970144865824771997751),(1270,371423119728061453049742663730),(1271,136905171460325),(1272,1032479775422526773471734046761),(1273,2271904730338006202848682145497134),(1274,1153061709319880926),(1275,314473645684224953690660061215),(1276,1116961435118477405),(1277,950370033166598281),(1278,9335178535359059173437),(1279,11363464596172743024676),(1280,7708197100478707265419444872511524),(1281,76473561146694288360972489),(1282,11437260579666835972134),(1283,900788651461156936),(1284,732891939054749636707565772838),(1286,1080990369707925609),(1287,1711437685778645084),(1288,1711437685778513980),(1289,314474552489270129104798400543),(1290,9445818463007429746864),(1291,8855464076159572877366),(1292,16712106225),(1293,75264155684704446714396840),(1294,1148555905367113890),(1295,140750106255527),(1296,631425591254555267487008948396),(1297,8855464086055177527368),(1298,122060489285782),(1299,76775645027646455489609894),(1300,3547447),(1301,126035128795207673676472356),(1302,77078245444448234050519202),(1303,7708197100478707265419444872773700),(1304,1080989268317118505),(1305,14093884496544566927454),(1306,1661881595122647120),(1307,109963310866579),(1308,314470321470415540720478142508),(1309,1098977826827509908),(1310,109958746873937),(1311,1720444882952634419),(1312,1153061708783009975),(1314,63140865380791356107833936900438474781),(1316,134154512211989),(1317,1044961022799282309),(1318,1080933737073991735),(1319,38388006873161902185701407),(1320,1044962120633180246),(1321,732891031327367257607480066056),(1323,129359674799147903906914324),(1324,619043772456439202245715722280),(1327,14020088513050473963612),(1328,14899929238),(1329,314474552489270129104999727135),(1330,14020088513050473570349),(1332,389300641935232441916208542080267184160785),(1334,140204713033911),(1335,134154848600212),(1336,1044945627757215877),(1337,9335137998565172445353),(1338,139652943814862),(1339,9445818464106941358256),(1340,1071983720276877513),(1341,1711436585125773363),(1342,76776124602454476995575958),(1343,8781695141205171814550),(1344,2150148367250544283765036835766278),(1345,8412679160296561352741),(1346,1607853794636169276),(1347,1121506819946389668),(1348,1135026966690889852),(1349,9003038032051945513128),(1350,7342628397935618048132),(1351,134153573466293),(1352,1135017065582436433),(1353,136905574113481),(1354,117659959222405),(1355,1035947774888738918),(1356,8486470663287281696936),(1357,77380661420845722727334094),(1358,14093884498192089145375),(1359,38387564200851427920691238),(1360,108203546882508916916019270),(1361,14093884489946423287870),(1363,119860593524832),(1364,8154384229017440518280),(1365,14020088513050473963580),(1366,77380661420841874503426226),(1367,933438225492970881168359890982),(1369,16711983273),(1370,16711999717),(1371,1040435979809603759),(1372,15237906878391454023718),(1373,113945870671143168243367972),(1374,140200014921894),(1375,125908041670825),(1376,1035937873579024425),(1377,105014636109975),(1378,9445872513900143747260),(1379,1693419987324559413),(1380,14094467253),(1381,124807187701924),(1383,124806717800596),(1384,14430011573),(1385,20771682440423528494610438377968091180),(1386,1080989263015518249),(1387,1040432131183132807),(1388,17181909173),(1389,1139547059999326328),(1390,1144046255203557417),(1391,1080963973643952151),(1392,1031423832416747653),(1393,1153061709118161007),(1394,131403921899695),(1395,100617462079638),(1396,13208364209916567396390),(1397,8560329696077853819015),(1398,141304357847136),(1401,118210252169394),(1402,118211661512887),(1403,14899929271),(1405,140200014946454),(1406,549710364806472495737670254724),(1407,9003096601389706879145),(1408,1135039055814598697),(1409,1103508366972870824),(1410,125906363785349),(1411,138551150149807),(1412,38387896323314496458702904),(1413,1098993767732551813),(1414,1116992775226073129),(1415,1116992766971650089),(1416,1720444885033402430),(1417,77380661380303427321823394),(1418,1080973869852729385),(1419,1135007169977704471),(1420,1148555358832672957),(1421,14093884498192089202719),(1422,5192923331761572848966106965835986),(1424,824251100920053800),(1425,5192928280801167231442936556495010),(1426,981897982156013608),(1427,36573843236356081890598931),(1428,9003056068993060733037),(1429,126035128867289459990429732),(1430,1080990362527146012),(1431,1080994217999442085),(1432,2097401),(1433,1153061709319626942),(1434,1720444883154198590),(1436,38388007003778938716012600),(1437,138003139313814),(1438,14765596805),(1439,14093884498193632993367),(1440,13134568225872583925796),(1441,1153060605445120093),(1442,134702926586022),(1443,1080994217999442092),(1444,77078171589914098054824056),(1445,136900472963112),(1446,8043708269824212246660),(1447,108202698242201285109932073),(1448,14093884489946423025695),(1449,7674777890300112208007),(1450,1148536116574019785),(1452,115463853326510728799461423),(1453,1482915),(1455,140204712902846),(1456,13134550211474074664996),(1457,7416347802642181832744),(1459,968383328137314332),(1460,106692389477358200485765142),(1461,1085493418707771593),(1462,208924121587772),(1463,14020097521898996146236),(1464,1711436584052023325),(1465,1044949476249239685),(1466,138553432187084),(1467,1720444884831576111),(1468,1148557009576886460),(1469,9408979022454189424813),(1470,1603340298196131876),(1471,93693817303195487094300710),(1472,38387195256937462955900969),(1475,139100503318676),(1476,1459210814321369092),(1477,77380661380308928101482672),(1479,1035946125218472070),(1481,9445881516150925017278),(1482,1010191111469124477347149619227),(1483,9408924972110828986569),(1484,1071984270166999175),(1485,13135104156977221902372),(1486,940942028867007175288410374204),(1487,108312969494662),(1488,76473450488747290592059524),(1489,9445881521098123239623),(1490,118209782366374),(1491,127008023060630),(1492,8892235975917911220360),(1494,118203875909655),(1496,138553297944773),(1497,1135041261147406484),(1499,127005875314835),(1500,105015642783906),(1501,118210789040294),(1502,8892375605650314944687),(1503,981902380337037398),(1504,968389382095954055),(1505,77078171670978891011383416),(1506,15827729787694709129230),(1507,111225344837137533896097839),(1508,13208332683068297371689),(1509,2535581007550171788198699187175453),(1510,886432171444096440866301599782),(1511,77380587606848379209236642),(1513,9150670547930928717944),(1514,9003038044147445563524),(1515,93091014622876103306788905),(1516,118211594215559),(1517,1144052852139499615),(1518,77380587633871627650302125),(1519,16712081637),(1522,2941239),(1523,13245041498890372005926),(1524,9408965499558397796542),(1526,36573843218337834285170696),(1528,1130537659036631188),(1529,127008023060627),(1530,1711437685778645052),(1531,1040449725516660871),(1532,1080983771162443888),(1533,596741507091464576815783280772),(1534,279807093712985205293581991984),(1535,118210990350469),(1536,1040453574143320214),(1538,93091309770781282659614765),(1539,8560293666731079549064),(1540,1044949476249747589),(1542,107599010140683813456879657),(1543,8523395679379461947524),(1544,1720444885033402462),(1545,9445881521099398168751),(1546,1153061709319905485),(1550,140202431144134),(1551,9408924972110828871878),(1552,1076486768202145926),(1553,122608969900183),(1554,1693419987257827384),(1556,626471413245770012427306827944),(1557,2040049),(1558,16712081609),(1559,314474553079800153585719410768),(1560,136903292125332),(1561,309519165997544756919495245870),(1562,9445872513900143747292),(1563,8597151127729539006632),(1564,1080989266169765993),(1565,15680241429891131244592),(1568,1035941177416278153),(1570,15975150612950527803412),(1571,17114800372),(1572,111225344855152483302244369),(1573,1715924790651093072),(1575,100617260531847),(1576,1134999471584419880),(1577,7932856639454627004456),(1578,963862687354986536),(1579,122060220809399),(1580,14430027926),(1582,9334903782242792947847),(1583,16711983305),(1585,8486470663288422318214),(1586,14093884491596093440062),(1588,756674562896945192),(1589,1116985073074888744),(1590,815243901531111464),(1591,8486358058453056209064),(1594,9150634525732254580777),(1597,1711436585125765173),(1598,8486358058452854882472),(1599,517249969098023311461261407400700556984364),(1600,134155184300228),(1601,1099004217925451977),(1604,13134590746619634556964),(1605,13208765042928458195045),(1607,134155184259205),(1608,136903963328645),(1609,9002898420463094104198),(1610,1148544913002610895),(1611,2150158270771006118243477641109550),(1612,1044931881915957383),(1613,1121499673456427156),(1614,8892375605650314879142),(1616,9445881516150320775343),(1617,36573991008492346958970936),(1618,10067443845),(1619,1085494518957596873),(1620,9408884439714182586569),(1621,2089209),(1622,118210252169382),(1624,1026930677478531177),(1626,228706539601976),(1627,13490110597),(1629,1031448572972048548),(1630,70126147096801536703266948),(1631,110512261218452),(1632,15369576595),(1633,8560329699926145007752),(1634,1035953269896061033),(1635,136905574113449),(1636,5192925804921273132636621099106478),(1638,118211594543254),(1640,9371950412022553395350),(1641,13208945174268498165830),(1642,134154513129620),(1643,14093884498193834369118),(1644,16712081639),(1645,122060220809351),(1646,8560329692229227577479),(1647,38388007003775639510040632),(1648,1080994217999245484),(1649,14899929223),(1650,232751467802138580158089740310),(1652,76775681952659249403863214),(1653,1116958684795887703),(1654,1098978926540275860),(1655,140200014823574),(1656,16711753897),(1657,262474118076930293647676858374),(1658,138003609215111),(1659,139102650998985),(1661,11363464596172743024660),(1662,93091900341310668878880788),(1663,1044962122512539817),(1664,125908846977172),(1665,125908846977205),(1666,118209647952019),(1668,1085481872896065705),(1669,120956212289669),(1670,226507516346424),(1671,197370458210360),(1672,633901773564598933446817456290),(1673,1153061706366836926),(1675,936859236700815493),(1676,8781695141207319584934),(1678,13825663119),(1679,12148162724),(1680,8560329696078257004680),(1681,13208422760010325221414),(1682,7933032307332180639879),(1683,141299526451350),(1684,14020097521897922011165),(1686,13221675141),(1687,118209782030471),(1688,1098977826827509893),(1689,139652943691981),(1691,124826276857169123925016614),(1692,9408979020804318355618),(1694,13208337187768711503919),(1695,12618469214426065682454),(1696,1135000024628928636),(1697,136902688022697),(1698,111225344864161882049978405),(1699,108203030288100962167349295),(1700,127005875388591),(1701,125908511432852),(1703,1116958685869645905),(1705,1035927981732978822),(1706,1098994319703179412),(1707,2576145827664243249198766473297964),(1709,77380661150593457308581999),(1711,900820540922560584),(1715,1022593786340566717746348089438),(1716,1116992771199787031),(1717,9335169516062693638264),(1718,32644797613768524266119209),(1719,9187527987482803634230),(1721,140754200338633),(1722,419245489656327940694835022077740082954246),(1723,124827752659750363341840478),(1724,1080995317645164711),(1726,851279296895164548),(1727,77380661434358721370972322),(1728,9445818460256972906672),(1729,127005875339411),(1730,9150666049822886010953),(1732,1026913082138239072),(1733,92367097372725),(1734,16376365203),(1735,1044935730206654600),(1736,1080989263015518304),(1738,139103053660256),(1739,8855473075661977755750),(1740,77380144848951916751347888),(1741,981897982156275784),(1743,11363739317949035880468),(1745,1085495618804056136),(1746,7416482921626991706247),(1747,124824800887933254664364063),(1748,9003056068993060839629),(1753,108202698242201286250643479),(1754,1035920281392980064),(1755,1080956277666685031),(1757,124807321936022),(1761,1035953272043544681),(1762,1085495069048594558),(1763,65894242622850078675615876),(1765,1139532215585407016),(1766,1153061709319626935),(1767,9408979022453518598306),(1770,127008962584740),(1771,9335183041156771029112),(1773,1099008615971963085),(1775,77380661434360919051714680),(1776,125908712800453),(1778,14967029965),(1784,107601666449312979251273769),(1787,1040432130780577942),(1788,262463237855265752723526688774),(1789,93091014622876103441031209),(1790,6247232240250835160568904196268059),(1791,74961924117189355776180264),(1795,134155184332996),(1796,16980336836),(1798,93997782959210404992327709),(1799,77380144857966263838302384),(1800,11364045611656393711669),(1802,116011228913830),(1803,139650796011693),(1804,92362802389045),(1806,13422764119),(1809,1098999269451415648),(1810,71951727255941422761915239876901904425),(1812,8412706200042778042536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8a4dfc3351a65 0x922371c5610896 0x110c3cc424989ae 0x100404283b29417) (w 0x8540618250810b 0xc0405f83ec8767 0x290e4218401876a 0x1c3459e89bf16e9)) (q (w 0x2c3440f80690406 0x173430f842d19be 0x291e44d88550ba6 0x3424424891110a1) (w 0x211c2048d4b01a2 0x1c3459e80a705be 0x17344d9881f0406 0x226c42a823d0ba6))) (q (q (w 0x211a204c65d1096 0x291c20489118876 0x26ca204c23d053a 0x1024034881f1222) (w 0x1734523865d1096 0x102614e823d0ba6 0x342a488c0a71615 0xfe44294a47814e)) (q (w 0x194014817f1086 0x2ae2065c8010196 0x21241f6874708be 0x2c34660813d0ba2) (w 0x25a440f870d1096 0x210c521806900ca 0x173406583b507f2 0x2a6252ac83d0ba6)))) (q (q (q (w 0x25a43868a55042a 0x210c521806900ca 0x295642383f9076a 0x3354202831d1699) (w 0x1c3405080f502fe 0x24441f68ccd0092 0x295442985bd14c2 0x32c423431d876a)) (q (w 0x17940b440cb863a 0x4f46878494863b 0x15f224ac5cd161a 0x151c49f85e592fe) (w 0xad43be863f0742 0x147c5aa8a9b108e 0x125440f8d0910a2 0xf9c17f884b08be))) (q (q (w 0x168c065832905da 0x102442b83b5079e 0x5a42e987c1017e 0x1a0c4a680c1107a) (w 0x212444d885505be 0x29c18e88431a96 0x1844068431d9002 0x32c1fc8a430406)) (q (w 0x32e0b4831d108e 0x338c53080890595 0x26fc1754089923a 0xf240458414863b) (w 0x10262f88a9a8117 0x305224ac6491725 0x78c4fa45d38c82 0x18462f5863b04ce))))) (q (q (q (q (w 0xed4648808901e9 0x170c32086108113 0x1c4448c8b9c8c83 0x1c360f185728d07) (w 0x1df616f8731174d 0x180c2cb803f0f5d 0x19ac48c89bb0bfe 0x1d243a3809b1452)) (q (w 0x12dc2e888850ea6 0x1ebe13d8259040e 0x33341f6831f1881 0x12a46118254863f) (w 0x1f0627181530caa 0x2fa2016c02d06d1 0x2782186c30d0702 0x152c3724369877e))) (q (q (w 0x1b960c98810877f 0x172409582e70911 0x1726214861a85cf 0x1202400c0bd15ad) (w 0xcf240fc5c71bc2 0x76a19ec0a1014e 0x138419541db8426 0x20f616582c9077e)) (q (w 0x210e16c83a7065d 0x2e5c3fa83f90ff9 0x20440828103100a 0x1fbe45d87ef0326) (w 0x3fc29884ed0a15 0x4160c98811020a 0x18fa0c9c30f07d9 0x142e2ee859719a6)))) (q (q (q (w 0x75648581d51821 0x1b92408c20713ed 0x1a0437248499b8a 0x212e6db8d968d03) (w 0x20a428c6431b99 0x14fc37240839c3a 0x21564bb86e48a7f 0x26ba42bc0c1129d)) (q (w 0x1704501489b854a 0x253e12b8d6c929b 0x33fa4bbc5c71905 0x13b40ce497f89ea) (w 0x13ce1de84f2833b 0x172233ac44b0ce9 0x190c6bf45c98b86 0x204e3278812935f))) (q (q (w 0x2f3a4f0c5c11851 0x340c71449f78c9e 0x290e2e58a8e9407 0x124a351c3050d45) (w 0x143c2ab44938896 0xee103803a8aaf 0x317252ac64f1a21 0x25fc4b54a5b8022)) (q (w 0x1436080850c92d7 0x67a4bfc4b5155d 0x2a4090419f82ce 0x6ce12b81b28243) (w 0x14421a9c4b506a5 0x12d471245118b8e 0x20625a808094bb 0x26ca142c9a90509)))))) (q (q (q (q (q (w 0x2df410549b3897e 0x22bc25e88e88417 0x1f4425887ce94cf 0x1f4425b87d694d7) (w 0x27364e688ee951f 0x366a211c2010845 0x1eb254bca97097a 0xefa552c7a5097a)) (q (w 0x6b44ff4aaf801a 0x1d4c335827917ea 0x283a0d6c7491232 0x177c61986fb084a) (w 0x109633886f90666 0x1f1a338c4211261 0x231a37cc2cb059a 0x11ba37dc8c5101e))) (q (q (w 0x21d446a41a5834a 0x21d65dc824c8f8f 0x5aa498c5df14bd 0x2fc384416b96fe) (w 0x136c4b04ab18176 0x742ac496188c6 0x27fc0b78585003e 0x117c103813d035e)) (q (w 0x2bfc0d0401d821e 0x2a5a00fc5b30426 0xdf44278429084e 0x14c4539864f0b1a) (w 0x205c1008dc3095a 0xe441c45858ad6 0x154e2a9848a909f 0xea088c1110871)))) (q (q (q (w 0x26ec489403b8e3e 0x244e3a987471452 0xfe44608bff115d 0x8541ba4a7387ea) (w 0x48c0c54a978172 0x2c8c29a87ee9573 0x2b3610086491122 0x133447f8bdf11b9)) (q (w 0x19413f4aef89a6 0x2bc61fa88d084ff 0x279456483250505 0xae44da82330b6a) (w 0x2bc44818b3101a2 0x15244744af98b96 0x12b4141889d0b16 0x16d443789e5053a))) (q (q (w 0x26d44d182330742 0x251c15c88ff1602 0x20e44818b310ca2 0xfd43ed879111a2) (w 0x172c46887db086a 0x37e44ad428382ea 0x2e2a57fc25913fe 0x2ec36f4b0b8c92)) (q (w 0x16d44d64b0d817e 0x4862c58ab50242 0x34465f86d304fd 0x1014357427f8152) (w 0xed40148bb300d6 0x2be446080fb15a2 0x9fc05480d10b96 0x28dc6a080d08d5f))))) (q (q (q (q (w 0x9fe13f86af0152 0x1e5c5988a731205 0xa0c4608ad1161a 0x9fe13f88d10152) (w 0x2a448880271aa9 0x168c5f842838b96 0x26b62d38d548d5f 0x328a490c29d1241)) (q (w 0x114a51bc4b108be 0x8dc11c826f020e 0x2ab42ed42398a3e 0x1cf457283870ae2) (w 0x15dc62385a31482 0x21fa229c4410c8e 0x54c6c7487f8516 0x1c44495820a9483))) (q (q (w 0x2112539c7010dfe 0x5a2065c3f50196 0xb4423b41698b9a 0x26e64dc85ce908b) (w 0x1b2e34d86cb1711 0x4e62a681390921 0x18da556cae518f9 0x169c2a94af98b46)) (q (w 0xcd42b088ee8aa7 0x15c450e863e91df 0x7e2d4801e961b 0x198e0d08a1d0cc5) (w 0xa9c50ecaf518ad 0x226c00f824e963f 0x226e0338ab8803f 0x5a442980cb108d)))) (q (q (q (w 0x8042718b0a8197 0xd661ac83ca82d3 0x132204c33f0811 0x2a2c4d8404d870a) (w 0x80414485c50786 0x211e3bd88be870b 0x2b14097893510f9 0x385c2d785b5117e)) (q (w 0x20fc4da8b310466 0xaf43dd88b30152 0x1fe43278289070a 0x215c11d412f82ea) (w 0x177c35447bb960a 0xd741bc8bbe90a7 0x2afc27a89590656 0x5aa545c2dd0b8e))) (q (q (w 0x5ae09b8a290d22 0x150252aca550c29 0x2ae62ad846309ae 0x32a585c8e30195) (w 0xa24065412f825e 0x2cde2f8863a9647 0x2d364568039113d 0xefa5a4c44b1691)) (q (w 0x2a845194b5797ee 0x2d7605f8bf69543 0x22c25b2c20d1a3d 0x1f225bac901185a) (w 0x22aa5bec7d7185a 0x38345024b7f9856 0x7a415e82910f66 0x4f400e8b8104de))))))) (q (q (q (q (q (q (w 0x236441a8e1911ca 0x35cc4aa84ad09ca 0x24ba272cc2d0bb6 0x2df43d9843b053a) (w 0x139432688ff119a 0x2dfc6168cab16ea 0x13965bf8c2d10d6 0xafc534827d0bfd)) (q (w 0xe5c14e843b0bbe 0x1dcc33e84210fca 0x9f648b876b1232 0x2dc43008a81169d) (w 0x23643fb845f0aaa 0x252462f8835095a 0x9f456f80b11a86 0x1db41c989190e3a))) (q (q (w 0x108448b87e50ed6 0x23343c68b7d0f66 0x23943bd88ff0bbe 0x139406585bf1526) (w 0x2dfc61688ed10d6 0x8ea13eccab16ea 0xad415c8c9b0192 0xc42272cad9041a)) (q (w 0x2cf42edc3290a4e 0x3341df858b05be 0xe3c06080bd0172 0x34a43b1870708b6) (w 0x23fc46684210876 0xc941e746018f66 0x16d404c85d901a2 0xa7c12780710b52)))) (q (q (q (w 0x24bc47682bf0522 0x1c1c22d83930c02 0x34a43b287630cee 0x10ec27280cb04f6) (w 0x1e345be87b30842 0x23fc6558b75119a 0x2dfc616827d0ef6 0x11e404f83be84fb)) (q (w 0x10262248408864b 0x286a23cc2d1101d 0x33a42c645d98b4a 0x9ec44246018b2a) (w 0x5040e481d69437 0x72614d81d30aaa 0x15540a08b5903ad 0x1eca0e9c29b03a6))) (q (q (w 0x32fc41a41d7925e 0x17443a489f10537 0x1b346a588d9141a 0xed45d383ed0602) (w 0x6040da89b68aab 0x9140838135006a 0x1d4c3a48a291456 0x330c50641b5840e)) (q (w 0x27c441a49b7895a 0x26dc2e88749036a 0xefc46c82df167a 0x32405d80bf1a96) (w 0x10842aa80ad019a 0x6d647f82590f66 0x6d44dbc3f51179 0x6d613e88fd1156))))) (q (q (q (q (w 0x105c2fc8df10795 0x6d413d87b28bf3 0x15b41df41b591fe 0xefa540cbf305fe) (w 0x2fc05d86cd0b0e 0x1c44407829a8b0f 0x283416885d10e92 0x23946a58a6f11b2)) (q (w 0x221214dc587174e 0x23645068a3713fa 0x96416882dd078a 0x27f604c88e50b86) (w 0x3824194837b17f1 0xc041f78b3b13fa 0x2e9c14d86cd00be 0x9642e18cf70b0e))) (q (q (w 0x289214dc039117a 0xa6c0da46cd8892 0x2334455827d11fa 0xa6e17e8326836b) (w 0x22f44fec3f51199 0x2b7e13e88fd146f 0x2d662e58c9314dd 0x6d45bac1750195)) (q (w 0x2dfe4c38d4a96fb 0x2de44a58b2f0465 0x1b345d942898512 0x8dc2da85871297) (w 0x15a45e488e48b0f 0x178434e86390666 0x71429585290bba 0x238c15886030bfe)))) (q (q (q (w 0x2dc42c3826f0572 0x1b9414488ff0842 0x1ecc466888f11da 0x1d1c4dd87491232) (w 0x236456a825b0ba2 0x23f406589870b96 0x2b45d388e48667 0x28fc1208243027a)) (q (w 0xccc480829d0876 0x1d4c3a38a291256 0x96c5bf8ad50ba2 0x2b7c3eb8b7d106a) (w 0x9f447e81b5119a 0xac44da41b59156 0x8ee10680c10476 0x9f447e89b70196))) (q (q (w 0xcce46681b510d6 0xfd445e80c10aa9 0x155647f827b0842 0x2a645e08215077d) (w 0x3041da8ba7196e 0x155401c88bd0b0f 0x9f447e8d8b0f66 0x23340da886b1156)) (q (w 0x2f041df43338666 0x3041da8203196e 0xccc47e8069146e 0x6d443588ab04fa) (w 0x14c0238328836b 0x31406183be808f 0xcce4998684818b 0x15122aac47f17e9)))))) (q (q (q (q (q (w 0xbfc60445e186c6 0x11fc507468589c2 0x223e13d85548d3b 0x294246cc1ff05a9) (w 0x14ec66448e589c2 0xa845dc82a51362 0x2f7445748ed866a 0x16a414882b1125e)) (q (w 0x56c56b82530b5e 0x1fd46af86dd1bee 0x24ce3e4843b0f4a 0x3044c3c91101a1) (w 0x29c2e18b4d076a 0x34b42d48a6e936f 0x21f414880c1049e 0x29c4db88af125e))) (q (q (w 0x56c69349b78876 0x26dc6af86dd1266 0x21f2499c7a50f92 0x18e42d685af186e) (w 0x12542ad837f0f82 0x24cc45882a70c92 0xac455b47c18fea 0x8344da893391c6)) (q (w 0x279c49788ae946f 0x80c4588291169a 0x2edc0358375049e 0x2400782150172) (w 0x1e9451b80cb0f82 0x22843fa81b504fa 0x30453e8af68013 0x170c5a689f7076a)))) (q (q (q (w 0x22c421d892f115e 0x1fd414882a7054a 0x1f063d287c91142 0x22bc3278a5b17b9) (w 0x17443a489191a52 0x26640af88171b16 0x16a410a86dd02ae 0x357c12782530b5e)) (q (w 0x1e943e487f5136e 0x2e3c5ec8cee82bf 0x21f41da87f58182 0x22843e0815f1162) (w 0x2c1428288d682bf 0x8341278aad1abe 0x28ec15c82b1056e 0x5d42e5883f136a))) (q (q (w 0x57c065897b041a 0x260da827d0012 0x57e57388e31369 0x32c2e580a919d9) (w 0x62c08f889882eb 0x80427d853f00d2 0x14fe10689b48a0b 0xedc3e0c26d0b21)) (q (w 0x1eec50189350bc2 0x8341258ae50dea 0x93447180b9017a 0xfd415b82b10ff2) (w 0x83429f82870572 0x6d40ba85050476 0x57a0bac0cb0012 0x1f020afc7fd041a))))) (q (q (q (q (w 0x238c1db85e115ca 0x24d469882b9056e 0x2c142e589b51406 0x2f405c85050e12) (w 0x5d43fe820d02be 0x57e0658009036a 0x23b2064c0c91765 0xa9c1d382d509c2)) (q (w 0x32c41f815e82eb 0xbc01983ce82bf 0xac1e7423b8262 0x8ec0e1807305be) (w 0xa844d88bb902ea 0x185415289c30b5a 0xae3278bb90a72 0x5d622883a51b31))) (q (q (w 0x57c10c85c30055 0x2902015c1b50012 0xac27d860100d2 0x245dc89b10a72) (w 0xa9415081b50c9e 0x2c00881168057 0x23dc0154117802a 0x22da015c2a5022e)) (q (w 0xe4459423b8072 0xb564c583328497 0xcce0da864f0056 0x33444c840b1679) (w 0x360c39f814d01b6 0x193c15e81ff1362 0x26c415e40db89c2 0xac19980db0bde)))) (q (q (q (w 0x36e0da80090c9e 0x16cc0f38d1d04a9 0x2ef42af81591b02 0x7e415e414d89c2) (w 0x7e4327814c82b3 0x22d45418b40829b 0x1d2438883f51052 0x362c11d824b0ba2)) (q (w 0x1944f64255998a 0x81410a864b0686 0x14dc304860f0b6e 0x33142328d8b04de) (w 0x273a199c0c107da 0x5d60ba824f080a 0x2bd40608a5b0666 0x7e43278255143a))) (q (q (w 0x5d2199c8f7029a 0x7e43278a1d0182 0xfd47048bbe82eb 0x16441d283a70642) (w 0x22d2282c24b0b1a 0x166c5eb45378072 0xfd446188290c4a 0x24ac28285470a6e)) (q (w 0x17443a987470cd6 0x14740ba824b13ce 0x240a68cc50666 0x7e4137802b0c9e) (w 0x362c0da80db11ee 0x16cc556414d82be 0x14c44f0839f0b1a 0x240a684ed0b82)))))))) (q (q (q (q (q (q (q (w 0xac327815f0432 0x36c47b81f90516 0x36c47b862d036a 0x2608b81b50012) (w 0xae32886470ae5 0xe2424182e30a85 0x36e26c84630b76 0x2cac23a80990bf1)) (q (w 0x124a08bc10f0e22 0x2a4a0a6c567060a 0x1dec43741758bb2 0x246462388711262) (w 0x324420b845b0e02 0x1b9405f80bb0df2 0xe6c2de8ab510c6 0x162c42e886b10c2))) (q (q (w 0x28437c4333876a 0x5fa1c4c3b517aa 0x2fdc1c48d2d014e 0xed42c585bd156a) (w 0x10ec62388708713 0x1b941c483330f86 0x217a199c8610b7a 0x2174430833307e6)) (q (w 0x26a424243338b16 0x105c4f8439f821e 0xfcc4554475873e 0x2d5a242c8cd0b16) (w 0x3041c44493818a 0x22f41c4c3330dca 0x56c4e04485890a 0x21fa249c4930a96)))) (q (q (q (w 0x24cc39d4505854e 0x26ac3c0453f841a 0x1e942108b2b0e02 0x1dec457851f021e) (w 0x16f462388b10866 0x152e51888a3113e 0x2ad4242838907e6 0x15ce28f89388abf)) (q (w 0x7c42b9877b1181 0x114c46187830f4e 0x152c1cd8a310abe 0x121455a83330712) (w 0x114c1f988b488a7 0xe242428ab50a96 0xfcc41444538b16 0x114c1c4858b104e))) (q (q (w 0x14fc19244538d9e 0x8342df86e51002 0x2ad422980cb064b 0x2802229c3330d9e) (w 0x14fe28f87111232 0xf822a5c77b11a1 0xa4412780ad062a 0x16d43e684431636)) (q (w 0x16741158099079e 0x11dc23782d10b3e 0x1d943af866b0e26 0x14fc5b786e90ed6) (w 0x191c46987a904f6 0x22cc0b988d10a3e 0x43c26383891662 0x231419280cb1056))))) (q (q (q (q (w 0x12142c588a10b7a 0x114c55a86cf0666 0xc14254417399b2 0x6fc2a243258aba) (w 0x81c08785588667 0x234c2c584f68713 0x11de32885d488a7 0x36c35181910055)) (q (w 0x12c23184d913de 0x19342de8477076a 0x2246488b31063a 0x207422988c3076a) (w 0x2464517402b8b16 0x32a06dc51f0e22 0x2b742c144538f2e 0x36c28f839b0e6a))) (q (q (w 0x331c4a3883b11a6 0x16f42e688df098a 0x105c168858b1162 0x2ad466c89010056) (w 0x3202015c5bd0bae 0x2fdc37040db8b7a 0xed405080a71106 0x234a015c02b02fe)) (q (w 0xac2c588b10836 0x106e5328c7e8057 0x32a23bc0bf077d 0x9ec3d4448595b2) (w 0x20ac70c87f10953 0x3440bf8a94898b 0x48405482830f2e 0x231459884c50196)))) (q (q (q (w 0x279426f84d9119a 0x152c3678173047a 0x11de23b8c0e82ff 0x32440508b5d0591) (w 0x3d61da80f501b6 0x19ac0b580b5010d 0x81c11e808f1452 0x2d640654087821e)) (q (w 0x11dc05d8c0e816b 0x131613d879488ef 0x1e543ba81f10ae5 0x1f5c3df87c90736) (w 0x1b3c0b9823d02ea 0x2794256817f19b2 0x1b9420b80f489b3 0x1e5c56840f599b2))) (q (q (w 0x32a26fcb310242 0x336436784df03ae 0x10ec07a8799053a 0x75e26c817302fe) (w 0xa7421d892f0f55 0x75c26f80cb0f9e 0x5cc55a86cf02fe 0x136613d87a483af)) (q (w 0x75e0eb8cab0055 0x1f6c14e8a7308b5 0x3d4655802b17b6 0x23fc1cd80cb021e) (w 0x20e413f88dd15de 0x336455a81d7115e 0x8f4047877b02ea 0x23e0bf86cf02e6)))))) (q (q (q (q (q (w 0x23042c583f3115d 0x3d6047817f0ef6 0xac3e48a071415 0x227c45185bd188e) (w 0x2ad4047817f02e6 0x5fa0bac58b04fa 0x75e07a817507e6 0x1b1c0038283018d)) (q (w 0x5cc11e81210152 0x214c3d340c7956a 0x32c1038e191506 0x1b3c0b981d7018e) (w 0xac1898ab5011e 0x3d40ba817f1956 0x224648831c8057 0x11ac29f408981b6))) (q (q (w 0x23e48c851f0d06 0x32a063c9a715d5 0x2b45b440db9936 0xc0c4d3832a81eb) (w 0x5ce0068dc68243 0x1184055831b1aa9 0x5c0098aae8157 0x2aac135893082eb)) (q (w 0xff43c6417f8bbe 0x5ce009817283af 0x5d2135c54f1865 0x373c18dc4270852) (w 0x289a1fec6e5029a 0x123409a8cf3038a 0x1d541a5858288c3 0x9e460285fc88d7)))) (q (q (q (w 0x122c5d1855289bf 0x144c0bf448b8b46 0x177c2a484af05f6 0x335c4968b6e82ff) (w 0x31ec08a86ca89ef 0x3224289897d0f3a 0x299438885490a3e 0x335c3b589190bbe)) (q (w 0x1d641ca842e822b 0x147c2578a5f1276 0xe562ef845f0a92 0x107422b85e50331) (w 0x117c66b8437072a 0x66628f85df095e 0x1dac48c8d290f55 0x6621cac43b19ae))) (q (q (w 0x1c0b641998a92 0x30c44fd894910b2 0x330416e84f10056 0x10be16f8858883b) (w 0x109c2e1808b0799 0x372c4c7408b8bda 0x664496893088af 0x115408a872e8333)) (q (w 0xc4c2c381991042 0x32ac4f2883b0a06 0x20c441185bd076a 0x20bc41684af1056) (w 0xf5461588350056 0x116448c8930822b 0x177c59f897d0ed6 0x311c41d875b0a92))))) (q (q (q (q (w 0x147c08a88290b7a 0xac417882d095e 0x45661588351056 0x24644bc8d290f35) (w 0x2cfc413876b083a 0x6663f0882907e6 0x2ecc2938405110d 0x32c4bc80fb08ab)) (q (w 0x189222cc3b50056 0x34a43ac892b18d2 0x66462f879b08b2 0x311c41d85490bbe) (w 0x17dc015882f0b76 0x45461588351056 0xe0c4fa41159696 0x33820ccc44b0c3a))) (q (q (w 0xf240bd84491bc2 0x115c49486111082 0x20a41da81991b96 0x190c2f580390b86) (w 0x115e08a88370fc2 0x22341ad83010ad9 0xb641da8bb30792 0xca405f8b6288b3)) (q (w 0xc5a281cc5909e6 0x116c32c814106da 0x2dc430180fd127e 0x24644dd8707007e) (w 0x1d243a387511452 0x174404d809d0ea6 0x20bc662845f110a 0x209c41182ed05fe)))) (q (q (q (w 0x81c210822107f2 0x2cf218bc82d04f6 0x2fc36b851386b6 0xc5c62c84f30a06) (w 0x2b4406584590b8e 0x2c941fc882705b2 0x20ec41c842d0892 0x1d4c51485f4862f)) (q (w 0x331431d85d10522 0x29bc6a580cb0b46 0x336c110888d15a2 0x19741da83eb015a) (w 0x31b466a840688b3 0xfe441345038b96 0x152a22cc4590a97 0x336c05d86d705be))) (q (q (w 0x20dc22c83b507d6 0xae46494459822a 0x336c22b8c6d0a06 0x152a281c459076a) (w 0x32c3d7882f05fe 0x45441b88230a06 0xfa422b88390842 0x11643248835076a)) (q (w 0x17444ee86028a07 0x20b461c827b0a3e 0x140c2e585c70196 0xc5c22c8649106a) (w 0x108408a88370442 0xc5e41d84571072 0x32c22cc2910be9 0x140e2d185cb0c7e))))))) (q (q (q (q (q (q (w 0x28a4281888d1765 0x2b41c185d10ea6 0x333430e881719b6 0xcfc64a844b16aa) (w 0x115c11083b5062e 0xc5e08a88371076 0x16b422bc5f11765 0x20dc18b8c548a07)) (q (w 0x104c6624317822a 0x154e11085d1102e 0x2bd218bc3170f35 0x22344264559854e) (w 0x304677837517b2 0x112c592455f876a 0x20842af8b1f0892 0x20a408a8c6a8abf))) (q (q (w 0xf3a2afc55f0adb 0x157a2b9c5a30b5a 0xc5e415883b062e 0x45441b8c551055) (w 0xfbc6048c528abf 0xe942af82f9060e 0x2dac662455f895a 0xcb402f86d717e6)) (q (w 0xe9408a88371812 0x113c2af8381095a 0x113e18b861f0abe 0x185c04a8e110195) (w 0x170c41489931042 0x213c2ee852f0012 0x187c48586291072 0x45441b85770626)))) (q (q (q (w 0x24ac3a9866b062e 0x24628455f8e8e 0x105c2af829d1042 0xc4c30f8115106e) (w 0xc5c415843b0aee 0x941a585e88b17 0x147422d846f08da 0x165c29785c314aa)) (q (w 0x18a459a88390bba 0x1f8441888231216 0xe941b585770626 0x24ac3a487110876) (w 0x17443a887070e8e 0xc5c4158221089e 0x3162012c115106e 0x9414e88210182))) (q (q (w 0x2dac41685d10b16 0x8841fa882905f2 0xc5c08a88371056 0x1b5a012c7bf089e) (w 0x2e9c05f80bb167a 0x20dc20b858b0aa6 0x2fc36b434b822a 0x2962227cba717e6)) (q (w 0x2f0459083451606 0x157c495829d1042 0x113c23285530e8e 0xc5c415843b167a) (w 0x45441b8413076a 0xcc45948a0e88db 0x331448c85c705ba 0x245c66f876b095a))))) (q (q (q (q (w 0x315c32e8821053a 0x11b46e5883914ea 0x20dc11083b50696 0x10ec012861f022a) (w 0x20ac2b683171056 0xd2e2708d18804b 0x352a012c0250f7d 0x1e64497882d12f2)) (q (w 0x15b42c38821053a 0x1e6c21087bf0876 0x20ac18b8025106a 0x20a4446809488db) (w 0x20dc2368839109e 0x51c4bc452f822a 0x206c1058c650aa2 0x2f04410829d16a2))) (q (q (w 0x10ec28b852f006e 0xed441888230f7e 0x1c4441c80951056 0x17443a3892b0e92) (w 0x213c4148413105a 0x9441a822108da 0x25608a8837062e 0x17c1838501180d)) (q (w 0x20a401282f9089e 0x45441b846d109e 0x1d1c492882e860f 0x10ec14e85d1089e) (w 0x20841e787bf05be 0x20d41108587111a 0xed42e18317004a 0x45441b884f1052)))) (q (q (q (w 0x88623688391056 0xb7418bc2f91a49 0x372c1108007060e 0x213c4148839012a) (w 0x25608a883708da 0x118c01780c50f25 0x352c5d382ff1baa 0x2542568c391096)) (q (w 0x20dc236884f1052 0x11ba012c025022a 0x1442017c5231a8a 0x45441b409585ba) (w 0xfbc02983e4822b 0x8860608c571112 0x201a11cc2390195 0x32a183c33f0892))) (q (q (w 0x24b469442118422 0x171c27c43e599ae 0x172c05582d28827 0xb4e01c88f48157) (w 0x2182227c64f0b11 0x96c459846d95ee 0x144605f8ba689f3 0x85a08cc1190195)) (q (w 0x8dc06542178432 0xa0614080ca846f 0x32a143c2870195 0x8cc06540a98152) (w 0x27e04f80ca8467 0x32a052c0a50195 0x1714065452f8b7e 0x157e2e580ca8aa7)))))) (q (q (q (q (q (w 0x32a08fc11f0195 0x864147420d841a 0x8be11780ca851f 0x32a107c20f0195) (w 0x4ac0654127824e 0x15b649b80ca8257 0x4c2096c2190259 0x86409941318432)) (q (w 0x8c611880ca8267 0x32a2c4c9450195 0x2bec065458b9292 0x16fe56480ca8b77) (w 0x32a2e2cad10195 0x2b8406545cb9476 0x176656580ca8bab 0x2c1a2f0cacf0195))) (q (q (w 0x1d0406545e58432 0x17be3bf80ca8bd3 0x32a2fccb870195 0x1b4c06546099346) (w 0x184649a80ca8c1f 0x32a316c7f30195 0x324c065464d9a06 0x1b1e68280ca8d07)) (q (w 0x32f2365c83f0195 0x2ffc06546cf8432 0x3ee07d80ca8da7 0x32a36bc9970195) (w 0x31bc06546e992be 0x1cfe57380ca8e77 0x22a23a0c21917f5 0x26d406547558432)))) (q (q (q (w 0x60e10c81828eb7 0x13aa3baca430195 0x2d6c06544eb8432 0x101e20380ca8eff) (w 0x32a3c0c7bd0195 0x8646be41cb8396 0x7460e880ca8f1b 0x26ca3c9c8190195)) (q (w 0xb9c06547978432 0x1e6610c887885cf 0x32a016c2190059 0x1abc065427f84fe) (w 0x1e764d680ca8d5f 0x32a141c2830195 0x139406547bb96ca 0xe161c280ca89cb))) (q (q (w 0x32a0b6c21902d9 0x86404a42898512 0x2ae05580ca812b 0x32e26881f117d9) (w 0x17d210ccab9116d 0xa6434d47bd853a 0x197c33980b70526 0x1bbc45a4005800a)) (q (w 0x135426488b71052 0x2de18987f9097a 0xffc1318b77192d 0x24642aa836f0afe) (w 0x2ce43a787390e92 0xd343a3892b1822 0x1092131c5df0ba2 0x11142238297053e))))) (q (q (q (q (w 0x2f9c3fb436f887e 0x102c06e43ff827a 0xaa415b81e6884b 0x111e2198d3683cf) (w 0x15fe17f8d171501 0x13a43028ac30c7d 0x16b41f78ca90ace 0x159e17f83e90b62)) (q (w 0x1816202835b0f45 0x19ce2108c4b1a51 0x1222377c3b516a9 0xf2c2d880a70f1a) (w 0x29c353478d8792 0x1d0c26288848d4f 0x28408182ca898b 0x19943a447bf967a))) (q (q (w 0xbdc5a747c18ba2 0x1afe35f8c6485ef 0x26ec120859f169d 0x1f863a987471452) (w 0x18fa0d2c1a90349 0x1d20d4c637056a 0x1784143836705ce 0x1941708233006a)) (q (w 0x28ac3a442e78256 0x9ec12e83678ba2 0x17c422486368bc3 0x81c12c82448c6f) (w 0x201e25b8b388fe7 0x1f8240cc06514e1 0x2dc45e47e1827a 0x190c28240b7899e)))) (q (q (q (w 0x20760768a048a0b 0x208609d80b10489 0x2076103881d0489 0xb6c29984ed0901) (w 0x208e42b85ba8a67 0x27920acc64902b1 0x2a445f81cb8396 0x20b61fc88b2904f)) (q (w 0x24c413882f913e 0x2a42e382370b6a 0x20bc1cc88be904f 0x2aa42034831904e) (w 0x1bd44fd80d100a2 0x193466082e70126 0x209c591883105ba 0x1fca413c7f90152))) (q (q (w 0x1d4c09e88319452 0x12b426d85d1116e 0x2b4414816d1c32 0x344545885f117e) (w 0xedc4fd8c4f18be 0x24c37a85b50b62 0x23020b6c7f91982 0x1dec46189e70ce6)) (q (w 0x1e9c3c1839d188e 0x227c2e388271166 0x20ee413816d106b 0x5b441d882f117d) (w 0x26e4381416d904e 0x13b4136832e8e07 0x31f424e88189077 0xa9c55e8ae506aa))))))))) (q (q (q (q (q (q (q (q (w 0x116c21689e70352 0x20ec45e83a10e06 0x20a46c58a950f06 0x21f465b806512a2) (w 0x16d42b986a7082e 0xba41e783b70b62 0x5b441388b30b8e 0x22fc62f883482db)) (q (w 0x1c7c691416d82da 0x2f521aac6b70cb6 0x7c444e449d8772 0x196e25d85490742) (w 0x22fa381c8471181 0xe7413e48359956 0x1e0c33983a11077 0x230c38188bf0f4e))) (q (q (w 0x1394459883513ce 0x20ec22d44e5917e 0x1e9c3c184211356 0x1dc438389e7117e) (w 0x1c0c272885f122e 0x1f2c45988351186 0x4f41aa894089cb 0x17ec10c88bc86ab)) (q (w 0x20a42e684d1097e 0x26467e87a68433 0x13843b3470389ca 0x22cc27287f906fe) (w 0x20a454185e08ecf 0x116a41ac4fb09da 0x4d41c784910c8a 0xccc677845f0b2a)))) (q (q (q (w 0x25dc42b8547116a 0x17c42068b3d0c72 0x10b46f2844d06ae 0x1d9c45b82a71166) (w 0x19242d087f902f6 0x17c446c8bbe8c8b 0x1684322873d1626 0x108444f815f106a)) (q (w 0xadc0bd88c1105a 0x22f445986490ff2 0x215a322c7a709ca 0x227c45a801f1136) (w 0x12fc05b84b11052 0x139415b8645095a 0xa9c3b382d5116e 0x7e3fc88bd0c92))) (q (q (w 0x89427381090009 0x2de12c8207110a 0x2ae409b8a8315fd 0x22e414882a90482) (w 0x81c414825b10ee 0x17744ef413790be 0x4dc07c86391182 0x28a433589191042)) (q (w 0x81c2e887530e92 0x217c414825b0c92 0x17642a040f98ab6 0x235c19981bd0322) (w 0x227c3fd84e10b1a 0x3e40978827105a 0x19243fc89c90ab6 0x1e9c45984e50f96))))) (q (q (q (q (w 0x904102875a81f3 0x1d4c51482bd0522 0x1fe438c84e50ba2 0x1394414825b0c92) (w 0x180c0e28ad2826f 0x4dc1378b0b0bfe 0x2dc45748bc90a8e 0x1d243a389191376)) (q (w 0x22d421085d112fe 0x22e409788271182 0x139412d88770ff2 0x1209bc829027a) (w 0x2bc57f8109021a 0x25043f988210532 0x17443a98a290cd6 0x22dc09e8137040e))) (q (q (w 0x1f2c43b88b901f2 0x20a412d87a71166 0x2efa07cc4e510be 0x276c31c8a770be2) (w 0x163c15481f90ac6 0x17ec10c84d5116e 0x20a407c84ad097e 0x3e627285cd0c92)) (q (w 0x6f40c5806910f9 0x138c53b8d390a8a 0x1fe42ad8acd1122 0x4de27282010c92) (w 0x28143f980af0009 0x60c23781350226 0x60e12c858d0a3a 0xfc0c184fb10f9)))) (q (q (q (w 0x19ac38889bb0762 0x1d4c3a487471452 0x22d4258845f0ba2 0x1f2c32488771172) (w 0x2dd412c82070402 0x1e9c09b88b709ca 0xb7470341839166 0x21f45df83570b8e)) (q (w 0x14d43f7863d1a26 0x13bc2c6859314ee 0x80445986490306 0x266c42c418389ca) (w 0xb740ce889700d2 0x80432484ef10fa 0x21f20cec13709ca 0x26ec0c68135112e))) (q (q (w 0x22d425885d10e8e 0x60c2a38561033a 0x2dd412c8137116e 0x7c42f88b301f2) (w 0xd200fc8bd09ca 0x3e609484890382 0xf82094ca2d1049 0xed441241378dda)) (q (w 0xca417e833d0596 0x1a0416e8cc113f6 0x1f6422181368307 0x149c01c88e7120a) (w 0x32dc12680ad026a 0x60c0da8bb902da 0x16d42d683130252 0x13c425683b5075a)))))) (q (q (q (q (q (w 0xbb419784db09da 0x3e468083810706 0xca417e833d0596 0x16c4660868113f6) (w 0x34209bc5c705ba 0xc44028816d8152 0xcbc26d83b5026e 0x1a044fd82dd0652)) (q (w 0xf0406841839982 0x136c1da831100a2 0x27ec16e8329065e 0x67666081370d02) (w 0x22141138a7b10dd 0x1e7c13d886e8383 0x4f405987f283f3 0x9ec3d6879b0f2a))) (q (q (w 0x8663358a290e06 0x23a409e8b170fe5 0x7e410c88c11072 0x28a404c82510382) (w 0x1d2448c87530cd6 0xed42da8d8b0ba2 0x21b45878cfa8383 0x180c3b2866b04a2)) (q (w 0x240c13d88cf0842 0x14f40e088370f6a 0x340401680990a3a 0x11c0288183033a) (w 0x136c09b81730622 0xcbc19484ad09e2 0x16d416e85c7157e 0x27ec1da83b70b62)))) (q (q (q (w 0x1de2016ccc10d02 0x15340f68375161e 0x19ac39c857d0b06 0x30bc3b28761120a) (w 0x4de47882bf0c06 0x1aa438d8597169d 0x21b458782070cca 0x19c20c1c42104f6)) (q (w 0x31f402587d90522 0x6440c1819d86ea 0x14742448107025a 0x23f413d8421026e) (w 0x240c46787b511ce 0x13c42768037106e 0x26405386cf059a 0x16c42da82dd0b8e))) (q (q (w 0x3304340802d071e 0x295a0c1c3b509ca 0x2c3c21a81c192c6 0x108413d87ed0fb2) (w 0x165c6a385e283db 0x81c33286a90e36 0x108413d886d161e 0x8640c8819c8433)) (q (w 0xbcc2448107025a 0x239c09b81830a3a 0x9ec21081ed09b6 0x240c46787b511fa) (w 0x25427884ed106e 0x16d415f82dd0b8e 0xed4272838f0b62 0xb3401b8d010132))))) (q (q (q (q (w 0xedc0168995167a 0x150a09bc6811982 0x256408e8bd306ba 0xb742e38cbb130a) (w 0x60e01683b70b62 0xde40064137826e 0xcac367835b033b 0x60c09b84ad012a)) (q (w 0x1a044fd83b705ba 0x265209bc02d1982 0x23020c1c02d076e 0x167c09c41ed95e2) (w 0x26ec36082270ef2 0x9ec3a987470cd6 0x23343d488c90b9e 0x8666c5882b118e))) (q (q (w 0x4342cf81390ed1 0x4e611682270212 0x1e9a0f5c1eb178d 0x19ac09c827b07ea) (w 0x17443a389bb0ea6 0x9ec2108664845b 0x1e6c11687b285e7 0x1ce40cb82f30f5a)) (q (w 0x8642e887490e9e 0xdc0f68d8b071e 0x26425684ed09b6 0x2cf46808095059a) (w 0xb41da82bf0306 0x25609b8cc10d02 0xcac1ae837902e5 0xb742e384f512b2)))) (q (q (q (w 0x1a044fd83b70b62 0x67209bc02d1982 0x16c419586cf129a 0xd743c685c88307) (w 0x16b42e381730636 0x1e3430d419d876e 0x152402541ed8b8e 0x1d3c39c85810c86)) (q (w 0x22f43c185d103e2 0xe46c5823b1052 0x21b414e8354845b 0x251c3f685490fb2) (w 0x150e47e85f701a2 0xb342a18c4f161d 0x28d42c045438b6a 0x24122a6c5490866))) (q (q (w 0x150c07c854d0252 0x23f4473878f03e2 0x8b42728837119e 0x16c42e38489076a) (w 0x16b40f683c1082e 0x1e3c0f8854c81f3 0x20dc46788fd11ce 0x18642e8412989ca)) (q (w 0x20a445e87830a92 0x4a401c8d8b0476 0x105c07c89f50096 0x16b42e3848903da) (w 0x1d2a07cc3b50b62 0x22f43c185d103e2 0x7b601c8d8b1052 0x4f4148824d10d9))))))) (q (q (q (q (q (q (w 0x15242238aa3026a 0x27d2116c92b0b6a 0x8b41e0c905128e 0x1e3c0f885830e66) (w 0x20dc46788fd11ce 0x3e428e81ed09ca 0x136c0ce837d06f6 0x60c25684f109da)) (q (w 0xed416e80950bee 0x1a04016838f13f6 0x25609b8cc1076e 0x105c2fb81290781) (w 0x265207cc38f132a 0x136c07c88270072 0xde41bd832b095a 0x10740b983a506fa))) (q (q (w 0x25432680a906b6 0xed44fd802d026e 0x330416e8681076e 0x2de42a488c2805b) (w 0x4e40f8826f0b02 0x20a445e87830a3a 0x149c01c823b03da 0xe3c1ad81970756)) (q (w 0x1d1c4dd87530cd6 0x362c2e8874f0e72 0x1e9c17988c0812b 0x86446840f99166) (w 0xc6c07c83f5026f 0xdc04a832905fa 0xafc6c585d10e92 0x337204ac05f0132)))) (q (q (q (w 0x10144ca413989b6 0xc5c1f783290636 0x60e02f80bf0602 0x2560c1884b0129) (w 0x25ac55f85270585 0x16fc04a819789ea 0x60c02f81390126 0x171c1c68cc1077e)) (q (w 0x25616e802d12ee 0x33041df8183032d 0xb44bb85c7071a 0x10d44b3419785ba) (w 0x1ed448187d905e6 0xde41d5419d919e 0x7b6016897706b6 0x7ac038826f16f1))) (q (q (w 0x1c1428e86770e72 0x10d422d8bfd0e16 0x24143ec81f111e2 0xdac293878f0252) (w 0x239c3da88370586 0x12b427888cf11fa 0xafc1c781ed0656 0x4e420b80930132)) (q (w 0x60c04a84e500be 0x171c1c68cc1077e 0x65c16e802d12ee 0x2c3c677890483d7) (w 0x1ed4481819d0ce6 0x353c46787d9086a 0x233c47e88370636 0x11c27882fd00a2))))) (q (q (q (q (w 0x65c0f5832f0652 0x17c0c1809509ca 0xb742df8cc1077e 0x24c04c85c7071a) (w 0x11e0168977082e 0xcbc193805f0595 0xcac03484ea812b 0x1a041658895059e)) (q (w 0xe3416e85bf1982 0x11c27685c7005a 0x2cc06f8cfa8307 0x21b45878207027a) (w 0x10d4339890519de 0x1ed413d88cf0fb2 0x13944738099106e 0x14c62f88971206))) (q (q (w 0xcac213830100a2 0x60c02f80130272 0xd6c1c780930b7e 0x13b404a83a512ee) (w 0x33042e3802d071a 0x146023868105ba 0x13b41958053112d 0x37e16e805f008e)) (q (w 0x22dc07c84bf1969 0x3e66c583f51052 0x23443d4827b0f81 0x37c6c580f91b6a) (w 0x4e419584270602 0x24c04c805f0026 0xe944bb835b082e 0x171c1c684ed012a)))) (q (q (q (w 0x14402386811982 0x14616e802d0b7e 0xcac21580690ea9 0x1441658343059e) (w 0x11c276809506b6 0xb42df8977071a 0xb742e386811982 0x4c1d2829a805b)) (q (w 0x11c1d381ce808f 0xee41db8172808f 0x17c42998aa680a3 0x8442db40938b56) (w 0x37e3248c12812b 0x83439d815710e9 0x3314016881681f3 0x5ce21d85168273))) (q (q (w 0x454012854b1055 0x1060208144804b 0x4562408b9f0905 0xf6502803d0be9) (w 0x18520a2ce170579 0x5d20c1cac51742 0xc4c04141978a7a 0x73e160866c833b)) (q (w 0x7ae30a8b470c2d 0xd5a0f6ca490bfd 0x190c2f5873d10a2 0x8b641087ca8433) (w 0x2504122809b016e 0x217c1038d9f027a 0x97443b88b90432 0x1a44514801f09a2)))))) (q (q (q (q (q (w 0x1e9c13787530cd6 0x2de3fc84a10476 0x86604c8d0110f9 0x4fc248854714d9) (w 0x22146ba859f10be 0x9bc43b88b9044e 0x8ec3d388f7038a 0x1d1c4dd87530cd6)) (q (w 0x9743fc84a10ba2 0x95209fc01f09a2 0x4fc494851d0432 0x1fe425085d1016e) (w 0x22cc321825d02ce 0x21f205bc01f09a2 0x866459813f805a 0x2a0c0b5822d15fd))) (q (q (w 0x59c43b88b90432 0x28a442f82070f4e 0x21442e887530cd6 0x2dc2e189430636) (w 0x7c268825d0aee 0x12b42a38b08816f 0x8ea10cc5950b22 0x2cf42f44227984a)) (q (w 0xd5c39e422d90fa 0x15b429382b90477 0x17e443e822d0eb6 0x8344118793014a) (w 0x3122116c4e50ff2 0x7c412d851f0cce 0x2dd414480251182 0x130c2bb855f0152)))) (q (q (q (w 0x217c2728827116a 0x7c4598783045a 0x2adc45b422d9186 0x105c5858bb90472) (w 0x2ac30485cb1182 0x22d43fc820d0d96 0x2ae054855f104e 0x82c057810b0221)) (q (w 0xa740b9881b1242 0x1c44495822d0876 0x1d4c3a487471452 0x2ac42f825b0ba2) (w 0x22d443b88b90f96 0x209c5ba85fb004a 0x278a055c4e50b9a 0x96c2e887471256))) (q (q (w 0x4bc42f88c31182 0x2ac45e815f003e 0xfe45ba80250bf6 0x22cc27288270b9a) (w 0x2ac41808c588157 0x2dd430786110592 0x42e1da85c50efe 0x1a7410c851f1199)) (q (w 0x18ec469829d0bbe 0x132420283a909f2 0x10ac29388cf11a2 0xac443088a1118a) (w 0x2c8c19987cd056e 0x1a0c06086af1662 0x1c696803308a6 0xed4054855f17aa))))) (q (q (q (q (w 0x3ec2e2835f082e 0x1b1a085c0ab0216 0x1a0c1648281084a 0x171407d855f0efe) (w 0x12462c41118152 0x2a405f80d1025f 0x42c5ba80248433 0x171410c811105d2)) (q (w 0x18b4144410b8156 0x2aec2e7422d8aa6 0x9b419442558a3e 0xa6e32384848513) (w 0x8da0c5c18b0049 0x18e2160c5531646 0x16cc11b42dd8d5e 0x79403f43178b4a))) (q (q (w 0x15602a83090956 0x1f2203fc2830221 0x86403f428387f2 0x245c3e8407f8156) (w 0xd7e1fc885c8613 0x2fc08886d30155 0x23941df43c18156 0xf040b6441d907a)) (q (w 0x3042dd407f80fe 0x101457b835e82db 0x157c07d83b51766 0x246450843c18bee) (w 0x101459b874908e2 0xac46588bb30ba2 0x1cbc22982e904de 0xed410c80b50222)))) (q (q (q (w 0x17dc2af80fb0b8a 0xf061e0802504b6 0xf020ebca3d03ad 0x42c055807f0152) (w 0x27c10882c080ff 0x2d610c80b4813f 0x9fc59183c18152 0x2dd4055807f0857)) (q (w 0x122648d89aa80ff 0x442248cbe5169d 0x30439f41118432 0x24ac3ec891710da) (w 0x1ed421085ff0eb2 0x177c40a826f1616 0x13ae3b589168433 0x42c05582190781))) (q (q (w 0x2f94123421980fe 0x2ac10c842a89e3 0x22b44c683ec8433 0x10ae44a80bf102a) (w 0x13d605d80bf1129 0x1d6449589170fb1 0x1fc10c89048a67 0x121422985c48433)) (q (w 0x44605582190222 0x220410ccc210c7d 0x1c17385d50b5e 0x1abc58c42e7814a) (w 0x1d7c3898c89020e 0xb9c46d851f0c06 0x2c8c13f826f014a 0x268447e88e71176)))))))) (q (q (q (q (q (q (w 0xb9e14d8287102a 0x13d41f585ad1631 0x205414388bb05ce 0x9fc14d87b50842) (w 0x369445642e79646 0x1ec1bb82ef05da 0x17fc3018597148a 0x1c0437f89191376)) (q (w 0x108415f83a11356 0xbbc2b188fc85df 0x151c0f081e50f1e 0x1340f341c5838a) (w 0x16b459d8bd9131a 0xcdc15c81c50c72 0x9fc585826f09ea 0xa1c45d87b51646))) (q (q (w 0x2d2421688e7102a 0x374363829b0fb2 0x13617384490502 0x9c032879d0325) (w 0x9e052800701a2 0x1c1425d81f11875 0x6041d089ab004a 0x151c2b181e111fa)) (q (w 0x64e21086af0c72 0x11942db863103cd 0x4ac118822f02c6 0x1e3c03e8193023e) (w 0xf8c06682b9056e 0x13400380a5004e 0x239c173842d0896 0x2c8c13f8b0b02da)))) (q (q (q (w 0x205414388bb0f6a 0x168c28140278536 0xa1c45d82b90c72 0x2c2c01385691646) (w 0x136052829b102a 0x2fdc15c85ad0c71 0x1b1c02684f5066e 0xa042248b4901ba)) (q (w 0x9c2b482871176 0x13614d88151616 0x15a402682b90c79 0xa1c45d8b0b004e) (w 0x444085829b102a 0x2ac1e0807f0156 0x168c2d78236804f 0x6840ee82bc809b))) (q (q (w 0x147c5e5407d9176 0x1c9c1d081f104fe 0x1ed43c7822d11b6 0x10d4107807d024e) (w 0x9446780270fb2 0x3fc026844116ea 0x26ac3c7407f8466 0x10845958701014b)) (q (w 0x1c9c4678027086a 0x236c28f8b75004a 0x8cc08387b50157 0xb404140dd8fb2) (w 0x1fc4a380dd0217 0x1d6c30f80270882 0x4f427887f680ff 0x3762a3855b11ce))))) (q (q (q (q (w 0x16441bd83570b11 0x236c01280dd0352 0x49c0de81190522 0x26c4059807d057a) (w 0x1f6447e886d0c92 0x3fc026802707aa 0x16d4102807f0466 0x1fe3ad820d041e)) (q (w 0x16446f2837b0751 0x311c03f40dd8352 0xffa03fc75b0b52 0x44643088c704b6) (w 0x90a08fc3f51189 0xfd403f412b84b6 0x151c2ad8111004e 0x26c415e8291040a))) (q (q (w 0x49c08c8025023e 0x134107864900fa 0x3fc03f875b041a 0x1dd2088c0270466) (w 0x16342c880dd0642 0x26c403e81bd0222 0x13401383d50c92 0x1d6c107823301fe)) (q (w 0x1c4442283d081bb 0x174412a8749082e 0x27f41fa886104b6 0x4640128c39023e) (w 0x1dd2088c107024e 0x32c02d88a10d7a 0x1e14083816704b6 0x32e08883f510c2)))) (q (q (q (w 0x16a42da820d01ba 0x8cc03f875b004e 0x9fc4fe8b75004a 0x3fc026807d0c86) (w 0x1d6c10780270466 0x9fa03ec0dd00fe 0x1f4093822d0222 0x16a411980ff004e)) (q (w 0x1fc3ad820d0b6a 0xe4013407d81ba 0x1a34078812880ff 0xbf406883a103e2) (w 0x2b6c02f81910f1e 0x2e7c35e8727082e 0x22b43ba802d079a 0x21b4219829d033a))) (q (q (w 0x1dec01288cf0fb2 0x154c18b83d516ea 0x1fc16085b5013e 0x17e4119807d0096) (w 0x23f204fc27f004e 0x9fc03f809f0ef6 0x23341f981b480ff 0x1d6c2da81ca813f)) (q (w 0x3c61f9802681bb 0x1f443d68c5f0f8d 0x44601588a510ca 0x35bc3e7813d0d75) (w 0x162c62f880b0976 0x3742978985004a 0x37601384330222 0x1ed4456802d0155)))))) (q (q (q (w 0x41c07880dd0fb2 0x2acc01240ab8466 0x91c0bf813d118a 0x1db451489190e3a) (w 0x231c10287730ed6 0x2cc221890d053a 0x21843e6802b01b6 0x2ac46788c90f52)) (q (w 0x27c0258027057e 0x1fc03e8233004e 0x36e106875a8157 0x16d406540ab8156) (w 0x157c5ba875b004a 0x36c04f80ab0466 0x9a03fc02700fe 0x1944242409f8106))) (q (q (w 0x29a204fc07f013e 0x1f943da878f072e 0x1af433e872f0346 0x1d6c3ba87730b6a) (w 0xa74059855f16ea 0x23c43ec886d153a 0xafc1fa89e7024a 0x30b406d802707aa)) (w 0x157 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,284377893859581741964303672503540174671538277199265798),(1,125908175003669),(2,17614015394803177156301048845757890564),(4,9372085500763611988040),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496796),(14,2576123542325499870564838168502313),(15,140202094755926),(16,419244492735331102007930362238493387800582),(17,886396201694690895436865437737),(18,1376296),(19,704564),(21,2040039),(22,1876169),(23,911231467481445198121057140781),(24,7181353014),(28,16979533911),(29,1052338497703708889209842769924),(30,93696215411453565665189895),(31,7261870192367526728186649626689543),(32,262464748901864310168371920935),(33,130868802688602808906743815),(35,8892375598501811748999),(37,17047003262),(38,138001326964788),(40,14161658060),(42,69823804902870147308519559),(56,386578382959305066761281567924922548912145),(62,140200350220340),(63,131954013012020),(64,8783169755489636329807197258555433),(65,16644636759),(66,262472003489930288054682533909),(67,71946615464798615456273562756710735901),(68,628948804001950398056052097186),(69,76472749431397802812129414),(70,8523427206779433664659),(71,126035977494082992298827836),(73,631425289133821359567631097952),(74,9224471039422762213428),(79,109963780456500),(81,8377635460247446709232008524611634),(82,106394622251642011513503836),(84,1220660),(85,628946385154042846135815249972),(90,118210117664820),(91,77078356016770753403199529),(98,1080982120351064196),(99,8560329705973928763527),(100,1135041261147406487),(109,12617965620),(111,1148555360107741359),(120,6510157876),(122,106693275069710118836174903),(123,1148557008570015906),(124,569509848799989663822848778292),(125,14765711412),(126,13208413748962578186278),(129,1335399),(130,139103590490275),(133,16644874327),(138,73753182904656193364574342),(139,8458074322377402419114149098725417),(144,8560329705973458960519),(146,139654150996065),(149,93696215411453015573733398),(150,774711505958502453),(151,118207567437959),(152,1026913085091250229),(153,1026915284114505781),(155,343044507361549711914196202274980458823686),(156,126455112474729),(159,125908443668577),(162,9445876983410950799533),(163,17614340000011127101951973209923690502),(164,402943173672859391873706630938115130556425),(166,1153061707843297487),(172,1148550408882847919),(174,819750800968704134),(175,824225259779063860),(176,1035923583082487942),(177,1035927981128999046),(178,1035927981531652230),(180,1148550411634475177),(181,1072087508158732360147104243748),(184,438261907473437279668800921608),(185,1720444883153936415),(186,131956026753228),(189,1148557009375174818),(190,309519165776233357734404456468),(193,5192923331761572853442764531343492),(197,1044931881580167208),(198,13208413752811003355174),(199,37480611392548597035008028),(203,9335133495515099644110),(204,9445881522746920943823),(207,37783396483985286678093865),(208,102266259734690),(210,13134550210374361554989),(211,732891937579010106412285345828),(212,140204511707358),(214,113945944534654265380479021),(215,89767428043307229095829545),(216,130870204740245898366582796),(217,255046176163273525740431646761),(218,16107044936),(221,140204712902839),(224,2535541389237231488941044300947476),(227,13577312602188096593959),(228,70622499146272974635121726990330511407),(230,124826276857168574034927678),(231,38387896287281850947977286),(232,13154541620),(233,8620969961438410917737639629439023),(234,1720444885033271343),(235,131954817900625),(236,9445818463007429484711),(237,860288146155643045),(245,633901773896676373164203671724),(246,114856955820322391270588437),(247,631419243840446821342454792354),(249,33853833920188962826453008),(252,1135007165749575733),(257,14429610120),(261,520010609877152226476819235011253307211807),(262,12282388532),(263,12550823988),(264,12013690932),(267,837769598262722613),(268,631424986385772037510161481862),(272,1035949974515802280),(275,113648362132222009615884344),(276,93091014604860055328464916),(281,103365100077108),(282,1884323),(284,4949348694679860699544089774489652),(285,77380661420835276292997303),(292,1085494519158989007),(293,139102583201888),(303,1153060607592603709),(305,21104030033901641661387213545088237624),(306,1032478867289171909012273487901),(307,633901773896676362166604251298),(309,2576175538829833561149505236582446),(310,1085487370991116421),(314,77380624486820780614983845),(318,16711024712),(319,16912449588),(320,12685107252),(321,109959283744798),(322,69288118900974379831655920396889563142),(323,12684992564),(324,72845824317529935047622789),(326,93695551301644764466978838),(327,1135011022429847605),(330,1720444884026351671),(351,67),(352,139100167503924),(353,131956228104398),(355,12986944727638283509791),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(361,68177841971287),(362,77380144821912175702892706),(363,14020088508101261893661),(366,77380661366775034978402356),(373,1026932878649892996),(377,126035128817723472588546068),(378,1040449725517078711),(379,487338517581237759051095552266591724183558),(381,108203030288100962368938063),(387,1148544363515273416),(388,115460901847496871576870967),(390,77078245336349749439611014),(391,1035941177416278150),(392,1035945575865442438),(397,139104328851662),(398,9371972932768462577796),(399,8597218684474540343433),(402,8892375605649576943782),(408,125909316911319),(409,1135037413527748797),(411,923326993851793540),(413,421971238626495623837783361260723659489286),(414,113810326331526),(416,7748766888976957276835357435682910),(417,986377388634980484),(418,14094442976435948740702),(419,119860593524899),(421,8892402627247341117606),(422,113945870734198511432958029),(423,69825431330871),(425,255046175978743030759926603796),(426,2576138397908276546015288344617001),(427,122610379309262),(428,120960306487444),(431,900819989153194038),(435,309521583664725542743728103460),(436,9003029042996780089491),(438,13208337187768711651407),(439,4237314471934693842528055072423750118110912543),(441,2150170653798176453410861072367660),(442,140200014921878),(447,9408924972660920082594),(450,1139543208755478580),(452,2109620692288900960890302295777300),(453,10000318560),(454,134154513096837),(458,4624703864185660634293361449541663),(460,2039997),(463,1032508487521463617753536962601),(465,2271892346101135253292025345753104),(472,93091014604860055328366597),(473,118209782268051),(479,131951194325124),(481,1139543212245262498),(485,14765555860),(489,138005085651092),(493,13577884560991651110985),(498,314474553079777631738687561757),(510,77380661434358721303863511),(512,14430052487),(513,129661795582611912733114394),(515,1135019269437947956),(516,9445881515601102069975),(521,8892371100950639263949),(525,4237311749177297981555786200275051154778791982),(526,69822882331462787459481686),(529,9445818459157528420521),(530,14832582811),(533,74961333861894898894962760),(535,70126184003803228830482565),(539,14093884496543895789647),(540,2150098843603716459575852614696964),(542,210023767433310),(547,1022576860013929463193937829926),(551,139104395952301),(554,623995532761325838564452794516),(555,9408974522703054258324),(556,11437841579752894668822),(560,345766766337638051008532878608395730739206),(562,15436906723),(565,61151708623732123861249260337978802217),(566,122060219875382),(568,1144024264971591777),(569,1085495067035377828),(570,1032479775533247770310637690921),(571,8855477608954727776388),(572,13134969046239419998249),(575,209465086115896),(580,14056927944257194131473),(581,77380661398322226495414472),(583,13208765033582005379170),(584,93997819861729392307134505),(585,594281042255989469686505963633),(586,1148550411634589886),(588,115460348697398782632910958),(589,8855513643798457016494),(590,9003038038646397755524),(592,1148557008704086178),(595,76775645059170552631640265),(596,68725919686709),(610,314474553374930038865783070740),(620,900788649783173173),(623,940927521757234823741596647469),(626,14362280022),(627,89464347826474012186419205),(629,15348263095205009743903),(632,13245041498340280549398),(633,14430027923),(634,1117010915222388856),(635,38388006967746293205286972),(636,8190899357064282710057),(642,1148557009576452269),(644,5030631864864080937448332884230327),(645,886442145340542829720847048774),(646,70126220901799928511668391),(648,127008023060615),(649,114912724066437),(650,9408924972109151125670),(651,1720444882952609823),(652,1720444882952609847),(653,11437733460926311882805),(659,16913244367),(662,1135041261147406469),(665,115159334475379869035012151),(667,1139536064412590180),(671,126035128889807458127020068),(672,71939646596776408078729384),(674,1135037413527748780),(681,16980549684),(682,38388007003777839204368440),(683,33854018585804027250196524),(684,140202162675895),(687,2007092),(691,9408879931166014693577),(693,1080990367828877417),(695,1139543212245450921),(696,1080995317645164718),(697,16845930644),(698,1144045712428351662),(703,8855477605105967636676),(706,1139537162984693865),(707,1080982121559285928),(708,14765670452),(711,1148550411634647238),(716,1720444882952806462),(720,77380661380308926490812592),(732,139102583545977),(738,14430011444),(740,1139548160517578940),(743,1693419987928547369),(745,140204713058509),(749,5111736739339339898792207077933190),(752,309521583664725538894430634013),(754,138551150108725),(759,73752887513523093794529332),(761,77380144848943670346965168),(762,11437526295343385714710),(764,139100503048244),(768,5192925804921273141655914646208686),(770,9150589484786903531640),(771,1391665617480417360),(773,299612925378680540035212025897),(776,115462210887732),(782,1148536116574019782),(784,9297839136966555172918),(791,1144032516678140054),(793,77078024029476705575362738),(795,1153061708313092311),(800,9408979020803647176866),(805,8043748802220925706402),(809,1153060609002791112),(810,1071984270166614182),(811,14093884498193834369086),(812,1787965337157812228),(813,314470925933356883127793164305),(814,127008492937417),(815,1823994134176776196),(816,1842008532686258180),(817,631423172849414610433667858594),(820,3514653),(821,3547445),(823,1769972931565568044),(825,38388006895683749955411997),(826,1153061706769506511),(827,3547421),(828,3383583),(829,3514655),(830,3547423),(831,1153061708313116883),(834,8892371093253386739845),(835,3252519),(836,252559716987521837668862312452),(837,9298280529317691228356),(838,819750800968704151),(839,3481897),(840,3547433),(841,911231467998003576728762228781),(842,314470925933343350887830331423),(843,1783483730447679532),(844,14942340130748496445506),(845,1819512527466643500),(847,126035018123768025208995866),(848,1878068121400131634),(849,8560329705974398599375),(851,15369732229),(852,309521885637763895933809229853),(856,118211593625623),(858,314470925933343354736255344681),(862,905331838540906661),(863,314473344153962524007675183160),(864,93089354384378223936118804),(865,9445881521099398504638),(866,3187015),(868,108202919607636519910301769),(870,140202431144086),(872,127008022913159),(873,118210989957172),(874,131406069620886),(875,8117513257766230212660),(876,14610298737421724516418),(877,1026900988382969956),(878,900800198816596040),(879,1134987379439861884),(880,1143994578694602878),(881,1148557009375387855),(882,1966243),(883,3383639),(884,896305396288897076),(885,3449175),(887,140202162643145),(890,963850593599782998),(891,819735405523927094),(892,7932829615108083712054),(893,107602884474849399105036329),(894,1035908187637710950),(899,3514721),(900,80273342496864),(902,1144046262788145343),(904,3416421),(906,3481957),(910,3449191),(911,3481959),(914,8855405520568055570473),(915,1117018059497611305),(916,37480832969660160073408558),(917,314474553374930038865850195999),(918,9408884439714182652111),(920,7932987261437885997188),(923,77077913371533560258347208),(924,3481969),(926,1153061709118423223),(928,596740298018057497146769309749),(929,314474553374930038865783070751),(930,7221300422609028972431230869250068),(934,14429905059),(939,1032473428561865710277509947433),(941,12617924660),(942,1026930674324283433),(955,37783433336941040001228877),(957,2072825),(958,8523364146487838040226),(959,1335348),(960,120960373522484),(965,139104395944136),(971,41209759582353600449017761263029493801),(972,70126110014145709307101237),(974,116009483796532),(976,124826276857168573564903465),(977,1117012568181407864),(983,20771641885506934479092479140827562013),(984,108202919607636518030991401),(989,12282265652),(990,93696437038094278304456726),(991,8117472725368711463015),(992,309521583664725542743728103444),(994,1085495064887869575),(1002,100615448461408),(1007,93091900048575593386975273),(1008,933438225492831272879184601129),(1009,77380661434356521475162295),(1011,255046175978743031858834210824),(1012,887309742778802308),(1013,169882667515960),(1014,1116993323036344440),(1015,140200551743609),(1016,37783101282014371540017193),(1017,11437526291494960676886),(1018,9408875423717761024183),(1021,9408924972109419585698),(1023,1035953266741813289),(1024,127005875388551),(1025,2576106208444534829790038315163670),(1027,314474553374970580061743726648),(1028,4665501443022380666878840074731654),(1029,38388006967746293205286953),(1030,38388007003766291043885087),(1031,13134545706772720951337),(1032,314473645684224953690861387807),(1033,9335137994714801209506),(1036,127556839325829),(1037,113945944395045975534002214),(1038,93693817303197135623413787),(1039,8707908163813708087502),(1040,93693817303195486557298695),(1046,117655865049161),(1047,117661166936150),(1048,15975425333627510374422),(1049,69825431593047),(1057,1085495067304075400),(1060,127558852305022),(1062,13758783636),(1064,140204712779959),(1065,314474552489270128005286756381),(1066,15570641059),(1067,100615448461398),(1068,70126184003803232857030790),(1069,633901773896676373164203933900),(1075,968374535534575763),(1076,1103494072315191428),(1086,117661166936161),(1089,1144032512986611838),(1090,4464580473187998277652),(1093,9408663734191759048854),(1095,314474553374948058761917800477),(1096,77380661380311127124476073),(1098,1116972980930379896),(1099,132504641413286),(1100,70125113953013925757911172),(1102,314470926191642825358326612016),(1117,140200551743650),(1125,76171182117838041390874757),(1131,633901471333153050184327233708),(1132,9445818460806594502829),(1138,1085494517279514710),(1143,633902378433359641576700772559),(1145,1148522920622260386),(1149,633901773675207329297907171490),(1156,117659958976566),(1157,1720444885033271358),(1159,73752887693690172526362772),(1160,134154512572549),(1161,933438225492831269580582469654),(1162,3383607),(1163,14093884498192760234015),(1164,3416445),(1166,14899929286),(1167,1697910392141611088),(1168,945879886450947027661186392086),(1169,1153060608667254932),(1171,93694961032856553415680031),(1172,1153061709319864540),(1173,3383679),(1175,38388006895683748747452445),(1182,140204713017564),(1183,13208364209916567396422),(1184,11437445230550093045801),(1185,1148557009576755388),(1187,141295700902008),(1189,77078319258442280174010516),(1191,3984960646211910934569),(1193,36572293687334791633207316),(1194,140754200109225),(1195,76473561187226685007274180),(1197,11363739315200122454036),(1198,1044962118283944007),(1200,1040457422434017446),(1202,111225344864159682825822285),(1204,1040449725517078678),(1206,8117391640234386587780),(1207,1035953266741813344),(1208,3121511),(1209,8117513260517559533700),(1210,37783101282012172315336733),(1216,1148555360108077278),(1217,1585389670891225168),(1218,136905573867689),(1219,1098993767866859653),(1220,262470492037476332793191841836),(1221,1153054008510218409),(1222,7933005284632488460420),(1224,100617260548159),(1226,138553297944785),(1230,104465886789779),(1231,487303126885849985666127053347903408390188),(1232,1148550411030200482),(1234,1044947826982305928),(1236,3416373),(1237,12987016787982040137745),(1239,9408979022454189777058),(1240,132503634845858),(1245,3383655),(1246,389300641935207681905832873525591345864708),(1247,17047478477),(1248,116010759012502),(1250,1139548161054703836),(1251,9408979025751919280290),(1252,1148550411634221218),(1253,1144045712428294318),(1254,633901471333153050184327495877),(1256,1080989268317249641),(1257,85838345315539249942134796),(1258,2150128559605231334346751075393563),(1259,13909340484717530357830),(1260,1085478022457639048),(1266,2040040),(1267,139652338819167),(1268,314474552489409743442361442333),(1269,124828970144865824771997751),(1273,2271904730338006202848682145497134),(1274,1153061709319880926),(1275,9335151512112028041378),(1276,1116961435118477405),(1277,950370033166598281),(1278,131949516423255),(1279,11363464596172743024676),(1282,11437260579666835972134),(1284,732891939054749636707565772838),(1286,1080990369707925609),(1289,314474552489270129104798400543),(1290,9445818463007429746864),(1291,8855464076159572877366),(1292,16712106225),(1293,37783396443427600794361876),(1294,122060220645559),(1295,140750106255527),(1296,631425591254555267487008948396),(1297,8855464086055177527368),(1298,122060489285782),(1299,76775645027646455489609894),(1300,3547447),(1301,126035128795207673676472356),(1305,14093884496544566927454),(1308,314470321470415540720478142508),(1310,109958746873937),(1311,1720444882952634419),(1315,14765072517),(1317,1044961022799282309),(1318,1080933737073991735),(1319,38388006873161902185701407),(1321,732891031327367257607480066056),(1322,5192923331761572853469155495108770),(1325,1139514621855711367),(1326,8783169831047500055721520677691433),(1327,14020088513050473963612),(1328,14899929238),(1329,314474552489270129104999727135),(1331,9298194951023394496617),(1332,389300641935232441916208542080267184160785),(1333,1035953266741813278),(1335,134154848600212),(1338,139652943814862),(1339,9445818464106941358256),(1340,1071983720276877513),(1343,8781695141205171814550),(1346,1607853794636169276),(1347,1121506819946389668),(1348,1135026966690889852),(1350,7342628397935618048132),(1351,1080990362527146014),(1352,1135017065582436433),(1354,117659959222405),(1355,17114259603),(1357,77380661420845722727334094),(1359,38387564200851427920691238),(1360,945894393560867997995703713862),(1362,1035937873579024412),(1363,119860593524832),(1368,118207634505824),(1369,16711983273),(1372,77077913371533558110601384),(1374,140200014921894),(1376,1035937873579024425),(1379,1693419987324559413),(1382,77077913371533557238087801),(1389,1139547059999326328),(1393,1153061709118161007),(1396,13208364209916567396390),(1398,141304357847136),(1401,118210252169394),(1402,118211661512887),(1403,14899929271),(1404,1153061708783010014),(1406,549710364806472495737670254724),(1407,51177732271744540592822693277680771078),(1408,1135039055814598697),(1413,103915527094324),(1414,5172608729671458850694393765396642),(1415,1116992766971650089),(1416,1720444885033402430),(1418,1080973869852729385),(1422,5192923331761572848966106965835986),(1425,16980090932),(1427,36573843236356081890598931),(1429,126035128867289459990429732),(1430,1080990362527146012),(1432,2097401),(1433,1153061709319626942),(1434,1720444883154198590),(1436,38388007003778938716012600),(1438,14765596805),(1439,14093884498193632993367),(1440,13134568225872583925796),(1441,1153060605445120093),(1442,134702926586022),(1444,9408956492909435781240),(1447,108202698242201285109932073),(1448,14093884489946423025695),(1449,7674777890300112208007),(1454,127008023134343),(1455,140204712902846),(1456,13134550211474074664996),(1459,968383328137314332),(1460,106692389477358200485765142),(1462,208924121587772),(1463,14020097521898996146236),(1464,1711436584052023325),(1465,1044949476249239685),(1466,1384500),(1468,1148557009576886460),(1469,9408979022454189424813),(1472,38387195256937462955900969),(1479,1035946125218472070),(1482,1010191111469124477347149619227),(1483,9408924972110828986569),(1484,1071984270166999175),(1485,13135104156977221902372),(1487,108312969494662),(1490,118209782366374),(1491,127008023060630),(1492,8892235975917911220360),(1494,118203875909655),(1496,138553297944773),(1497,1135041261147406484),(1500,105015642783906),(1501,118210789040294),(1504,968389382095954055),(1505,77078171670978891011383416),(1506,15827729787694709129230),(1508,13208332683068297371689),(1510,886432171444096440866301599782),(1513,9150670547930928717944),(1514,9003038044147445563524),(1515,93091014622876103306788905),(1516,118211594215559),(1517,1144052852139499615),(1522,2941239),(1526,36573843218337834285170696),(1529,127008023060627),(1531,1040449725516660871),(1534,279807093712985205293581991984),(1536,1040453574143320214),(1540,1044949476249747589),(1542,107599010140683813456879657),(1543,8523395679379461947524),(1544,1720444885033402462),(1550,140202431144134),(1551,9408924972110828871878),(1552,1076486768202145926),(1557,2040049),(1558,16712081609),(1561,309519165997544756919495245870),(1562,9445872513900143747292),(1570,15975150612950527803412),(1571,17114800372),(1579,122060220809399),(1580,14430027926),(1585,8486470663288422318214),(1586,14093884491596093440062),(1594,9150634525732254580777),(1600,134155184300228),(1605,13208765042928458195045),(1607,134155184259205),(1610,1148544913002610895),(1612,1044931881915957383),(1614,8892375605650314879142),(1616,9445881516150320775343),(1618,10067443845),(1619,1085494518957596873),(1620,9408884439714182586569),(1621,2089209),(1622,118210252169382),(1627,13490110597),(1638,118211594543254),(1640,9371950412022553395350),(1642,134154513129620),(1643,14093884498193834369118),(1645,122060220809351),(1647,38388007003775639510040632),(1649,14899929223),(1650,232751467802138580158089740310),(1653,1116958684795887703),(1655,140200014823574),(1656,16711753897),(1658,138003609215111),(1659,139102650998985),(1661,11363464596172743024660),(1662,93091900341310668878880788),(1670,226507516346424),(1673,1153061706366836926),(1680,8560329696078257004680),(1683,141299526451350),(1684,14020097521897922011165),(1686,13221675141),(1687,118209782030471),(1691,124826276857169123925016614),(1694,13208337187768711503919),(1695,12618469214426065682454),(1699,108203030288100962167349295),(1700,127005875388591),(1703,1116958685869645905),(1705,1035927981732978822),(1707,2576145827664243249198766473297964),(1709,77380661150593457308581999),(1715,1022593786340566717746348089438),(1716,1116992771199787031),(1717,9335169516062693638264),(1723,124827752659750363341840478),(1724,1080995317645164711),(1728,9445818460256972906672),(1730,9150666049822886010953),(1732,1026913082138239072),(1733,92367097372725),(1734,16376365203),(1736,1080989263015518304),(1738,139103053660256),(1741,981897982156275784),(1743,11363739317949035880468),(1745,1085495618804056136),(1747,124824800887933254664364063),(1748,9003056068993060839629),(1753,108202698242201286250643479),(1757,124807321936022),(1761,1035953272043544681),(1767,9408979022453518598306),(1771,9335183041156771029112),(1773,1099008615971963085),(1775,77380661434360919051714680),(1776,125908712800453),(1778,14967029965),(1787,1040432130780577942),(1788,262463237855265752723526688774),(1789,93091014622876103441031209),(1790,6247232240250835160568904196268059),(1791,74961924117189355776180264),(1796,16980336836),(1798,93997782959210404992327709),(1799,77380144857966263838302384),(1802,116011228913830),(1804,92362802389045),(1806,13422764119),(1809,1098999269451415648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x941028a290255 0x18a45ba875b0ee6 0x177c221829d0166 0x234c3e68861119e) (w 0x9c11980db0156 0x1f403f809f185a 0x225c30881828157 0x16d410782af143e)) (q (w 0xe142fc82c1057a 0x2ac13f85530c9e 0x8cc07f804d013e 0xea2026c07f00fa) (w 0x29dc2c98d13005a 0x2c2c45d856311ae 0x1f60268b23050e 0x1fe08188491009))) (q (q (w 0xa0403f89b100f9 0x162203ec61f009a 0x344c1ab844d081a 0x151423d82dc80ff) (w 0x32846f2807f0b22 0xf5458588bb0ac6 0x1345918287004e 0x13414089b100fa)) (q (w 0x1af43ce407d8efe 0x1fe2af83cb079a 0x20c047802d1189 0x218412d85cf0e92) (w 0x9bc4fe84d107ea 0x2cc40128b2304fe 0x9c026807d16ea 0x2ae08588da813f)))) (q (q (q (w 0x1c0448c86030a3e 0x23f421084351356 0x233c3da87d90f1e 0x9bc0138b31013e) (w 0x13403e8b2304fe 0x27e20b807e80fb 0x9a065c02d1141 0x27c04140db87ea)) (q (w 0x21843e68b75149e 0xa1c13780db11a6 0x13403e8b2304fe 0xb446d409f804e) (w 0x1ed44f4890481bb 0x27c3ec88cf10da 0x2c8c13f826f004e 0xae4598807d009a))) (q (q (w 0x147c462407d809a 0x231420b8238813f 0x2334041802d00fe 0xa1c01380db118e) (w 0x2c2c6a48b750abe 0x173403e820d0efe 0x36e0268b2304fe 0x36c2bb83f702bd)) (q (w 0x13206dc07d004e 0x149c40441038732 0x1af420385ef01f2 0xf54456802d00fe) (w 0x2dd42af8b23004e 0x35241438bb90f76 0x834026877f1616 0x3c408180db00fa))))) (q (q (q (q (w 0x2a406d8103119e 0x13602e8024804f 0x176334881d01d1 0x234a03ec43b0ce5) (w 0x2acc3e7407f8c8e 0x2e3c5ec8d2681b7 0x222078c3b50182 0x1c1c559845b082e)) (q (w 0x2d4434a8771004a 0x22bc1cd80f110de 0x23fc2a48235004e 0x23a44838b310ca2) (w 0xed43ed8cab17b6 0x226015877b11a2 0x942c3869510dd 0x1f6c5ed808919e2))) (q (q (w 0x2cc4483865111fe 0x1dec47488d11956 0x1f6a044c02b004e 0x33c401380250d2a) (w 0x23fc1f988af0866 0x23a42e684e50ca2 0x311c48388d10056 0x94a07cc0890b7a)) (q (w 0x160414887331aee 0x1e4458083a10cb6 0x176a081c8ff0a92 0xb7c03283b7132a) (w 0x2f43108b3d071a 0x261401281030172 0x237425780f910de 0x23fc1f988af005a)))) (q (q (q (w 0x10cc01588e90ca2 0x13942de8c47120e 0x2cc446885cd0112 0x22c41f988d28113) (w 0x40e58e861281f3 0x222085c9ab0f11 0xe5406d40898ef6 0x22428f80271566)) (q (w 0x2acc04f80888223 0xe6c3d4409f8222 0x9ec3d284b90afa 0x2243ac87330bfa) (w 0x322c1f44111804e 0x10cc27280db076a 0x10b44dd85cd0f9a 0x27c088892b19ae))) (q (q (w 0x2242ef854919e2 0xa7423684e481b7 0x10b406d843b0886 0x444495865719ae) (w 0x177c2e68cf1013e 0x218204fc5490112 0x139206dc02b0442 0x335c21680db1066)) (q (w 0x36e04f80890b9a 0x4d41f080ad1a4d 0xbc436484970b3a 0x2314598802d1142) (w 0x12ec2a4883310c2 0x30343b6871d0dd6 0x1dac04f80250e22 0x36e013808901b6)))))) (q (q (q (q (q (w 0x2184078c58701e1 0xac06d84e50bae 0x27c2bb85bd0b9a 0x24640f68cfa81b7) (w 0xf7c66b41119352 0x1c6c3b582450f62 0x4f425d85490d66 0x38641a783548233)) (q (w 0x12ec2a4802701b6 0x1e5206dc09f004a 0x386453189191a52 0x22404f8025027a) (w 0x316208fc02701b6 0x1ec427280ad05da 0x1acc38d8119048a 0x81c70c813d023e))) (q (q (w 0x152404485cd004e 0x46604f80250976 0x10b421d82210f85 0x175c01580f0823f) (w 0x2464694879f0b7a 0x9c08f8cd70ed6 0x27c2bb80890056 0x2172078c11901b6)) (q (w 0x1eaa08cc863005a 0x34a43d2811f805a 0xfcc3b5880b1232 0x3c42728b3f0866) (w 0x152404f802501b6 0x27e04485cd004e 0xe6c0448673004d 0xac04f88c7114a)))) (q (q (q (w 0x36e04f802b0f5a 0x10b42198af709c9 0x14fc380810a81e3 0x43c3d6827b0842) (w 0xb427e88d5004a 0x12b446380f101b6 0x9c2e6802b13ca 0xc2206dc09f0112)) (q (w 0x9c69487591256 0xac06d88650112 0x27c01587ad013e 0x27e015809f118e) (w 0x9c3d981d70ce5 0xc4c61587d70876 0x36e044809f04fa 0x42e43081b31189))) (q (q (w 0x27c06d8c2b1199 0x27c50c8900813f 0x1fa06dc5bd188e 0x49e04f8b3107e6) (w 0x311c04f802d1162 0x108430141298b7a 0x1fc3dc812b84f6 0x2a1c15d895482bf)) (q (w 0x27c02581271162 0x2cc2093c5bd188e 0x4a446f851f02be 0x311c04480270ec2) (w 0x4a606d809f0b7a 0x303446f802d01f1 0x23ac0138089004a 0x16f4623802b013e))))) (q (q (q (q (w 0x49c094871501b6 0xc7c488888281b7 0x386417940f9876a 0x108422d81810e02) (w 0x10b415d809903ae 0x3445ec898d0f72 0x220c3708c5914c2 0x12c0448235004e)) (q (w 0x175c03f8651076a 0x27c4f280f90406 0x139401585bd188e 0x323a03fc5cd01b6) (w 0x17dc053838d08aa 0x36c27283b50112 0x22601585bd0b9a 0x1fc5ec8d2710e1))) (q (q (w 0x80c04488830dc2 0x175c1da89e501f2 0x311c04f80db09ca 0x1fe01585cd0b7a) (w 0x21c44698bc108e1 0x2182044c07f120a 0x2634436809f86be 0x2f6462c8cef01b7)) (q (w 0x8d437c80bf00fe 0x49e29a859081f3 0x1e92094c3f9115d 0x4a4497815f87f2) (w 0x4dc08e818082db 0x272c093856b02da 0x2ee415282b304ce 0x27c69382530522)))) (q (q (q (w 0xdc11a8027057e 0x240a01bc0d10132 0x94c33982a504ce 0x1e3c467839d1a4e) (w 0xdc3da842b10da 0xea420783c905d6 0x26fc4c6845114ea 0x2f6462c8ccd085a)) (q (w 0x22403f802719b6 0x8d437c80bf01f2 0x1d3437c40378406 0x2a3406d40898dee) (w 0x2d7401b85a918b2 0x1fc0448011017e 0x131423840378406 0x57a07cc12901b7))) (q (q (w 0x9c094888504f6 0x234450d87a8824f 0x4de0138dc3024e 0x60408386070455) (w 0x943cc84ff0402 0x9ec210839d0366 0x1e3c46788db1206 0x4dc3da88e70856)) (q (w 0x316421682ed131a 0x170c2e38cdb17b2 0xdc103820300fe 0x2645ae8011004e) (w 0x262a09bc0bf01a2 0x6540dc82170c66 0x192410087410302 0x6cc012879909fe))))))) (q (q (q (q (q (q (w 0x8f4013846511b6 0x5b603f88ad11ce 0x267a0bfc6490845 0x2dc42ff80d70b2e) (w 0x24644dd80e905ae 0x1c2c38086ff0cee 0x60e21089ab0972 0x1a94356891500b9)) (q (w 0x9470c813d19f6 0x18140c188fd02fe 0xd240b68de10792 0x19cc48286cd1692) (w 0x9c15f827b0842 0x4dc06880990406 0x2d7447387d90f6a 0x233c456839d006e))) (q (q (w 0x10b405f807f0f1e 0x176029838105da 0x7a40c0847d1931 0x152425c8025113a) (w 0xa743c588fd0d6a 0xce422482eb120a 0x22b41ce87d9004e 0x10b403f878f119e)) (q (w 0x190c1b0892882db 0xf240b684510026 0x14c02e890315b6 0x239c09b80370702) (w 0x295202ec07f16ba 0x17462c416d8c9e 0x61c012405d817e 0x2fc02e83ea82ff)))) (q (q (q (w 0x4e43e2856a80bb 0x286c4684139895a 0x61e1fc88a48307 0x107c2b781d708b5) (w 0x250459a8a39004a 0x9c15f829d16a2 0x72428c818f0a32 0xa0c2388027040e)) (q (w 0x1c1c4ad843d0356 0x28a433589bb1256 0x1d4c3a387510e9e 0x9c12c88850ba2) (w 0x3e406d82eb030e 0x10b40138b5d137e 0xd8449e812681b7 0x36c366844b0026))) (q (q (w 0x2645ae80370272 0xf2402e80bf01a2 0x36e5ec8cdb026e 0x9c06880990305) (w 0x231c45084bd0f52 0x24a207ccb5d017e 0x190c5538d951bb6 0x3342093c6cd0896)) (q (w 0x1afc466864f0ca6 0x3e409388d3053a 0x231c45087cd097a 0x9c12c80bf16ba) (w 0x247c2e840f9885a 0x333453a418383ae 0x13645484187817e 0x1d44383845b07f2))))) (q (q (q (q (w 0x10a412c88850ba2 0x112c5ec80130272 0x36c20b8405030e 0x2645ae842d01f2) (w 0x17409b80bf01a2 0x17666d8027006e 0x316206dc9d90049 0x4405f805d131a)) (q (w 0x1ca4504405d8406 0x1fcc706801881f3 0x9409e8c59015a 0xb24165832b09f6) (w 0xefc20e82350dfa 0xb4101805d0db6 0x107200cc3d5004e 0x2ea209bc3d517e6))) (q (q (w 0x4e61df82c90596 0x1cdc4e483790b25 0x135c324858f0ab6 0x135c53b8aa6830f) (w 0xd6c1ac418f8492 0x1fbc0c9c53b0b22 0xe2c48785a30c72 0x53455383b516ba)) (q (w 0x63c01588cf0626 0x19243fe89c90c6e 0x16ac4c0414d8ab6 0x2a9c0c7c44b0e5a) (w 0x22440b484e306ba 0x192431b87fd1392 0x1a3425541698ab6 0xaa415385ab07e2)))) (q (q (q (w 0xc1424a89810cfe 0x676324855b0896 0x2a9c3fd814d1141 0x156c0b48637033a) (w 0x233a0a6c7fd0c92 0x534459802b07ee 0x15040878b9a82d3 0x1c4423980251b12)) (q (w 0x6f401385f50d66 0x2284270858d0a3a 0x19242ad846702d2 0x1fbc14887fd1392) (w 0x2cc154802b119e 0x21840a688b30f9a 0x2b3455c4169854e 0xaa41538169118a))) (q (q (w 0x5a601588cf0ffa 0x135c0c38ca90125 0x16ac2d1814d0ffa 0x19242ad81690c72) (w 0x164419982bc8127 0x1ff44e4833506f6 0x156c0b484950496 0x233c049814d0c92)) (q (w 0x17c424a844d0056 0x19242ad81690c72 0x25844504093829a 0x12dc2678d91118e) (w 0x2694553414d919a 0x16c420689fb194e 0xbda0b4c4e10ffa 0x192a0c3c45f1792)))))) (q (q (q (q (q (w 0xc041da8cf70116 0x2cc5e286b88117 0x70a0cec435124e 0x375c30b41ab83fe) (w 0x5245f641c395b6 0x12e426788e68293 0x72601c885e838b 0x72e224844b02e9)) (q (w 0x8a209cc0690271 0xf3c10380990fd6 0x1bd46c585c30df2 0x132c16482cd0072) (w 0x255a0ebc0250db6 0x138c42a41dd8b82 0xfe436e41e5846a 0x23940f6c89503cf))) (q (q (w 0xb241df823500fe 0xfd4384420d8e12 0x83403f8895041f 0x7960f28024841b) (w 0x8d403f84e103d9 0xd1a0f6c709077e 0x22542dc83251c12 0x8341df823500fe)) (q (w 0x32042dc41018202 0x1fc08088950852 0x1b7c10685c303da 0x75c09c81e68203) (w 0x225436f87090202 0x79a09cc02700fe 0x1fc44a813903ba 0x83416783bf0e12)))) (q (q (q (w 0x13ec01241398dbe 0x40600a810083af 0x204a0eec37b0c09 0x12bc17d4105820a) (w 0x7b619a841283cf 0x159a110c2571bf5 0xaa40ac422d8896 0x37e15480de82b3)) (q (w 0x6b2117c5eb138d 0x1b9423b41ad84b2 0x8ce0158dfe8463 0x21211ac02b0a11) (w 0x143c4f94085858a 0x8e612b8388846f 0x20212ac55104d5 0x12d400e408184ae))) (q (q (w 0x99e0628492803b 0x40a135c5c307f9 0x148423541038b86 0x1615f800484fb) (w 0x9208bc11708e9 0x7f401241fb83f6 0x46e08d802483fb 0x920fac1f50049)) (q (w 0x13bc01242018402 0xa0626e802484ff 0x92141c4e30049 0x7dc012428789d2) (w 0x1a6034802483ef 0x92031c0630049 0x52c012406180c2 0x53e0a780248297))))) (q (q (q (q (w 0x920aac1550049 0x474012415382a6 0x48e0918024823b 0x92033c0670049) (w 0x5e4012417782ee 0x5460a8802482f3 0x920c0c1810049 0x61401241898312)) (q (w 0x58e0b38162804b 0x5820aec16702b9 0x59c096416182ce 0x4c60b38130825b) (w 0x14020c2c1670a0d 0x59c035429b82ce 0x59e1fc870880d7 0xb436e42af8dba))) (q (q (w 0x4b2160c3f90573 0x4b62438481037a 0xcaa162c2010311 0x75c19542c980d2) (w 0xcac15742d780d2 0x5e410682cb02ee 0x1a2c44a417781fe 0x4e42fb820d02ee)) (q (w 0x3fc1a18337059a 0x4e615382d481ff 0x79416582d7055d 0x29d20bbc20d077e) (w 0xf2c32e8b97194e 0x8a452e80990dfa 0x1d1c33587111376 0x1b6c2e887530e92)))) (q (q (q (w 0xefc0b386dd005a 0x5dc12e82cf041a 0x59e37a8089040e 0x132c26a82b90db5) (w 0x9c107817702ce 0x59c03f889482cf 0x7960a9825282cf 0x83603183b302cd)) (q (w 0x5fc126811b1771 0xabe0a88166841f 0x7de0fe81f70341 0x7f63b887211541) (w 0x10ba15cc391058d 0x75c19642c7800e 0x54c55e42cb80d2 0xb3e2a48806859b))) (q (q (w 0x6c13984390d11 0xf405782310002 0x19ac48c85f5140a 0x1d240d685511452) (w 0x2ce421684450ea6 0x21cc2bb872b0ba2 0x229410385df114e 0x612c829d059e)) (q (w 0x366c465808d02cd 0x10fc48c841b0692 0xc1450288110d66 0x12945cc84a3026a) (w 0x151c2a8854f0af2 0x229c43985770dca 0x12b414e88af0bbe 0x9cc01041ad88c6)))))))) (q (q (q (q (q (q (q (w 0xf426f80af08c2 0x19ac48c85f5140a 0x2c443b9876b1452 0x27442618463035a) (w 0x229400084ad162a 0x81c12c829d059e 0x229c43985770c3e 0x32b2000c8af0bbe)) (q (w 0x118c51384a503c6 0x2c544e8802182a6 0x21742bb861f095a 0x85408a41ad8002) (w 0x2d74127849f0b52 0xa4457a8cad07da 0x28a08ac0c108c6 0x95434c83ad0412))) (q (q (w 0x153c216843f07d6 0x30408a8b1119be 0x1554451851d0a4a 0x2464453887316de) (w 0x17443a3892b0e92 0x217445781ad09b2 0x111461940a38002 0xa5c4958cd7087e)) (q (w 0xb3c3a38263053e 0x15ac45285d10a92 0x229c43985770146 0x2f6463140a3915e) (w 0x456060825315ea 0x1dac48c8d291141 0x152408a82911622 0x6b642e87a5114a)))) (q (q (q (w 0x8340f1c11b0301 0xecc0fd830b02ce 0x6b40a98df71776 0x2174051825d0182) (w 0x1b9444f88af0002 0x18c65240018aee 0x99c0d6c0c10147 0x21842bb81530766)) (q (w 0x8261fc825904ba 0xa742fa86b10e55 0xfe41da886111a2 0x8242e887531452) (w 0x95670e8001099e 0x261a08bc51f022d 0x16a410a8089014e 0xed411e8291049e))) (q (q (w 0x242c46840898182 0x1b4457b842d0112 0x17443a3892b07f2 0x412a84cf0412) (w 0xc41b740899c3a 0xb3c66b834d053a 0x24ac3a489190a92 0x231c2ef85d10e8e)) (q (w 0xc626782bf07f2 0x10b42cb848f07dd 0x17d435f8627015a 0x26ec3a98a29053a) (w 0x15242e887471256 0x10b41768aa08413 0x21bc0608af718b2 0x24ac01888e90412))))) (q (q (q (q (w 0x133c2e887471376 0x13402e40318002 0xed45c781ad04ab 0x96412e8861059f) (w 0x41fc80890062 0x41fc88b31c3a 0x387441740019c3a 0xdc697838a8063)) (q (w 0x33346ca8c8f079a 0xed42e188610182 0xa7405685f48113 0xe2c1e68d95199a) (w 0x231c3a98b5d1452 0x22412c82090ba2 0x228426785c3076a 0x59a16ac0310002))) (q (q (w 0x323c1e682dd8142 0x2b466682e78636 0x1d4c5ae8a290bea 0xa7410485d1114a) (w 0xed42e1857704b2 0x28469782c085df 0x323c1e6803705d6 0x33346cd831b1c12)) (q (w 0x217457b80c1137e 0xb061da85c307f2 0x2d7423186a305cd 0xbbc256858513a2) (w 0xfe42e183b50582 0x42bb861f05aa 0xdf460440018062 0x55409b82ff094e)))) (q (q (q (w 0x53403488c714f2 0x12b426884b71b22 0x30240b3414d8aee 0x118c253837d018e) (w 0x31e17f8a7909b6 0xb061bd8d2d0afd 0x2b406087bd10c1 0x245412c8d0c85ab)) (q (w 0xb9e06082d510c2 0x187c466814d174e 0x53c2d289f685d7 0x132c2a3834b0946) (w 0x177c46882e70c56 0x29d414e87730c52 0x23144308a29085a 0xb8406082d507d2))) (q (q (w 0x9b4195862f0776 0x187c3428065074a 0xbac27082ff0ffa 0x25a40b48c0e84db) (w 0x2fcc175826d1562 0x31620b4c7fd05fe 0x17343cb426d9562 0x16dc1e3886685c3)) (q (w 0x854325840f0822 0xfac3848c5908ca 0xb7c16c87310efa 0xbae1da8bc10ffa) (w 0x1bec09e88310e2d 0x45c3a442ef918e 0x97404985d1119a 0x1d242e742f18996)))))) (q (q (q (q (q (w 0x45e265825d022e 0xecc12782ad02c1 0x17c0b38bf3042a 0x304068806500d2) (w 0x4f448985d0855b 0x231c43084bf04b6 0xbb417f80ad0182 0x174217bcc1d0d9a)) (q (w 0x4f448942fb8fc2 0xbb405688610b9e 0x18746668c5709f2 0x231c1838aa70896) (w 0x228426788b3076a 0xc5e03f88ce8613 0x192c553844b07dd 0x2d3a190c6cd0ffa))) (q (q (w 0x24544dd824507ba 0x1a9c5584245827a 0x3dc11781271b2a 0x49e1da85c70ffa) (w 0x37845a7845d0259 0x2ac43528ccd1376 0x2ecc04c80a719fa 0xed4183812711a2)) (q (w 0x1fc46780831166 0x42c2e3848d0f52 0x42e11e84c10626 0xe2c2e381271765) (w 0x316405680bf05de 0x233c08582ed062a 0x20c4598307076a 0x42e189848d00fe)))) (q (q (q (w 0xed408587f510c1 0x123403f80831166 0x6646ca410b8626 0x23442e186431286) (w 0xbbe1da826f04f6 0x1b32135c64304d5 0x29bc5d982e91562 0x23440cf88c50b8e)) (q (w 0xbbc04988cd04d6 0xed45ae838b0f52 0xbbc08588c7064b 0x1fc46780831166) (w 0x233a085c7a90626 0x2342195c02b064a 0x233c195824b05e2 0xae01688c50056))) (q (q (w 0xe9c0238311064d 0x33ba195caa705b2 0x5843f388610fd2 0xcb4168856300ae) (w 0x1ff419389cd1812 0xc9e32488c7118a 0x2184102889906e9 0x1c5c335808717ae)) (q (w 0xb4416f83230df6 0x231c25a88c90ffa 0x17d2191c02d118a 0x2b414888611c1a) (w 0x1c2404b863b0e7a 0x1942d4840b080a 0xc8c42c83cf0796 0x43c1c58311064e))))) (q (q (q (q (w 0xedc324825d04f6 0x45c466832b0be2 0x231446888c71166 0x9143524323805a) (w 0x12d422f82070442 0x151c38d818c848b 0x101431c8135073e 0x17c44c873d19de)) (q (w 0xcac2f88323000e 0x97413d84b50ffa 0xa9c08b88cd0c92 0xb446288d1118e) (w 0xc8c68988ee8647 0x19241228861054e 0x231412e8117119a 0xac46388b3005a))) (q (q (w 0x234413d810b1142 0x1fc467824b0f52 0x21840b885948647 0x21341e5837506c6) (w 0xe2c176805707ce 0x11c193832f1342 0x233432483a711b2 0x33dc16c88d1022e)) (q (w 0xc8c37782f7154e 0x231c03f88cf04ba 0xb4462810f0056 0xae3fe810b1142) (w 0x208435289bb030d 0x11e10382211c1a 0x30418f8cb7006d 0x1bc4362804710c2)))) (q (q (q (w 0x119c63a831307f6 0xf5412e85cd095a 0x1f02023c8c7076a 0x33346f083c9082e) (w 0x2ecc04c80a71562 0x231401685c7060e 0x97401584ad008e 0x1f343d482ef076a)) (q (w 0x388a023c32511a2 0xed464a8b5d1b2a 0x1b8c0c240578b86 0xc0463a410b8dde) (w 0x2ac43668c591bc2 0xf341e48c8f0716 0x170c02b810b1b2a 0x173401583b5008e))) (q (q (w 0x16bc571818c808f 0xa9c6778375026a 0x2cf41cf871b0faa 0x42e01688c504ba) (w 0x16bc2f880c906e9 0x8ea064c5a30b5a 0x218408580c90a4e 0xbc44638aed048a)) (q (w 0xb413d88c5033e 0x22cc1258e1d11a2 0x12b43d4825d008e 0xae01383170056) (w 0x2162023c55905e9 0x13c0bc80b9173e 0x16a45a28375059a 0xb1a085c2a700d2))))))) (q (q (q (q (q (q (w 0x16d470a82cd02f2 0x5c61538069071a 0x2f605e815119dd 0xe2c0b380b901a1) (w 0x21840858171017a 0x14fc3a485d104b2 0x23140348027020e 0x2344466802d1b22)) (q (w 0x42e03f88cf0496 0x2e43a48ac710c1 0x5c605080d1011e 0x174404c808f0e91) (w 0x18fa0bcc259110a 0x64419783290936 0xd941ab80750756 0xb7c01a80c90a4e))) (q (q (w 0x2f41c58167167a 0x5c40bc8861054e 0x1a44668d910216 0x233c12588d104f6) (w 0x231401387a900fe 0x2f945024035805a 0x151c4308ae904b2 0xaf42c68291054e)) (q (w 0x4cc09a81b9037a 0x25bc16381890316 0x192410081d7118e 0x1a446280350126) (w 0x9c4598083005a 0xd603f88cf0056 0x59446c80bf0641 0x233c15387ef0552)))) (q (q (q (w 0x1d6324809300fe 0x2bcc4d2830102c9 0xa3c2248269154e 0x5ec0dc85e51342) (w 0x6240c58075057a 0x1ff403481d70b42 0x19241008093004e 0x42e5ec816480eb)) (q (w 0xc540dc8d5b127d 0x1aac4dd871516c2 0x9fc4ff88c50d4a 0x42c0c08189020e) (w 0x1ff415e817b0bca 0x231c25e82010c92 0x9641da87a905de 0x1d445082cf10c2))) (q (q (w 0x9c04980350056 0x1c220b8c07f119e 0x42c0c0811b00ba 0x80c0b887ef0552) (w 0x1d416783b50402 0xd4015807f119e 0x2ac463141718126 0xed40b88063009a)) (q (w 0xd4015809300ea 0x21840bc88c480eb 0x15c16685c711a2 0x2a9c187884d19aa) (w 0x13cc66682ef0716 0x59c26786cd077a 0x18c02688a11562 0x9c01587a900d2))))) (q (q (q (q (w 0x233401a807f119e 0x48c525409380ea 0x5e2091c28108c6 0x218409188c51b22) (w 0x34438488d10182 0xbbc1c5820300ae 0x9c3d48b5d119a 0xd403f88cf0056)) (q (w 0xd41da809300ea 0x49c6ca810280af 0xed42f586430332 0x21840d68036824f) (w 0xc4624171876a 0x5c43d78179110a 0xbbc1da812711a2 0x24c02b88c7096e))) (q (q (w 0x233c01a8075119a 0x21ec015802700fe 0x265419440038f52 0x26ec2858a5e8057) (w 0x12dc3a487471232 0x87410d817c806b 0x1d61748a6e80af 0x73c3b583d70d41)) (q (w 0x24e22f85df19ae 0xc46980010f99 0x233403f88cf004e 0x231c13d84f68003) (w 0xbd446887a9085a 0x234c430808915ee 0xed446680270006 0x226000802d118a)))) (q (q (q (w 0x74c34982950cdd 0x1f32093c7390a92 0x49c463816982d2 0x1d3c51487111256) (w 0x17443a987490e8e 0x1bcc0448259040e 0x232401683fb118a 0xc4c46983d5004e)) (q (w 0x233c4668001029a 0x2f32000c00300fe 0xd0424c842d026a 0x2262a489bb1256) (w 0xe9c29d82b50b21 0x2ee4325857503fe 0x30450e8a25054a 0xf2a093c2f905fe))) (q (q (w 0xc0401682eb0f7e 0xbe453a82ff118e 0x1ff40018001024e 0x172093c0c118b2) (w 0x5361da80071a5e 0xf341e58a4710d1 0xe2c06889bf14ea 0xed457b8ccd029a)) (q (w 0x49e00180c1024e 0x2bf44df8a7512e5 0xed400187fd1562 0xb9c1f541718716) (w 0x18c52384d514ea 0x9c00188d302e2 0x1fc46788a1076a 0xb9c66641718f9a)))))) (q (q (q (q (q (w 0xc469806309aa 0x1fc46783b5004e 0x6145588ccc830b 0x22843e683b502e2) (w 0x231426485d082e3 0x9c12c82e9030b 0x80c0b3807f119e 0xf2c2e18526830f)) (q (w 0x49c4308187079e 0xb5448a8747076a 0xe2c3e6802701a2 0xc469807f119e) (w 0x6162e38184830f 0x23442ef827b0221 0x61c0c283cd1b2a 0x1ea435989150e8e))) (q (q (w 0x1f340b880d105aa 0x218412c800311a6 0xe2c1da8027024e 0x5c603f88cf1142) (w 0x383a0c2c2d50f99 0xf0c6718451070e 0xed412a41878a62 0xa74305818d800e)) (q (w 0x2d7446384bd0f9a 0x234c45083b502e2 0x49c43082590006 0x5c603f88cf004e) (w 0x5c4180800704d9 0xc0b488d2835b 0x5c403f88cf004e 0x73e100818a82d3)))) (q (q (q (w 0x6210dc81902e1 0x234c14e82e100d2 0x9c09388610006 0x231c0b8807f119e) (w 0xfbc21683bd02d2 0x6b410d87091562 0x139c01d41ad8f9a 0xa744a089530d6e)) (q (w 0x231408781af0f9a 0x12b40eb84ed027a 0x964000800311a6 0x233c013812710c2) (w 0x5a4463817100fe 0x6be24889408077 0x4d41208be501f9 0x117c0d782010312))) (q (q (w 0x9c10382590962 0x86e25f82fa81fb 0x407e80cb1189 0x1fc467812710c2) (w 0x5a446381710626 0x601d81ad05da 0x964000821b00d1 0x233c013812710c2)) (q (w 0x5a4463817100fe 0xd3c01d81ad05da 0xc469812710c2 0x1d2425484748003) (w 0x974265803b8ba2 0x92c468802700d2 0x22cc70e802d118a 0x32e03f88cf0002))))) (q (q (q (q (w 0xc469880d0f99 0x22cc12588d1004e 0x3f603f88cf0002 0x36444b781530589) (w 0x49e46284ad0996 0x4cc0d08213041d 0x6240bf81fb03ea 0x98a0b4c28702a6)) (q (w 0x13dc2a4821f00ae 0x34202bc0930a3e 0xb1444c81510716 0x15c46681d7058e) (w 0x1ff443d8169118e 0x92c46880271192 0x234c3e68443118a 0x3f443081270006))) (q (q (w 0x22cc70e802d0196 0x15e03f88cf0002 0x49c02b825d0075 0x231406580fd10c2) (w 0x92c70e802d11a2 0x1fc46780011166 0x54c4e04001804e 0x7da01dc0c105ea)) (q (w 0x15e5d281890426 0x2ba2049cbf3018d 0xed463140c789e2 0x116022812e8197) (w 0x58207ec1530419 0x30c1d9824f03be 0x354c0bf40c3842a 0x76c0c441278316)))) (q (q (q (w 0x682097c25304a2 0x23cc10982530296 0x1ac068414b9116 0xb12035c1670172) (w 0xa0c0c4417182a2 0x18c0f1417f82a6 0x854331816703f6 0x54c2d485b30b6a)) (q (w 0xc320d6c2cd017a 0x16cc0f784a5050e 0x6440cd85690b5e 0x6b416680bd02a6) (w 0x34f41b941ad854e 0x28e4313893f1822 0x11ba0edc5df08be 0x2a140efc52b0226))) (q (q (w 0x17ca0f1c2790a56 0x1640f941ef86f2 0x26c21c8a0902de 0x5ac13b827115fe) (w 0x1a44110810f0452 0x166103866b0762 0x40600580110201 0x2684012c11b0049)) (q (w 0x1ffc6e1820100ce 0x804012416f895a 0x9603381d71342 0x1d4c3a389bb0101) (w 0x1840eb817080cf 0xfb44c681288103 0x1c0078101017e 0x1a4407c4101876a))))))))) (q (q (q (q (q (q (q (q (w 0x6bc39182930532 0x2a241768349169e 0x4f422f86cd07da 0x38343db40f9929e) (w 0x4f407c80ad0fe6 0x3e63ed86ef076a 0x37c31c855b02c1 0x32b406083750b5e)) (q (w 0x19d42c940df854e 0x17940ac41718ac2 0x516145814482b3 0xed4034838d0031) (w 0xa0c0a78c9c835f 0x11240cb8928829f 0x65e07b822f0636 0x34009801702cd))) (q (q (w 0x2c0088166801b 0xa744a0400b802a 0x23a443787db0023 0x18c0b34013920e) (w 0x6f40c54015809a 0x46c1574017836e 0xf6c453404d825e 0x33d461083e880c7)) (q (w 0x4be31d863d0b5a 0x7ce0a5804d0315 0x1962106c0bb02cd 0x262436c8271164e) (w 0x84e28f812a841f 0x1a454b80c103e5 0x8b44d2817483e7 0xbfc1438069183a)))) (q (q (q (w 0x540fb817e8437 0x29fc12680b90556 0x156c14181530caa 0x18dc0c7800c8173) (w 0xa0c53b855b0c92 0x63e10086490ab6 0xa9c0a98cad0359 0x7de005837e835b)) (q (w 0x2bfa0d6c00b0359 0x1d4c335820702d6 0x256a10ec25b0ba2 0x2bc002810d09ce) (w 0x1a444a0828d027a 0x81c12d88210cd6 0x15a40ae40059452 0x258426d84630242))) (q (q (w 0x21ba086c2db14f2 0x81c3ef4121854e 0x37c57a8bc082bb 0x2d210fc649054e) (w 0x2d607d80a90c1a 0xed448e8cdb0431 0x367c13785c88433 0x33541e4809906c2)) (q (w 0x1162117c5c30852 0xfac10c823b815a 0x17ac1da822f0396 0x4bc11d83ea845f) (w 0x29c2b9412f876a 0x336c54d80bb02ee 0x5d416c83b514c2 0xfa20bbc6ef0812))))) (q (q (q (q (w 0xed467b81cb0116 0x184194408b8dca 0x7444ca898d077e 0x1b941da86d30f02) (w 0x2632030c17505b2 0x1a465b83ed0406 0x320bac3b50182 0x1b8c32081cb884e)) (q (w 0xc1c5d841d18ba6 0x66207dc5c501f6 0x8ee1da886f0c86 0x86610c85a31765) (w 0xcf405685f50522 0xcfc1da818d07d6 0x1fbc58642418016 0x92e00581fb03ea))) (q (q (w 0x16dc1f88091042d 0x27d423282a30706 0x3dc2e1864316be 0x24600583b50bd6) (w 0xb450b812b0f3d 0x17c4232809481ef 0x1b4c030802d131a 0x8bc12040618abe)) (q (w 0x17443a98a290cd6 0xfe45c7885d04b2 0x336c1f4830f0ad6 0x27d204ac003076a) (w 0xc3c1c180fb016a 0x2541da83e919b6 0x9644eb85d0812b 0x2d643788e911ba)))) (q (q (q (w 0x46407b8971127d 0xb405a831310ca 0xd43d540f78116 0x1d24515827b16ce) (w 0x2d407b82590ba2 0x15c40f08181020e 0x168c15a81a90a8e 0x59c59e838d082e)) (q (w 0x5dc01680690176 0xfa41768cdb07d6 0x6d4000808b076a 0x254377824b0626) (w 0x2bdc04a802d141a 0x254377808b00c2 0xd600583b507d2 0x8c464a831b191d))) (q (q (w 0x1e92030c5c3076a 0x1d2451189190256 0x96411885d10246 0x41fc88af10ba) (w 0x25601a826b0cba 0x2544e881230461 0x9c57b80350cba 0x1d4c514812e806b)) (q (w 0x19241af82590ba2 0x2ec4c64095806a 0x29841f4810b004a 0x26840008191012a) (w 0x63c0058035076a 0xda45d94025806a 0x263437486d70422 0x1b4c66d83e908ca)))))) (q (q (q (q (q (w 0x157c0e883b5005a 0xd40e880fb0016 0xd40c7800b004a 0x4741988482804b) (w 0x12b46e185c70a6a 0x25600580351342 0x336c085816f0419 0x64404a802d14c2)) (q (w 0x9401a83b51342 0x2bdc01a818f0016 0x8ec14688e8804b 0x28a41f580ad0122) (w 0x58c39285d10ea6 0x2474187802504ba 0x86201ac3b519b6 0xfac05d8167014e))) (q (q (w 0x2461da8cdb060e 0x24414885f506bd 0x1d4c51483eb015a 0x336c0b187250ba2) (w 0x17dc012825d076a 0xc244664035806a 0xf541878335006a 0xed466d891d004a)) (q (w 0xa6c161832e806b 0xb459e82df00ca 0x2ec0b380350dde 0xed42e683eb19b6) (w 0x171c03a4035804a 0x45c1fc88a280eb 0x2441fc88aa8123 0x29c03a80610252)))) (q (q (q (w 0xd432e80250462 0x233408b88d08123 0x29c03a8091118a 0xd401280610462) (w 0x31d40b8403595ee 0x18dc4874061861e 0x1842ad8c9515f2 0x1d432489a103fe)) (q (w 0x336c05d8167014e 0xed42e6891d07d6 0x1860058035004a 0x17d4432893f10c5) (w 0x2be431d85470522 0x59c324838d0b46 0x1d1c51489bb0176 0x2b417685d10ea6))) (q (q (w 0x298466d83e90ffe 0xed4030865d005a 0x2bdc01a802504ba 0x65c0814025804e) (w 0x17ac2e984290c86 0x59a01ac00b076a 0x79408a4061814e 0x59a048c2a70182)) (q (w 0x2e3a04ac0c5133a 0x335205ac00b0172 0x2a62af83b50152 0x1f0205cc3f90005) (w 0xfb418087a50842 0x2840538167017e 0x31605c83b50132 0x3de0eb80691085))))) (q (q (q (q (w 0x32dc59e83e70055 0x1a443780190057 0xd445782d902ea 0x112c224800d076a) (w 0x6600580b9004a 0x1e94210842d0305 0x24442e8259004a 0xb7466a40fb8172)) (q (w 0x3ec4e885c70246 0x24442e87af114a 0x341da87a50842 0x11240c680b9036a) (w 0x59a048c0250896 0xb6403482030056 0x1124006818d0122 0xafc2fb80250896))) (q (q (w 0x41c1b3402b8032 0x540c48181095a 0x9ec21080bb04b2 0x1e94065816510ba) (w 0x63407b8159016a 0x942258449001a 0x63c10085f70172 0x1d7200cc0190056)) (q (w 0x59a015cac103da 0x2d745f9857f0a26 0x252048c2d9076a 0x21bc09080c1196e) (w 0x23a408085d100ce 0x23d400c825d0122 0x2e4457802d11ba 0x112c224800d006a)))) (q (q (q (w 0x3e44374067804a 0x15dc3fd821f11d2 0x22bc01688dd00ce 0xd400c825d0172) (w 0x942258449001a 0xbcc3d240678016 0x1d242e38cd50132 0x97408b85d11146)) (q (w 0x112c224800d076a 0x24605c81b5004a 0x1d4438389ab0f0d 0x67c3d584210ba2) (w 0xb4012825d085a 0x9ec08b87aa812b 0x6d4048802d012a 0x43c2f040918172))) (q (q (w 0x31466a85c71146 0xed43d2827b0842 0x942258449001a 0x1204ac25d0172) (w 0x1f3c46a886302ba 0x1d4c335847516da 0x9742e887491232 0x1eac01187ac816b)) (q (w 0x9e413d827303f2 0x17443a389bb016a 0x25401687fb043e 0x9741ea80670122) (w 0x112400680350032 0xd600580250896 0xac01687fb0ffd 0x3401a84d1036a))))))) (q (q (q (q (q (q (w 0x2e4012844b0892 0x34054800b0032 0xc012844b0892 0xfc41c384aa8007) (w 0x54c5d289c10b66 0x5200cc3050182 0xa0c0a980570766 0x34a448b8794804b)) (q (w 0xd60e380408057 0x32012c00b0049 0x16342d585651b52 0x174c5a440418b2a) (w 0x22b202bc00b0c82 0x239c0e284af01ba 0x2845ae816680cf 0x7b43d14091876a))) (q (q (w 0x236c47e80958492 0xd02054c4cd09a6 0x10205ac71b0ed6 0x72020cc350a62) (w 0x18e200ec94f04be 0x93c12985af1af2 0x9fc2f680408173 0x193c4fb8201186a)) (q (w 0x34dc47340418016 0xd2062c13502a6 0x34dc0fe8173005e 0x24ac21d854908be) (w 0x1241624035895e 0xa04010404982a2 0x3e63f888da8043 0xf34647818d05b9)))) (q (q (q (w 0x105c07dc5c3076a 0x1a5208ac9030203 0x251c0cb41198876 0x236c3ec8119120a) (w 0x21b4587820706a6 0xb440b388e7029a 0xf2404c80a10122 0x170c1da83cd191e)) (q (w 0x2c47e8903082e 0x333208ac8cf022a 0xf246f0811d89ea 0x30d42d685ed191e) (w 0x48632784170b82 0x117c25a823910d9 0x59c16888e7029a 0xf2404c80a10122))) (q (q (w 0x170c1da83cd191e 0x40409088db082e 0x233c4fc8903022a 0x285456d410180fe) (w 0x804020827f0a62 0xe8a020c5c30c9e 0x10dc06b835100e2 0x24ac14f80e901d6)) (q (w 0x1d64339892f0cee 0x34a42ef843b0eca 0x54412840d784f6 0x1b8c56d805681d7) (w 0x45600588ba80af 0x2262090c00b0341 0x2c47d41298016 0x58e00589c8825f))))) (q (q (q (q (w 0x26ba0b7c00b1771 0x2c25041718016 0x60e0058dce82ef 0x27da0bdc00b02f5) (w 0x2c6fb41918016 0x686005896c833f 0xf0a046c00b0119 0x2c19e41c58016)) (q (w 0x5b6005816c838f 0x7ca09cc00b0271 0x2c0cb41d18016 0x5a60058168832f) (w 0x52a0c3c00b030d 0x2c0ba414b8016 0xed403a811c8017 0x26f4089820a823b))) (q (q (w 0x1bfc33e87111256 0xa7422d870b0e02 0x251c0cc41758876 0x21b43c78175120a) (w 0x6c05180ad0182 0x47446d8d8517aa 0x63418d81c70fb2 0x40407d85c3076a)) (q (w 0xe6c3da889311e2 0x233c2fb88fd115a 0x5d60468166823b 0xfac18d84510d4e) (w 0x7861da8bf7199a 0x239c0f080f508b5 0x1f6421d829d0232 0x22b41cd810104ae)))) (q (q (q (w 0x3d647e88cf0c3e 0x3040a681e1171d 0x3d630f80f510da 0x4664878c8f0121) (w 0x5ac1148df90441 0x2da438580b10cd6 0x1f6421d829d08b6 0x23c4080820704ae)) (q (w 0x22b4269839b1126 0x5ae46d810f11fa 0xc6c647831d0791 0x21b40608af7199a) (w 0x170c1da80f502d6 0xc6a07ac61f119e 0xed40cb81030332 0x3d448289470bd6))) (q (q (w 0x3d63da85f7023a 0x32c183852d09e9 0x2444a54103876a 0x40c091809189ea) (w 0x115a08ec3b50b8e 0x13d405381a90b46 0x116c2a3842d07d6 0x1d8c39c87070afa)) (q (w 0x361428f812b0ec2 0x1f4482811d11b6 0x4041da818d0fb2 0x240c456839b0f6a) (w 0x48e07a88fd119e 0xe6c0b5c07d0fb1 0x22b446789030f6a 0x2c3c21681c0832f)))))) (q (q (q (q (q (w 0x2ecc0a68cdb0132 0x9ec08083070206 0x1ed446783b51206 0x1d605380748333) (w 0xed42e381990122 0x1c044c18af68123 0x25d428f8b2b161e 0x40404888db021e)) (q (w 0x233c481839b0f6a 0x65c48288ad09a6 0x24647e80f50246 0x634101838d02cd) (w 0x3d603485c3076a 0x22439941238122 0x7c45c0858110da 0x239c6a785490f1e))) (q (q (w 0x1c9c48284f512d2 0xb4045838d11b6 0x48c47e85c3076a 0x1f62044c8cf0122) (w 0xb04317408b8876 0xbfc06082671802 0x151c0d4412397e6 0x1cd422d857d085a)) (q (w 0x147c04785a30e02 0x59c46d80a7071a 0x63401680670406 0x24146a78069076a) (w 0x4046a787d900fa 0x335a047c8fd04f6 0x34a43ac892b0116 0x2c3c04c82ac832f)))) (q (q (q (w 0x9ec087897502fa 0x23c0cb890501ba 0x23e47e87b511ce 0x86c6a7816b1209) (w 0x48c587416b91fa 0x23f404988db12ea 0x2c3c08680f88127 0x8b460e87a3008e)) (q (w 0x23c17f816b0126 0x244044890304f6 0x11e46788fd0f6a 0x19ec5b081131379) (w 0x91c35986b90e22 0x2b40c081350f1e 0x244405182d10066 0x12cc5ea8a6f0036))) (q (q (w 0x236c21d829d038e 0x3ec02087d915b6 0x224c4788201031a 0x81c45680470f6a) (w 0x236a044c5c3076a 0x10a400e83c905c6 0xfbc0ee8590803b 0x13d40f789230daa)) (q (w 0x1d40e28531038e 0x250470688db030e 0x743d187d9053a 0x170c3c58089161e) (w 0x233c02387b50c9e 0xed430f88e710da 0x240c2998d28803b 0x233c3da801d0113))))) (q (q (q (q (w 0xc545b0401d90da 0x1aac4dd8715127e 0x2e52047c4b30d4a 0x19f407980ef00f6) (w 0x198434d81df0e2e 0x31c0a181410cbe 0x10a03dc45f040e 0x1a6c18a865f00ee)) (q (w 0x1c445b081df0632 0x8fc57487230e36 0x27fc04d807b0532 0x9842a3808f0456) (w 0xd6c1b181210b22 0x1e3c1e581070236 0x29c1a482e50302 0x10b45a480150036))) (q (q (w 0x2ec27a845f0966 0x236c0b2848b015a 0x4740ac81030196 0x224c4788201031a) (w 0x21b44738207115a 0x15c481827b0c92 0x7448287d9008e 0x11402e401b8f6a)) (q (w 0xed403a85c70206 0x3162021c04700ae 0x3834176828d015a 0x2c3c02188db0366) (w 0x15c481827b0036 0x239c45680470f6a 0x6e00e890510da 0xc142c981dd1239)))) (q (q (q (w 0x80407d8adb0aba 0x224023864f0506 0x11c3da818f120a 0x2b6c08c401d919e) (w 0x37f43ab4043876a 0x339412186b31352 0x10b43ec82d1053a 0x71c48e80ad14de)) (q (w 0x236c0218305199a 0x2545ae89050152 0x170c1da80570ca6 0x81c45680470f6a) (w 0x5d2021c0470c9e 0xed45ae809500ea 0x1bc0368438808b 0x3543c7805b14a6))) (q (q (w 0x23c44e980e901a6 0x19a4355868f1126 0x16e13d82210d5a 0x168c36181930229) (w 0x3402d80991766 0x58c64a86370fb2 0x214c48286490ab6 0xed402288db021e)) (q (w 0x233c02387b50202 0x2c3c0218903040e 0x22b4436801b003a 0x6e0a68b8e801b) (w 0x28fa00ecadb089d 0x291a021c2051322 0x26403580d114ea 0x19ac49580430456)))))))) (q (q (q (q (w 0x241469487650eb2 0xed4666814d119e 0x9ec57b842d0182 0x10c32480de8087) (w 0x236c087801d1206 0xed40a68045199a 0x67c02380250f6a 0x3600680c10036)) (q (w 0xa7449780f51205 0x241421d87b510da 0x34005800d0fb2 0x42c2d38b7a8037) (w 0x5ec15e8a1f022a 0x2f0c0b240438c92 0x6c0e8804302b2 0x75c10080690312))) (q (q (w 0x1f6200dc00d008e 0x38344a08043853a 0x343da802d11b6 0x6c473890510da) (w 0x30c44a4045919e 0x114060814d196e 0x116467801b001a 0xa14149871b0045)) (q (w 0x14a429589411042 0x253c70684b504f6 0x15c46d87d91206 0xc4c02387b5005a) (w 0x21b45878207001a 0x11c00d8045043e 0x6e47388cf001a 0xed42e1838d1129)))) (q (q (q (w 0x24bc4818bf30a22 0x1f643da886d053a 0x6c46789050116 0x16c46534023801a) (w 0xbfc06082f50c5e 0x11c006801b0046 0x16c45e9850c8047 0x8c60f8515183a)) (q (w 0x11c00d84e105fe 0x2bc32c400d801a 0x10ec401401b8162 0x1c443b9820a8047) (w 0x11612186b31452 0x32011c29d0045 0x168c1e9400d80fe 0x3467588be808f))) (q (q (w 0x10b40788d6a80af 0x17604188be80b7 0x27543da406b801a 0x259401780ef03ce) (w 0x1c3c399867d0e3a 0x7343b9876d0282 0x117c6328549153e 0x23c444988e700ce)) (w 0x25741f0402f853a 0x91c2cc862b026a 0x1b648a86e71256 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,96),(1,17114521721),(2,589389166230694606219403856973695744811039),(4,9372085500763611988040),(5,118210990366760),(6,14429388853),(8,93696436957029485011869727),(9,767599600444676240517840150569),(10,9799016488),(11,1067480666646577192),(12,1040449725315604520),(13,14647012062339440762884),(14,9335169526509597991032),(15,140202094755926),(16,76775645023141755612487720),(17,314466089824173472904628133910),(18,1085494518219202600),(19,52),(21,115466435870718984106467381),(22,1876169),(23,2765605485499293134979770887778992816537198614),(24,14362935417),(26,320305351912980045538975494376577908599782796012355615),(27,968389377733460022),(28,16979533911),(29,1040449724912951336),(30,93696215411453565665189895),(31,7261870192367526728186649626689543),(32,9335169526511141060648),(33,1116962534629826615),(34,11601929379992006942716360060286325492501363023894),(35,16846127252),(36,8892375588055242825768),(37,17047003262),(38,574459492967980442753128529960),(40,14161658060),(42,69823804902870147308519559),(43,1116958684795887669),(44,4828276050758811778287664560583420609019846685),(45,9335169494617988800607),(46,136353804779640),(48,10000416902),(49,13577884612119143186529),(51,1117019159479066729),(52,13490004008),(53,136352864600117),(54,68626101373391014139195579842492252182),(56,386578382959305066761281567924922548912145),(58,15369691269),(62,38388006895676051561898013),(63,249),(64,1085478023396909096),(65,16644636759),(66,32040039488516880866050069),(67,71946615464798615456273562756710735901),(70,1040457422702567571),(79,109963377582134),(81,10067419176),(82,106394622251642011513503836),(85,136347495727191),(90,1030021426576278999395742834782),(91,77078356016770753403199529),(92,633902377990588229915568955542),(94,140200014569512),(97,8486470648441458442281),(98,68626425773114519270355758593312800808),(100,140204646031543),(101,1035946125218201734),(107,11602063195353064818041053460679233553791013068820),(109,1085478022256066600),(110,136352931709028),(117,824256598411108392),(123,132504910110760),(126,8523364136588206456872),(127,6161955694830848868392),(130,1139543212245459132),(136,8458368982935135597618757265449013),(139,4612231016111485132841),(141,95118829854760),(143,13489700892),(146,139654150996065),(147,70126183859667699789512744),(148,8560194574341781913732),(149,14020088505352818434077),(150,604184865318429929678664278057),(151,77380587606836832189685934),(152,1026911433608568873),(153,1026915284114505781),(155,8523364146483743998084),(156,9445881516150857629879),(159,125908443668577),(162,9445877019145078702253),(163,17614340000011127101951973209923690502),(164,402943174017665320798662909233545957679140),(165,1148518521837371432),(166,14429905031),(167,1085494518957334568),(168,100616522227752),(169,127005875298344),(170,127004801294376),(172,1148556459619246133),(174,93091900048576693099929641),(175,109959283744796),(176,1035923583015108649),(177,140203907670193),(178,1035927981531652230),(179,9798992004),(180,69823878703366585937469480),(182,76473782561672966144917711),(183,12819292332),(184,1148557009576927463),(185,1720444883153936415),(187,140204712976573),(188,309521583996821001806285299765),(189,140204713058493),(191,8892371075659052679208),(192,792724804889280552),(193,1148557009576845532),(194,93699683800198826989191221),(195,633902076238798224416887726215),(196,1044931881714384936),(197,1044931881580167208),(198,14429511720),(200,1139544862318362798),(206,240186664045588888474223894542),(207,127005875339414),(208,990892533268676740),(210,13134550210374361554989),(211,732891937579010106412285345828),(213,8892393596405767504012),(214,140203236188200),(215,9002979492399185059880),(216,130870204740245898366582796),(218,16107044936),(221,140204712902839),(225,633901773822889378175855853688),(227,13892755590),(228,1139528365683712054),(229,139103053660364),(230,124826276857168574034927678),(231,1085495064552079400),(233,8620969961438410917737639629439023),(234,1720444885033271343),(235,132506789158952),(236,9445818463007429484711),(237,34897343597550057887119129673395410492580658888748),(241,37783433336941040000999469),(243,13208377720165559361615),(245,633901773896676373164203671724),(250,11879702568),(251,1148550411701772471),(253,11879686184),(256,16174686248),(260,35725578552354923345286464728943992863),(261,520010609877152226476819235011253307211807),(263,90552633044032679757586308832677235061417642263887876),(265,114852565058370488725053469),(270,20106723629176317131498320186482860038),(272,11363649245956488470569),(275,113648362132222009615884344),(276,93091014604860055328464916),(281,8523301082346944397352),(282,594283158466672309414565298359),(283,277332120254960645426268094510),(290,255046176679737321609002131497),(292,1085494519158989007),(306,1032478867289171909012273487901),(314,77380624486820780614983845),(318,7464808181607777688554819541139497),(321,132506789404712),(323,128108608430120),(324,72845824317529935047622789),(326,93695551301644764466978838),(333,9150666052579048063017),(348,12987016787981905813535),(351,67),(353,131956228104398),(355,8560325195776761331845),(356,1044945627757707304),(357,1085481872896081960),(359,1035946125218471976),(361,68177841971287),(363,1085478024404041768),(392,1035945575865442438),(413,421971238626495623837783361260723659489286),(416,7748766888976957276835357435682910),(418,14094442976435948740702),(427,122610379309262),(431,900819989153194038),(438,13208337187768711651407),(442,140200014921878),(454,134154513096837),(472,93091014604860055328366597),(473,118209782268051),(479,131951194325124),(498,314474553079777631738687561757),(512,14430052487),(513,129661795582611912733114394),(530,14832582811),(542,210023767433310),(547,1022576860013929463193937829926),(551,139104395952301),(568,1144024264971591777),(572,13134969046239419998249),(575,209465086115896),(580,14056927944257194131473),(590,9003038038646397755524),(629,15348263095205009743903),(642,1148557009576452269),(648,127008023060615),(651,1720444882952609823),(653,11437733460926311882805),(659,16913244367),(667,1139536064412590180),(683,33854018585804027250196524),(697,16845930644),(706,1139537162984693865),(720,77380661380308926490812592),(762,11437526295343385714710),(768,5192925804921273141655914646208686),(809,1153060609002791112),(813,314470925933356883127793164305),(814,127008492937417),(821,3547445),(827,3547421),(828,3383583),(835,3252519),(840,3547433),(843,1783483730447679532),(847,126035018123768025208995866),(848,1878068121400131634),(852,309521885637763895933809229853),(864,93089354384378223936118804),(865,9445881521099398504638),(883,3383639),(890,963850593599782998),(899,3514721),(902,1144046262788145343),(904,3416421),(911,3481959),(915,1117018059497611305),(917,314474553374930038865850195999),(924,3481969),(929,314474553374930038865783070751),(930,7221300422609028972431230869250068),(942,1026930674324283433),(955,37783433336941040001228877),(976,124826276857168573564903465),(977,1117012568181407864),(984,108202919607636518030991401),(1009,77380661434356521475162295),(1014,1116993323036344440),(1016,37783101282014371540017193),(1017,11437526291494960676886),(1024,127005875388551),(1031,13134545706772720951337),(1037,113945944395045975534002214),(1039,8707908163813708087502),(1040,93693817303195486557298695),(1046,117655865049161),(1064,140204712779959),(1067,100615448461398),(1069,633901773896676373164203933900),(1086,117661166936161),(1090,4464580473187998277652),(1095,314474553374948058761917800477),(1098,1116972980930379896),(1156,117659958976566),(1157,1720444885033271358),(1162,3383607),(1163,14093884498192760234015),(1164,3416445),(1168,945879886450947027661186392086),(1171,93694961032856553415680031),(1173,3383679),(1175,38388006895683748747452445),(1184,11437445230550093045801),(1185,1148557009576755388),(1187,141295700902008),(1191,3984960646211910934569),(1193,36572293687334791633207316),(1202,111225344864159682825822285),(1209,8117513260517559533700),(1220,262470492037476332793191841836),(1236,3416373),(1237,12987016787982040137745),(1245,3383655),(1246,389300641935207681905832873525591345864708),(1247,17047478477),(1250,1139548161054703836),(1258,2150128559605231334346751075393563),(1267,139652338819167),(1269,124828970144865824771997751),(1276,1116961435118477405),(1279,11363464596172743024676),(1282,11437260579666835972134),(1289,314474552489270129104798400543),(1296,631425591254555267487008948396),(1300,3547447),(1305,14093884496544566927454),(1310,109958746873937),(1315,14765072517),(1318,1080933737073991735),(1325,1139514621855711367),(1326,8783169831047500055721520677691433),(1328,14899929238),(1331,9298194951023394496617),(1332,389300641935232441916208542080267184160785),(1333,1035953266741813278),(1335,134154848600212),(1338,139652943814862),(1351,1080990362527146014),(1354,117659959222405),(1355,17114259603),(1362,1035937873579024412),(1376,1035937873579024425),(1389,1139547059999326328),(1396,13208364209916567396390),(1403,14899929271),(1407,51177732271744540592822693277680771078),(1415,1116992766971650089),(1418,1080973869852729385),(1430,1080990362527146012),(1433,1153061709319626942),(1438,14765596805),(1440,13134568225872583925796),(1441,1153060605445120093),(1448,14093884489946423025695),(1449,7674777890300112208007),(1454,127008023134343),(1455,140204712902846),(1465,1044949476249239685),(1468,1148557009576886460),(1490,118209782366374),(1494,118203875909655),(1513,9150670547930928717944),(1529,127008023060627),(1531,1040449725516660871),(1534,279807093712985205293581991984),(1544,1720444885033402462),(1570,15975150612950527803412),(1586,14093884491596093440062),(1619,1085494518957596873),(1622,118210252169382),(1627,13490110597),(1638,118211594543254),(1650,232751467802138580158089740310),(1653,1116958684795887703),(1655,140200014823574),(1680,8560329696078257004680),(1683,141299526451350),(1684,14020097521897922011165),(1695,12618469214426065682454),(1699,108203030288100962167349295),(1707,2576145827664243249198766473297964),(1715,1022593786340566717746348089438),(1716,1116992771199787031),(1728,9445818460256972906672),(1734,16376365203),(1745,1085495618804056136),(1747,124824800887933254664364063),(1753,108202698242201286250643479),(1757,124807321936022),(1761,1035953272043544681),(1771,9335183041156771029112),(1775,77380661434360919051714680),(1776,125908712800453),(1778,14967029965),(1796,16980336836),(1798,93997782959210404992327709),(1802,116011228913830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xaec0fa82b7025d 0x2714050804680ef 0x4cc0de815501fe 0x2cf403b82330312) (w 0x170c3c789ab082e 0x240c6758069005a 0x1bfc143800d117e 0x23f4023c28700da)) (q (w 0xa7410388bf19d6 0xbc006806b0fb2 0x33ac01688db11fa 0x3403587d9117e) (w 0x2de400b81ea80ef 0x1ee2f5828702ee 0x216c1588de516bd 0x6c2044c5eb1286))) (q (q (w 0x88c0d2808b8a46 0x3bc49389bd01c2 0x23e04e89150cf2 0x1c404782911665) (w 0x1c2c38086770e22 0x22420b8adb08b6 0x23c4449878f0742 0x240c3da87d90b86)) (q (w 0x351c00688bf03ce 0x23f446d845f1376 0x105c37f89aa80e3 0x19c04480710f1e) (w 0x24144a3807b11ce 0xb447e85c300ee 0x1ac03488bf19d6 0x1fb2038c00d1206)))) (q (q (q (w 0xd041488e15071a 0x26ec49581cd018a 0x71a03bc02d11b6 0x6842d78dd701d6) (w 0x147459e89c50fda 0xe844d5857d082e 0x1ccc37f80690f1e 0x33ac2a48077011f)) (q (w 0xd5c044407790da 0x24144a381bb10a2 0x5a4473806700ee 0x170c034807110da) (w 0x1ac01688fd117e 0x60a038c00d1206 0x10c48289471bbe 0xa3412188e70522))) (q (q (w 0x95c11086a5122a 0xb446d85c3040e 0x10e038890300d6 0x1ccc1298135088d) (w 0x7c432d85810522 0xb1c3f6878f0742 0xb446d84c7117e 0x246473854900b6)) (q (w 0xee43888479079d 0x1fb41df80b50142 0xa6c048806500be 0x236c26385c311ce) (w 0x3402d88fd005a 0x16cc02a40919206 0x2254400830302b6 0x2cf40d087ed0142))))) (q (q (q (q (w 0x24e1d7869e80ab 0xa7c311898913aa 0x19e4495851714d2 0x148439c85810dfe) (w 0xdac38087050a46 0x105c56d845b17fa 0x1e3c1d081f100aa 0x23c444987d90f6a)) (q (w 0x16c01688db098e 0x65421283cc80b7 0x28410a83b9012e 0x17c3f683bf033e) (w 0x170c048805b00ca 0x3448188fd117e 0x24144a387e280b7 0x1c4021886d00b6))) (q (q (w 0x34481806b005a 0x4cc54a80a28087 0x9d40994071828a 0x62c038817f058e) (w 0x187c041806903ae 0x104100864f117e 0x740994083801a 0x75c2d0818b058e)) (q (w 0x24140b8805d00d2 0x3410080410106 0x24843ec401d8c9e 0x88435289151256) (w 0x10601688db04ae 0xeb41db8d3f0511 0x2d4a02ec38d05be 0x185c0e183c5074a)))) (q (q (q (w 0xd14050816714b6 0x24ac02e87ed01a2 0x15cc0b6405d8dce 0x1e00380a70622) (w 0x59c52d82fd0385 0x1c3f680d10142 0x14747048bd30652 0x1c3c4078b4105a2)) (q (w 0x236c08788bf00ba 0x1e473800d005a 0x66c150816104a5 0xee404b83cd084a) (w 0x33c0668895042a 0x1e003806500be 0x15456d83a51a41 0x113a02ec3131b46))) (q (q (w 0xee404b8195084a 0x33444a819f042a 0x174032805f019e 0x1ac020886d000e) (w 0x10600688bf0866 0x2aa041c17b0271 0x21b4587828d1c1a 0x5c43da88e70106)) (q (w 0x193c00e8041120a 0x22fc48185c30086 0x12240954041801a 0x10d43da878f0842) (w 0xb446d87d90a3e 0x1ac021c00d117e 0x68204ac04111fa 0xc4416f8527038e)))))) (q (q (q (q (q (w 0xcbc43681690092 0xe3c14e802d0596 0x17dc3da807d125e 0x241421a81d700d2) (w 0x1f64024c00d117e 0x5c2c6409780d6 0x1924100855b1442 0xb5c1e284148137)) (q (w 0x13c02980d901a2 0xa9c31a8165001e 0x5c0dc858d057a 0x26c1638133032a) (w 0x3dc3d180510be2 0x62c0c4800d005a 0x75c10085a100d2 0x1ac04b81590c92))) (q (q (w 0x3e02085f7012a 0x2ba404c8c450e45 0x17c10281350342 0x1fb444a837519de) (w 0x151c2b08357167a 0x43c25a86390c76 0x239c01688db0192 0x5e54b82a7001a)) (q (w 0x100a027c2570489 0xdb40ed89d5075e 0xa7c14b89bb1256 0x24bc3bb87590ec6) (w 0x10d4210807d1a52 0x1ed42ef845f03c6 0x236c4788893096a 0x22fc48287d9005a)))) (q (q (q (w 0x1b43524051801a 0x14e1038221053a 0x67c3f6806516e5 0x30441b885570346) (w 0x1d6414f82971256 0x1f4694892f071e 0x3445f87d9086a 0x14c43687b511ce)) (q (w 0x241402888e71b46 0xb446d83130aee 0x22fc03587d9086a 0x5c4364053801a) (w 0x3445f88e7009e 0x13e324802d11b6 0xaf435282911b4d 0x21b458781bf0442))) (q (q (w 0x58c0fb8a210b1a 0x19240278da30ab6 0xb446d87d900a6 0x3c04a806b0626) (w 0x3445f80410bee 0x21b4282814a801f 0x170c05687d90166 0x24ac04740419206)) (q (w 0x19c148854918ca 0x5a412988fd11ce 0x225443681510102 0x3443ec80a10166) (w 0x33ac482802d196e 0x22fc48180410b86 0x10603480ad001a 0x1340a5404f8086))))) (q (q (q (q (w 0x2cc4368049152e 0x8040eb818b0fb2 0x1a4020804f11fa 0x2b400688bf00d6) (w 0x363444a4049801e 0x13e02a805f009b 0x3b44c486230125 0x82c28b8581053e)) (q (w 0x1484388892b0e72 0xdac38086ff0e0a 0x105c56d845b17fa 0x2440cf81a3009e) (w 0x7c41d080b310da 0x1c9c3c787d9021e 0x170c0168cb711b6 0x2b447888931206))) (q (q (w 0x3445f89050866 0x1fc406e404f91fa 0x14e035804904ae 0x93c10a8cb7077d) (w 0xa44473825302b6 0x1d64495890b1466 0x14c43689f90bfe 0x2b447e804f0bbe)) (q (w 0x10cc0358049001e 0x14e00688bf120a 0x5bc12981570099 0x5b2026c44f0322) (w 0x1dbc5a083450a3a 0x15638d871f0e22 0x5bc15885390355 0x12d402a8db280bf)))) (q (q (q (w 0x15621980ad08be 0x4d402a8ca711cd 0x1cc02f8dbb04a6 0x13456d8429074a) (w 0x1f6408780b310da 0xb465b88db0262 0x241405689030b86 0x8da026c00d117e)) (q (w 0x1441c983970806 0x1f6422d80ed07b2 0x1d8c38388930f1e 0x24ac0ea8c111216) (w 0x177c4fc85ff0eb2 0x3445f89050866 0x3c0298577009a 0x2e2028c06b0092))) (q (q (w 0xa9c2828851033e 0x170c3ec80b310da 0x2b445f8903128e 0x10c47e40538c3e) (w 0x1ac007800d00a6 0x20c6b4404380a2 0x22fc48185c302e2 0x1b0c00b40538c92)) (q (w 0x21b41ba82a70b5e 0x14c2fb87d90166 0x1ac02880430c92 0x22fc00780ad0092) (w 0x9ec3da400f801a 0x160420c8d56802f 0x7c41d089ab04fa 0x11c0174043898e))))))) (q (q (q (q (q (q (w 0x15c47e8207053a 0x241401688db0fb2 0x1ac020800d117e 0x239c0338076805f) (w 0x22fc2e1886d02d2 0x1a40068903005a 0x23f4482802f00d6 0x8c0728ce4805f)) (q (w 0x81c12b80b3053a 0x1ac027805a8083 0x112023c02f120a 0x2c3c10380b3053a) (w 0x1c9c087804710da 0x23f44498905005e 0x236c3ec8057117e 0xbe035800d005a))) (q (q (w 0x1e3c35c87071355 0xaf409a8291048e 0x105c47e80690302 0x7ac0db81bd1286) (w 0x21b45bc802d0bd6 0x170c32181c310a2 0x1c2c05240459206 0x1143938b0f010e)) (q (w 0x214443682070166 0x250c3da81c3082e 0xb446d802f0c86 0x9bc47889030b86) (w 0x22fc47e806b001e 0x5c3ec8057001a 0x170c00e802f801e 0x1e44ea401d9206)))) (q (q (q (w 0x104672819d072e 0x1e3c059829d04ee 0x23c444987d90f6a 0xbc32781c306d6) (w 0x170c035800f04de 0x22fc48284331206 0x7412b8207001a 0xacc0668dba8083)) (q (w 0x1c6c0805d194e 0x10cc020886d009a 0x3c13781c3120a 0x1ac45f801d0b86) (w 0x240c006802f0c9e 0x239c4a7886c800f 0x2de40b888510a3a 0x70c46d801d000e))) (q (q (w 0x240c2e1864f020a 0xbc035800f04de 0x182003c00f002e 0x1c467400d8142) (w 0xb446a400780fe 0x5e24e8166801f 0x1e9a00ec3f90001 0x230a017c7b70072)) (q (w 0xc438401f803e 0xc45b404190be 0xc460404591d6 0xc3ee4047920e) (w 0x9446140498f96 0x234a012c28303ee 0x21ba026c8b30006 0x109c0c8404f8392))))) (q (q (q (q (w 0x118c298814f103e 0x1462e182830492 0x1a82029c4290395 0x19ac3a4822508d2) (w 0xc45a40558ea6 0x2442f405791be 0x22f400189008013 0x17616988b880b7)) (q (w 0x17e44f80031161 0x1863dc80030f4d 0x1c28f84c3111d 0x6e00d869680cf) (w 0x1e841468bad0f61 0xc2c08d816680d7 0x540fd82350302 0xecc0cf85b30e1a))) (q (q (w 0xec00c8ba5195a 0x1c00181530182 0xee0c280068033 0x144416482df026d) (w 0x1b6143806905fe 0x1ce06080fd01a1 0x1a03bc4c302f1 0x7402f4079803a)) (q (w 0x190c03d407f800e 0x9ec03b407b8b86 0x7c2bb807b008e 0x1b403480571186) (w 0x1c030807f005a 0x1ee1fa800080ef 0x1de03b807f800e 0x62040c3f5000d)))) (q (q (q (w 0x6b401288c30042 0x1c03b807f0082 0x860af80068033 0xfe44f540258002) (w 0x40128d290eb2 0x6d2012c019000e 0x1aa40338107039e 0x1a414388b50f4e)) (q (w 0x94189802d00da 0x1fc00c80010bbe 0x96103800704b2 0x62a018c031000d) (w 0x29bc00b80290066 0xfe445785c300a2 0x804018818d001a 0x9400080070506))) (q (q (w 0x2b451e8022802f 0xf3420b8053199a 0x22bc3e488ab0b86 0xed40c6800d07f2) (w 0x6400080170062 0x5e012800704b2 0x80432780710315 0x206c2a881468047)) (q (w 0x2d440b9820b007a 0x24ac3e589e7053a 0x1d243a38a290e22 0x6d426185d10ea6) (w 0x22d445c88c10046 0xb40368069050e 0x96401280170626 0x123400082bf047a)))))) (q (q (q (q (q (w 0x1fc00380190c3e 0x34039835e802f 0x40038031031a 0x5a442f4019802e) (w 0x64016806d00d2 0xaa00bc07f002e 0x1d1c49587491232 0x8e416805e8033)) (q (w 0x7a4148851b0301 0x14842a385830c7a 0x10b4218820f12ca 0x22420b845b0572) (w 0x84c46085c30c86 0x1e0c08381130742 0x1f2c45983b115fe 0x7c3d385771a8e))) (q (q (w 0x26ec3838739007e 0x1d3c514866b1232 0x1d4c3a487470ea2 0x15c258845f0ba2) (w 0x1fc46188b9008a 0x81c018802d00d2 0x1c00b82bf04b2 0xa64848006804b)) (q (w 0x8e003807f0045 0xce18882c30651 0x2cf401988510a4d 0x542bb802305be) (w 0x2f454b801f0dea 0x9403f88c310be 0x21402a4015802e 0x1d0c22288850a52)))) (q (q (q (w 0x1f2c13d888f0ba2 0xb445a87a70962 0x1c12c82070062 0x177c00b88b71172) (w 0x342011c07f002a 0x75c04c82c70252 0xf9421088bd01ae 0x1a43d387cb13ce)) (q (w 0x217c45980310626 0x5430f82bf0046 0x5c03f88b71172 0x2484089801a8047) (w 0x279c57f83b102e6 0xfc45987a70f96 0x19ac4dd892b03a6 0x1d4c3a3874f1452))) (q (q (w 0x22d4258845f044e 0x9641038031005a 0x5430f8007057e 0x230400b88b71172) (w 0x2d0a00dc07f0046 0x296c4d5857d1a4e 0x3437f873302a2 0xe842a480d11ace)) (q (w 0x1c4439c8034804b 0x1c0437f87050e0e 0x215c59e841708b6 0x279c3c183a1004a) (w 0x12c445980090f96 0xc4c0168069116a 0x230400d804f0062 0x1fc45c88b70046))))) (q (q (q (q (w 0x5c00380150c3e 0x1c258811e802b 0x5c55280068037 0x4d406d401b8036) (w 0xa741048a05036a 0x9642e887531452 0x1a400a8313000e 0x1c2e181ae8047)) (q (w 0x8c3ed8025802a 0xc601288e88047 0x32a011c0170046 0x5c14e8243015a) (w 0x540c6820704b2 0x743e44033800e 0x1d4c51480230066 0x7600382590ba2))) (q (q (w 0x2b467280e30035 0x2644d480d113fe 0x41c50289530d66 0x8040c4818b026a) (w 0x1c12c84b7036a 0x1a418984ad040e 0x5c018843b053a 0x18040ec81888037)) (q (w 0x2a3c29882010c9e 0x1a400d87db14d6 0x1c00a8003002e 0x1614533401b895a) (w 0x5c003801d0036 0x6241008b2c8037 0x284c21d8135125e 0x17442568207053a)))) (q (q (q (w 0x1c00b82590032 0x740168a6a803b 0x96400c85d100d2 0x13aa00ec007002e) (w 0x171c13d87c90222 0x746e18021076a 0x177c00c85d107f2 0x96400b80150036)) (q (w 0x84c02d401b800e 0x49c02b804703ae 0x63401680250096 0x6c1ea806900c2) (w 0x9642e887491232 0x1c00b80150006 0x1c00a800308e2 0x49402d401d8036))) (q (q (w 0x6c475801d096e 0x5400183d5002e 0xda00dc001000e 0x1a41da85c3071a) (w 0x6c04f80150036 0x2dcc01b401d800e 0xf9443583b503ae 0x1f0c03e843b071e)) (q (w 0xc43880690f3e 0x5c4328007002a 0xd7c00d801d10de 0x6c43080070036) (w 0xb3c00a800b0037 0x2e00d8015002e 0x2cf4194837b14e9 0x5617f865d05be)))))))) (q (q (q (q (q (q (w 0xcec2f3827104c9 0x2084121821d015e 0x1d2415f8207053a 0x9742e887531452) (w 0x30a00bc0070016 0x2c032816717e6 0x2fdc0078ac08037 0x1c25f84cb076a)) (q (w 0x59a00ec0bf0016 0x1f32010c06517e6 0x13446388610022 0x1eb2008c00b000e) (w 0xa743e74023802e 0x2c12e894114ba 0x1c443a98a29000e 0x963a389bb0e92))) (q (q (w 0x4c2e1800d14dd 0x203c168879f1a52 0x28a4016802510c6 0x1d2448c87110ea6) (w 0x2c12e80030ba2 0x28a40354031800e 0x17443a389bb0ea6 0x1524003800b04ba)) (q (w 0x4240d389fe8067 0x1240208005027a 0x1a441ea803111f2 0xc2e887530cd6) (w 0xc6003800b04ba 0x219401ac8e10045 0x100401887d111d6 0x1d4c51483d50022)))) (q (q (q (w 0x2c12e80030ba2 0x540b34031800e 0x565f985110042 0x8600380030062) (w 0x53465b801b006d 0x84060823d076a 0x12fc265800e8037 0x54003800b0036)) (q (w 0x32a007c0070006 0xa3401280ad030e 0x1c001800b04ba 0x193c32987531452) (w 0xd43e84015801e 0x2c12e85d1002a 0x1d4c5148013000e 0x2c12e80030ba2))) (q (q (w 0x42457f4013800e 0x12441080050532 0x23e4475894100c2 0x28a41ea82bf0026) (w 0xc2e887530cd6 0x81c003800b04ba 0x97400c85d08027 0xf5400880070016)) (q (w 0x9742e887531452 0x5600980070016 0x23e447580050091 0xf54009815d002a) (w 0xc2e887530cd6 0x16003800b04ba 0x28a44a080331499 0x2c12e85d10ea6))))) (q (q (q (q (w 0x8c3e84013800e 0xf5400880630026 0x1ce43a98a29001e 0x2c12e85d10e9e) (w 0x132002c005000e 0xc45883d507f2 0x16002800f000e 0x3c008c07910b9)) (q (w 0x1643ca4005800a 0xa7403a87d30f9e 0x2b405d85f502ce 0x17443a98a29057e) (w 0x4e003800b04ba 0x170c3ed80170f6d 0x10b453a843d079a 0x1d1c4958ccd14c2))) (q (q (w 0x2c12e80030ba2 0xed45ae800d000e 0x8743ca4015800a 0x1d403187cf021e) (w 0x59c2bb829d0276 0x2ec00985f50fe6 0x3c15f8015015a 0x1d3c39c87531452)) (q (w 0x1c005825d0ba2 0x11c400283b516ba 0x160038003001e 0x3c003800308e1) (w 0x24ac3a489190056 0x9742e880050e8e 0x132002c0070016 0x141ea8007002a)))) (q (q (q (w 0x28a41ea804d0076 0x2c12e85d10ea6 0x1f32009c005000e 0x974530842d0e56) (w 0x4c00280070016 0x17443a98a290076 0x14003800b04ba 0x1400383d5009a)) (q (w 0x342002c00f0022 0x29d40068973148e 0x2bdc0a68ccd137e 0x1c00180c1076a) (w 0x3782001c005001e 0x171c0b3812d011a 0x118c256801d00ea 0x2b0458a875d0492))) (q (q (w 0x3c00580070006 0x1f2c01c87da8007 0xba002c003000e 0x1c001805d002e) (w 0x3e05b88c2801b 0xc00680811182 0x13c00280070016 0x360008003000e)) (q (w 0x1c008c13f1169 0x45c00540138006 0x245c00f8013000e 0x17443a3892b0006) (w 0x1f2c003800b04ba 0x3400080810006 0x22006c0030052 0x2304006823d07f2)))))) (q (q (q (w 0x4003861f0006 0x522004c003003e 0x28cc31286870af6 0x1b043a2859b0d2e) (w 0x1a44006823d0452 0x1d2438887530cd6 0x9742e887471256 0x36005810f000e)) (q (w 0x7c403780e70115 0x343c189ab0086 0x5cc21d820b053e 0x1c443a988b9057e) (w 0x1c1c3a3892b0e92 0x17443a787390ea2 0x1c005810f04ba 0x14dc3d380050006))) (q (q (w 0x4460887d005a 0x2400780070006 0xc46080070016 0x2600187a6800b) (w 0x97400f847f1a51 0x2400280070016 0x42006c0031166 0x974459800d0fe2)) (q (w 0x9ec00180070016 0x1c03d80050012 0x227c01688b4800b 0x1426584d50006) (w 0x1c1fa800b000e 0x270002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h76 h80 h92 h96 h106 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z1226 96),(R u37 Z2287 37),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1527 96),Z2588,Z3491⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4164,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1800,Z2695,Z3759⟩,⟨(R Z1036 u92 92),(R u101 Z1995 101),(R Z2884 u64 64),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1299,Z2345,Z3225⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4105 u112 112),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R u96 Z1580 96),Z2639,Z3540⟩,⟨Z924,Z1856,Z2765,Z3791⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1363 u59 59),Z2399,Z3292⟩,⟨⟨(R u76 Z548 76),Z4131,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2657,Z3602⟩,⟨Z954,(R u101 Z1896 101),Z2802,Z3839⟩,⟨(R u85 Z1112 85),(R u106 Z2150 106),(R u121 Z2977 121),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z177,(R Z4056 u112 112),Z177,Z177⟩,Z1447,Z2511,Z3327⟩,⟨⟨Z676,Z4148,Z676,Z676⟩,Z1754,Z2679,Z3680⟩,⟨Z985,(R u101 Z1937 101),Z2840,Z3877⟩,⟨(R u85 Z1168 85),(R Z2196 u59 59),(R u57 Z3111 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1242 57),(R u101 Z2310 101),Z3193⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1539 96),Z2592,Z3505⟩,⟨Z894,Z1810,Z2699,Z3763⟩,⟨(R Z1040 u92 92),(R u101 Z1999 101),Z2893,(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1312 u58 58),(R u106 Z2372 106),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4109,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u96 Z1588 96),(R Z2645 u123 123),Z3566⟩,⟨Z928,(R Z1866 u108 108),Z2770,Z3817⟩,⟨(R u21 Z1080 21),(R (R Z2059 u72 72) u112 112),(R u121 Z2934 121),(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1378,Z2420,(R u96 Z3299 96)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4135 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2661,Z3635⟩,⟨Z962,Z1905,Z2811,Z3859⟩,⟨(R u21 Z1131 21),(R (R u106 Z2164 106) u108 108),(R u121 Z2981 121),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4060,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1478 85),Z2548,Z3337⟩,⟨⟨(R Z694 u16 16),Z4152,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u106 Z1758 106),Z2683,Z3718⟩,⟨Z990,Z1957,Z2850,Z3881⟩,⟨Z1182,(R (R Z2217 u108 108) u123 123),(R u57 Z3124 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3204⟩,⟨⟨(R u65 Z446 65),Z4096,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1553,(R Z2616 u59 59),Z3515⟩,⟨Z899,Z1817,(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨(R u85 Z1060 85),Z2019,Z2909,(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1332,Z2386,Z3251⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R u96 (R u80 Z1635 80) 96),Z2649,Z3572⟩,⟨Z933,(R u37 Z1878 37),Z2790,Z3825⟩,⟨Z1102,(R u57 Z2083 57),(R u121 Z2942 121),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1391 u92 92) u123 123),(R (R Z2432 u79 79) u112 112),(R u96 Z3308 96)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4139 u112 112),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1712,Z2665,Z3644⟩,⟨Z970,(R u37 Z1909 37),Z2815,Z3863⟩,⟨(R u21 Z1142 21),(R u106 Z2168 106),(R (R (R Z3074 u58 58) u59 59) u64 64),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z262,Z4064,Z262,Z262⟩,Z1506,Z2564,Z3410⟩,⟨⟨(R Z748 u16 16),Z4156,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1773,Z2687,Z3725⟩,⟨Z1014,(R u37 Z1961 37),Z2855,Z3885⟩,⟨Z1201,(R Z2222 u123 123),(R u121 Z3143 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1288,Z2333,Z3208⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,Z1570,(R Z2620 u59 59),Z3522⟩,⟨Z920,(R u44 Z1833 44),(R u101 (R u85 Z2745 85) 101),Z3784⟩,⟨(R u85 Z1065 85),Z2027,(R u57 Z2924 57),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1338 u92 92),Z2391,(R Z3259 u123 123)⟩,⟨⟨(R u76 Z541 76),Z4127,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u96 (R u80 Z1648 80) 96),Z2653,Z3578⟩,⟨Z943,(R u101 Z1891 101),Z2794,Z3829⟩,⟨(R u85 Z1107 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z2973 121),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z147,Z4051,Z147,Z147⟩,Z1398,(R u44 Z2446 44),Z3321⟩,⟨⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z4144,(R (R (R Z665 u69 69) u78 78) u79 79),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,(R u106 Z1749 106),Z2675,Z3665⟩,⟨Z980,(R u101 Z1932 101),Z2830,Z3873⟩,⟨(R u85 Z1156 85),(R u44 Z2174 44),(R (R (R Z3102 u92 92) u108 108) u123 123),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z308,Z4084,Z308,Z308⟩,Z1518,Z2577,Z3460⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4160,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1796,Z2691,Z3742⟩,⟨Z1019,(R u101 Z1985 101),Z2860,(R Z3899 u72 72)⟩,⟨(R u96 Z1217 96),(R u44 Z2240 44),Z3178,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4003,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1231 u72 72),Z2299,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4089,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1530 96),Z2589,Z3495⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4165,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1801,Z2696,Z3760⟩,⟨(R Z1037 u92 92),(R u101 Z1996 101),(R Z2885 u64 64),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1302,Z2349,Z3226⟩,⟨⟨(R u106 Z495 106),Z4106,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u96 Z1583 96),(R Z2641 u123 123),Z3545⟩,⟨Z925,Z1857,Z2766,Z3792⟩,⟨Z1076,Z2034,(R u121 Z2931 121),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z113,Z4038,Z113,Z113⟩,(R Z1364 u59 59),Z2401,(R u96 Z3294 96)⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R u37 (R u1 Z1672 1) 37),Z2658,Z3613⟩,⟨Z956,(R u101 Z1898 101),Z2803,Z3841⟩,⟨Z1128,(R u106 Z2160 106),(R u121 (R u106 Z2978 106) 121),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4057,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1449 21),(R u121 Z2516 121),Z3328⟩,⟨⟨Z677,Z4149,Z677,Z677⟩,(R u106 Z1755 106),Z2680,Z3689⟩,⟨Z986,(R u101 Z1939 101),Z2841,Z3878⟩,⟨(R u85 Z1170 85),Z2209,(R u57 Z3112 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1245 57),(R u101 Z2311 101),Z3198⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1541 96),Z2593,Z3508⟩,⟨Z896,Z1811,Z2700,Z3764⟩,⟨(R Z1041 u92 92),(R u101 Z2000 101),Z2906,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4025 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1313 u58 58),(R (R Z2379 u78 78) u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4110,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1592,(R Z2646 u123 123),Z3568⟩,⟨Z929,(R Z1868 u108 108),Z2771,Z3820⟩,⟨(R u21 Z1081 21),(R (R Z2061 u72 72) u112 112),(R u121 Z2939 121),(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1384,Z2425,Z3301⟩,⟨⟨(R u76 Z593 76),(R Z4136 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2662,Z3639⟩,⟨Z967,(R u37 Z1906 37),Z2812,Z3860⟩,⟨(R u21 Z1133 21),(R (R u106 Z2165 106) u108 108),(R u121 (R u106 Z2982 106) 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4061,(R Z190 u72 72),(R Z190 u72 72)⟩,(R u85 Z1481 85),Z2560,Z3339⟩,⟨⟨(R Z697 u16 16),Z4153,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1761,Z2684,Z3719⟩,⟨Z1011,Z1958,Z2852,Z3882⟩,⟨Z1189,(R (R Z2219 u108 108) u123 123),(R u121 Z3132 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3205⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1565,Z2617,Z3517⟩,⟨Z901,Z1818,(R u37 (R u21 Z2720 21) 37),Z3778⟩,⟨(R u85 Z1061 85),Z2020,Z2910,(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1335 u92 92),Z2388,Z3253⟩,⟨⟨Z531,(R Z4124 u112 112),Z531,Z531⟩,(R u96 (R u80 Z1640 80) 96),Z2650,Z3574⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2791,Z3826⟩,⟨(R u85 Z1103 85),(R Z2086 u42 42),(R u121 Z2943 121),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2433 u79 79) u112 112),(R Z3311 u112 112)⟩,⟨⟨Z619,(R Z4140 u112 112),Z619,Z619⟩,Z1724,Z2666,Z3645⟩,⟨Z971,(R u37 Z1911 37),Z2823,Z3864⟩,⟨(R u21 Z1143 21),(R (R u106 Z2169 106) u108 108),(R (R Z3099 u108 108) u123 123),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4079,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,Z1507,(R Z2565 u58 58),Z3427⟩,⟨⟨(R Z749 u16 16),Z4157,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1782,Z2688,Z3726⟩,⟨Z1015,(R u37 Z1969 37),Z2856,Z3886⟩,⟨(R Z1206 u32 32),(R u44 Z2228 44),(R u121 Z3144 121),Z3993⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,Z1289,Z2339,Z3209⟩,⟨⟨Z465,Z4101,Z465,Z465⟩,Z1571,Z2626,Z3524⟩,⟨Z921,Z1847,(R u101 (R u85 Z2746 85) 101),Z3786⟩,⟨(R u85 Z1066 85),Z2028,(R u57 Z2925 57),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1340 u92 92),Z2392,(R Z3260 u123 123)⟩,⟨⟨(R u76 Z542 76),Z4128,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 (R u80 Z1652 80) 96),Z2654,Z3579⟩,⟨Z944,(R u101 Z1892 101),Z2795,Z3830⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z2974 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,Z1403,(R (R Z2459 u16 16) u64 64),Z3322⟩,⟨⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z4145,(R (R (R Z666 u69 69) u78 78) u79 79),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,Z1750,Z2676,Z3666⟩,⟨Z982,(R u101 Z1933 101),Z2837,Z3874⟩,⟨(R u85 Z1157 85),(R u44 Z2175 44),(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z309,(R Z4085 u112 112),Z309,Z309⟩,Z1519,Z2580,Z3465⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4161,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1797,Z2692,Z3752⟩,⟨Z1022,(R u101 Z1986 101),Z2863,(R Z3900 u72 72)⟩,⟨(R u96 Z1219 96),(R u44 (R (R Z2245 u12 12) u42 42) 44),(R (R Z3179 u58 58) u64 64),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1235,(R u101 Z2304 101),Z3187⟩,⟨⟨(R u1 Z415 1),Z4090,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1533,Z2590,Z3500⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4166,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1808,Z2697,Z3761⟩,⟨Z1038,(R u101 Z1997 101),Z2888,(R (R Z3909 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1310 u58 58),(R Z2351 u42 42),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z499 76),Z4107,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u96 Z1584 96),(R Z2642 u123 123),Z3563⟩,⟨Z926,Z1860,Z2767,Z3810⟩,⟨(R u21 Z1077 21),Z2043,(R u121 Z2932 121),(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1365 u59 59),Z2402,Z3295⟩,⟨⟨Z558,(R Z4133 u112 112),Z558,Z558⟩,(R u37 (R u1 Z1677 1) 37),Z2659,Z3620⟩,⟨Z957,(R u101 Z1901 101),Z2804,Z3854⟩,⟨Z1129,(R u106 Z2161 106),(R u121 Z2979 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4058,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1470,Z2537,Z3331⟩,⟨⟨Z681,Z4150,Z681,Z681⟩,(R u106 Z1756 106),Z2681,Z3703⟩,⟨Z988,(R u101 Z1940 101),Z2842,Z3879⟩,⟨(R u85 Z1171 85),Z2211,(R u57 Z3117 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1265 121),(R u101 Z2313 101),Z3200⟩,⟨⟨(R u65 Z440 65),Z4094,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1544,Z2594,Z3509⟩,⟨Z897,Z1813,(R u37 (R u21 Z2710 21) 37),Z3773⟩,⟨(R u21 Z1049 21),Z2009,Z2907,(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1314 u58 58),Z2382,(R Z3237 u59 59)⟩,⟨⟨Z512,Z4111,Z512,Z512⟩,Z1597,Z2647,Z3569⟩,⟨Z930,(R Z1869 u108 108),Z2777,Z3821⟩,⟨(R u21 Z1083 21),Z2064,(R u121 Z2940 121),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2430 u79 79) u112 112),(R u96 Z3303 96)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4137 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2663,Z3641⟩,⟨Z968,(R u37 Z1907 37),Z2813,Z3861⟩,⟨(R u21 Z1140 21),(R (R u106 Z2166 106) u108 108),Z3052,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z258,Z4062,Z258,Z258⟩,Z1496,(R Z2562 u58 58),Z3341⟩,⟨⟨Z736,Z4154,Z736,Z736⟩,Z1765,Z2685,Z3721⟩,⟨Z1012,(R u37 Z1959 37),Z2853,Z3883⟩,⟨Z1195,(R (R Z2220 u108 108) u123 123),(R u121 Z3137 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1277 121),Z2325,Z3206⟩,⟨⟨(R u65 Z450 65),Z4098,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1566,(R Z2618 u59 59),Z3519⟩,⟨Z903,(R u44 Z1820 44),(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨(R u85 Z1062 85),Z2025,Z2911,(R (R Z3940 u78 78) u79 79)⟩⟩,⟨⟨⟨Z87,Z4030,Z87,Z87⟩,(R Z1336 u92 92),Z2389,Z3257⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,(R u96 (R u80 Z1642 80) 96),Z2651,Z3575⟩,⟨Z936,(R u101 Z1889 101),Z2792,Z3827⟩,⟨(R u85 Z1105 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2944 121),(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R Z1393 u123 123),(R u44 Z2436 44),Z3317⟩,⟨⟨Z621,Z4141,Z621,Z621⟩,Z1728,Z2667,Z3661⟩,⟨Z972,(R u37 Z1912 37),Z2824,Z3866⟩,⟨(R u21 Z1144 21),Z2170,(R (R Z3100 u92 92) u123 123),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4080,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,Z1510,(R Z2566 u58 58),Z3456⟩,⟨⟨Z830,Z4158,Z830,Z830⟩,Z1785,Z2689,Z3735⟩,⟨Z1016,(R u37 Z1970 37),Z2858,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u96 Z1213 96),(R u44 Z2229 44),Z3155,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4016,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1290,Z2343,Z3210⟩,⟨⟨Z476,Z4102,Z476,Z476⟩,Z1572,Z2627,Z3525⟩,⟨Z922,Z1848,Z2753,Z3787⟩,⟨(R u85 Z1068 85),Z2029,(R u57 Z2926 57),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1341,Z2394,(R Z3262 u123 123)⟩,⟨⟨(R u76 Z546 76),Z4129,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 (R Z1654 u92 92) 96),Z2655,Z3587⟩,⟨Z945,(R u101 Z1894 101),Z2796,Z3833⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R u121 (R u106 Z2975 106) 121),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4053,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1409,Z2488,Z3323⟩,⟨⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z4146,(R (R (R Z668 u69 69) u78 78) u79 79),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,(R u106 Z1752 106),Z2677,Z3668⟩,⟨Z983,(R u101 Z1934 101),Z2838,Z3875⟩,⟨(R u85 Z1159 85),(R u44 Z2179 44),Z3105,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u79 79),(R Z4086 u112 112),(R (R (R Z348 u69 69) u72 72) u79 79),(R (R (R Z348 u69 69) u72 72) u79 79)⟩,Z1520,Z2583,Z3467⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4162,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1798,Z2693,Z3756⟩,⟨Z1028,(R u101 Z1987 101),(R Z2880 u64 64),(R Z3901 u72 72)⟩,⟨Z1221,Z2276,(R (R Z3180 u58 58) u64 64),(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1239 57),(R u101 Z2307 101),Z3188⟩,⟨⟨Z429,Z4091,Z429,Z429⟩,(R u96 Z1537 96),Z2591,Z3501⟩,⟨⟨Z883,Z4167,Z883,Z883⟩,Z1809,Z2698,Z3762⟩,⟨(R Z1039 u92 92),(R u101 Z1998 101),Z2889,(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1311 u58 58),(R u106 Z2361 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4108,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R u96 Z1586 96),(R Z2644 u123 123),Z3564⟩,⟨Z927,(R Z1865 u108 108),Z2768,Z3816⟩,⟨(R u21 Z1078 21),Z2049,(R u121 Z2933 121),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4041 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1367 u59 59),Z2404,(R u96 Z3297 96)⟩,⟨⟨(R Z564 u79 79),(R Z4134 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2660,Z3632⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z2806,Z3858⟩,⟨(R u21 Z1130 21),(R u106 Z2163 106),(R u121 (R u106 Z2980 106) 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z183,Z4059,Z183,Z183⟩,(R u85 Z1475 85),Z2541,Z3335⟩,⟨⟨Z690,Z4151,Z690,Z690⟩,Z1757,Z2682,Z3716⟩,⟨Z989,(R u101 Z1941 101),Z2849,Z3880⟩,⟨Z1180,Z2214,(R u57 Z3118 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3202⟩,⟨⟨(R u65 Z443 65),Z4095,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1551 u78 78),(R Z2615 u59 59),Z3512⟩,⟨Z898,Z1814,(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,Z2908,(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1319,Z2385,Z3247⟩,⟨⟨Z524,Z4112,Z524,Z524⟩,(R Z1605 u79 79),Z2648,Z3570⟩,⟨Z932,(R Z1870 u108 108),Z2778,Z3823⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),(R u121 Z2941 121),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2431 u79 79) u112 112),(R u96 Z3305 96)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4138 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u101 (R u65 Z1704 65) 101),Z2664,Z3642⟩,⟨Z969,(R u37 Z1908 37),Z2814,Z3862⟩,⟨(R u21 Z1141 21),(R (R u106 Z2167 106) u108 108),(R u44 Z3072 44),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z261,Z4063,Z261,Z261⟩,Z1500,(R Z2563 u58 58),Z3349⟩,⟨⟨(R Z747 u16 16),Z4155,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1771,Z2686,Z3722⟩,⟨Z1013,(R u37 Z1960 37),Z2854,Z3884⟩,⟨Z1198,(R (R Z2221 u108 108) u123 123),(R u121 Z3138 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1282,Z2329,Z3207⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1569,(R Z2619 u59 59),Z3521⟩,⟨Z906,Z1822,(R u101 (R u85 Z2742 85) 101),Z3783⟩,⟨(R u85 Z1064 85),Z2026,(R u57 Z2923 57),(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R Z1337 u92 92),Z2390,(R Z3258 u123 123)⟩,⟨⟨(R Z534 u12 12),Z4126,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u96 (R u80 Z1646 80) 96),Z2652,Z3577⟩,⟨Z941,(R u101 Z1890 101),Z2793,Z3828⟩,⟨(R u85 Z1106 85),(R u121 (R u106 Z2096 106) 121),(R (R u121 Z2945 121) u123 123),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,Z1396,Z2437,Z3318⟩,⟨⟨Z622,Z4143,Z622,Z622⟩,(R Z1734 u42 42),Z2674,Z3663⟩,⟨Z979,(R u37 Z1913 37),Z2829,Z3868⟩,⟨Z1154,(R u44 Z2172 44),(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z305,Z4083,Z305,Z305⟩,Z1517,(R Z2567 u58 58),Z3458⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4159,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1787,Z2690,Z3739⟩,⟨Z1018,Z1983,Z2859,(R Z3898 u72 72)⟩,⟨Z1215,(R u44 Z2231 44),Z3158,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1294,Z2344,Z3211⟩,⟨⟨(R u76 Z488 76),Z4104,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1573,Z2630,Z3534⟩,⟨Z923,Z1854,Z2764,Z3789⟩,⟨(R u85 Z1069 85),Z2030,(R u57 Z2927 57),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1346,Z2398,(R Z3263 u123 123)⟩,⟨⟨(R u76 Z547 76),Z4130,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1659,Z2656,Z3591⟩,⟨Z946,(R u101 Z1895 101),Z2797,Z3835⟩,⟨(R u85 Z1111 85),(R u121 Z2109 121),(R u121 Z2976 121),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4055,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1420 u12 12) u32 32),(R u57 Z2490 57),Z3325⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4147,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u106 Z1753 106),Z2678,Z3670⟩,⟨Z984,(R u101 Z1936 101),Z2839,Z3876⟩,⟨(R u85 Z1166 85),Z2188,(R u57 Z3106 57),Z3981⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u79 79),Z4087,(R (R (R Z350 u69 69) u72 72) u79 79),(R (R (R Z350 u69 69) u72 72) u79 79)⟩,(R Z1524 u32 32),Z2586,Z3488⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4163,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1799,Z2694,Z3758⟩,⟨Z1031,(R u101 Z1988 101),(R Z2881 u64 64),(R Z3905 u72 72)⟩,⟨(R u96 Z1223 96),(R u37 Z2278 37),(R (R Z3181 u58 58) u64 64),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
