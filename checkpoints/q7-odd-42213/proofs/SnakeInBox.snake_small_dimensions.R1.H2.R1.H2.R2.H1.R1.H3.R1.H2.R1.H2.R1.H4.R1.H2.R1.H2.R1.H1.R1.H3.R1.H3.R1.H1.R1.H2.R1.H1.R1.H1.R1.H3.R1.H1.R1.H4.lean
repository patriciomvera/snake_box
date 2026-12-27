import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 1695949) (lf 16712016073)) (node (node (lf 15944059559941) (lf 138548129792016) (lf 15944059559941) (lf 15944059559941)) (lf 12819226791) (lf 15101206729) (lf 1892567)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 53332555702301) (lf 3244301)) (node (node (lf 86441664369572614550798358) (lf 138553498501216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 97926090784102505085681668) (lf 15101313244) (lf 3244351))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 5167947789) (lf 13429788191944845393964)) (node (node (lf 113811198713999) (lf 136349911810076) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 12544182333624451366932) (lf 8389615709)) (node (node (lf 10134659209) (lf 14362894422) (lf 10134659209) (lf 10134659209)) (lf 12685107357) (lf 123709890863261) (lf 3359007)) (node (node (lf 1297089471455674396) (lf 16913358972) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 56630151028807) (lf 130307766132933) (lf 3408201))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 7449747535) (lf 16040911055)) (node (node (lf 1543675923) (lf 136350046027806) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782372) (lf 12617996332616565440534) (lf 8523833439)) (node (node (lf 102815008776339) (lf 116561655005256) (lf 102815008776339) (lf 102815008776339)) (lf 8523341871) (lf 52232909938719) (lf 3424553)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 13208364209916567371814) (lf 3490133))) (node (node (node (lf 40134925950981) (lf 3539327) (lf 40134925950981) (lf 40134925950981)) (lf 12684992653) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 46732801122309) (lf 98967321215016) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973103820838) (lf 6376087635) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 136353669906516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1540272) (lf 122610245099679) (lf 3424565)) (node (lf 6912548903) (lf 110514274869385) (lf 15638257893) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 57728186064937) (lf 1695939) (lf 9150634525732254580904)) (node (node (lf 9887797121271134789636) (lf 92369446043676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452239) (lf 8265082710607389065360) (lf 8120901689)) (node (node (lf 2080563207) (lf 125356405981236) (lf 2080563207) (lf 2080563207)) (lf 104466222637210) (lf 68725718556701) (lf 3358995)) (node (node (lf 122608365592727) (lf 15772450916) (lf 122608365592727) (lf 122608365592727)) (lf 125907840344261) (lf 6913040483) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 15906513101) (lf 16980484301)) (node (node (lf 927837190414786694) (lf 92369580261406) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879653521) (lf 14765695172) (lf 8389501021)) (node (node (lf 10067542152) (lf 15302418532) (lf 10067542152) (lf 10067542152)) (lf 12685058205) (lf 139103053717661) (lf 3178785)) (node (node (lf 417827) (lf 139654620758136) (lf 417827) (lf 417827)) (lf 56630687948871) (lf 129757943210148) (lf 3195211))) (node (node (node (lf 11208302727) (lf 3342715) (lf 11208302727) (lf 11208302727)) (lf 3020201997) (lf 7449862223) (lf 16040714415)) (node (node (lf 82814444134824463330082835) (lf 12080021539) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608667668) (lf 66526426882133) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 126457259802696) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325179) (lf 69825364418591) (lf 3162411)) (node (lf 125906229469349) (lf 1646665) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 9731907719) (lf 85771570872336) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 53331750363153) (lf 1007715)) (node (node (lf 14295408787) (lf 116559507521576) (lf 14295408787) (lf 14295408787)) (lf 1396149972701069334) (lf 14967087323) (lf 3252619)) (node (node (lf 121508719730843) (lf 125358687682646) (lf 121508719730843) (lf 121508719730843)) (lf 680003) (lf 8265145767599913156766) (lf 3359031)) (node (lf 88859811084653856798556166) (lf 1044949476249747652) (lf 16712016103) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 89464347826477860678582280) (lf 1925339) (lf 876643)) (node (node (lf 918828892453707908) (lf 109961632350236) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 6107619411) (lf 8389615707)) (node (node (lf 10256777031044682629126) (lf 136351522422836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570860061) (lf 123709890977949) (lf 3277079)) (node (node (lf 999903581552459918) (lf 15435915366) (lf 999903581552459918) (lf 999903581552459918)) (lf 125907571875973) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 13758931085) (lf 139104127590573)) (node (node (lf 82209907356971112272592904) (lf 109961766567966) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3557187603) (lf 120960574849172) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 1597547) (lf 32437673631771) (lf 32437673631771)) (lf 16980091037) (lf 9298154428528259072156) (lf 3195173)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 1892455) (lf 3342667))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 14966989007) (lf 16040960209)) (node (node (lf 84672462880915) (lf 14362001443) (lf 84672462880915) (lf 84672462880915)) (lf 12617949332) (lf 53332287332425) (lf 140203706269886)) (node (node (lf 51129237069845) (lf 138551887888456) (lf 51129237069845) (lf 51129237069845)) (lf 140200551768223) (lf 140202833862875) (lf 3309867)) (node (lf 810742502202318980) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3359067))) (node (node (node (lf 110512261111943) (lf 9664225296) (lf 110512261111943) (lf 110512261111943)) (lf 4228243471) (lf 14027448521) (lf 811059)) (node (node (lf 14295474325) (lf 126455112319016) (lf 14295474325) (lf 14295474325)) (lf 66524279119913) (lf 1810525) (lf 3350935)) (node (node (lf 990895282651824268) (lf 136353804124246) (lf 990895282651824268) (lf 990895282651824268)) (lf 1613893) (lf 9371950412022486253726) (lf 3522871)) (node (lf 127005338427527) (lf 1044949476249731208) (lf 136904835915945) (lf 3162467)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 128104984289445) (lf 6241787981) (lf 1941613)) (node (node (lf 25840603750407) (lf 125354795368476) (lf 25840603750407) (lf 25840603750407)) (lf 11879702673) (lf 51132995510293) (lf 8255135803)) (node (node (lf 14429708439) (lf 13423370312) (lf 14429708439) (lf 14429708439)) (lf 68723570745373) (lf 123709890928845) (lf 3375389)) (node (node (lf 53328528793629) (lf 139653412798566) (lf 53328528793629) (lf 53328528793629)) (lf 8412634141899923931268) (lf 13134568226422340206628) (lf 3227975))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 8707854109071898083468) (lf 69826438291503)) (node (node (lf 936828446616682632) (lf 125354929586206) (lf 936828446616682632) (lf 936828446616682632)) (lf 31339638579237) (lf 12617996333166656897094) (lf 16980345020)) (node (node (lf 10404369013426501148690) (lf 16912449603) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 69825498701911) (lf 3211559)) (node (lf 29140078338053) (lf 127008023060679) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 13893165199) (lf 15906709681)) (node (node (lf 46732801122323) (lf 1925155) (lf 46732801122323) (lf 46732801122323)) (lf 3825623063) (lf 1794139) (lf 8389599329)) (node (node (lf 51129505521685) (lf 125358553464916) (lf 51129505521685) (lf 51129505521685)) (lf 12752224432) (lf 123710025162911) (lf 3211569)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 66527500738633) (lf 3277149))) (node (node (node (lf 11342585993) (lf 123154966773776) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 123709085556937) (lf 2040039)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 8254890043) (lf 51133398294557) (lf 3547567)) (node (node (lf 34636831121431) (lf 126458870415456) (lf 34636831121431) (lf 34636831121431)) (lf 46734143692805) (lf 106389051217826615441096736) (lf 3244349)) (node (lf 31338833174565) (lf 745551) (lf 15638241449) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (lf 31339370061861) (lf 1679555) (lf 16712016041)) (node (node (lf 24740957921293) (lf 139647641436176) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 123709085524113) (lf 2039929)) (node (node (lf 2080563219) (lf 116560312827956) (lf 2080563219) (lf 2080563219)) (lf 12819341499) (lf 68725987057693) (lf 3211535)) (node (node (lf 86441664369572614550798350) (lf 139653010145376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 97926681079912863791333380) (lf 123709958095056) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 7315628109) (lf 16980484325)) (node (node (lf 96217938911367) (lf 138548935098396) (lf 96217938911367) (lf 96217938911367)) (lf 1450157) (lf 12544200348022960848916) (lf 8389615677)) (node (node (lf 10067542152) (lf 15033172035) (lf 10067542152) (lf 10067542152)) (lf 16980091067) (lf 139103322218653) (lf 3440927)) (node (node (lf 1297089471455674384) (lf 17046683755) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 56630687899719) (lf 130307766132901) (lf 3457353))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 6375989319) (lf 16040911023)) (node (node (lf 3422724115) (lf 138549069316126) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782356) (lf 122060220711062) (lf 8523735103)) (node (node (lf 837756402579759250) (lf 117661166649416) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341855) (lf 69825364451359) (lf 3457321)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 13208337187768711561254) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 3178881) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 53331750412361) (lf 130857723101360)) (node (node (lf 10182836931262867980292) (lf 11274838056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396149973103820822) (lf 8255168603) (lf 3187075)) (node (node (lf 85837127663780156267462668) (lf 138552693194836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1597507) (lf 140202699612319) (lf 3473717)) (node (lf 56627600613383) (lf 128106595147913) (lf 136904835916005) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 89464347826477860678582308) (lf 1794255) (lf 1925227)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 5839167571) (lf 1693419987324829752)) (node (node (lf 47830836371463) (lf 126455917625396) (lf 47830836371463) (lf 47830836371463)) (lf 1548349) (lf 105181121531399715726917660) (lf 3490067)) (node (node (lf 855771350710796430) (lf 136354743648356) (lf 855771350710796430) (lf 855771350710796430)) (lf 112713432342661) (lf 106993846205060452603936802) (lf 3178821))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 14027432077) (lf 16980484269)) (node (node (lf 927837191354310790) (lf 98966650126366) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450129) (lf 14765695124) (lf 8389500989)) (node (node (lf 1228936) (lf 15435874371) (lf 1228936) (lf 1228936)) (lf 16980091061) (lf 139103053652125) (lf 3211553)) (node (node (lf 811043) (lf 139654889193596) (lf 811043) (lf 811043)) (lf 56630687883271) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (lf 7315234853) (lf 6375989263) (lf 140203773452463)) (node (node (lf 10134659219) (lf 1597475) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 53332287348809) (lf 14093884496544365527102)) (node (node (lf 981886983952621714) (lf 13422649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819226783) (lf 69825364353055) (lf 3195179)) (node (lf 125905424130181) (lf 44535120453701) (lf 1908841) (lf 3473751))) (node (node (node (lf 92918464454791) (lf 86871082516496) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 12396644407632502292552) (lf 1007699)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 3825639465) (lf 14832853147) (lf 3260675)) (node (node (lf 846763051944411276) (lf 126458199326806) (lf 846763051944411276) (lf 846763051944411276)) (lf 811075) (lf 9371954918371161194654) (lf 3408183)) (node (lf 96218610196615) (lf 936859236700815496) (lf 15638257865) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 89464347826477860678565896) (lf 1053962173398220994) (lf 1007723)) (node (node (lf 17043571204103) (lf 116558702215196) (lf 17043571204103) (lf 17043571204103)) (lf 1369121227842879504) (lf 5839151123) (lf 8389615675)) (node (node (lf 10671546515) (lf 138550545711156) (lf 10671546515) (lf 10671546515)) (lf 33538661785629) (lf 139103053766869) (lf 3244315)) (node (node (lf 999903581552427150) (lf 15772467302) (lf 999903581552427150) (lf 999903581552427150)) (lf 125908377247941) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 82209907429028706310520840) (lf 116558836432926) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 483379) (lf 1761367) (lf 139104127525053)) (node (node (lf 50029859676187) (lf 1925315) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971885) (lf 1826911) (lf 3227941)) (node (lf 29139809902597) (lf 118211393167559) (lf 61029942616163) (lf 3178833))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 16040730831) (lf 16040960177)) (node (node (lf 1220629) (lf 15033172003) (lf 1220629) (lf 1220629)) (lf 12148048020) (lf 66526963769429) (lf 8523849849)) (node (node (lf 51129237069837) (lf 139651399532616) (lf 51129237069837) (lf 51129237069837)) (lf 1144019321196232862) (lf 123710025195679) (lf 3326251)) (node (lf 1026915284316102788) (lf 99135164195684672269221896) (lf 66527500755017) (lf 3440987))) (node (node (node (lf 9731907717) (lf 13087408144) (lf 9731907717) (lf 9731907717)) (lf 7449600047) (lf 15101206735) (lf 679987)) (node (node (lf 12147925125) (lf 11275165736) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 53332555817045) (lf 3416479)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 46734412161093) (lf 1843297) (lf 3359035)) (node (lf 95668787273862) (lf 647245) (lf 128108608430249) (lf 3195235)))) (node (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (lf 128104447385737) (lf 7315529805) (lf 68726792429645)) (node (node (lf 9961593105864873598982) (lf 126454307012636) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1450159) (lf 12544200349672429731908) (lf 114248139091603012690067514)) (node (node (lf 14429642887) (lf 14227767363) (lf 14429642887) (lf 14429642887)) (lf 11658900734477227884572) (lf 139103322218709) (lf 3440925)) (node (node (lf 53328528793617) (lf 16643981419) (lf 53328528793617) (lf 53328528793617)) (lf 8412670172895966150788) (lf 13134550210374361710628) (lf 3260743))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 936845489248256140) (lf 126454441230366) (lf 936845489248256140) (lf 936845489248256140)) (lf 29140480991253) (lf 12617996333166656897046) (lf 139104060407996)) (node (node (lf 87421711769747) (lf 16913031292) (lf 87421711769747) (lf 87421711769747)) (lf 4228341791) (lf 53332690001951) (lf 3309863)) (node (lf 55528894341157) (lf 118210990497927) (lf 56631493189671) (lf 3391829))) (node (node (node (lf 22541129293831) (lf 3408255) (lf 22541129293831) (lf 22541129293831)) (lf 12684992677) (lf 16040845519) (lf 15638077617)) (node (node (lf 29139004465157) (lf 16643981347) (lf 29139004465157) (lf 29139004465157)) (lf 3825524759) (lf 6376104027) (lf 211114689265784)) (node (node (lf 33537050976269) (lf 126458065109076) (lf 33537050976269) (lf 33537050976269)) (lf 1556668) (lf 140202833862863) (lf 3244337)) (node (lf 3154452519) (lf 99135754527527676485861384) (lf 66527500738601) (lf 3342685))) (node (node (node (lf 13490069641) (lf 126453501706256) (lf 13490069641) (lf 13490069641)) (lf 12819243183) (lf 14027432137) (lf 2040023)) (node (node (lf 117108525670533) (lf 139649252048936) (lf 117108525670533) (lf 117108525670533)) (lf 4228341787) (lf 53332555767885) (lf 3383707)) (node (node (lf 34636696870935) (lf 15033262176) (lf 34636696870935) (lf 34636696870935)) (lf 55530236715013) (lf 123710025212113) (lf 3277117)) (node (lf 22542605918217) (lf 876623) (lf 136904835899593) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 1794253) (lf 15638012073)) (node (node (lf 42333143965709) (lf 86871887822876) (lf 42333143965709) (lf 42333143965709)) (lf 12819226767) (lf 14027399313) (lf 8121032793)) (node (node (lf 47830836371475) (lf 117659824472116) (lf 47830836371475) (lf 47830836371475)) (lf 12685107355) (lf 68725718556749) (lf 3244303)) (node (node (lf 86441664369572614550765582) (lf 126459138850916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 97926681115943859833552900) (lf 15101313232) (lf 3326271))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 14027432133) (lf 15906676941)) (node (node (lf 113810124955783) (lf 139648446742556) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 12544200349672429617172) (lf 68727732019261)) (node (node (lf 10067542152) (lf 15033983072) (lf 10067542152) (lf 10067542152)) (lf 139100906021045) (lf 139103053717709) (lf 3490079)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 47833655336967) (lf 128108474179749) (lf 3490121))) (node (node (node (lf 9597689991) (lf 3277179) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 7449731143) (lf 17114718415)) (node (node (lf 1812127763) (lf 139648580960286) (lf 1812127763) (lf 1812127763)) (lf 11363446580124630417428) (lf 53332287348821) (lf 8523604031)) (node (node (lf 981871590655615122) (lf 123158724870216) (lf 981871590655615122) (lf 981871590655615122)) (lf 11732696719070832476190) (lf 69825364418639) (lf 3506473)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 13208364209916567142438) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 3211649) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1433647) (lf 44535523123217) (lf 130857454665904)) (node (node (lf 10537312403) (lf 13087604776) (lf 10537312403) (lf 10537312403)) (lf 1396146674166186006) (lf 8255135771) (lf 3195139)) (node (node (lf 85837127663781805736230924) (lf 139652204838996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 565315) (lf 122609976598687) (lf 3506485)) (node (lf 6912598055) (lf 114912455598217) (lf 128108608659657) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 89464347790445215167578120) (lf 1925327) (lf 893035)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 6107603027) (lf 2040040)) (node (node (lf 5838725143) (lf 12080472116) (lf 5838725143) (lf 5838725143)) (lf 33539064504349) (lf 123709890978005) (lf 3178773)) (node (node (lf 999886538786652302) (lf 138553766936676) (lf 999886538786652302) (lf 999886538786652302)) (lf 125908377215173) (lf 1876069) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3506547) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 14832738501) (lf 15906480301)) (node (node (lf 1187857) (lf 10603749406) (lf 1187857) (lf 1187857)) (lf 434227) (lf 14295793812) (lf 8389369917)) (node (node (lf 1212552) (lf 15436636262) (lf 1212552) (lf 1212552)) (lf 12684992669) (lf 8265136760400524181660) (lf 3244321)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 127558718357668) (lf 3260747))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 7449731087) (lf 140203773255855)) (node (node (lf 10403094675) (lf 13422362659) (lf 10403094675) (lf 10403094675)) (lf 103366241058964) (lf 66526963769431) (lf 17114587327)) (node (node (lf 1286173) (lf 15772221512) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 105785658228184424664121374) (lf 3244331)) (node (lf 125906229502117) (lf 48933166964805) (lf 66527500755045) (lf 3490135))) (node (node (node (lf 11342520455) (lf 92368640737296) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 10537312389) (lf 123156577386536) (lf 10537312389) (lf 10537312389)) (lf 8120639541) (lf 14967070875) (lf 3293443)) (node (node (lf 990878240020267148) (lf 14362173526) (lf 990878240020267148) (lf 990878240020267148)) (lf 1614019) (lf 9371954918371161129118) (lf 3473719)) (node (lf 127005338443943) (lf 1044945627757707400) (lf 15638257833) (lf 3514795)))) (node (node (node (node (lf 106662426886276) (lf 3195245) (lf 106662426886276) (lf 106662426886276)) (lf 92919941079177) (lf 1679437) (lf 1941739)) (node (node (lf 25840603766799) (lf 117658213859356) (lf 25840603766799) (lf 25840603766799)) (lf 11879702697) (lf 6107586579) (lf 8523833435)) (node (node (lf 14429642899) (lf 139650057355316) (lf 14429642899) (lf 14429642899)) (lf 68723570810925) (lf 121510733455517) (lf 3277083)) (node (node (lf 8191210140077751713934) (lf 136354877866086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377182341) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 14832738445) (lf 1957999)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 417811) (lf 48934106488855) (lf 16980476124)) (node (node (lf 10404368998033204142098) (lf 16643981379) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971869) (lf 53332690034775) (lf 3309861)) (node (lf 55528894308389) (lf 127007486189767) (lf 57731273252903) (lf 3211601))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 14966972615) (lf 16040927409)) (node (node (lf 29139004465171) (lf 15301640227) (lf 29139004465171) (lf 29139004465171)) (lf 103366241058964) (lf 66526426865737) (lf 8523849825)) (node (node (lf 51131384569883) (lf 117661971955796) (lf 51131384569883) (lf 51131384569883)) (lf 12819341489) (lf 123710025162959) (lf 3522863)) (node (lf 1026919682362613892) (lf 99135754491495030974873608) (lf 66527500754985) (lf 3178845))) (node (node (node (lf 11342520453) (lf 109960827043856) (lf 11342520453) (lf 11342520453)) (lf 7449468943) (lf 123709085573265) (lf 1666398938913718322)) (node (node (lf 14295408773) (lf 15771959336) (lf 14295408773) (lf 14295408773)) (lf 4228358203) (lf 53332555816989) (lf 3482023)) (node (node (lf 18144022454295) (lf 139652339056726) (lf 18144022454295) (lf 18144022454295)) (lf 55530505183301) (lf 6510338141) (lf 3506491)) (node (lf 126455515504774) (lf 745549) (lf 16712016101) (lf 3228003)))) (node (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (lf 128104984289417) (lf 6241755205) (lf 68726792429613)) (node (node (lf 87420906365063) (lf 10469859356) (lf 87420906365063) (lf 87420906365063)) (lf 11879686313) (lf 102762089264516544363790356) (lf 2072701)) (node (node (lf 118208171532423) (lf 14228676692) (lf 118208171532423) (lf 118208171532423)) (lf 11658900734476825231388) (lf 123709890928797) (lf 3490077)) (node (node (lf 53328528777233) (lf 16644923512) (lf 53328528777233) (lf 53328528777233)) (lf 1630279) (lf 13134568224772871192612) (lf 3342663))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (lf 1925307) (lf 5436465223) (lf 13503584176538449985582)) (node (node (lf 936845489248256136) (lf 10604077086) (lf 936845489248256136) (lf 936845489248256136)) (lf 33538930286629) (lf 12617969311018801217558) (lf 139104060407996)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 8523341883) (lf 69825498701855) (lf 3375401)) (node (lf 55528894275589) (lf 127007083520135) (lf 61029808136231) (lf 3424597))) (node (node (node (lf 40134925950983) (lf 3441023) (lf 40134925950983) (lf 40134925950983)) (lf 11611185293) (lf 14966972559) (lf 130857723298000)) (node (node (lf 46731190509573) (lf 16912449571) (lf 46731190509573) (lf 46731190509573)) (lf 3422871575) (lf 8255152219) (lf 211114689265760)) (node (node (lf 85835946946058649289785356) (lf 14227955796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12752224432) (lf 123710025097375) (lf 3375413)) (node (lf 56628003282983) (lf 114912455614661) (lf 57731139051561) (lf 3211615))) (node (node (node (lf 13490266249) (lf 15771762704) (lf 13490266249) (lf 13490266249)) (lf 11879702671) (lf 15101206733) (lf 2089191)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 8254906427) (lf 68725987057749) (lf 3178761)) (node (node (lf 52231030431771) (lf 15772418144) (lf 52231030431771) (lf 52231030431771)) (lf 55531042086981) (lf 123709958095056) (lf 3326269)) (node (lf 57727112241189) (lf 876635) (lf 136904835899561) (lf 3391845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 31339370061833) (lf 1925325) (lf 136904835670185)) (node (node (lf 9887797121270329483268) (lf 10469269532) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 15101206673) (lf 8121032761)) (node (node (lf 5838659603) (lf 123157382692916) (lf 5838659603) (lf 5838659603)) (lf 12819325083) (lf 51132995575837) (lf 3522833)) (node (node (lf 122606218076311) (lf 15301697636) (lf 122606218076311) (lf 122606218076311)) (lf 117111747322053) (lf 15101296848) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 14832771277) (lf 15906676909)) (node (node (lf 113811198828687) (lf 10603487262) (lf 113811198828687) (lf 113811198828687)) (lf 1450153) (lf 121510330671253) (lf 68727731888189)) (node (node (lf 1228948) (lf 15301640259) (lf 1228948) (lf 1228948)) (lf 12685058221) (lf 121510330736797) (lf 3522847)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 56629748359175) (lf 129757943210180) (lf 3162443))) (node (node (node (lf 10134560903) (lf 3309947) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 5302181903) (lf 17114718383)) (node (node (lf 3422740499) (lf 11274616867) (lf 3422740499) (lf 3422740499)) (lf 11363464594523139899412) (lf 48934106603593) (lf 69827243532351)) (node (node (lf 981886983952629915) (lf 125357748158536) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325087) (lf 52232641437727) (lf 3522857)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 13208364209366475784230) (lf 3408215))) (node (node (node (lf 9740205152082650513412) (lf 3342721) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 3288719399) (lf 53331750395977) (lf 129757943038128)) (node (node (lf 12147925139) (lf 109962437656616) (lf 12147925139) (lf 12147925139)) (lf 1396149973103722518) (lf 104576584825608357357961242) (lf 3227907)) (node (node (lf 121506572230805) (lf 123159664394326) (lf 121506572230805) (lf 121506572230805)) (lf 581699) (lf 140202699514015) (lf 3522869)) (node (lf 6912532487) (lf 128106595131529) (lf 128108608659625) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 1204359) (lf 1204359)) (lf 89464347826474012186542088) (lf 1794243) (lf 909419)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 5704933395) (lf 8523849851)) (node (node (lf 5838659591) (lf 15772057652) (lf 5838659591) (lf 5838659591)) (lf 68723570860085) (lf 139103322218715) (lf 3227925)) (node (node (lf 999903581552459926) (lf 139653278580836) (lf 999903581552459926) (lf 999903581552459926)) (lf 117111478853765) (lf 59930162520133) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (lf 483375) (lf 15906480325) (lf 139104127590605)) (node (node (lf 26940249612297) (lf 13087522846) (lf 26940249612297) (lf 26940249612297)) (lf 3959857203) (lf 120960574849172) (lf 68726792364093)) (node (node (lf 17044376608787) (lf 1925187) (lf 17044376608787) (lf 17044376608787)) (lf 16980091053) (lf 9298167940976811278492) (lf 3178789)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 129757741613220) (lf 3293515))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 14227767331) (lf 10403111059) (lf 10403111059)) (lf 12617949348) (lf 66526426882121) (lf 140203773386943)) (node (node (lf 33537051025429) (lf 136352864600136) (lf 33537051025429) (lf 33537051025429)) (lf 17114325151) (lf 123710025195735) (lf 3260715)) (node (lf 125906229436549) (lf 40136939708425) (lf 57731273498697) (lf 3539287))) (node (node (node (lf 13490004103) (lf 98965710602256) (lf 13490004103) (lf 13490004103)) (lf 7449468967) (lf 123709085573321) (lf 811091)) (node (node (lf 12147990677) (lf 125355600674856) (lf 12147990677) (lf 12147990677)) (lf 8120639529) (lf 122060556427418) (lf 3326211)) (node (node (lf 990895282651873428) (lf 15772336214) (lf 990895282651873428) (lf 990895282651873428)) (lf 1630403) (lf 9371954918370892693662) (lf 3506487)) (node (lf 127004935774343) (lf 1044949476249747592) (lf 136904835915977) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 5436448837) (lf 1958123)) (node (node (lf 43432789811215) (lf 123155772080156) (lf 43432789811215) (lf 43432789811215)) (lf 11879702697) (lf 1744981) (lf 8523833403)) (node (node (lf 10671546503) (lf 13422362691) (lf 10671546503) (lf 10671546503)) (lf 68723570810909) (lf 139103053766813) (lf 3326235)) (node (node (lf 18144022470673) (lf 138553901154406) (lf 18144022470673) (lf 18144022470673)) (lf 7822338331541218279556) (lf 13134568226422340206660) (lf 3211591))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 15906480269) (lf 69826438291535)) (node (node (lf 792713258540826760) (lf 123155906297886) (lf 792713258540826760) (lf 792713258540826760)) (lf 1482805) (lf 52232641372183) (lf 16980476092)) (node (node (lf 10404369013426501156891) (lf 16644595832) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9298010295745849426076) (lf 53332690001999) (lf 3326245)) (node (lf 55528088969221) (lf 113812943986823) (lf 61029808365639) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 16040714439) (lf 15906709713)) (node (node (lf 46731190509587) (lf 15435874339) (lf 46731190509587) (lf 46731190509587)) (lf 4228325427) (lf 66526963769417) (lf 8523817057)) (node (node (lf 33537319477269) (lf 123159530176596) (lf 33537319477269) (lf 33537319477269)) (lf 12752224432) (lf 140202833862871) (lf 3178801)) (node (lf 1026919682631049348) (lf 99135754527523827993837576) (lf 57731273269289) (lf 3244381))) (node (node (node (lf 13490004101) (lf 117657408552976) (lf 13490004101) (lf 13490004101)) (lf 91277957943850287122137102) (lf 14027448465) (lf 2089209)) (node (node (lf 14295670933) (lf 136350717116456) (lf 14295670933) (lf 14295670933)) (lf 4094124083) (lf 68725718605909) (lf 3514795)) (node (node (lf 34636831121435) (lf 125359358771296) (lf 34636831121435) (lf 34636831121435)) (lf 55531042054213) (lf 6510338129) (lf 3178813)) (node (lf 1384489) (lf 876621) (lf 15638241481) (lf 3309923)))) (node (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 96217938927759) (lf 15771861020) (lf 96217938927759) (lf 96217938927759)) (lf 11879686313) (lf 12544200349672429731860) (lf 8389615725)) (node (node (lf 963857191810515078) (lf 14362001475) (lf 963857191810515078) (lf 963857191810515078)) (lf 12685107381) (lf 139103322218701) (lf 3522845)) (node (node (lf 1297054836638056464) (lf 16912449643) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 47834058006599) (lf 13134568226422339960868) (lf 3375433))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 128655344124076) (lf 6376005711) (lf 17114718439)) (node (node (lf 936845489248239752) (lf 15771877406) (lf 936845489248239752) (lf 936845489248239752)) (lf 33538661720085) (lf 12617996333166656798742) (lf 2089087)) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (lf 4228243487) (lf 69825364451415) (lf 3408169)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 13208364209916567371846) (lf 3473749))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (lf 15906218149) (lf 16040714383) (lf 130857723297968)) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (lf 4228177943) (lf 6241869851) (lf 211114555015264)) (node (node (lf 85837127663781805736280084) (lf 15772319828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1556656) (lf 140202833862815) (lf 3391797)) (node (lf 2751782919) (lf 128106595147973) (lf 66527500509225) (lf 3277151))) (node (node (node (lf 7379454313395251101828) (lf 136349106503696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 123709085556881) (lf 2089175)) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8254873627) (lf 53332555767837) (lf 3178765)) (node (node (lf 86440483642843358226989070) (lf 136354475212896) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 55531042021381) (lf 123709958095056) (lf 3211583)) (node (lf 31339370061863) (lf 12175328519692063703106) (lf 128108474212521) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e234dc6130d35 0x12e24d6c3a30996 0x255a4d7c3a90a6e 0x259a4d8c955099a) (w 0x26c64d884d30992 0x26ce03480730029 0x12ea4dac8390fd1 0xd3411f49b78916)) (q (w 0x1dc00a49b98692 0x213c3fe49bb80de 0x26fe42c87c4937b 0x19c417249c18f3e) (w 0x1bdc406876f0b86 0x12fc3e587cd0dea 0x1bd61d185d703c2 0x21324e1c8590ed1))) (q (q (w 0x76c170484d909e 0x1d340df82310682 0x1b9c37186e90e5e 0x2a24e2c0070dc2) (w 0xcc1cc49c78512 0x12a425586231393 0x3340a149cb8d6a 0x5c4182814a939b)) (q (w 0x154c209416d82da 0x19cc25d49cf8aba 0x274e15682e293a3 0x131c24f49d5821a) (w 0x3cc00a49d78916 0x216442b49d981ce 0x44c08b801490af 0x277608684bc93b7)))) (q (q (q (w 0x277e2aa83b30985 0x3f44f0c38f0959 0x244c311890893c7 0x258c311895893cb) (w 0xd1c1a5823e93cf 0x27ae2c485be93d3 0x1ee24f6c0f70955 0x12744f7c7c510b2)) (q (w 0x1adc4d5449d8972 0x122c24e49f18cee 0x1d8441c871a893b 0x19dc300895293e7) (w 0x191c14549f58d1a 0x62a4fbc23f1372 0xcac35c49f9869e 0x27f642c87e493f7))) (q (q (w 0x132425c89ef0941 0x209c33a49ff8916 0x20e43b04a018df6 0x203441287ca8ec3) (w 0x28164e1875c9407 0x181c3464a0785c2 0x282e42787ba9413 0x169a506c7e50af1)) (q (w 0x27f43e24a0f8c46 0x284617682c493fb 0x27ce0b289f3058d 0x4e23f5c7ed0fd5) (w 0x4e217fc4e505fe 0x20e43de4139845e 0x1ef61c384a889cb 0x70c0e48989047d))))) (q (q (q (q (w 0x28562e689769427 0x8fa50bc6010d19 0x26e44b24a19853a 0xe1c2584a1b92be) (w 0x287e1538360943b 0x161a510c76905c1 0xab45084a238902 0x289633d89749423)) (q (w 0x3dc4704a278cee 0x3dc4804a2991d2 0x3dc4b04a2b9282 0x188c35e4a2d9222) (w 0x1bde37b871c945f 0x1c764b180f71225 0x28c648a80f712c9 0xffc3a887e10f5d))) (q (q (w 0x191c11f4a338462 0x28d6191832f0c2e 0x250a51bc6b70cbe 0xd7a51cc94f0cf6) (w 0xa9c1ac4a3b9372 0x28fe323865e947b 0xd3c1af4a418c46 0x8c437887529487)) (q (w 0xbb45038a108ea7 0x1d7c4278834940f 0x281e1568a06948b 0x166a523c34f0325) (w 0x10941f74a498ce2 0x94c11f4a4b87da 0x293e427875e949b 0x1af2528c9370029)))) (q (q (q (w 0x1d92295c52b0c52 0xb14529c7c10fda 0x1efa52bc4a114ab 0x166c2508801104a) (w 0x296e19a82d094b3 0x8a23e0c7ed0f81 0x186435e4a5d854e 0x20de41c883694bf)) (q (w 0xd1c530c259047d 0x156426143478696 0x299642c880694c7 0x29a62e18a678ff6) (w 0x1282535c6230cbd 0x1d441184a6d8ce6 0x29c6278858694df 0xd4a539c55f0b09))) (q (q (w 0x160253ac3030502 0x7bc1134a7789d6 0x10b42094a798be6 0x16142c3845509d2) (w 0xa740e1822894f7 0x29fe153835e94fb 0x52523c55f148d 0x4b2540c11b022a)) (q (w 0x22bc00a4a8381de 0x46408d8115115f 0x24744ed88b2950b 0x18141538226950f) (w 0x2a2e19883609513 0x2142546c76110a1 0x149c50e4a8f9072 0x1d7c427873e943b)))))) (q (q (q (q (q (w 0x4b2548c20b0ebf 0x1be43e74a9381da 0x16b254ac7710982 0x19cc1614a97871a) (w 0x2a6e41886e69533 0x8fa54ec0070e9a 0x20e43a04a9f8666 0xc961928a9e9543)) (q (w 0xffc0038a9b0f55 0x2a7e15682c09537 0x12e2551c8310f55 0x213c3d04aa58a72) (w 0xc2c16847a18f76 0x2aa615682e0954f 0x1bba555c1b50b35 0x19bc2cb46ef8de2))) (q (q (w 0x1bcc3dd87fd0936 0x1bce3f687cc8de3 0x6d41054aad8ede 0x13fc06f849e955f) (w 0x2ace24584b89563 0x2ad633282590cb9 0x18ca55bcaad097d 0xb9255ac65d156a)) (q (w 0x1fb43d24ab9955a 0x2af630c865e9577 0xd841af832d13d1 0x2b061bb849a957f) (w 0x1a272c4e510a1 0x2882374c6e90dce 0x1e841e946fb8df6 0x27bc5524a21894a)))) (q (q (q (w 0xd62561c48b093e 0x1972562c28104f2 0x19cc24f44898912 0x10a43194ac7858a) (w 0x2882564c65f0cca 0x11843324a2188c2 0x24041bb89089597 0x1d064da8740959b)) (q (w 0x1dc23a3c6f90e8d 0x7b411f47718df2 0x1be637c8766936b 0x8c23b3ca9d0461) (w 0x19c41704a9d8e9a 0x1eae3d583fe959f 0x1cfa568c31f047d 0x20943d14ad3937a))) (q (q (w 0x2b563d084a08f47 0x1a56bc4fb0935 0x127a370c6e30dc2 0x2b6645186e389fe) (w 0x12f23a1c8250e85 0xdc424d4adb9572 0x2b7e2458aa495bb 0x83a570c2ad05c9)) (q (w 0x23ea571c1b50bba 0x2b0a572c8eb0a72 0x48a573c0df09fe 0x216439e4ae98202) (w 0x5ba576c76915d7 0x34c0934aef827e 0x2bce3b882e895e3 0x4b257ac0d3093d))))) (q (q (q (q (w 0x2ab425e4af780fa 0xc9c5684af985d2 0x2bee36a896495a3 0xb0a57ec6d51229) (w 0x1d1c1054aff940a 0x2c0e42c87fa9603 0x2c1616286710b31 0x2c1e1a1810d15f1)) (q (w 0x2c2633284290cbd 0x3e4585c25303a5 0xca416882cf06c2 0x74c129836081f3) (w 0x170a586c2d10062 0x200c407859b03f2 0xf5c2c487a50fda 0x24042eb8acd1212))) (q (q (w 0x16fc33486ca83f3 0x12f433785be8f4b 0xd6c14c8ad0961f 0x14244eb4b1186be) (w 0x1adc2d182ce9627 0x18c44dc45a38d1a 0x2c5619586b706b6 0xd6c1b082a11371)) (q (w 0x2c6612c86b6962f 0xd6c58681cd13d1 0x142424f4b1b859e 0x2c7e2408662963b) (w 0x2c8609881331465 0x1ffa3d0c7a107b5 0x19ec4824a8f951e 0xd8412982cc9647)))) (q (q (q (w 0x2c9e2a489a8964b 0x2ca64db89ef093d 0x2cae19589a115a1 0x2cb6190832d047d) (w 0xb3a597c3710b5d 0xb3a598c23503a6 0x213c4044b0d961a 0x18dc31c8a329667)) (q (w 0x2cde33785c2966b 0x12f259cc0490255 0x131c4eb8b3b93de 0xb4a59ec48b0746) (w 0x2cfe079812d0052 0x19cc2604b4193b6 0x2d0e3b687cb05d2 0x1db4365866d05d1))) (q (q (w 0x203441c882510ba 0xa6c1af4b459016 0x2b445a4c9e9168f 0x170a5a5cb1b064e) (w 0x1f3433887ed101e 0x2c6a3e6c4bd15f2 0x2d0a57cc9e9064e 0x2d0e1a1810d0a92)) (q (w 0x64c0c585530291 0x2d361af80e704fa 0x147c5a7c4790b0d 0x2d165a285c096a3) (w 0x13640af81311669 0x11f443a8413032e 0x1874331848708e6 0x1c6435886190c36))))))) (q (q (q (q (q (q (w 0x252c46689191096 0x4cc2734b538d1e 0x139627286b096ab 0xdf430d8b578946) (w 0x1ffe41c87fe96b3 0x6c43588a8f0b31 0x2d6459a8b5b8c3a 0x1f4417482b316aa)) (q (w 0x2d145a988590ed2 0x28ac143848b0a12 0xa6c169835f01a6 0xd0c086854903a6) (w 0x2244185832715a2 0x3e458688b10b12 0x17d45a5868f128e 0x7dc466894b12a2))) (q (q (w 0x28ae59f81e10b96 0x128c00e8197010d 0x1c643dc816302be 0x1f4442088590dfe) (w 0x8c40998b550e92 0x18045154b53966a 0x2d76300894c9457 0xcac2d1c5a31619)) (q (w 0x2d740fb8a2b16bf 0x28ac30089009457 0x2d861b383a31457 0x65c331848710ed) (w 0x1c64358815f0c32 0xc043b988591096 0x2cd25b1c2b30262 0x1ac4251861b091a)))) (q (q (q (w 0x2d96347884b0f72 0x186c2cc8ad30419 0x1c59a8059036e 0x404081848d0256) (w 0x16240f082e90cea 0x2d4a5b3c68f0686 0x19cc5ac8b350a86 0x21643b4882716ce)) (q (w 0x1d3441886e716ca 0x1a3c2848b5b0462 0x12341ff45438b12 0x1ee435884a30c36) (w 0x170440388591096 0x1d443f087af0a86 0xddc5ad8b630462 0x3dc14389550a12))) (q (q (w 0x1a3c169835f01a6 0x25cc0e982650536 0x2b4444a85890686 0xe9c185832b064e) (w 0x3e44b488b50742 0x17d45a58a39161a 0x172c34181f70c02 0x23444b781e106ce)) (q (w 0xe9e59f867b12da 0x1b9e25685a505a5 0x19ec5b083a71209 0x25d41d189f4874f) (w 0x19dc34682eb074e 0xcac58643a78cf6 0x1da630c86b68e9b 0x57c3e888590e31))))) (q (q (q (q (w 0x209e248813316aa 0x12a4255847d1391 0x2d0c45549c98b0e 0x243c4e788aa96a7) (w 0x2d7c4d54b5991fe 0xa8c4f44b61922a 0x8fa5b2c35b06c2 0xcbc19189e9168e)) (q (w 0x20945a188ab16ca 0x24242c485c3101a 0x2d7c4878b230bea 0x20944064b678b96) (w 0x16245a185c316d3 0x17d45a5898d1186 0x2d9c4b989131342 0x19ec33b85cb16c2))) (q (q (w 0x28ac263895896c3 0x19bc1b58589160e 0x209440685c30ce2 0x2d9e0f085cb1686) (w 0x186c246854b07fd 0x1ebc35884a30d96 0x1f8442587b910ba 0x202c3a888591072)) (q (w 0x170c1188543100e 0x162401b8b6316b6 0x25a44ec850906ee 0x24844aa88951472) (w 0x2d9c468891f12da 0x19ec2e586830d1e 0xc2c07c860103c2 0x74c16980f701a6)))) (q (q (q (w 0x17d40fb8b0d064e 0xa1c19c8265167e 0x2cf22a1c29b06be 0x28c4086854b8a12) (w 0x34c4ba89f5114a 0x150c4b78ad08ea3 0xb4c07b875116ce 0x2c3407c832703a6)) (q (w 0x19ec33b81f70bea 0x2d345684543967e 0x2be40938329063e 0x1eea425cb411636) (w 0x275c2e187bb9666 0x22cc45c85090b12 0x2c6e45a88b1110a 0xddc2c085330939))) (q (q (w 0x26242988509098e 0x25bc4a6895f113e 0x2c6c5a584070822 0x74c16980d301ee) (w 0x17d458680f9064e 0x172c0fb85430c02 0x2cfc34e81e10cf6 0x2b3426384a0893b)) (q (w 0x16122a1c3c90916 0x104c4e78b3388e6 0x27264e485190a1a 0x131c33a82d90979) (w 0x22ac4e489030916 0x20943e5882b1686 0x24242c485c3101a 0x1a3c51583c90bea)))))) (q (q (q (q (q (w 0x243c47e8b23122a 0xbac5b0849d11fe 0x7dc33b83a703c2 0x161216cc68d0b96) (w 0xc645ad43a78ab2 0x20ae2aa8584893b 0x14842c349cf88e6 0x16025a6c47d1697)) (q (w 0x2d862a78b5b8a22 0x2502403caeb100d 0xbac48a4aeb8c02 0x2db6175890896d7) (w 0x1d9a5b7c0951641 0x4c40978093012a 0x24e0cb8181030a 0x14642d283e70731))) (q (q (w 0x27b409682d3095a 0xbac4858b3f01ee 0x126a5b8c68d125a 0x14244db8b7393de) (w 0x22ec44d8549021a 0xbac485884b01f2 0x26644b5848b098e 0x26141bb86770cf6)) (q (w 0x7dc30085f51292 0x256c346892d1326 0xbac485484b96e2 0xb64425899716be) (w 0x14245b942d983ee 0x26ac2a488c296e3 0x2a3c3584b7392e6 0x294c2514b758b3e)))) (q (q (q (w 0x2de62f4868c96ef 0x49a400c8251001 0x26ca5bdc12b004e 0x26ce095812701ce) (w 0xd7a16ccb7905b1 0x2b444f48b7d84f2 0xa844f44b7f864e 0xa2a5c0c35b06c2)) (q (w 0x2dfc4f48299013e 0x2dfe5c0832715a2 0x20ca5c1cb370979 0x2e1e25f8b85937e) (w 0x166a5c4c13d0611 0xa41664b8b86e2 0x4f40b74b8d804e 0x177c2ea8948971f))) (q (q (w 0x2e4e15183609723 0x26825cac6230d6d 0x1b4c4b14b978d6e 0x166c58187c49733) (w 0x16241d18377097a 0x2e6e36989509607 0x2c325cec2ef1339 0x9ec5264b0d972a)) (q (w 0x3bc58e88a0949b 0xc9c5924b9f81a6 0xd7c14d8ad0964b 0x14cc0c94ba186b6) (w 0x2e9607b84ac9747 0x269c5d3c32b1619 0x2ea616c81f705de 0x2eae19480ef05a1))))) (q (q (q (q (w 0x26da5d6c35306ad 0x131c4eb8baf93de 0x26e45a34bb1929e 0x13a421685309767) (w 0x12042c2858707d6 0x1a742a48bb1176b 0x26525d8c8a10a12 0x253c59e8bb78cfa)) (q (w 0x1a745d889a9176a 0x25c4450850901a6 0x276c54080531182 0x3cc07b8a2d13b2) (w 0x4ac541812d0202 0xb324edc937056e 0xb644ed4b0b9616 0x2b24340860893b7))) (q (q (w 0x1a7414d835f050e 0x47a5dacad1064e 0x2c03b8bb51692 0x2b44193804703ee) (w 0x161c21986329693 0x120403f46338cc6 0xd7c1438633090e 0x2b445a48bb58536)) (q (w 0x11c34e81f7064e 0xd845c68b0a9693 0x2c2e09081f71692 0x19925a4c4290b0d) (w 0x2425c6c5f70902 0x121c05d8663086e 0xa141438b8d00fe 0x1a21bc29b06be)))) (q (q (q (w 0x20c59046ef8dde 0x2ee60cb815f02ca 0x2c945688b3f086d 0x11c5858bab05a2) (w 0xb645ce81f70242 0x153c2614b0b93b6 0x275c26387a09777 0x11f42098bbb12e2)) (q (w 0x2ef649b846108e6 0xa6c1af82870cc5 0xa8c598823e977f 0x10cc5df8ad106c2) (w 0x16142c384e90a62 0x2ef64c58377177a 0x1a740fb898b0bba 0x2f064a788a10a12))) (q (q (w 0x2f0e23e8625177d 0x130c5dd85550825 0x15240868bae978b 0x2ebe4b889d7098e) (w 0x26a44608bc3178a 0xa6c1af89f713d2 0x24dc18f832715a2 0x2c8418c8bb893ef)) (q (w 0x6140c08097012a 0x2560cb871b0e46 0xc6459a848d16a9 0x1b2c31b86391772) (w 0x142438d87d310ba 0x2a84106471b8d1e 0x26540f0871b0bae 0x2f1429984150d02)))))))) (q (q (q (q (q (q (q (w 0x24d449b899b0986 0xb3c0d68baf11b6 0x8fc4dc82f31352 0xce413d82a31182) (w 0x27dc1ad836116ca 0x1144a78bc10a12 0x22844dd80490096 0x3dc51689d910fe)) (q (w 0x26cc06980ef01ce 0xadc585812716f6 0x16416c8937173a 0x18c1ed420d93b6) (w 0x1f4e19c835a8e37 0xbbc106485d8616 0x1b4c4d0420d9752 0x29424ecc9a51367))) (q (q (w 0x11c08a867b167e 0x10dc5da49db825a 0x2b444f4811f0016 0x11c19383290656) (w 0x24cc5a08352886f 0x276c21b8aa18476 0x4b41b0831f06be 0x26e433b899c886f)) (q (w 0xd84193835f086e 0x1f361d187cc886f 0x254c24589db898e 0x10da585c96512ea) (w 0x10de106828d03ee 0x26a44608bb112e1 0x26e44f48a8100a6 0x267449b896114a2)))) (q (q (q (w 0x20242e04a818202 0x186c3fe8b35109e 0xa445b18b750b36 0x21dc28483770b12) (w 0x247c4b6894312d2 0xa3445a889511a2 0x245c51547fd8d1e 0x1ff424589db1457)) (q (w 0xd7c19c83610616 0x276e2fa8601051a 0x2bac5a0c3a316cd 0x276a543c955150e) (w 0x11cc243841309b2 0x47c319801108fa 0xadc56889e9050e 0xc9c194832b06be))) (q (q (w 0x17d4080828d06c2 0x17d45858a870d1a 0xd7c19c82b70c02 0x19dc3468101051a) (w 0x19dc55086791096 0x3dc0908a810cf6 0x10dc06980f301ce 0xca40ff82090406)) (q (w 0xd7c1b08327063e 0x2ef221bc20d051a 0x124022894f13ee 0x29444dd85090096) (w 0x267449b88a112c2 0x2dec09583290656 0x49c07b80e701a6 0x4341d18b1a926f))))) (q (q (q (q (w 0xc2c4ed87fd1456 0xa341af833906c2 0x22ca3fec5f50c02 0x1ff44aa8aeb1682) (w 0x1d4446247fd8bea 0x11cc20984d90ffa 0x18cc008806908fa 0x2b444f48287176a)) (q (w 0xcac1af82b703ee 0x3dc06983270652 0x19dc34685f50cf6 0x2882319c28d06c2) (w 0x142426383a306ee 0x257c5ae89890cc6 0x185c30a889f12de 0x19e42fa884b0c66))) (q (q (w 0x7dc49b868d0cf6 0x7fc1048203040e 0x34c5bd812b0652 0xd8421b812701ee) (w 0x2d9a101c20d051a 0x74c1d182d301ee 0x7dc30085f51456 0x230c59f8997056e)) (q (w 0x27a44b986791356 0x2684346867b1372 0xcac1938203134e 0x834146836106be) (w 0x73c169420385de 0x126c0a88180841b 0x20e43dc87230942 0x12ec3e287c910b2)))) (q (q (q (w 0x54624584c706ee 0x47a21bc5890b81 0xf5a319c00b0012 0x16242e1472395aa) (w 0x74a3e2c3a30ea3 0x1f2616984ad071a 0x1ff624085eb07dd 0x26da425c9e906bd)) (q (w 0x20e44054937898e 0x13242458b1c9017 0x26ee28d84aa9073 0x8fa4edc5330b01) (w 0x244a4fbc32f0646 0x37c58e4a218da6 0x8cc11c83369457 0x5e40bd815e9503))) (q (q (w 0x2a1e2458b2882f3 0x27da4e0c9c107b1 0xac2564aa18536 0x3d4585c12d15ab) (w 0x2ca61d184b89637 0x240426383a303f1 0x1c9e3c4872683f3 0x2d0617582ef1221)) (q (w 0x19dc4e48b531229 0x1f14481880d104a 0x24045b681f90746 0x2de430085f51216) (w 0x2d04346890f11fe 0x7fc10482070406 0x2c8c1018b4105b2 0x276a0fcc2031682)))))) (q (q (q (q (q (w 0xbac0fc41ff89e2 0x80e1de87fc83f3 0xe0c1ff8aa30f19 0x82628d89ec840f) (w 0x2e4a16cc10d1185 0xcac16847fd864e 0x209608688ba901b 0x27264a883771319)) (q (w 0x2a8e016825d03a5 0x193a4e3c45f138d 0xdbc1e3464f8c2e 0xf161b783c4878f) (w 0xe6a1e1c36f0785 0xdb41cb439b86da 0xe661b68398872f 0x187a310c60d0c41))) (q (q (w 0x69c0f4461f8c1a 0xe161b2838483d3 0xeb21c1c3650705 0xd9c1d843ad86ce) (w 0xebe1b383ae8763 0xe0231ec60f0c79 0x183c31d438186ca 0x162e308858a8c77)) (q (w 0x7020dfc1a5037d 0x1c453c41c1834a 0x2b7e2628ade94f3 0x2c623e2c5cf0f89) (w 0xdb453d4b198666 0x2b0e2628ac294f7 0x209a4e5c40f1395 0x183c59a48278a82)))) (q (q (q (w 0x27160d289c4966b 0x1a376c6ed000d 0x1bac00346e58dca 0x1bae38480c8800f) (w 0x8c2064c70b0191 0x1d2c11847098e92 0x8c63a782308e17 0xc0213bc75504ed)) (q (w 0x1dd418047498ee6 0x1d2e3d383fe8603 0xffa3a7c7a907fd 0x1ebc1ff47558f5a) (w 0xffe3d883fe8ee7 0x162a273c7d109cd 0x1fe42c547758fea 0x1ea63f9858a8f4f))) (q (q (w 0x162a3d6c7f70b15 0x20a433a458b8fe2 0x1ec641786748f5f 0x1a6a33ac82d0ce9) (w 0x212434d47d1908a 0x1a6e423869a8fe3 0x1baa390c8590e41 0x21643a446eb90b2)) (q (w 0x139e42c84e68e93 0x1c923d7c84f0f5d 0x1fb406447258fda 0x1c7e3c4871e8193) (w 0x9da383c7890e0d 0x21043ca42778f12 0x1e56420881a8f13 0x1d2a384c8410e11))))) (q (q (q (q (w 0x21042c5474b9082 0x1cc642187308b17 0x1b923f6c8431029 0x210c38546e59086) (w 0x1d3e421874e8e17 0x1c3a3d4c8430f51 0x20c4399470f9062 0x1e36418878c8e67)) (q (w 0x1dd23ccc8310f31 0x20843c747759062 0x1e6e410879a8f1f 0x8c2003c821000d) (w 0x20843aa42319042 0x1e463f087908eab 0x1dca376c7e10dd9 0x1e1c3c247738fc2))) (q (q (w 0x1cde3c387368f0b 0x1df238bc7870e2d 0x24cc00a477d8f0e 0x102620480148f0f) (w 0x521b6c36d0029 0x24c400a47e19196 0xd8e1b180148fe7 0x521b7c36f0029)) (q (w 0x103c00a44038806 0x1fd64728014881f 0x523fbc9290029 0x247400a47f99232) (w 0x206e49d8014902b 0x52410c93f0029 0x24b400a48299242 0x20be4928014905b)))) (q (q (q (w 0x52418c8ff0029 0x223c00a484190e6 0x4e0098412802b 0x104a006c00d0825) (w 0x6ac3d340118022 0x1e9e0d587ac8827 0x1ea22c5c1ab0b15 0x6ac3ba47a98356)) (q (w 0x1eb62628ae68eeb 0x2c0a202c4051395 0x6d458248438b9e 0x7c0d78766908b) (w 0xcfc19d81df01aa 0x275417282c30582 0x1be43b8810d055a 0x21260da859e908f))) (q (q (w 0x213e0da8a490581 0x251a42cc06f0405 0xfc2439c5df0bb6 0x223e24085f7071a) (w 0xb4c592802903a5 0x293c4de884e9197 0x440098a50909f 0xfc2472c99d001a)) (q (w 0x23fe2fb84810722 0x4248cc77105c5 0x1ae248ec5510ab6 0x94c0eb492184c6) (w 0x7bc2f98a79044a 0xd0c17689d4844b 0x3a407a87f48be7 0x120430283ee924b))))))) (q (q (q (q (q (q (w 0x132426789409253 0x91420f8a32925b 0x24c62cc859b0c1a 0x24ce2f6863f0cbd) (w 0x24ee2a385410ee5 0x24fe4c7837712a5 0x272e4a985d9131d 0x15f2524c4c9136d)) (q (w 0x2b9e2ad8a7988e6 0x2c0e48085d91211 0x2c164c685d912a1 0x1bae158812f0dd5) (w 0x25c0c08b6f0309 0x2bfc4ea4097830a 0xa1405b4aff855a 0xc416740b784f6))) (q (q (w 0x8fc598cb3116a7 0xd841ad8b1904f6 0x1e2c1c04b55901a 0xb34551817096c7) (w 0x123c2468a9a9547 0x2d9e36a89a89537 0x293c5058a6d0585 0x7740f1876694db)) (q (w 0x2d561958b5496db 0x8fa598cb3105a1 0x4d2150c2a10532 0x78421b40c5818a) (w 0x69c0d2820a96df 0x2674150887e96eb 0x2ea615a82e29727 0x297a5d7c7431075)))) (q (q (q (w 0x163c5004bb189e2 0x10c62188090976b 0xd8a5dec1e10b85 0xfaa07ec0eb01fa) (w 0x77c17243b7876e 0x3400888209783 0xd3c1ae4bc3934a 0xd141188782978b)) (q (w 0x34c255478385ea 0x2f262b284c2978f 0x2f2e1b483650935 0x18825e6c62b0d6d) (w 0x106c5e7c74b1026 0x2f3a20dc60d048a 0x1c243ab4bcf8c1a 0x842cf47578526))) (q (q (w 0x2f4e19e82e097a3 0x2f4a5eac2450c41 0x1bbc3c94bd38566 0x2f5e1b280210702) (w 0x170a5ecc6110b31 0x99c1734bdb8ce2 0x9a41704bdd84d2 0x69c0d2820e97bf)) (q (w 0x186c1be86f097c3 0x2f8e02085c28de3 0x2f961358267086d 0x20ea16ac32b05a9) (w 0x162434585991002 0x2fa622485be97cf 0x2fae19583291145 0xe025f1c03f17c5))))) (q (q (q (q (w 0xce41704bed882e 0x2fc617e834497df 0x165a5f9c63f0cc9 0x6dc5e84bf58b12) (w 0x2fde19582ce97a3 0x108e20e84230b3d 0x18345ea87531031 0x2fee4fd899e97f3)) (q (w 0x1ad25fec63f0da1 0x18742cf4bff8c32 0x2f663068bd89803 0x74a601c03506d9) (w 0x7c1074c058c56 0x4c00887f6980f 0x2aec41e4c09801a 0x303615588829817))) (q (q (w 0x303e30686110b2d 0x3046256842d0a5d 0x1a2c609cb691075 0xcce1998bcc982b) (w 0x20a260bc01306dd 0x25bc009800d0022 0x3ac59287c89833 0x53c27347c993c6)) (q (w 0x306e246849a89cf 0x90c2cc86690d61 0x21344de82450482 0x166c569820e983b) (w 0x170a569c58903c2 0x16242e88b6f088a 0x11ec4724c1f83c2 0x10b41cc4c2188e2)))) (q (q (q (w 0x3ac611c4ab095a 0x1dc44084c258016 0x1cf2614c2e1184f 0x4c5e146fb8df6) (w 0xa1c5684bc3934a 0x2dfe5c08b7f1622 0x30ae151829b047d 0xd62199c3331371)) (q (w 0x26f42cb4c2d9856 0xecc1dd8c16985f 0x30c620b8596982f 0x30ce525839b07d9) (w 0x30d61f7802b07d1 0x12b261bc39b07d1 0x2d4c16840eb81d6 0x130c08082e696a7))) (q (q (w 0x1da618587689873 0x30ee31485250d69 0xb3a598cb311859 0x301635b8b53180a) (w 0x165a5f4c3a117d1 0x246a616c3750c36 0x10bc1cc4c3d9796 0x88e0fa8222987f)) (q (w 0x16fa620c1e705c9 0x245a220c441087a 0x310e1b3836507a2 0x44c08b8b3f0fe9) (w 0x311e2fa88ee988b 0x1f1c505849b06ee 0x2efa624c48b136e 0x940484c4b88c2)))))) (q (q (q (q (q (w 0x1612626c0bb017a 0x31462ae8c4f88de 0x2382629c455078d 0x23d45aa8c5585da) (w 0x1fd262bca1711ee 0x49c09580e700de 0x316e1958b9498b3 0x285c47b8c5718aa)) (q (w 0x317636988fa98af 0x317e03b80f30259 0x1ff44dc4c6198b2 0x1324543854911f6) (w 0x1fd4284811b11d6 0x28a407780e71112 0x318408088f501a6 0x26e2631c8e118be))) (q (q (w 0x318c62e8c65964a 0x315c47c82ed11c2 0x22a450b88f711ea 0xbb45d088e098af) (w 0x315c50b88f711ea 0x315e2648a869743 0x318408981170fe9 0x2e8417688e118be)) (q (w 0x1ad25d0ca1711ee 0x3c03f4c618c46 0x49c0958c6381fe 0x316c5aa4c6796f6) (w 0x1f146234b5591ea 0x2cf43dc82db14ca 0x19e447588f113ae 0x37c47b868d0cf6)))) (q (q (q (w 0x22245aa88e105da 0x2e8447384f10a46 0x1ad432b858696ab 0x27ec4704c698d1a) (w 0x2d5463488f705da 0x1a3432b86b496ab 0x82447082ed11ee 0x2d54474851b0b0e)) (q (w 0x2d56465812c8caf 0x1ac2634c8e11452 0x19a415e89b703fe 0x200442985970b3e) (w 0x1ee43df87c1137e 0xddc24584c70942 0x19a43378b5698d7 0x200c3e084a296af))) (q (q (w 0x2d5c35885970cd6 0x1a3434388f69007 0xbb447b4c6d8b96 0x31ba638c68d18df) (w 0x31be56888e10cee 0xa6c615834906b6 0xd34637434991ea 0x23d41a4835f06c2)) (q (w 0x22242a588ea98df 0x23d41a98b2d0232 0x2cf22a5c1010606 0x46c4758c6b0d52) (w 0x152c54080ed0fea 0x195c47c8ba111ce 0xd841af8c6f18da 0x4ac065810101a6))))) (q (q (q (q (w 0x23e22a5c8e1025a 0x31ce32b8c6b8da6 0xd4a63acc6f11f6 0x249407881171502) (w 0x222263bc30301ee 0x2cf42a585090652 0x23bc4758c7711d2 0x19ec069810111e2)) (q (w 0x4b40958b790bea 0xd8463a88f70d1a 0x23e45d088e706be 0x23aa2a5cc6f0cae) (w 0x13c459e8c758cf6 0x2de432d88f10b0e 0x31de08080d30d1a 0x31dc63cc6d311ed))) (q (q (w 0x195c47c8ba111ce 0x4b42a58c6f11f6 0x6ec59a4c778256 0x1ffc2df82c7185a) (w 0x1d862c4880b0ec2 0x214404a861b0d61 0xe8c27888270ec2 0x196c47888ef0b0e)) (q (w 0x23dc3468b790bea 0xbb415683430a92 0x22a44758317032e 0x3c408b811b1112) (w 0x31dc4748a29124a 0x4b409580d30202 0x239c47988e3118e 0x23ec3478c6d1742)))) (q (q (q (w 0x21b432b88f918de 0x152c61582f30556 0x29c4358454b91ea 0xb1c1ed859108c2) (w 0x1be450087a310a6 0x1f0c3dc87bf0f82 0xc2c62383770942 0x2d9424584c70d1e)) (q (w 0x239c02c88f5055a 0x154c18281488fff 0x2be40c9818b06b6 0x2dfc073807f008a) (w 0x1a343ff88e101de 0x2dec0698c7311ee 0x23e45d088f5024e 0x311a022c54b0cae))) (q (q (w 0x12f43e387af0b12 0x2de447847ff8746 0x238415687ff1017 0x23e4347868d188a) (w 0x2e8447384c70cae 0x31e402281010916 0xf5a022c65711f2 0x23bc3d183a306ee)) (q (w 0x2de42fa87cb11e2 0x23dc346810d136e 0x11445485490da6 0x23e45d088e7098e) (w 0x31d42a580590cae 0x11632b88f918f2 0x11f4008800d00fd 0x189433347ff890e))))))))) (q (q (q (q (q (q (q (q (w 0x116636804494e3 0xd841a68ad118a9 0xd261a488f506be 0x1160228c6f11f5) (w 0x23e447b834918b9 0x1b9c63443498cae 0x1b9e47488e11452 0x1464514c5f50731)) (q (w 0x10945144af98956 0x2c6c57c84a70b0e 0x6b437c82c695f3 0x1d840988180985b) (w 0xc5c42a88510e4e 0x30ac179876090a3 0x186430d8663012a 0x65c41388510d62))) (q (q (w 0x15744548343021a 0x23bc2c2853308b6 0xc5c43685f508e6 0x2494008888900d2) (w 0x143428c851d01a6 0x2be425484ad09e2 0x1a3c1d186e7055a 0x19e447588fb11e2)) (q (w 0x1a3433d85cb0cee 0x152c02288e90692 0x2e84473865711f2 0x23cc47188c711ea) (w 0x19bc16d85c2808b 0x26fc53284b9097e 0xf64234886c812b 0x2cd216dc05900d2)))) (q (q (q (w 0x4c4099824908ce 0x6640af81650af2 0x2c840dc86ee8493 0x140427a812f07fe) (w 0x9d41248181089a 0x2da442f81850f4a 0x1bcc1a181990e4e 0x12fc45487cf0f96)) (q (w 0xb6c0958101022e 0x1d743cf87e5058e 0x132c1d180950e32 0x23b447988e3118e) (w 0x2561568037008a 0xd840dcc6590d6d 0x239c04a830b0493 0x2b9433c88f10c02))) (q (q (w 0x1b5447c867b11d6 0xbb447b867711f6 0x2494069804511da 0x31c42e580f11112) (w 0xb6e36c88f8812b 0x12ac1f3842d1451 0x23dc3468b1b095a 0x25604a812d05da)) (q (w 0xbce1ac86530d6d 0x1ada1a4c0730259 0x2afc198835b068e 0x113630088e6868f) (w 0xd1c44487ad0746 0x23e4346867911e2 0x23d433b88fb0daa 0x11447682ed11ee))))) (q (q (q (q (w 0x1406475809511d2 0xcc434681b91515 0x1a34624844c8373 0x22240dc88f909fa) (w 0x12ec3e38a0b1562 0x1404454810d0a76 0x23b4475848b098a 0x23dc04a88e9008a)) (q (w 0x1b5447d409585da 0x23dc33d80948373 0x45c095409585da 0x3012280c069089b) (w 0x1b5447c832b0bea 0x152e346867711f6 0xccc35b86231661 0x1b6447d88f90656))) (q (q (w 0x23d42a588f70dae 0x1ff44dc835a8a97 0x1c660868a488dcf 0x1d8647385d311e1) (w 0x23b404a854b11c1 0x16940e94045808a 0x11c0964095806a 0x1e2c1c1454b824e)) (q (w 0x2c940e948278dc2 0x26b2436c2d310a3 0x7342d44925966e 0x43454341cd8c4e) (w 0x2b9606f8a869453 0xd6a57cc10d126d 0xaac1b04ba1869e 0x31262308662988b)))) (q (q (q (w 0x1ae262ac3a3097d 0x31a61988c5d8a52 0x2cb2636c65906b1 0xd3c1ad86d104fe) (w 0x2c9404a4c6f957e 0x2c961bb8a58812b 0x2c3a638c38d0951 0xf62587c9bf14ca)) (q (w 0x146c35e4c738f3e 0x31e6240866698ef 0x31ee26883770949 0x127a63ec4810b09) (w 0xb82270c4db09c2 0x293263fc1a70352 0x29361b0835b060e 0x12aa640c9c31065))) (q (q (w 0x1602641c4a90066 0x24f2642c4eb09da 0x16044914c878daa 0x322e27e8bca9913) (w 0x238a646c0cd06c5 0x17a4301892b177a 0x2da41b583670b96 0x12ac6418c8c991f)) (q (w 0x2f2a649c4eb1923 0x1eb44464c958a12 0x1ae44fd833111fa 0x1f1c5058c8b1272) (w 0x160449184c5154a 0x19dc49e8c931236 0xda41b3867b123e 0xb0a649c4eb09da)))))) (q (q (q (q (q (w 0x37c5588c9794a6 0x191c3684c9989a6 0x1b5c49e834d1937 0x1b441448192993b) (w 0x323607a8c8c993f 0x1ae44978c9d13ed 0x328649c84eb09da 0x3282651c0f306c5)) (q (w 0x33c0934ca18db2 0x3222653c0cd194b 0x13ac64989351942 0x120448b4c8989da) (w 0xda41b389dc9927 0x32862ed859a93bb 0xb32654c8e3124e 0x19f44954cab8392))) (q (q (w 0x5b2657c5d5195b 0xd8c0a2800d011a 0x11e4006408d925e 0x4642ac89df0afe) (w 0x1554237857e82db 0x514076808c9963 0x32c4497836302da 0xf5c2ef88e29967)) (q (w 0xd941b3805900ea 0x1a2c2e98cac996b 0x13545e58a0b106a 0x32e62ad86d0996f) (w 0x27bc5e54cbb8c8a 0x161265ec4c913ba 0x32f448f8cbf8aae 0xd8a660ca73115a)))) (q (q (q (w 0x11cc661c013001a 0x331e4978427198b 0xc14664c30706b5 0x3340b38ccb8292) (w 0x293652682cc999b 0x15546274ccf82d2 0x135448f891719a3 0x11cc6604cd38992)) (q (w 0x1ee4500868f127a 0x23f41568cd31796 0x148449c800d199e 0x24bc1b18ccb0a46) (w 0x3334278836b06d2 0x247c65e88ac999f 0x335606f82c299a7 0x246c6668ca5199d))) (q (q (w 0x30ac4fb8bc4999b 0x22b42998141193a 0x19fc48f8cbd0972 0x1b6436b8939127a) (w 0x26fc1b4892f06ce 0x248c2698bcb0f72 0x50648d84f1199a 0xda41b38ae90979)) (q (w 0x335e33f891e999f 0x2d92667c077199e 0x59c16181450616 0x32dc48b8ccf01a6) (w 0xab417686d7127a 0x26fc3e186f9125e 0x248c2698bcb0f72 0x5220b3c91b09e2))))) (q (q (q (q (w 0x32a265bc3050652 0xb340d681cf038e 0x59c47e80f3196e 0x1efc400814106c6) (w 0x333449184d31796 0x13c41b583651236 0x1b5c33f893c8283 0x2f2e36c893882cf)) (q (w 0x2c2c1b14ca99246 0x32240a08c8d194a 0xd9c2ef83d68283 0x6d46504cb786ca) (w 0x24aa650c36b06ca 0x333647185d50d02 0x24e4667c6d31279 0x336e12f81d099b3))) (q (q (w 0x2a2a66ec3310d79 0x24e44468cdf854e 0x290a670cc8b09fe 0x4040934ce3854e) (w 0x339e02c812c99cb 0x4b2674c07d0251 0x32d2675c36300ee 0xd8c675891709aa)) (q (w 0x32d6093812d019e 0x33ae1b583671779 0x32d2676c3310d71 0x324448d883d1576) (w 0x5b40a24cef8282 0x3b4491891f122e 0xd8c26984c909aa 0x33bc06980cd0942)))) (q (q (q (w 0x20d45058c911236 0x32241b28369125e 0x2d3c009416d8282 0x248c48b8cb31962) (w 0x322449784d309aa 0x33c0464cb38282 0x160409385550ab2 0x34c6668ce11246)) (q (w 0x32cc61e84a10d16 0x32241b28369092e 0x3242046c16d0282 0x4640a240cf8282) (w 0x3341b180ed16f6 0x2343df87a3196a 0x23664480cf1236 0x161c1b1846f0025))) (q (q (w 0x32342588387071e 0x133448d89171246 0x24bc34584c9099e 0x10942288cc2819f) (w 0x24bc2c385810962 0x32742b380129923 0xc144fb8149028e 0x1ad435c8c690c52)) (q (w 0x1b6436b8939127a 0x32344978c911246 0x1f2c3d18cb49923 0xd9c2c085330972) (w 0x3312659c4c906d2 0x34c4ff4cb588fa 0xd9c2c08cb30a66 0x27dc35c4cb386ca))))))) (q (q (q (q (q (q (w 0xd9c4ff8533193a 0x1b6449c8365125e 0x249c2e68cac998b 0x37c4468331145e) (w 0x24f44fd88fd198a 0x248c36c86d71272 0x33c648891b1966 0x32240b6808d123e)) (q (w 0x334651408d8282 0xa9c632835e819f 0x203449c86d3127a 0xbb447e80cf125e) (w 0x23604682ef008a 0x1b42067c38d0959 0x30da0a0c6450ace 0xcbc35b416d986a))) (q (q (w 0x30de19c82e2986b 0x1ae2648c6311869 0xd8a651c3050a4a 0x1f3a07dc0cd01f6) (w 0x2c0440249199232 0x5c40128124995b 0xd1c0a5402581da 0xcc4497835b060e)) (q (w 0x11d42c243479912 0x331637c88049967 0xd940da859d058a 0xd1c665459d86d6) (w 0x9ec53043479912 0x2986497835b06c2 0x332e1b483670979 0xb0a530ccc914c1)))) (q (q (q (w 0xb0a664ca010eba 0xd941b480df16ee 0xd1e653834696ef 0x3336255842d0959) (w 0x4b2608cc110955 0xbac0228ce180ea 0x33c66468c1099df 0x33c41b180fb1615)) (q (w 0x3ec6528c89068e 0x3ee1a38c8919e2 0x321a652c5d719d5 0xd1c49c89230cfe) (w 0x34c0944c87923e 0x33ce23d83f099e3 0x2b7c67ac6771279 0x131464587b9137e))) (q (q (w 0x246c643893906ce 0x23449a892301f6 0x24bc65a40fb868e 0x13c4080802495bf) (w 0x1ee43b5849b05c6 0xab46778a010f5e 0x3b418282d111fa 0xda465383630296)) (q (w 0xd0c347836b06ca 0x14742554025915a 0x9448d8c8d190f 0x946538144804b) (w 0x3345bd8362804b 0x960128187024e 0x942c08cc70b09 0x9649c8677127a))))) (q (q (q (q (w 0x245a066c5cb0d19 0xce41af4187942e 0xe62653c28d1917 0x323428c84ad1636) (w 0x161c48b84c71236 0x247c56f8a170bea 0x3224012868d0cf6 0x3ec1a3808d126a)) (q (w 0x2361df84c2804b 0x51400880fb823a 0x47600785230a3e 0x1a321a3c7250edd) (w 0x11f400843bf8bea 0x16042c384ed08a2 0x3236036812a9913 0x332c652810111c6))) (q (q (w 0x30f43dc89bf14ca 0x64a65ac497098e 0x2941838cc7822e 0x5140a4855d19df) (w 0x246c28c851d0022 0x24bc27884eb196a 0x24bc6448923001e 0x61c48f892b1246)) (q (w 0x61e012867b0cf2 0x1132644c55f18f9 0x32d6012844d80de 0x1f2c5b480cd19d5) (w 0xd9c1b4853b0982 0x28244714cf7821a 0x247c65a88ad19ee 0x61c33c892b0cf6)))) (q (q (q (w 0x33d65528cf4996b 0xd9c652880f0de6 0x33d267bc4cb06d2 0x33d6265836906ce) (w 0x18d443882a90cc9 0xf442df846108d2 0x33e61b5836506ce 0x18d42e381d9044d)) (q (w 0x21c4154806b0cca 0xdac1b3846108d2 0x33d43e58b69191e 0xc14183835880d7) (w 0x8a40f581c5047e 0x173c493892f044e 0x1ac1e98059054e 0x1e8c5b48c8f19f2))) (q (q (w 0x33dc4718cf50f96 0xd9c65a89170996 0x19ec48f802506ca 0x1ae0c386791256) (w 0xd5a0c3c06d044d 0xc5c16142a993d2 0x171e037812a87a7 0x24d2647c5cd1255)) (q (w 0x326265ac06b02ce 0x23f444682ad05da 0xda4185832b0662 0x52267ac6b91933) (w 0x24f45d0830502d2 0x22b43dc89bf154a 0x13c42758cbd187a 0x3c1b4836719ea)))))) (q (q (q (q (q (w 0x247c5e58497099a 0x32340224169926a 0xbcc3684ba185de 0x24e464e834f13ee) (w 0x2a94299893d0db2 0xd9c41989bf0972 0xbce2668369125e 0x238c02682a7030d)) (q (w 0x172c08b8caf0326 0x328c008404d869e 0x13427685670292 0x1b6449e893918d2) (w 0x24bc179868b0dae 0x2e8448d84cd001e 0x177c345404d822e 0x2e8607b880c85e7))) (q (q (w 0x51418284eb0d71 0x1b6449c8c690286 0x247c0b4891b009a 0x24d4012800f196a) (w 0x1914368404d80d6 0x2f2e1de83ec82d3 0xd2c05184ed198d 0xc144fb81490286)) (q (w 0x248c497851b0d72 0xd2e012800f009a 0x147c0a48cef0021 0x2774456858109d6) (w 0x27fc3dc8533137e 0xda449783670942 0x2776264800f06ca 0x37c47e832b1499)))) (q (q (q (w 0x223449789dd01a6 0x24d4012834b1236 0xd2e026892300d6 0x148c1988a610d79) (w 0xd2e02689230696 0x277627685590289 0x6060c0834705c5 0xc141a3cb490d79)) (q (w 0x27740a580110a46 0x24bc27685590aaa 0x4742c0414b801e 0x247c0a58a77125e) (w 0x13449180250696 0x52e15687ae823b 0x321a1a5c2ad0585 0x130c4ee89ff81e2))) (q (q (w 0x1a2c6058cb693bb 0x277448d4a618bbe 0x298426784d5123e 0x11c03688e305de) (w 0x277600780590096 0x247c53bc11b0255 0x247a5a4c9dd099e 0x3236080811b1996)) (q (w 0x328e15682ed07a5 0x3dc07888fd111a 0x1be450584a11236 0x323406987cf0f8e) (w 0x27745a4812b025a 0xd6a4eec36506d2 0xb8c0a18339060a 0x3c0958101022e))))) (q (q (q (q (w 0xc5c161875d1386 0x23f444682ad05da 0x1bc06980f701e2 0x24725a4c9dd122e) (w 0x32362c3858108f2 0x24f464281450a3a 0x2d2409281170da6 0x245c037800f125e)) (q (w 0x11bc008414593ba 0x323427885211982 0x245c667892f190a 0x2d260a2891b13ba) (w 0x4ac08d811719a5 0x246c5a4888d0a12 0x277448b806f028a 0x27762ab8c7c828b))) (q (q (w 0x30f25a4c6d3127a 0x24e2646c4f10a3a 0x134491811d028a 0x96012806b126a) (w 0x287a026c55f0b05 0x195c47e806b8656 0x298208ec2ef05da 0x4456f414580c6)) (q (w 0x195c2a88cce8caf 0x161c2c0847d08e6 0x27b448d4a61925e 0x298449c4adf89aa) (w 0xfba657cc6114c3 0x32d61b1806f0776 0x32de08a80e701a1 0x2b7e56f8a23122d)))) (q (q (q (w 0x30561778c1519d5 0x32f617785db0d15 0x476345811d14c1 0x310c530c4610b0d) (w 0x176408e883d1576 0x249c56f8a23122e 0x1b4c49c411d995e 0x24bc14d8ad1172a)) (q (w 0x24f44dc830895bf 0xa8c6158ad115be 0xc26012892f0536 0x116c56fc0111985) (w 0x24bc33386650866 0x30544714c4389d2 0x172c2f085f91256 0x15ec1848c42982b))) (q (q (w 0x512184c11d182a 0xa041af414585de 0x330614b8221195f 0x238c0e48a1f15a2) (w 0x121c48b8871028a 0x24bc18485850902 0x310c2c24145982a 0x11cc49786568613)) (q (w 0x3362438c4270caf 0x1ff41af832b1372 0x305649782a7143e 0x12e448f89cf15bd) (w 0x146443885850a66 0x282c4df8c3d0a1a 0x238c65e88351066 0xd9c0a28927182a)))))))) (q (q (q (q (q (q (q (w 0x4742788369125e 0x22b408684c0828b 0xd9c4e7855d123e 0x2b7a60ac53306d2) (w 0x30542c24adf925e 0x324a60ac87115be 0x13a448d858509aa 0x17ac32e4c3d8a1a)) (q (w 0x133c30c892b122e 0x2da448f859719d6 0x1f2c4e7845b137a 0xd9460a8adf0f8e) (w 0x21c42c285db06d6 0x2d2448f4c3d987a 0x246c26a84c9122e 0x147c28c8b499272))) (q (q (w 0x238c0a2811d187a 0x1d41cc4c3d924e 0x3dc5d28519025a 0x310e48b84d51236) (w 0x120430282a70611 0x51408e8c3d1886 0x23608d808c8613 0x2b7c1ca83630aaa)) (q (w 0x143428c8ba5196e 0x1354267891b123e 0x12c07e80ce987b 0x1204447838d07d2) (w 0x1dc47f40fd8bee 0x247c65b8cb511ff 0x17dc07e891b0992 0xc2461e89170902)))) (q (q (q (w 0x3f6012811d028a 0x15fa08ec4c90d15 0x16409541458aba 0x17645ca89268613) (w 0x24a453d83f0987b 0x249c65088e300fa 0x172c4978b950902 0x24e461ecc3d122e)) (q (w 0xb0c345830b0d46 0x1be45008801106a 0x1f0c3dc87bf1416 0xd941b480d30942) (w 0x23f417682ad06d6 0x200461e4c439236 0xd941b484a10f7e 0x148c0b74c3d9236))) (q (q (w 0x1a2a649c0df111a 0x12845058835187a 0x941b283691926 0x310c48d88fd05da) (w 0x325c2504c3d81fa 0x324e1b283691887 0x324c06f83311119 0xbb41568c3d0616)) (q (w 0x30f648d80fd11fa 0x161c2c085510cad 0x1ee44df8c149943 0x2d346508c8d0a22) (w 0x2802646c0df111a 0x128464987b90d46 0x24e4369893d191a 0xdac1b28369187a))))) (q (q (q (q (w 0x3f447e82ed055a 0x155456f4c3d9236 0x15442774c8d8a9e 0x24e451184049927) (w 0x94649893d0da6 0x18144714ca1987a 0xa6c324859d0cca 0x249c1cc865715be)) (q (w 0x1864311842f13ee 0x34c49786b50d72 0xab44dd8c830952 0x1676369893905da) (w 0x2b7c65ac47d0b0d 0x32842ce893d15ce 0x167661e80fd11fa 0x24f4650c55b0b09))) (q (q (w 0x330e49c8adf0da6 0x146c286851910e2 0x1b422cecc3d0b3a 0x1daa61ec45108a6) (w 0x14646614cc78f5e 0x2dda661c51b0a1a 0x24e44468b77862e 0x332e278851f0a42)) (q (w 0x2b7a5a4ccc31691 0x332c5a4850f1056 0x330c48d84c9123e 0x245a415c2ed055a) (w 0x246c56f84d508de 0x2d26213851b0a1e 0x2234237851115bd 0x13c426a8b77122e)))) (q (q (q (w 0x2d265a48939084e 0x2d2448d850d10e1 0x20ae17682ad1056 0x46c08a8c8306c5) (w 0x245c267891f0986 0x15fc228846f089e 0x17ca438c8fd1056 0x247c54ac10d152a)) (q (w 0x156c2aa88ad127a 0xd9c43885330aba 0x2a52438c8fd06d2 0x2b7a54ac36906ce) (w 0x20ac2a98b49969e 0x245c07e887111fa 0x2d225bbc59d099e 0x22b454a893d0aa2))) (q (q (w 0x20ac267891716ee 0x3f42ce887111fa 0x10942c34a958a66 0x247c2a78adf0952) (w 0x21c447e882b152a 0x12a254ac0fd0b3a 0x13bc56f4b49884a 0x21c454a857d1692)) (q (w 0x3f447e859d1056 0x94277457d804a 0x167407e88fd1056 0x21c46588ade90e3) (w 0x245c07e88fd1056 0x246c264891f09aa 0x247c646859d0afa 0x16742be891b0992)))))) (q (q (q (q (q (w 0x246c26a8917169e 0x23f42ce882b0afa 0x1bc1e340fd81fa 0x18041f883e90cf6) (w 0x180c346457d8cf2 0x12e44f78c948b3b 0x19ec48b891f098e 0x246c49c888d0afa)) (q (w 0x146428f8521085a 0x14cc200836906ce 0x24aa2bec5870b0a 0x18042f48917194a) (w 0x3f42be89349057 0x161c2a98c148afb 0x24f45a188ad0b0a 0x1bcc33d8677123e))) (q (q (w 0x32940f0880f16d2 0x285c301891711c6 0xd9c5bc892b0d1a 0x15f62be80fd126a) (w 0x131c4048a0b1929 0x223450b8917194a 0x24ac28685111236 0x19ec33c84ef123e)) (q (w 0x195c07e8935004a 0x13bc32b48718afa 0x143c32b4025804a 0x15f44388939004a) (w 0x78433c892a804b 0x13043e7877105ce 0x24f4456810d0686 0x247c56f85510aa6)))) (q (q (q (w 0x942998c8d08a2 0x24d41b4836703f2 0x238a012c57d01fa 0x3f449a80250b3a) (w 0x49a012c57d08fa 0x14e44d640fd81de 0x19ec33b891f127a 0x24ac415880f0de6)) (q (w 0x1a3430185e911c6 0x245c012892306d2 0xcd45ca457d942e 0x173461787c6866b) (w 0x14cc48f892b0972 0x1914368867f0cfa 0x18ac4938adf1372 0x2e5429285130c32))) (q (q (w 0x24bc1b386b90d6e 0x24d41b5836506d2 0x11c433246578afa 0x199c229865e9057) (w 0x17dc1c683e890e3 0x197a446c3b308e2 0x7dc30448ad8c92 0x2a5603781248c13)) (q (w 0xd345a7cc3d0cc5 0x24bc35989f70536 0x133466b4b778c8a 0x149456f8b770cae) (w 0x1b6449e89390a26 0x24d401289230dae 0x323c34546578afa 0x23f431582ed1266))))) (q (q (q (q (w 0xa9c1ac83331372 0x2e544938cbd11c6 0x126c5058835125e 0x13c432b891b09a6) (w 0x1b5c49e836506d2 0x9449186d91272 0x24e464c857d126a 0x24d401289230db2)) (q (w 0x195e32b891b0afa 0x2fa47ec0ef02dd 0x946544adf8556 0x1ae25bbc57d126a) (w 0x165a60acb770cae 0x30be1b583650b9a 0x26f46178623124d 0x1ad43e3892b0c32))) (q (q (w 0x327429984b90cfa 0x1b5c49e8c1513ee 0xda44978367099a 0x15f449a80251246) (w 0x248a32bcb770cae 0x195c48f802502ce 0xfc2012c57d126a 0x3a406741678902)) (q (w 0x195e41a868a8afb 0x2ffa493c07d1511 0x12a2495c59709e2 0x146c35a4b778a36) (w 0x305607b82d297ff 0x4b2617c5ef0d19 0xb4a646c02b0066 0x4aa647c1c901ce)))) (q (q (q (w 0x26f432b4c9580fa 0x9740e84c9985e2 0x25cc2638962993b 0x2a8432f4ca592a2) (w 0xb92550c623172a 0x4c40a4ca993a2 0x32c64af8011001a 0x2862661c1c9059d)) (q (w 0xa5c1134a19852a 0x12c1e341ed83da 0x332e1f483f108ae 0xe6e01984a70735) (w 0x1f141d181fb07ad 0xcf41a08a32999f 0x335e01a81d099a7 0x336606c80e10ddd))) (q (q (w 0x42675c3070291 0xb8a677c46f08f2 0x9c10f4cf593a2 0x33ac0c64cf78062) (w 0x33e607484ac99d7 0x1ef267dc4990695 0x2f040df47bd8a32 0x2a743768733021e)) (q (w 0x10c25e4cfd94de 0x20cc3b889bf05ca 0xeba67fc10f107e 0x1bcc49b443d887a) (w 0x24de4ea810d0ede 0x12fa421c48b1085 0x34061d187c51406 0x6ac0d383a30b85))))))) (q (q (q (q (q (w 0xddc5d288ce9a07 0x6944de859b06e2 0x16945d24d058356 0x1b4c46d4d07982a) (w 0x342e1bb859a9a13 0x1f82686c1ab034a 0x1b42687c0e701e6 0x343f04d118a66)) (q (w 0x344e2ad891d0026 0x46c095806d1619 0x2c36195880d1a1e 0x16a268ac68d11b5) (w 0x345e46a81c90c46 0x172c68186011199 0x233468688ce9a33 0x17d4300820911aa))) (q (q (w 0x346440489bd0b96 0x2344346867911ae 0x4041844d1b961a 0x1dc43a382e517c2) (w 0xbbc467811d107e 0x6a40d388c70412 0x346c46d8b0d11a2 0x1a2c64082e48413)) (q (w 0xb3a184c1a9034e 0x82419583610432 0x1ac1044b0d8b96 0xc9468782d08413) (w 0x235c03e81ed10b2 0x23642ec85cd119a 0x8245868d1b11b6 0xb425f0cb0d1a2e)))) (q (q (q (w 0x19746878643064a 0x235424088590c46 0x17542ed88cd11ae 0x8245f088c70bbe) (w 0x346c46d88d9161a 0x4400987e08413 0x329c5ba4b0d801a 0x1dc43a38be198fe)) (q (w 0xd6c58c89e8994f 0x2c6619588d906c2 0x229c1a1867711bd 0x17ec6024d0f9632) (w 0x340c33c88d69a2f 0x1db45b48d17119a 0x229c0868d0f05d2 0x6a40d3832b1632))) (q (q (w 0x2c6634685cb0b3a 0x2c64687c67b11a1 0x2e541538b309633 0xccc46c832b06b2) (w 0x236c36b88df11b2 0x82610488d31632 0xe5a58cc6351a21 0x122c3d74b31885e)) (q (w 0x202268bc1ab0352 0x235c46a8d031a0a 0x19ec46885e90bea 0x341630088cd0b96) (w 0x1a3268dc3271371 0x3dc57b4d059a0a 0x347e31f8ac89a3b 0x2b42661c31f1985))))) (q (q (q (q (w 0x1b9e37387fd1766 0x237446c86d311be 0x82668288db0412 0x3c41638317110d) (w 0x23240d281a901a6 0xa341b04bb38412 0x235c33c88da9a0b 0x3452690c5d10bb6)) (q (w 0x2bda68ac5cb0d0e 0x2e2a691ca4f1766 0x348c46384ad1a42 0x69446680cf11aa) (w 0x293c5d989bd0356 0x17d446a4b8b919e 0xdc468a868d0b36 0x26f40d581a5095a))) (q (q (w 0x236a68aca4f1766 0x23244678d1505da 0x1b544694d158412 0x19dc25588df0a3a) (w 0x177c50f88c69a43 0x236c2678ce50612 0xc2c18b88871a42 0x2ecc5c58d150582)) (q (w 0x232452788cf034a 0x20aa184c1a90412 0x19f446b482b8c8a 0x2ece35182c09717) (w 0x189c0e880f5019d 0x23541c68a970b4e 0x172c10488c70bb6 0x4a408082e49a2b)))) (q (q (q (w 0x235c11287e101d2 0xfc446a838f0b9a 0x345403e8481111e 0x172c10481a9034e) (w 0x1b4c33e88de844b 0x1f8646685d311ae 0x234c3b58225119d 0x1a1c18487e10db2)) (q (w 0x82417688c8844b 0x14642868d129a2b 0x233424085870b0a 0x234c36984cf11be) (w 0x89468a86d90d16 0xc2441a88cf11b2 0x235c68c868c844b 0x236c18488090cf2))) (q (w 0x299c6864225844a 0x233446a88d70f8a 0x69c30085f50bd2 0x894184c68d0b96) (w 0xc03 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,67),(34,11274756136),(38,1148541614803255455),(53,16980025513),(70,122060220784775),(73,3189150858733221330172583010611119795462086660),(74,8597070046992320995476),(75,26125523834744210752942738446213621525698821931025),(91,860283745827127432),(98,10404368998033204142103),(100,129660319644891343849947155),(102,2039913),(103,125908377215124),(117,117111143178387),(124,125356473647261),(125,999917328669073543),(126,12147990678),(142,13872496536164938457144),(156,10404369007379187195922),(160,140201625632927),(162,1013430876397756575),(165,1878068121400131637),(168,16783410208714565355257269412828520470),(179,1044958822098567304),(180,140202632405182),(182,70126110207823587592184006),(188,703177749932507118923143110676),(192,232751467802116052264348237846),(195,1044931881915957383),(220,1144006672718241832),(223,10773348923201055662084),(224,10773348927599370608644),(230,127558718234797),(244,10847144907794660253702),(246,1044962118888398984),(252,15099961385),(255,15100272733),(257,1040455222470705287),(259,2150183033198643116711202311913476),(260,1482787),(262,125906229297285),(273,574473697957081921931403395206),(274,68725315895331),(280,14794766160564486242338),(292,16980451516),(315,130870278536229392593764366),(336,128655344148625),(340,1053945678710276255),(362,139100368961684),(364,1134993975838171159),(365,1134999473195065384),(377,13872496527367905673257),(383,1270082716897075218),(384,129359563983575473029791770),(388,136895036825635),(402,1139539361270243502),(409,1148557008905429173),(410,139103590326429),(419,1139534415548489916),(420,9933299845),(421,1387141674337476628),(433,80273342496835),(438,108311694327940),(439,109411205955716),(448,11953868503918762827780),(449,11953940561512800755716),(450,11953940565911115702276),(459,954875284611965060),(460,1026932878649892996),(461,1026942224767164565),(467,123709488234655),(470,12027664488512367419398),(471,12027736546106405347334),(472,12027736550504854511622),(475,7674777890300112208007),(479,2040037),(481,963883583378350214),(482,1035941177416278150),(483,1035945575865442438),(489,93091900048575593386844180),(511,15053020595190753755202),(513,112709740839044),(514,1139531666702377160),(516,113809252466820),(519,120406322233476),(521,1837524729771876418),(525,37480722203630075017445425),(529,13134550210374026240036),(536,887303695062114436),(539,13208364209916567396390),(542,12027736547755672788998),(544,13208337187768711651407),(550,13490184327),(580,589330793883496443754443243664),(590,2535603289261842429467073706270749),(624,12544213862120780636180),(626,12581242475300793319484),(627,8376937252090876889603288491859989),(640,10671497351),(661,139101979771037),(673,841868142126996347231526092820),(677,1212551),(702,125908377215123),(709,1751956336851836994),(718,2039977),(721,1139547607540342952),(739,13490110599),(761,11437553349378890440735),(768,136897586978851),(772,9150634525732254580777),(783,1639370194458083372),(784,1639378441399271468),(793,117658348609669),(797,1648378493358686254),(798,1648386740299874350),(807,1144045712428351662),(811,1873563972419649592),(826,1927607717301207090),(845,14905536733288342437946),(880,14351864145614343290884),(881,102762273731957281458987028),(882,14499438098204019703812),(883,17114677429),(884,14647012050793696116740),(885,1022563257384520706310814203923),(886,14942159955973048942596),(887,15089733908562725355524),(888,1032479775533247787904971481165),(889,3514711),(890,255044061096568090691220348950),(891,3514653),(892,3547445),(893,1337603177948004390),(899,3547409),(900,14352044302795457003554),(901,14499618255385133416482),(903,3252501),(907,3350811),(908,12618117933655130808351),(909,812120101089506725772176728081),(910,1134989028035821620),(911,3547421),(912,3383583),(913,2109588501919387212659114977165320),(914,3514655),(915,3547423),(920,3219749),(921,3252517),(923,3350821),(928,2892073),(929,3481897),(931,3547433),(932,124826092160020613624643610),(933,14352044320389790793794),(934,139103523217576),(935,14499618272979467206722),(936,13208337187768912887846),(937,15089914065743839068194),(938,14794766178158820032578),(939,32038674262801896899362832),(943,2531625),(944,8486403086198965608488),(947,2150098843603384418178676142686212),(948,16979435581),(952,3547447),(953,14942340130748496445506),(954,1787985133870800962),(958,3350845),(961,311992928758700115104102629406),(962,3350847),(963,129202415255684),(964,3187015),(966,3252549),(967,3285317),(968,3318085),(970,3187055),(972,3252551),(973,3285319),(976,103064763441275221303656456),(977,3481929),(978,7748766872050519959116362566647870),(979,1819510331262394434),(980,1769970735361318978),(981,14610298737421724516418),(982,38386973832974677473402909),(983,1878068121400131634),(984,1945622115810689074),(989,2941269),(990,123709353992393),(992,3514709),(994,13208332683068834390054),(996,959377233696587923),(998,2109625641027444646753116438708246),(1000,14757962780698666025018),(1001,1540159),(1008,900788653071867939),(1013,3514721),(1014,3219821),(1016,15053110685878018850874),(1017,80273342496875),(1018,756685010740740136),(1019,1026900988382969956),(1020,900800198816596040),(1022,1482925),(1023,579423948506633073266473107593),(1024,3481957),(1025,63140865368410444705342629295335899156),(1027,2941225),(1029,136900472782888),(1030,16980025492),(1034,954843394345042004),(1037,1134987379439861884),(1040,1143994578694602878),(1042,1035914782559625239),(1043,2028429149014349121198275170451460),(1044,963850593599782998),(1045,1148545462221480112),(1046,1035908187637710950),(1047,1008886589873487968),(1048,810728206269186100),(1051,3449209),(1052,102763306898245296610058260),(1056,657604719426961424),(1057,255046176716752422890486661142),(1058,7221300422609028972431230869250068),(1059,589386673542742630592715360864084414423069),(1060,107598382910851808959569961),(1061,128654673019039),(1062,3416445),(1063,1032473428561865710277509947433),(1064,8412530541514160504964),(1067,3383679),(1068,127008694149255),(1070,516157),(1078,1026920232118288516),(1080,129757943029936),(1081,1026930674324283433),(1094,1031442526463713481),(1095,1031448024021803144),(1110,1062977069301235887),(1111,711649014467035166),(1125,1026920232118288521),(1138,1117012568181407864),(1150,990895284262510746),(1151,125909182521477),(1164,1544768760807047190),(1166,9408893443614701092999),(1168,139104127516845),(1170,59489889652982095774036266286032928806),(1171,13490266278),(1172,1013420430365892744),(1173,107603732466633186743132228),(1174,954873080286224471),(1176,3969674219586581375372662935562599130225475618),(1177,1148547662855143593),(1179,232759024658503399257626026015),(1181,122407650373614628820762655),(1183,9371972920119111884869),(1238,103366958043230825345597513),(1239,103366958043227526810714191),(1240,1008923978503233625),(1241,138554236723321),(1242,8634116660276118233255),(1243,12617996333166656921622),(1244,140203437580460),(1245,139103322153108),(1246,3416421),(1247,3383639),(1248,103669226351082535891025928),(1249,3383607),(1250,28318010464902690997973752921244127099424610500612),(1251,131401304367238),(1252,9298185943824139460677),(1253,9371972920119112179817),(1254,837756402579759253),(1255,15101255887),(1256,12617996333166656643094),(1257,1396149973103845398),(1258,11437373172956122226719),(1259,12544200349122673844244),(1260,139654890086521),(1261,15101296735),(1262,140202833797321),(1263,1013428127551529110),(1264,117111478452357),(1265,117111478722693),(1266,1067452076055625780),(1267,1067469668241670228),(1268,128655679651999),(1269,13208364209916567396422),(1270,14765695157),(1271,2810197),(1272,1121526062204829820),(1273,1866130252360779871084523250941964),(1274,16711139400),(1275,139103925936302),(1276,1148505326489878670),(1277,16980345013),(1278,2892119),(1279,15101239453),(1280,1860053722890649650),(1281,2941271),(1282,2548021),(1283,4464391318154217029652),(1284,16711753897),(1285,3416405),(1286,124522938512046053061689376),(1287,139103792046276),(1288,1387175209240657940),(1289,6863004042621361627236),(1290,8412724170455587283040),(1291,2040009),(1292,128655344148649),(1293,954868135906754644),(1294,959379434061930644),(1295,1540265),(1296,1135006070667681844),(1297,15101296841),(1298,139654687866966),(1299,16711139414),(1300,28413151358217949832011796),(1301,102763306749625409194074141),(1302,1116974629257904180),(1303,139103590645948),(1304,1143996227424780340),(1305,2150158270771006118241827568320546),(1306,140204713042109),(1307,1148557009039982768),(1308,109959216545864),(1309,140203437457580),(1310,12752224425),(1311,1148547662922252463),(1312,9408979015856314253487),(1313,17114202271),(1314,3088693),(1315,1148541610709139598),(1316,12618117933655130808342),(1317,1044947826982305928),(1318,1053945679045681300),(1319,3416373),(1320,1116972980930379896),(1321,2793781),(1322,12580931688989460824084),(1323,1785062519713513823478733091405844),(1324,2109620692289638961272484285153300),(1325,139100368904340),(1326,127554691563656),(1327,139102986403949),(1328,15101296721),(1329,1013428126947205270),(1330,3383655),(1331,2941285),(1332,13171443699621292458022),(1333,1139541563179573424),(1334,1032468592268291441402105470996),(1335,14905446625006743552034),(1336,1044961021591658672),(1337,140202833739935),(1338,1144019321397502110),(1339,14429520007),(1340,123709958095055),(1341,1053966021823094981),(1342,1044934630963486856),(1343,1556649),(1344,1135011022027219100),(1345,12147990664),(1346,118207634505758),(1347,28413151358217949831938068),(1348,110512261349512),(1349,16979984541),(1350,3121461),(1351,3121509),(1352,93393356740225405496377380),(1353,10537205893),(1354,110510986133639),(1355,1044961021927170212),(1356,11363568181163262910484),(1357,2150145892881844370974053398265860),(1358,14610298719827390726178),(1359,1387141674337476644),(1360,1139541563313815781),(1361,68916889132202542184505492),(1362,103367843486943064869191750),(1363,12147916861),(1364,1396149973103845414),(1365,107598235323386771133603881),(1366,2810167),(1367,732891939054749636707565772838),(1368,102762273731957281459183645),(1369,12617996333166656921670),(1370,76171108339870595209101516),(1371,11474298200596664598550),(1372,1544765461869412374),(1373,3514697),(1374,130857454403693),(1375,128654672912541),(1376,102762421323925919114084425),(1377,38386973855493776128655380),(1378,12617900199),(1379,6896781864114308599321605406228500),(1380,76171108339870595208839340),(1381,130857454403665),(1382,8412616116498780954676),(1383,1396170314471637030),(1384,128655545508014),(1385,257522661737762752333334478856),(1386,117107921592453),(1387,102762273731957281459380292),(1388,6896643234174049970198980449681428),(1389,217903744076384857418759454742),(1390,12544673229832528240722),(1391,114358941221000),(1392,1396146674367512598),(1393,732891031327367257607480066056),(1394,232760535926521445025317101590),(1395,140202833838287),(1396,9933226007),(1397,1121524414547656776),(1398,2548009),(1399,8117553784115361456276),(1400,1228821),(1401,1950092726867640342),(1402,12544457057050414456914),(1403,13490266260),(1404,12617996332616766791711),(1405,1144030861974052948),(1406,1144013269788008500),(1407,26296424243130092059090964),(1408,130870057148278909912268836),(1409,8412616116501197168692),(1410,9298185943824139755625),(1411,314463369556620914147390177311),(1412,130857454641328),(1413,14295400581),(1414,1053962173398220835),(1415,1022571721747150195846537592854),(1416,128655612616849),(1417,102763306745121808962527252),(1418,1148557008905740469),(1419,140203437555857),(1420,140200484135007),(1421,1745029),(1422,102763306749625409193877524),(1423,1071986468787396784),(1424,17613853160286055090968586459025743899),(1425,136901277958196),(1426,2109620692289638961272484620697620),(1427,9372062948129113825311),(1428,103366958029716727928602697),(1429,103915996954748),(1430,128655545450653),(1431,129757741350981),(1432,1067469673342738564),(1433,15101313231),(1434,2576140873485644109582156943425570),(1435,13208337187767704928294),(1436,11208409223),(1437,12581075822871382114326),(1438,31133234447846165530722324),(1439,1482885),(1440,136351521906729),(1441,15643410979491829563423),(1442,2576138397908276708165766120521750),(1443,1556655),(1444,120960574955725),(1445,123709018448029),(1446,15101173917),(1447,9408911464059450671280),(1448,139103322087625),(1449,12617949317),(1450,125356473647252),(1451,309517654471344368206515503124),(1452,8302039248048467902494),(1453,123709958086813),(1454,136904970149960),(1455,139104932503720),(1456,123709756727453),(1457,14315051745353585434628),(1458,15705014431),(1459,1144050653183541345),(1460,3481959),(1461,1144013269854789673),(1462,17614360195764927671581866039235985412),(1463,13208364209916567396393),(1464,103670001114336381075226653),(1465,9372081014208897974367),(1466,10920940896786848227363),(1467,139103322153156),(1468,2040039),(1469,1228933),(1470,12752117927),(1471,128655008456849),(1472,128655478218897),(1473,7261949420530040947505290333700118),(1474,3088727),(1475,13909268418326325411862),(1476,855787295844065437),(1477,17113595939),(1478,1071982620496699568),(1479,8117414171977157157012),(1480,1035937873579024425),(1481,1116994974048518160),(1482,16980418748),(1483,129758144200828),(1484,1135023662853726292),(1485,1135017065783959624),(1486,136355212894249),(1487,6896633338210444523070281029951570),(1488,16980287669),(1489,855771350442295391),(1490,14295793845),(1491,16980025512),(1492,1396149973103591443),(1493,1482909),(1494,9371792768440791842974),(1495,3088681),(1496,139100838273117),(1497,93091900350318417889607716),(1498,124826092371712337643085874),(1499,140204376522854),(1500,25942836127355921462632720756362311845709443399697),(1501,1013430327111630998),(1502,13208337187768711561257),(1503,15839396015),(1504,11437233554769597087751),(1505,1144034165945630846),(1506,140200350449823),(1507,14765694997),(1508,968387732626989206),(1509,8560329692229227577479),(1510,16980082861),(1511,37480722203628425615786028),(1512,107598382910851807147368453),(1513,1396185707433099302),(1514,1639378441399271473),(1515,207996898847158477818943389702),(1516,1603340298196131876),(1517,13208337187766832357414),(1518,1396146674099150870),(1519,11437233554770134163494),(1520,11438314448367986745379),(1521,13208337187768711176199),(1522,13208337187768912715823),(1523,299614134341578315137754267684),(1524,108202698242201286787850313),(1525,103915996545052),(1526,11953868506667541897220),(1527,1396220891603812390),(1528,11732696752056516853790),(1529,1148545463832150192),(1530,13134568226422474448964),(1531,16980025508),(1532,307042075775525141743355133986),(1533,120958426775659),(1534,140203236507838),(1535,139104060448981),(1536,107599010100150315084259364),(1537,108312969494662),(1538,1139536062668251304),(1539,732891937394475107831146151941),(1540,8634103167071704154212),(1541,3088713),(1542,139649856028688),(1543,1603340298196131908),(1544,9298167939327207899284),(1545,3088743),(1546,14295670948),(1547,70730204196258027646017668),(1548,981902380337037398),(1549,12544200351321898524740),(1550,126035128849273411609174061),(1551,1612345298226110505),(1552,1117012568382709880),(1553,1026937826451816580),(1554,1026937826452086931),(1555,2941239),(1556,1616826354844975142),(1557,15704998065),(1558,15975623494759893843988),(1559,16711999689),(1560,107598382910851810973065293),(1561,70126110207819738898301060),(1562,16980476077),(1563,1396220891603812374),(1564,93699942342885263777660966),(1565,16980287693),(1566,140201759989950),(1567,1067478469435760772),(1568,11437445227251222364167),(1569,1785062519713513841494781069770772),(1570,1540241),(1571,1121524411594997800),(1572,130857722839121),(1573,15839125585),(1574,62871669684270893469147278),(1575,123709957988553),(1576,123708951306399),(1577,1035950524204638342),(1578,103366958029716727928528918),(1579,36573474445607390108893204),(1580,7416406361532837953576),(1581,16980418741),(1582,139102516641949),(1583,13490364549),(1584,16980418780),(1585,4300366066397728973297321344311428),(1586,1148546560659202196),(1587,64080447947945132453707920),(1588,16980287645),(1589,1134999473597915176),(1590,130307765813436),(1591,1148546562739396765),(1592,125908847075529),(1593,124523196739434889154707464),(1594,136900472651816),(1595,1139540463198052540),(1596,1062977070509400240),(1597,102762421346446116274118676),(1598,15101313225),(1599,170428463513635),(1600,3088695),(1601,14765695109),(1602,15101288603),(1603,123709353599124),(1604,140202833682591),(1605,1441855),(1606,1613957),(1607,125906229469331),(1608,16980418733),(1609,1148541614803345562),(1610,13490266262),(1611,12580949705037439189012),(1612,13171520261364042342441),(1613,140202632265903),(1614,810740302977540228),(1615,9408839381174497566870),(1616,140202833739983),(1617,11363757365882515595284),(1618,9298122900031526633561),(1619,1950115817014501411),(1620,846844682090604492249159221270),(1621,1031427680908943508),(1622,107900466575600955592851492),(1623,11812593831),(1624,981901280825409620),(1625,123709957988497),(1626,15101296845),(1627,118209647952019),(1628,1148548761964372158),(1629,140202833731774),(1630,1693419987123503145),(1631,140202833797328),(1632,127555094257828),(1633,125906632220841),(1634,2924853),(1635,1400686560898859058),(1636,302086991293749620346058063892),(1637,72241878047169870420320452),(1638,14295867540),(1639,487338849888236706186831970438570788069413),(1640,123709488226505),(1641,2576128490155799620174094440693794),(1642,93090424327065744601137181),(1643,887308094182588581),(1644,123615801299355078483943430),(1645,1067452079008948356),(1646,139104060407965),(1647,16979927197),(1648,11342610565),(1649,17114144927),(1650,1212439),(1651,1212425),(1652,110512261218452),(1653,549711270947250233615007760526),(1654,16980344989),(1655,8634089656273023344775),(1656,10067443733),(1657,1044947826982289544),(1658,846844682090604492249562021910),(1659,792726454291046533),(1660,14295793811),(1661,93090719587568061933617205),(1662,231979223440663917566649083369781772598003513814040580),(1663,113944505517494023913619463),(1664,255046176938117856474140295190),(1665,13208337187767973388323),(1666,1540145),(1667,128108474310837),(1668,136347965693987),(1669,107598235323386772274618404),(1671,16710811683),(1672,140203706007647),(1674,8120639523),(1675,1878068120661958691),(1677,1148546560659267765),(1678,117111478722729),(1679,631425590996300850455075225772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6446f8c8911a5 0xb9408688a70da6 0x232430088db05da 0x34360d481a70412) (w 0x340c689cb8b11bd 0x20cc68b8a650d1e 0x23343f0868b106a 0x236c26482ed1a1a)) (q (w 0x89410488c90c02 0x3436176868a8fc3 0xbb45d94d198992 0x293c68b860111b6) (w 0x6940d487e10ed6 0x89611282091192 0x180646e8c6111a9 0x1ad42d384f115b9))) (q (q (w 0x172c2ed88d50c46 0x2b7619c8c7e8fc3 0xa3406f8a8b110d 0x1d1c37c8b75058a) (w 0xbc43f0811d107e 0x132411288dd034a 0x122c10488c90352 0xb0442e8c7e96eb)) (q (w 0x47441f86f910bb 0x82446481a50352 0x2ac466f88869767 0xd6a68bc2091192) (w 0x233256ec33115ba 0x18042ec8d219446 0x221c06f849f09e2 0x232468b88d315ba)))) (q (q (q (w 0x2ecc46e8d150412 0x8945ba88c71a2a 0x180624589c30992 0x2b7641f86f90581) (w 0x148c24f80df110d 0x2dd610488c909e2 0x236a52fc30b14bd 0x1f8446346018c02)) (q (w 0x177c69047e19a2e 0xd6c1838a189767 0x5bc5d988c71516 0x23643f088d316ea) (w 0x37c185888701a6 0x345416282c10d16 0x6a4300875d1066 0x122c11288dd034a))) (q (q (w 0x236c26482091192 0x6940d4885c8c03 0x1be468a82091192 0x236c30087c30ee2) (w 0x148c35c43098612 0xbac30188c68c03 0x12b23f0c2091192 0x166c069885d86e2)) (q (w 0x202437c89bd058a 0x235446b87c51022 0x181c2fe85f1119a 0x6ac0d281a9034e) (w 0x1f842e582091192 0x17c618488cf0d1a 0x1a343f085cb194d 0x2f82303c5f1118e))))) (q (q (q (q (w 0x1d743b189c30e86 0xdc425680d3058a 0x6a430388050b36 0x233c3f081ab034a) (w 0x172c2f888c70612 0x6ae10488c90d1a 0x23346818ca71021 0x23542f185fb11ae)) (q (w 0x1f842f888c70356 0x31c20d5c68d0b96 0x133c46988cd0a36 0x293c41a868b099a) (w 0x89446e8309119e 0xd6a2f1c1ab11b6 0x178c2f8c2c10616 0xce410488c9034a))) (q (q (w 0x2c322f1c1a918fe 0x16045a4855d0aa6 0x181e46c851b0b0e 0x2a845ca864713ed) (w 0x1f8646c86d711be 0x181c46985e30b96 0x69c172810d114e 0x237418488cf0352)) (q (w 0x178e0d588db044a 0x6940d486f90be1 0x344a2f8c2091192 0x20fc34585cd0dae) (w 0x13342f188d50be2 0x89446e860711a6 0x6ac46d8309119e 0x4344538c7f0672)))) (q (q (q (w 0x69e0d481a705ca 0x1f8446a85cd1715 0x1a2c36b85cb11be 0x34c4dd88d3099a) (w 0x270c52788331422 0x233c0d281a70ed6 0x236c11288dd0612 0x69610488c90356)) (q (w 0x69e2c084510b0d 0x1eba0d4c30b0d71 0xbb40d242258d2a 0x82446481ab11b6) (w 0x6ae529849e834b 0x288a104c1a51a1d 0x236458643098a46 0x17c61858bb08bc7))) (q (q (w 0x197c33384530c9d 0x1d0c02c820e8c0f 0x19fc46f47e18252 0x69446886d7110f) (w 0xe5a453c20911b6 0x147c1a348c7806a 0x232618582c0868f 0x1612466c8a711a5)) (q (w 0x143c2f148cf890e 0x23342c089cf0a3e 0x14aa466c1a511a2 0x147c65a452b8662) (w 0x15542a785e311ab 0x237446688a711a6 0x34222f1c1a511a2 0x234444385e30412)))))) (q (q (q (q (q (w 0xc2c1b041a5834a 0x178e1b587a68413 0x104a3bac36b0ee9 0xdac2c5441386d6) (w 0xdae1b587a88b17 0x1d421cdc42d0735 0x173421b47518b9a 0x1ea61558bc48f4f)) (q (w 0x23f20f6c5ed03d9 0x144c20248878652 0x1bae06a86ea880b 0x210a453c5cd17cd) (w 0x11cc3ff4843898e 0x23362e88ad28fff 0x15ae2b5840b0add 0x1bc22b7c5d116dd))) (q (q (w 0x12043ff46f18a0a 0x17542ed89848fff 0x13cc27d83fe91a3 0x235e2c48aaa91a7) (w 0x235a3b0cb910ec1 0x212246cc5cd1932 0x26f44278ac10be2 0xbc434588351416)) (q (w 0x29b441a45f18bb2 0x3045f1876691b7 0xb14160826905ea 0x1be455482e50416) (w 0x78415687710e8e 0x90c1604767834a 0x1d1c37c87670416 0x82a3b3c1e1055a)))) (q (q (q (w 0x17445f282730df6 0x1bb237dc56f03c2 0xb940108be30182 0x26f44e182c50b36) (w 0xab439f873d149e 0x17440da8589004a 0xb1246ec1a503c2 0xab437c87670032)) (q (w 0x123c3d84767804a 0x2f5437683810d22 0x24c400d83cf083e 0x1d9c402859b0b32) (w 0x2374107820b0076 0x29bc38487911026 0x17442e18c1f004a 0xab437d858903c2))) (q (q (w 0x6942b7860f036a 0x1a6424a87b08e13 0xe0454d87b0892b 0x1eac5e7878d0d26) (w 0x2d8a1c0c1a5083e 0x12543d886e1091a 0x91438483810d32 0x166c2cc83cf083e)) (q (w 0x307c0128767100a 0xec105856f0c1e 0x7842e885c3041e 0x28021c0c1a50b12) (w 0x6f416244958826 0x1e363d0849a837b 0x1e8624584c706ee 0xb22409c1a5104d))))) (q (q (q (q (w 0x13c4185849f14a6 0x1f12413c6b50d6e 0x333c2cd47bb8f76 0x1efc53287a31002) (w 0x131c2458ac10f72 0x10bc35e48dd8b12 0x2e9404a8c1491bf 0x26fc654409581ee)) (q (w 0x10b446348fd9386 0x31842d385a91263 0x33644694a6d8c46 0x2a860d28ac10942) (w 0x2aae1628cc50b35 0xbde17a82f705c1 0x9a4567cacf0b81 0x16941cc426b84d6))) (q (q (w 0x16fa2d2cccd006a 0x2b4e2c485bf8746 0x2c364bb86d7131d 0x161a5a4c9891811) (w 0x26aa5b1c4810a3a 0x4544104b6f8db2 0x176c47d4b758236 0x3c00480fe9717)) (q (w 0x1d3c3ee854c9763 0x2f3e49e89a31767 0xb925eac3a30979 0x126a5f0c7c5184e) (w 0xb925f3c3ff09ee 0x38a604c107056a 0x31fe0d286e10e1a 0xe7c559843f07b1)))) (q (q (q (w 0x329e12081c09933 0xd22236c29108d9 0x39c093434981e6 0x23f44194ca9822a) (w 0x29245c2811c998b 0x3dc4288c149493 0x2e1607b8ce090a3 0x333e4b986d512e9)) (q (w 0x12ba681c6d31785 0x100c207836d0a5e 0x14f429d8974895f 0x22d429c88c49a13) (w 0x1b5c4d54d099a12 0x344e4d086e71a1f 0x12ba68ac6d91a1d 0x1b645cb44af81ee))) (q (q (w 0x27f425f4b978c2a 0x345e369898293fb 0x2602690cc8f1849 0x3dc1684d238da6) (w 0x86e10d812c9a4b 0x61c2574d2781ee 0x12be194832b170a 0x30925c2c2170259)) (q (w 0x72411384af00fa 0x4b2257c0f7170a 0x3dc69384af042a 0x85607b82d31a4a) (w 0x12be435819d1109 0x12bc0cc819b10d1 0x133426b89428337 0x340098840895f))))))) (q (q (q (q (q (q (w 0x31fa420c87d0022 0x160a434c107021e 0x130a435c47d0a42 0xb9a023c0470096) (w 0xeba5c2c343021a 0x15145194d278f3a 0x24a694c1a50a7e 0x6945904093834a)) (q (w 0x2ee60d28bb89643 0x211a59ac1a51669 0x6945b64847834a 0x1b860d286e096db) (w 0x1b92003c1a5000d 0x69454d46e5834a 0x1bbe0d286ee9537 0x1bb2374c1a50dd1))) (q (q (w 0x69453746ed834a 0x25e0d2809694df 0x2a723a9c1a50ea5 0x6943854a9d834a) (w 0x8c60d282308e17 0x1d5a519c1a51465 0x6945eb4757834a 0x2fe60d28bf897af)) (q (w 0x334a3c1c1a50f05 0x69466c4cd3834a 0x6960d28cfc99b3 0x23aa67ec4e90ad9) (w 0x2202695c969036a 0x1882696c95108d2 0x162446b8599083e 0x94c3304d2f836a)))) (q (q (q (w 0x1b8437e466184be 0x6fc37687349a63 0x2c962c48b249a67 0x34d633b86791331) (w 0x4c0068011105d 0x11ec32e4d3792fa 0x1bbc1ff4d398c52 0x34f659683609a77)) (q (w 0x2d5e163859116ad 0x1f0c3dc86f91402 0x19c45ab4d3f8946 0xbce17882f296af) (w 0x199a6a0cc130add 0x237a6a1c4810c46 0x6d416248df885a 0x89c01482209a8b))) (q (q (w 0x352626784b89a8f 0x130a6a5c9b50b91 0x35226a6c681078a 0x104a6a7c545073e) (w 0x35461d183a519b2 0x1eaa6a9c0c118fd 0x25526aac5370a6a 0x24b6496894309aa)) (q (w 0x34ea6abc4d51299 0x37406b8d5986e6 0x122c26788390936 0xe5a6adc3a5073e) (w 0x3d42584c8d991a 0xa9c47a4d5d871e 0x1be45058ac69abf 0x2762563c83f106a))))) (q (q (q (q (w 0x267430a867d0d6e 0x19726b0c35516f2 0x358e30a86170902 0x16a26b2c6150d6d) (w 0x185420385a7118e 0x359e2ef8d5e918f 0xf0a6b4c6d91341 0x6d41094d6b8096)) (q (w 0x35be029812a9adb 0x35c63d58799075d 0x32f41778b01107d 0x173450988f49603) (w 0x284e11e823b0baa 0x1a2c6b9c1f911e9 0x1b6441a82a712fa 0x257c44f88391416))) (q (q (w 0x35d606980f701de 0xb34096821703a5 0x8dc5a485cd1aea 0x2d4c208840d080e) (w 0x35844c98d651342 0xd54692895f0992 0x172c50985a89aef 0x13246bb82d11aea)) (q (w 0x257c6b289a10c2a 0x35844c983551a4a 0x35de2fa81d29427 0x8dc34682cf0432) (w 0x84210cc35516a6 0x2ebe0f0868b175e 0x23d43b084d5173a 0x164037806d129a)))) (q (q (q (w 0x32a43c3811b0256 0x8644ce8a131832 0xa345a98d2512be 0xd54208840d080e) (w 0x257a10ccd611326 0x227c4b780f11a32 0x268409583170236 0xb0c1088d6500b2)) (q (w 0x270c52787431066 0x784170876b0eda 0xbc42a580d3055a 0xa346af83390baa) (w 0x243c6b0899306aa 0x32c0964a138432 0x84402c80cb8256 0x784554876d0e86))) (q (q (w 0xa9c47a82f10baa 0xce41468a130f0e 0x8644878d611326 0x2bb657682109427) (w 0x23d417581e11552 0x172c1468059043a 0x78457682e296a7 0xd4a576c2ad05d6)) (q (w 0x32c3c381170cee 0x8f411d8b530256 0x243c6b089930672 0x284c4ce868d0432) (w 0x35941e989a0847b 0x4b406980ed113e 0xb8c3b58a4f16a6 0x2dec08082ad05d6)))))) (q (q (q (q (q (w 0x262401985aa87a7 0x1640d681b5025a 0x26742ea8aed0416 0x1db43a183d30d1a) (w 0x23d417581e105c6 0x2dec08082ad054e 0xce430a828d047a 0x243c6b0899306aa)) (q (w 0x2a4416242198432 0x8f615682eb03c2 0x12221aac1e11551 0x103420386170556) (w 0x17546af43d38c2a 0x18541c685a68913 0x32a42a58c029427 0xf6c2678c1901ee))) (q (q (w 0x7e410987451576 0x25341e988c700c6 0x10341558841051a 0x169c1b884070822) (w 0x197423085a9035a 0x35a21e9c6170c2a 0x34dc30a852d0d6a 0x231e2088407081a)) (q (w 0x358c50983e51506 0x16a432e8cd707a6 0x185430b82370b4e 0xf4e1df899d11ea) (w 0x231c5cb83311ad1 0x1044203840d1a6e 0xf6c0d68b2e87cb 0x20f43a38abb0426)))) (q (q (q (w 0x185417882f3107e 0x349436c8b2a918f 0x135c463890f0476 0xf944ce806308d2) (w 0x104420684071a6e 0x78410843e5933a 0x284e0318bae918f 0x161428d855713b1)) (q (w 0x133c4af8c190b0e 0xf940fc8a1309aa 0xf4c32d85f7129a 0xaac42088f5051a) (w 0x12242038411081a 0x1e1a1e9c3bf133a 0xf96065812b0236 0x2caa1e9c3d31311))) (q (q (w 0x243c16782d31aea 0xa3458081ad036a 0xc5c42344898476 0x1d445d28811121e) (w 0x24bc305839d07be 0x3a43c343df83c2 0xfac256807700de 0xe6c1f3812c8c17)) (q (w 0x146c4d083df0c16 0x12045b18a23113e 0x25f42af88bf1ac6 0x1324266894d12be) (w 0x2e740f08489099e 0x1634368867f12de 0x19dc4ce88f50ba2 0xf7e1e986170432))))) (q (q (q (q (w 0x2e740f0834305cd 0x12260808119117e 0x2692305c2ef118d 0x231e1ef88478dae) (w 0x8f2497c5d10c15 0x34c079890f036a 0xa3402c812d07ca 0x8f61e988f50ba2)) (q (w 0x34c48781b50591 0xd6c093830b1656 0x1b4c0fc823b0912 0x1cfc39e8a4f1386) (w 0x231c4be823d125e 0x269447a8219051a 0x10342088c1907be 0x8f61e98683080e))) (q (q (w 0xb0419e824f0e11 0x270c52782ad06aa 0x26f42cc873d14ca 0x17442c481b50e7e) (w 0x1226656859887cb 0x306411e867b1339 0x8f6208840d080e 0x14b435a86d51341)) (q (w 0x104420684071a6e 0x196c2c348c78c2a 0x231c1ad832b0a62 0x104420380951756) (w 0xf7c4d282190d1a 0x26845958d648433 0x35d44d0465b8476 0x2142463cbf705a6)))) (q (q (q (w 0x25344af892f93c6 0x74a4ecc4cf0992 0x276411b88c7167e 0x17442c68219133a) (w 0x86611e88f507a6 0x1dc11bc0f50259 0x231e1f2820a847b 0x243c0da81e105d6)) (q (w 0xf4c2e8828d0432 0xa9c1ef89a511ea 0x7641ce85c88433 0xf7e3778d2687a7) (w 0x1b5c4be82a71ae5 0x264c33e868b134a 0x358c4be49d98432 0x359c4d2894d0dae))) (q (q (w 0x264c4ec867d0b96 0x19e44ce49d98432 0x8644c989d913c7 0x284e0318d6c93b3) (w 0x17ac2f0894d1692 0x104420684070b96 0x8441e983d89507 0x11844a68d6700c6)) (q (w 0x243c541865d1ac6 0x210447a81f90cb6 0x1b5c4be82ab054e 0x26945bc899d0da6) (w 0x101c30b828d0cfa 0x264c30a8411081a 0x2aec41f87470432 0x169a1e9c9d9107a)))))))) (q (q (q (q (q (q (q (w 0x12ea4ecc5a919ae 0x7e40224a83820e 0x132407a895e9523 0x4b4065899d06de) (w 0xf0c4b783e30bde 0x8644c98d63081a 0x278a1e1c40d0786 0x264c1e1897d099a)) (q (w 0x1a041e9896f0432 0x278a1e1c2191326 0x25341e983e3899e 0xf0c1e083bd12de) (w 0x25f21e0c2191326 0x19e44ce84cd0406 0x264c1f1894d00de 0x17ac2e442038432))) (q (q (w 0x1e1c065807d03e6 0xf0411d8617047a 0x8644c983e3129a 0x1a044b740cb8406) (w 0xf4c10c89930196 0x80e0288b388197 0x1a044ce84c912dd 0x32c4af83d30cf2)) (q (w 0x4a2065c2191326 0x1ad210cc11501d2 0x12dc173423b8c2a 0x1f44a643c18ea2) (w 0x6d446343c3899e 0x1e721e9c5d103c2 0x235a1d6c3ad0dde 0xe8c49243e386ee)))) (q (q (q (w 0x19669880648bdf 0x1e1e1d5810f1705 0x2994463cbdb05c1 0x29942f749258ee2) (w 0x175c46e49e3937e 0x2abc403843695db 0x185c065865e965f 0x2d4e3018b398c2a)) (q (w 0xb043ae89e316b9 0x2d4c47a81b503c2 0xab459c85cb0a72 0x23d4504894c96a7) (w 0x270c3e0835513ae 0x37c161875d0eca 0x146c1af895f0672 0x13c40658b5312fa))) (q (q (w 0xc2c33c8993113e 0x269430a86b50662 0xab433d896f0cee 0x2d4e6b2832b121e) (w 0x26225c1c5f51671 0x26925a9cb8316a6 0x26845c1c6770daa 0x2e944af49a196a6)) (q (w 0xf5448784c706e2 0x1d1c55d8ae307b2 0x170c0318811101e 0x118424381e110fa) (w 0x180c33183a311ea 0x32c30a861716ba 0x25f42c48b390b96 0x19ec4c9896f1342))))) (q (q (q (q (w 0x17d44c443d58cf2 0x243a1eacb3907aa 0x180c47a865b05d6 0x25f2407c3d51672) (w 0xf543018a911706 0x49a1eac80f1672 0x6d4160480f81e2 0x268602783c490fb)) (q (w 0xf625a9c30b0585 0xabc1604b5d9816 0xddc27b8c1a9707 0x2e765b685c2972f) (w 0x2ebe0db837f0b35 0x78e0f183ab0ea1 0x1ba25edc54507fd 0x8ea5fbca9d03be))) (q (q (w 0xbec09b423b8a36 0x32b618582cc826f 0xf544ce86d30cb5 0x34c601584b09a4f) (w 0x355a6afc52319b9 0x20d468686630902 0x185430b82c3149e 0xab41ea899d0196)) (q (w 0x1ada6abcd27121e 0x37c6ab8d618616 0x8ec4af8d5f113e 0x26cc693890f0c2a) (w 0x8ee1ea899d12fa 0x8ec69382ed121d 0x160211dc3d5133a 0x101c07b85310d9a)))) (q (q (q (w 0x14c44ed46cd8822 0x104420384971492 0x197a4d9c3d5133a 0x185430b88511a0e) (w 0x34746904d078196 0x1a744d9895f1a0e 0x26ce06583610652 0x161c3c6c4610f19)) (q (w 0x14c41bb848b0a12 0x2534690898912be 0x2a4457b83c3191e 0x47c31980591366) (w 0x1b342a58127025a 0x22fc194810d113e 0x1a74521835f06c2 0x32c20884070cb6))) (q (q (w 0x26944be83d5133a 0x22fa203c4b30476 0xbb419c834f13aa 0xb92366c3d5133a) (w 0x264c45f81e1021a 0x1b34368867d0abe 0xf544ce82ed0c2e 0x2c7c4a6489f855a)) (q (w 0x270c4198d0d099e 0x32c30a8617113e 0x4b230ac3d5133a 0xb0c68680d30786) (w 0x1dac4e18a4f1066 0xd841af830b0d9a 0xbb4156861511ea 0x26740658407121e)))))) (q (q (q (q (q (w 0x8ec4d2897d07aa 0xf0c33f896e8787 0x2ce211dc23b134a 0x8ee11d83c38b96) (w 0xf62203c6690b81 0x211c4ce461580c6 0x196a423c23b07aa 0x267411d890f0db2)) (q (w 0x43c374465b87aa 0x290c2b486d0913f 0x32c208840d0c2e 0x12cc366823b0ae6) (w 0x343441f8771108e 0x267411d84cd0cb6 0x79c3c340cb87aa 0x9b413985c0881b))) (q (q (w 0x185e07a81288823 0x269232dc02b072d 0xf544ce86d70cfe 0x32e065896f0476) (w 0x6d42c48767041d 0x32e1e180ca8477 0xebc01d80430421 0x12e40208d528787)) (q (w 0x26fc264848b1492 0xf56012811d1066 0x306a366c8130935 0x1e4c1ff838309b6) (w 0x1e4c1c18be68ecf 0x22fe26e8a00908f 0x23d63aa87d90a15 0x1532487c3f90a15)))) (q (q (q (w 0x2e5c1d7494d8fbe 0x126a4afc79d07fe 0x25f61ff896f86fa 0x15bc604860f1a75) (w 0x33bc4e3498983c2 0x160c368813f0906 0x32c2af8a47031e 0x264e221874a8907)) (q (w 0xd82021c043041d 0x3143a4499d8656 0x1a6e34d8a00818b 0x7843058ca7041d) (w 0x269637683df0e6a 0x26ce1078ca70421 0x204a4e3c2730689 0x1dea58fc01b079e))) (q (q (w 0x20c2118c31b0462 0x1dee677800d0026 0x2ce62f5848107d1 0x206a07ec0fd1149) (w 0x4ac0738be780de 0x272462f8c1b824e 0x27ec4c04d0793f6 0x29240808d069a4f)) (q (w 0x288c5664d078b1a 0x341e2c68d07120e 0x2a8a241c34f0905 0x2212551c0ef0652) (w 0x229438c85810abe 0x2a8c44b4d539546 0x22aa6a9cd531aaf 0x24542c0855f021a))))) (q (q (q (q (w 0x20e43698d53120e 0x20cc4df8a491a0e 0x12842c6849f09e2 0x122c08e88351416) (w 0x17dc3334d078992 0x3bc52d4d538c46 0x280416e89b294b7 0x358e209873509ba)) (q (w 0x7844098023041d 0x34ea6b2cb1f0746 0x24026b3c379073e 0x26026b4c9071446) (w 0x13c44fd89511446 0x1bbc3768d629adb 0x2c7c24583791ace 0x107402081071aca))) (q (q (w 0x358c6b68d689ac7 0x12e4278883f0e8e 0x132408e8833137e 0x230a6b6ca490916) (w 0x26744d58d739486 0x35b60128d6c9aeb 0x3f41b08d1b06bd 0x120c48040fd8196)) (q (w 0x241c48a888b1156 0x84c146848381fa 0x41c6b188130046 0x40401286d30e32) (w 0x1074278883f0e8e 0x20cc4df84b90082 0x292424584c9023a 0x41c58f4d1b9ada)))) (q (q (q (w 0x946b688391a36 0x282c24f84a1083a 0x26fc25c8041106a 0x122c264811d1066) (w 0x2fea683cd071492 0x24345d5889d163a 0x282c24f84f11a0e 0x122c264811d106a)) (q (w 0x346e17c8a009a0f 0x228a6b6c67d132d 0x2fac35c8d799546 0x244c676888a9af7) (w 0x13c42c68d7b1afb 0x84a6bfc4ff09fa 0x2c7c40980231a0a 0x1d1c0128beb020e))) (q (q (w 0x12e4020841d107e 0x132408e8833137e 0x13fc27e8a490916 0x946bf8d631afa) (w 0x12e441f87471492 0x132408e8833137e 0x13fc27e84f10916 0x267c52d889c9a0b)) (q (w 0x13f427f8d05121a 0x282c24f84a11a0e 0x1324245811d106a 0x141c69d4d0585de) (w 0x301a683c0dd09f2 0x7c1094c078032 0x18445004d638032 0x33945244d7d8c26))))))) (q (q (q (q (q (q (w 0xadc6bfcd0501a6 0x1a5431d86ca9b03 0xdcc1ff4d8387f2 0xa3e1478a9c9b0b) (w 0x20326c3c0590245 0x1b4c4cf4d8981a6 0x7e44068d229b17 0xadc68280d31b02)) (q (w 0x363612282129b03 0x359c117833d1b05 0x208c4098d65138a 0x284437781b5035e) (w 0x1d1c3b882ad020e 0x10442b883f0df2 0x292441989bf0972 0x132424f84a1083a))) (q (q (w 0x47441a8a0b0916 0x354434a8a009b07 0x122c1bb83731ace 0x34c6724d8f81b2) (w 0x784222863a9b23 0xacc34b82e10d96 0xfa2117c22f067a 0x18826c9c4810bee)) (q (w 0x6cc6c14d95849e 0x360a6cbca111b07 0x122c1568a111afa 0x20fc37c8833004a) (w 0x2d40324d83823a 0x90c1268213016b 0x1a5c365424d804a 0x111c126831b067a)))) (q (q (q (w 0x1de421e83df088a 0x17c26ccc0250dd2 0xe041608d9906ee 0x17c6156869d036a) (w 0x26c0d7824d0581 0xd541a0833d153a 0xe0c1f9841707be 0x1c1466c87931b1e)) (q (w 0x9406c80e10dd2 0x1c1624582ad1afa 0x366e15681af1389 0x8bc6cd81a90581) (w 0x17c4382849b09e2 0x1c6415681a11afa 0x1ba43ce88230e5a 0x37c07080d919b2))) (q (q (w 0x1d1c3b880251b06 0x282c41f87070df2 0x10442b8a65106a 0x47441989bf0972) (w 0x35fc524848b0992 0x360e0da8d9a8be3 0x366e2f88d811441 0x47441f86f91b2d)) (q (w 0x206c04e80569b2f 0x5bc0b8813b0116 0x18c24d888109e2 0x7640f08d99079e) (w 0x90c109820b00b2 0x230c45181a10636 0x360c160830b0da6 0x208c3968779045e))))) (q (q (q (q (w 0x38466c86e90f3a 0x41c6cb80d301be 0x366c6c58719055a 0x12e41ce80410be2) (w 0x1c1c50589bf10ae 0x4043b887470df2 0x292441f88351066 0x94264848b023a)) (q (w 0x7e4178890680af 0x81a02bcd8100ae 0x15a045c9af135a 0xe7c1c140578dae) (w 0x1f543ec874b0f1e 0x178a04ec41d0a16 0x4ee1cf83a30ee6 0x81c3c583a90b15))) (q (q (w 0x1a9c500813b0706 0x1a6a117c41d013a 0x162e1cf813b0ee6 0x211c50083a90bc5) (w 0x1b7424585050d42 0x141427b87aa8be3 0xa3a350c6dd0d37 0x17dc2d5428f8522)) (q (w 0x1a4436e478f8c46 0x35441b987ab1402 0xaee15d848b073e 0xa3c1338065041d) (w 0x99e01286e9153a 0x1ac23ecc30f1705 0x243a188c6930622 0x2d4108484787e6)))) (q (q (q (w 0x2db4133820a816b 0x9405a490f804a 0x359c2f188be816b 0x127c25081b5083a) (w 0xab46be84c91422 0xf6a45fc3a30916 0x2a725b6caa903f6 0x204a5c1c20b03b6)) (q (w 0x360624f84a1083a 0x1b361f988470d99 0x13746cbc2f90fe1 0x35f401286a09b33) (w 0xbbc08e8833055a 0x1a861cf88670916 0x76c12182f91539 0x83c10982c11402))) (q (q (w 0x2b041e782bb0bc6 0xe8c45f86a10936 0x20fc37c87470992 0xab46be88351416) (w 0x122c177811d1066 0x1bbc43386ed0dd2 0x6d46c042bb804a 0x35f42f846a19422)) (q (w 0x219c3768833055a 0x20d450582bb0dde 0x132401282ef023a 0x16ba2f8c1b50916) (w 0x219c36e4d9b8d66 0x946cfc6ef1b3b 0x170413981a49b43 0x368435886690d26)))))) (q (q (q (q (q (w 0x107c1ef81e106aa 0x17c424d881307e6 0x1dc40da81af057e 0xab46be8a65109a) (w 0x282c15d86a11066 0x47441f86f9106a 0x94083810f05de 0x178a2f8c48b0992)) (q (w 0xc3c18a8a01121e 0xab46be8d9f0d46 0x2e0a351c0250dda 0x93436e830f04ce) (w 0xe041ef843d088e 0x6842f882c10d46 0x1cb415d86a101be 0x1bbc374879d10ce))) (q (q (w 0x43408380250992 0x1c1c37c8747021e 0x299441a8a0b107e 0x47441982ad1afa) (w 0x284215dc48b05de 0x2db22f8c0e10366 0x142c3f8841905fa 0x37c3ed849909ba)) (q (w 0x2aa4134821089bb 0xffc34c81a503b6 0x137424d83cf06e6 0xe7c156848b035e) (w 0x90c1e7821289bb 0xbe46cc831b0936 0xab424584dd0582 0x361424d44dd81be)))) (q (q (q (w 0x280426e869b0d22 0x122c1568d7d1aa2 0x1b3226ec39f0ef2 0x26a34cc6ef0fb6) (w 0x9a454e46a184e2 0x1be42f882ba8d47 0xaee177811d107e 0x367a366c67d1309)) (q (w 0x2924083810f00ae 0x356a487c02505de 0xb746be8a010d22 0x142424d83cf1366) (w 0x20fc3a385e3121e 0x34141ea88351416 0x1bb439a80570576 0x29240878025020e))) (q (q (w 0x20cc4df84b90746 0x122c26482ef023a 0x2b046078d06879f 0x941cf83cf06ee) (w 0x26f4505810f020e 0xaec68283d5106a 0x47441989bf0972 0x15c524848b0992)) (q (w 0x18f420343cf85de 0x704123822b0d62 0x784032828f0416 0x107c1ef89a50622) (w 0x126c40983f307ee 0x20fc3a3890f0a12 0x299441a884d1416 0x12e415d8d0507aa))))) (q (q (q (q (w 0x132408e8833137e 0x208c37480570916 0x41c37687350dde 0xbbc524810f004a) (w 0x349c4834407879e 0xf7c31e856e96db 0x28025c1c6ef1046 0x349e1708c0f85fa)) (q (w 0x2676483899d1301 0x1a442ca84e70d61 0xf7c0f089891602 0x26fc25c8a6505de) (w 0x76c1888a9c89cf 0x84c10881b10b2a 0x139c1fd8d5b9b0e 0x20fc3a387710202))) (q (q (w 0x1ba40698833109a 0x94524810f020e 0xf54284849b0de2 0xbbc08e88351416) (w 0x2e0a273c4c90916 0x5825c1c3df17ca 0x68c04382930272 0xc443498bb48273)) (q (w 0xc2c09c828f0566 0x2e0c1fc83fb06c2 0x126c273828d183a 0x101c48785090de2) (w 0x20fc38f810d079e 0x299441a884d1416 0x12e415d8d0507aa 0x132408e8833137e)))) (q (q (q (w 0x1c4c38080570916 0x41c374875b0e5a 0x941778a49021e 0xf3e5fd890c8273) (w 0xbdc17082fb02c1 0x194057828f0566 0x10841ef89a503c2 0xbbc24c881307e6)) (q (w 0x22aa057c0250dd2 0x26746ba8915009a 0x1d1c6b1828d021a 0x8424d84f1107e) (w 0x12e415d8d050272 0x15c5248833137e 0xbbc08e88351416 0x1d4a026c4c90916))) (q (q (w 0x28043da869308da 0x13dc3ba83ff0e9e 0x118420c804d0d36 0x2aec012839f07b6) (w 0x8424d8d63107a 0x7840ed88351416 0x6410782dd1afa 0x4e400f883f0e8e)) (q (w 0x26fc25c82bb1a0a 0x20cc52480570992 0x120c24582ef023a 0xa3406e810d0202) (w 0x13c441f87471ac6 0x341409c80210936 0x20cc4df84b90576 0x20d450580571492))))))))) (q (q (q (q (q (q (q (q (w 0x132424582ef023a 0x1df418e8748809b 0x2fe420d881909be 0x31217bc2450c42) (w 0x257c3578a330e2e 0xe7c1ed82f7172e 0x316122848b0936 0x19a406280fd1ad1)) (q (w 0x1345d78bd10846 0x78416e84f11afa 0x126c14681db05be 0x7c6b180dd041e) (w 0x341409c80190042 0x26fc55d84b90576 0x43c3a38a0b137a 0x20cc41e8101021a))) (q (q (w 0x474524883f106a 0x94264848b05de 0x33b44cf404d80ae 0x346c16140c5913a) (w 0x4ec6b382b10b16 0x19f44c841398916 0x4e425042bb9346 0x13cc27d88d319b2)) (q (w 0x127a17bc39f0916 0xaec17b82fb9b22 0x282c41f86f9004a 0x132425c8041106a) (w 0x20cc4df89ad1492 0x1b6424582f1023a 0x280404585e28577 0x1df418d82f91afa)))) (q (q (q (w 0xb143c98791035e 0xc15883830586 0x17c4409408b937e 0x1be401284990116) (w 0x20d45058ab1107e 0x20cc4df84b90082 0x292424584c9023a 0x13ec27982bb05e2)) (q (w 0x1b346308d6c8117 0xc76630898e8577 0x13c44d782bb1356 0x336406288d3137e) (w 0x94278808b0942 0x10441a8a0b1562 0x47441989bf0972 0xbc4524848b0992))) (q (q (w 0x2e5419888908117 0x2e2461540c58f1e 0x226445c833106ba 0xbec52442bb8196) (w 0x132424588351416 0x13404582f1023a 0x22e02686d900ae 0xbee4848c611225)) (q (w 0x22c6bf43d593f6 0x101e40689148117 0xc6a045c2ef0115 0xac415786e90ef2) (w 0xb2427e837f049e 0x127c2508845058a 0x6d455882f1004a 0x21246ca884e8837))))) (q (q (q (q (w 0x336440c84fb0932 0x2924020841b004a 0x282c41989bf0972 0x122c264883f0df2) (w 0xbc408e8835137a 0x2a4004808e8907 0x8fc09e818b02d6 0x2f1429582a30536)) (q (w 0x19f445d889b069e 0x145c577416b8196 0x2294462852b1786 0x35b44d5416b82d6) (w 0x67c056816b09bf 0x10f4185843b0af2 0x4341c082c107be 0x29940808057055a))) (q (q (w 0x34c558883d0fd6 0x1ba43968cd90f3a 0x106c07080d9004a 0x26fc25c8a490082) (w 0x20fc3a386f91066 0x120c56081b5137a 0x47441a8a0b009a 0x22c264848b05e2)) (q (w 0x242a026c04d0db2 0x32c51d40578cfa 0x1346c88d048117 0x4e2026c2ef1492) (w 0xe946b340ad874a 0x17dc2d3413986e6 0x33620cfc62302d7 0x4e41ff84bd0216)))) (q (q (q (w 0x150406c848b06e6 0xec021441b8a8e 0xfc01c820e8087 0x3272021c043097a) (w 0xc4c164443d805a 0x41c3704483835e 0x142c04e87d5097a 0x41c064409d883a)) (q (w 0x11242e285e289cf 0x22fc1ff81db1402 0x1bbc6c181a50fa2 0x139c00386ed1b02) (w 0x1dc441e830d02aa 0x20cc6be85f114ca 0xab416184e119fe 0x132424f84a1083a))) (q (q (w 0x6bc41a8a0b0916 0x47441f86f91422 0x41c25e415585e2 0x355410386e9015a) (w 0x55404e85370a72 0x127c25084e1083a 0x17c44df88351416 0x20cc6be883f0df2)) (q (w 0x132408e82ad19fe 0xf7a04ec2f10916 0x55617280ad83c2 0x4342a3841b097a) (w 0x188606c82ad0916 0xd542e282730c79 0x35442f186af83c2 0xfd427187671402)))))) (q (q (q (q (q (w 0xab46be8a6507f2 0x1fc21fcc8230916 0x17142098a0105fa 0xbf61568a651552) (w 0x104c1608d971401 0xf6417e81e103f6 0x110c21f84490d32 0xbf63f182ad0a9a)) (q (w 0x1bb466c80df07f2 0xab46be862101b2 0x1d2234cc9bf0916 0xafc4e2833d0d2e) (w 0x1712366c2ad035e 0x1b260f083550d92 0xc6c115809b0499 0x1b242098a0105f2))) (q (q (w 0x105c36682c10137 0x151409a83ff06e6 0x68434c87050a7e 0x35f453289bf0c42) (w 0x336406f848b055a 0x1c5437087770e52 0x3643728703000e 0x1374056422b804a)) (q (w 0xbf408684bd05ca 0x37c15689bf0916 0x2b606c86e919b2 0xb8c0f086c70929) (w 0xf4404d424d85ca 0x1b34160824d096e 0x2b42a481a1026a 0x136c28588470832)))) (q (q (q (w 0x1d1c3b8822b0936 0x299441a8a0b0e0e 0x20cc6be883d1576 0x1ca466c87db01be) (w 0x1c38a86e10eee 0x27406c86e50e06 0x20fc37c85f1009a 0x132408e82ad19fe)) (q (w 0x26e01282f10916 0xaea056c4b702a9 0x31445c898f069e 0xbe416081ad09be) (w 0xab42098a010fe2 0xdc41b980ad0d5e 0x14d46aa88d30936 0x26c29d85370a72))) (q (q (w 0x36466c86e91046 0x134012809d01be 0x299441a8a0b0ee2 0x35f441f86f90be2) (w 0x4741568cff1066 0x26e178848b0992 0x2760128cd91b39 0x2b621184db0a15)) (q (w 0xdf404e853f17b5 0xab46be80ad0936 0x1f6c06f81b50916 0x25ba04ec02519b2) (w 0x27429b8d5511a6 0x284406c8cd90dd2 0x35f467f809b036a 0x132424582ad0be2))))) (q (q (q (q (w 0x1be4419804d004a 0x20d44de8a0b107e 0x171204dc2f1023a 0x4140ee854d166a) (w 0x28cc37787750fba 0x2761ff87ab0e9e 0xe0c2e281fb07b1 0x20cc53287930826)) (q (w 0xf5a056c83d1576 0x2b2062c3a500ba 0x41c21f84490dde 0x8bc50084bd013a) (w 0x14140d7830f0d4e 0x284427082c309fa 0x29944df849f0942 0x17c441a8a0b1456))) (q (q (w 0x20cc6be883f0df2 0x132408e82ad19fe 0x171204ec2f10916 0x9a405a40ad83c2) (w 0x2240d281db1552 0x1b8437f82ad035e 0x1a9c1604089804a 0x104c50086930112)) (q (w 0x151c1e881a1015a 0x110c21f844b0892 0x13f424c85050d36 0x299438387470ee2) (w 0x282c515883d1576 0x33644198d7d106a 0x36437087290dd2 0x13241568cff013a)))) (q (q (q (w 0x1be42f880250916 0x226178811d107e 0x1bb4505877107f1 0x20fc37c85f101b2) (w 0x33fc04e8cd90da6 0x122c41982ad0992 0x4d6178811d106a 0x5563f186d90a99)) (q (w 0x209443d8b2d0f51 0x686065867d1136 0x22946068b2d06b9 0x99419c80cb0342) (w 0x8140fd81a504ee 0xbc401282c1035e 0x112c15686f90ee2 0x9a410541a18892))) (q (q (w 0xc5453781db1552 0x280434981a1057e 0xf6405680630826 0x10fc2248383097a) (w 0x4d40aa83f30886 0x1b4c044849b0c42 0x36466c86ed0f26 0x1dc40268025013a)) (q (w 0x2aec53289bf0e8e 0x282c04d8a2b107a 0x20fc37c85f1106a 0xab467f88331afa) (w 0xbc424584c9023a 0x2abc1348aa88113 0xc543768a6f03b6 0x284416080d9061e))))))) (q (q (q (q (q (q (w 0x35f467f8089036a 0x1be404d82ad0be2 0x20fc41987710e8e 0x132424582f1023a) (w 0x13c46304089804a 0x4bc08280c88137 0xe0c3c88734813b 0xe401f83d91366)) (q (w 0x4221843f097a 0x26cc01f84bc8193 0x81c39a83a500ba 0x600080c90ee6) (w 0x282c082c575093d 0xf0a09ac11d106a 0x42c65384bd0756 0x3746838043018a))) (q (q (w 0x23d439a879701ae 0x126424587730e9e 0x151c0008d3a82ab 0x35c68341a18a82) (w 0x68415a809c83bb 0x1b1c500409d9576 0x8ae2c08906840b 0x132424f84f10a66)) (q (w 0x47441a8a0b0916 0x35941d7424d85de 0x2743cb800306f2 0xf3c00088f50e9e) (w 0x1d1c0868547097a 0x2aec41989bf107e 0x107427884e1107a 0x122c264849f0942)))) (q (q (q (w 0xbbc08e88351416 0x9de2f085a6813b 0x81415fc1071751 0xb7425e4205856a) (w 0xde400d820f075e 0x81450086ef0046 0x15144df848b0bc6 0x8c00d820e85fb)) (q (w 0x9321e7cc090dde 0x132424f84f113f6 0x47441a8a0b0916 0x9f4595424d85de) (w 0x35d41a78a4706b6 0x2ecc22184bd0202 0x267c41989bf1356 0x5721fcc9811186))) (q (q (w 0x84c12182910346 0x34a4011801b003a 0x81434b82ff0dde 0x76c0f085e305fa) (w 0x1cac3cb8715079e 0x1dcc3a7875507fe 0x41fc854511ea 0x274126899f1226)) (q (w 0x127c25084e1083a 0x1dc401284c90916 0x282c41f871f0e8e 0x2aec41989bf106a) (w 0x276177811d107a 0xf7a0aec0571229 0xf6a0d1c0210272 0x11bc3bd424d8032))))) (q (q (q (q (w 0x35c09c89010b0a 0x147c291850f1116 0xa46065890d0b02 0x1ae428383311115) (w 0xa4424d84f102aa 0x942458907121a 0xafc19d858a8523 0x15240d082070186)) (q (w 0x43425e85410a8e 0xd6a0d0c021137e 0xcac17ec0cb18ca 0x12f4406829087bf) (w 0x20f455d848b021a 0x20d45058833137e 0xbbc08e883f0e8e 0x34c2a385410992))) (q (q (w 0x2542148c533013a 0xdc40d083731b26 0x2aec41f87470ee2 0x43425e839d107a) (w 0x47441989bf0992 0x26344cf848b05de 0x141c5f582fc8343 0x2dcc0d0849b02aa)) (q (w 0xa444cf89131302 0x12cc0b985470a82 0x1d1c01284c90916 0x26fc41a8a0b107e) (w 0x47441e8abb1066 0x55604e80d305de 0x77c0d0c03b1365 0x77c0d084bc8523)))) (q (q (q (w 0x68639886e5021e 0xeba211c63103a1 0xa441e7878903c2 0x1d9c1c187370f16) (w 0x1b421c1c3f507fa 0x170c31a867117de 0x572224c1e1015a 0x253224ac0d3101a)) (q (w 0x2f5460480070706 0x12dc24a81e10756 0x844df80250916 0x11241ef8056892b) (w 0x101c5328533092a 0x361c64c405781a6 0x404060881307bf 0xfcc22180c9097a))) (q (q (w 0x26fc012848b00ae 0x9da02bc02101a6 0x306484890b13ca 0x8fa224c0cb1371) (w 0x32c53d423f8196 0x137606589e8892b 0x2b2226fc0cb157d 0x32c568450b8196)) (q (w 0x18860658b2c8bc7 0x2ad234cc0cb1629 0x32c5b246af8196 0x1b360658b808d8f) (w 0x27da37fc0cb1095 0x32c19247058196 0x1c4e0658b10864b 0x2c5a006c0cb0019)))))) (q (q (q (q (q (w 0x32c15047298196 0x4606580108543 0x2472009c0cb0025 0x32c632472b8196) (w 0x1cd606587fe8e5b 0x30aa3a4c0cb16fd 0x32c373474f8196 0xcce06583328dcf)) (q (w 0x29323a9c0cb182d 0x32c63747558196 0x1d9e0658a188eb7 0xaa23bcc0cb19dd) (w 0x32c68f42a98196 0x1df60658d3c8ef7 0x26d23c4c0cb1a95 0x9043ab40cb8196))) (q (q (w 0xacc3998bdd051e 0x33fc02182910786 0x6843cb81a30272 0x20fc3a387710916) (w 0xa460108833137e 0xdc4069880d0181 0x126c27883d48183 0x1dc4264848b00ae)) (q (w 0x20d4505883f0e8e 0x47441e8abb1066 0x1a7404e815505de 0x15e0fb804d0112) (w 0x2802126c4190499 0x93463f43d58566 0x9406281dd11ea 0x1a746c4809c818b)))) (q (q (q (w 0x9360fb804d0112 0x122c24d84f10456 0x20d450585330992 0x13404482ef023a) (w 0x2f4c147478f83ee 0x9437480650402 0x82c0d682d48403 0x3043c742d585ba)) (q (w 0x13434e8089013a 0x31f448040c183ee 0x241c48683ff06e6 0x14cc01283cf049a) (w 0x151429f80890e8e 0x20fc3b8804d00ae 0x299406081e10f0e 0xbbc08e8833137e))) (q (q (w 0x2432126c4c903ee 0x301c63f81dd101a 0x30243c3824d0936 0x15c2a280c103c2) (w 0x1324245809d01a6 0x1dc40128089009a 0x20d4505883f0e8e 0x4744198a65137e)) (q (w 0x15e0fb869d05de 0x2802060c2b31a4d 0x3043f8828f05aa 0x1bbc34e89b300ca) (w 0x94370872f0dd2 0x1941498212849b 0xbe40e08161033a 0x28043f882ff045a))))) (q (q (q (q (w 0x1a7412681db05ba 0x1cbc00387150dde 0xdcc21080250dc2 0x68c20983ff097a) (w 0x1c7c3b88c7f0dde 0x14d429c85370a76 0x1264069804d00ae 0x26fc01081a10eb2)) (q (w 0x47441f87471066 0x7dc012808905de 0x12f20b0c48b0992 0x122c0b0810f0522) (w 0x26fc01280890992 0x14dc177811d1066 0x7dc02680570a6a 0x261c34c89a282c3))) (q (q (w 0x13402b853902c2 0x2fc4500416183ee 0x1e741b587850347 0x303c2c541c18f2e) (w 0x7041d783730276 0xafc25e8d7d03b6 0x1408380c31812 0x1324245815d02c2)) (q (w 0x20fc3b880250112 0xbbc08e8833137e 0x14e429b853b0d3a 0x7dc02680570a6a) (w 0x19c413982e08277 0x78405685c30c7a 0xb9c35080b482c3 0x6740b084b7015e)))) (q (q (q (w 0x105c1b9842100ca 0x14ec383871f07fe 0x15c29a85390a6e 0xf3c4118c7f009a) (w 0x26cc24581a10e06 0x29943c386e10e5e 0x30242648833137e 0x78404480250ee2)) (q (w 0x47441f87470042 0x2b2032c1f705de 0x1941fb860f1aca 0x4ec0f08c090f0e) (w 0x1d1c3b880250992 0x20cc53289bf107e 0x38a032c2ef023a 0x126a057cc09180e))) (q (q (w 0x132424580650aea 0xbbc08e88351416 0x4140fb804d00ae 0x20d450584c90916) (w 0x13402b82ef023a 0xacc68d405783ee 0x30c0d182be80cb 0x841e786ef03b6)) (q (w 0x1b9c4d541058f0a 0x22436c89130277 0x7dc026853900ae 0xfc01c89b282c3) (w 0x10c65383c3097a 0xfe1d784bc8073 0x5fe0a7815702fd 0x425e83a50705)))))))) (q (q (q (q (q (w 0x134264848b021e 0x1dc40fb80250112 0x20d4505883f0e8e 0x20f455d8833137e) (w 0x2ff20d0c2ef023a 0x361c4d941a3869e 0x1d1c044810105ba 0x7dc177811d107e)) (q (w 0x1ac41258d8c8383 0x26cc0ed8a6f0632 0xacc0e084bd163e 0xffc39784e31402) (w 0x1bbc37086ed0826 0x20d4426804d0342 0x20fc3a38833137e 0x9404482ef023a))) (q (q (w 0x70624584c903ee 0x12f4409810107bd 0x35c0e084430192 0x9404484c90916) (w 0x1d1c06981f7009a 0x2aec41989bf107e 0x1264177811d107a 0x187c35840c98042)) (q (w 0x205c1a2822d05ea 0x280420987750f0a 0x76c3698bb309c6 0x31fc0618c09057e) (w 0x21a425e84430342 0x134264848b0192 0x5840fb80250112 0x20d4426883f0ee2)))) (q (q (q (w 0xbbc08e8833137e 0xbf2061c0210932 0x362c3588bcf0616 0x184c1fd83fd121a) (w 0x22402680c30c1a 0x584069805703ee 0xbbc08e8835109a 0x192c59540c38932)) (q (w 0x3261a786d106b6 0x1eac37787750409 0x14fc2a2800107fe 0x265c46180c91356) (w 0x122c061899f1226 0x14cc01280890992 0x1dc402b81f7009a 0x20cc4df883f0e8e))) (q (q (w 0xbbc08e883d1576 0xe408240c38042 0x1f8c398836b0f36 0x26fc2a687dd0fbe) (w 0x44c40d41a18042 0x317c2a581270383 0x1b4c5b9891312a2 0xfd41b981a10d7e)) (q (w 0x122c25980c307e6 0x94044804d0992 0x584069805703ee 0x20fc3a387711066) (w 0x178a061c2ef023a 0x1b4417e835f04fe 0x2294194835a8343 0x2a9c35842058342))))) (q (q (q (q (w 0x21343068613121a 0xce4102422d906a 0xa4406b8205857e 0x20fc3b88533004a) (w 0x8b42a085470a92 0x34c24c804d02aa 0x1324061810d097a 0xbbc08e8833137e)) (q (w 0x7dc04481610916 0x134061854902ba 0x26aa061c1f70112 0x3264cb88c30192) (w 0x945d985051226 0xe2116c4db0a66 0x35c06e81dd018a 0x1eac47a87370f32))) (q (q (w 0x1d1c012808907fe 0x2aec41989bf107e 0x282c24d84db107a 0x1324245811d106a) (w 0xaa201cc1f7009a 0xb412e808f0542 0x221c0b882cd027a 0x141c451891317d6)) (q (w 0x1b4c4618039082a 0x7dc044804d045a 0x13c40b080d300ae 0x20d450580c30936) (w 0x132424582ef023a 0xa3407e815c8073 0x22428488691ac6 0x126c41f8747004a)))) (q (q (q (w 0x30c2a288351416 0xe422184bd0202 0x26fc26481f7009a 0x122c177811d1066) (w 0x23c1fc8912811f 0x22401c83f30a8a 0x136c0b08057004a 0x20d450580c30936)) (q (w 0x132424582ef023a 0x81201cc1f7009a 0x1a4c1ea408f81a6 0x358c23683da818b) (w 0x23c0ae40fd8032 0x31453780fd01c6 0x2bc0ef81db1ae2 0x1d2c38787750f66))) (q (q (w 0x1424282869b1276 0x15242a38155097a 0x940448039021a 0x1d1c3b881610a66) (w 0x2aec41989bf107e 0x30c24d84db107a 0xbbc08e88351416 0x7dc02684c90916)) (w 0x73 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1152672666259216955453633417319302144652108700034247865733816076541959),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(18,67),(28,2454434036766015518095088508280853),(31,56831109137902311603547863432860712966),(33,56830500670565962210576654018210463751),(34,11274756136),(35,122060220211335),(38,50779349004306307181355049),(43,76469022671120475678744617),(50,1860040527677202491),(53,16980025513),(68,50779349004302458756177961),(69,17114202284),(70,122060220784775),(73,389300641935207681905832873525591345864708),(74,128107400306856),(75,3189150858733424164177580376726053472253952017),(77,16980418653),(78,168800160675839940535767219498443054850068),(86,13208364209916567142441),(90,1814678264449886429629721034218077748269536200645098389508),(91,860283745827127432),(96,124833028297934009629343782),(97,2454429084401321621242483745038357),(98,1860055372158091323),(100,76170517805311175156351006),(101,1040433780048076967),(102,2039913),(103,125908377215124),(117,117111143178387),(124,125356473647261),(125,999917328669073543),(130,20742051528419028900425776648166261924071276586583887641223174),(142,13872496536164938457144),(154,20106683047034715207992609949413212180),(155,10404369016175280226331),(156,2150158273491421285300415744196626),(157,138550612836476),(160,140201625632927),(162,1013430876397756575),(165,1878068121400131637),(168,16783410208714565355257269412828520470),(174,98964503052340),(179,1044958822098567304),(180,140202632405182),(181,129757741654212),(182,70126110207823587592184006),(188,703177749932507118923143110676),(191,708120443072083948519915954190),(192,232751467802116052264348237846),(195,1044931881915957383),(205,711654512695975969),(207,139103590490308),(208,1148539963522326676),(209,140203236507807),(210,28317776298909169624835093184787814037842225676292),(211,15101296847),(212,16980344893),(213,11400502217102437531668),(220,1144006672718241832),(222,93091014604860055328292869),(223,10773348923201055662084),(224,9297875168512487489660),(230,127558718234797),(238,262471398990104467994314973190),(241,108203325431501441642864647),(244,10847144907794660253702),(246,127005338443912),(252,15099961385),(255,15100272733),(256,421971238626510478513570461031981555695620),(257,1368199),(259,2150183033198643116711202311913476),(260,1441853),(262,125906229297285),(266,123159597981865),(268,118211795378312),(269,128104447385748),(273,574473697957081921931403395206),(274,15385156568508619440178),(277,999920075635687476),(279,2531761961262765412458834822233743725466952946314031366148),(280,37480611392548597035008028),(283,14295302277),(285,589428548463732511108972005698330039754790),(286,14295834757),(287,12483674284),(292,16980451516),(307,27038962371686654977385556949101292786752914767876),(309,886458763716739079471632867366),(315,129757876101316),(336,12483698833),(340,103365905580191),(349,9335079426472389361692),(351,1396163717401870355),(364,1134993975838171159),(365,1134999473195065384),(377,13872496527367905648681),(379,1391947130046575228456145150704890195710456662612380646794746355163142),(381,990890882390327348),(384,129359563983575473029791770),(388,139103322054813),(392,14020088505352482938909),(398,1144053408338002020),(402,139100905971886),(409,140204712648885),(410,139103590326429),(419,139103322087612),(420,12147892357),(421,1387141674337476628),(426,11437445230550160154665),(433,80273342496835),(438,108311694327940),(439,109411205955716),(448,59488956659663841742898514876069871620),(450,11953940565911115702276),(459,954875284611965060),(460,1026932878649892996),(461,125359158239381),(467,123709488234655),(470,212949263467218831024366600196),(472,12027736550504854511622),(475,7674777890300112208007),(479,2040037),(480,59489240657964740403864085509127471142),(481,54172044679000361373051270024059551785),(482,1035941177416278150),(483,1035945575865442438),(487,556753465871342752221904209436245007581190),(489,38387195256938012711714857),(497,881444743842984925567394422825),(498,89767428043307229162938409),(511,15053020595190753755202),(513,112709740839044),(514,139102919499976),(515,1144053403506163764),(516,113809252466820),(518,108211478896886720471162887),(519,120406322233476),(520,13208337187768711503919),(521,224307217989731),(525,3813571724458678552529372836044835211920531477),(529,76473302878739515617616004),(536,887303695062114436),(539,13208364209916567396390),(542,98967322140813),(544,13208337187768711651407),(548,17114325164),(550,13490184327),(577,93089354384378223936118804),(580,2190757759251544524219286053765156),(586,123709018398917),(590,2535603289261842429467073706270749),(599,963880279541031001),(622,12819202207),(623,11812462749),(624,12544213862120780636180),(626,12581242475300793319484),(627,129660504256460463429287955),(640,10671497351),(645,9298230997419579277484),(661,16980222109),(673,841868142126996347231526092820),(677,1212551),(693,1144037465621446814),(695,1612349146651205673),(702,125908377215123),(718,2039977),(721,1139547607540342952),(722,8597142115033665544340),(735,108202919607636519910301769),(739,13490110599),(753,12685058222),(759,7261949420530040988041536411869222),(760,11363739331692796911621),(761,11437553349378890440735),(768,139103321948317),(771,9372008966515296960686),(772,9150634525732254580777),(773,89464975231979385956671496),(778,812120101089506725772310945809),(779,117108055801989),(784,12685000861),(793,117658348609669),(797,1648378493358686254),(798,1648386740299874350),(807,1144045712428351662),(811,1873563972419649592),(813,954875284611965065),(816,1071984268623061157),(826,1927607717301207090),(845,119688268305299409180672066),(848,9961593115210722435078),(849,14610298722576975142956),(855,9298230997419579539660),(867,1540255),(868,59489240672820323180530519413797330985),(870,12617769105),(880,1751936540138848260),(881,102762273731957281458987028),(882,1769950938648330244),(883,2089141),(884,1787965337157812228),(885,124824616379946375282081811),(886,1823994134176776196),(887,1842008532686258180),(888,126035128849273411341033549),(889,3514711),(890,255044061096568090691220348950),(891,3514653),(892,3547445),(893,886396201694681885488428949540),(895,11812569247),(898,16980091054),(899,3547409),(900,886396201694690895986621251625),(901,1769972931565568044),(903,3252501),(905,12752167057),(907,3350811),(908,12618117933655130808351),(909,812120101089506725772176728081),(910,1134989028035821620),(911,3547421),(912,3383583),(913,2109588501919387212659114977165320),(914,3514655),(915,3547423),(916,17114300561),(917,1148541615004549255),(918,140200551817364),(921,3252517),(922,1013429776952918153),(928,2892073),(929,3481897),(931,3547433),(932,12148007057),(934,139103523217576),(935,1523889),(936,13208413748962578186278),(937,8043748802220925706372),(938,103366240985236),(939,3910970979345934680080),(941,140202632011933),(943,2531625),(944,1035937876733272169),(947,12483698857),(948,16979435581),(952,3547447),(953,14942340130748496445506),(956,1013429776953188487),(957,77078319204407881946759340),(958,11812585629),(961,38085074311364760144543774),(962,3350847),(963,886468435123296014099766624263),(964,71939646596761015184359593),(966,4239281126499911338646651638677512),(970,3187055),(972,3252551),(976,257522056942897136030431387656),(977,3481929),(978,7748766872050519959116362566647870),(979,13208413752811003355174),(980,140200350310545),(981,14610298737421724516418),(982,38386973832974677473402909),(983,1878068121400131634),(984,1945622115810689074),(989,12581143384562709635110),(990,123709353992393),(992,3514709),(994,13208332683068834390054),(996,959377233696587923),(998,2109625641027444646753116438708246),(1001,1540159),(1004,11363757331797856657444),(1008,1052294373571513433226658234404),(1013,3514721),(1014,3219821),(1017,80273342496875),(1018,756685010740740136),(1019,1026900988382969956),(1020,900800198816596040),(1022,1482925),(1024,3481957),(1025,63140865368410444705342629295335899156),(1027,2941225),(1029,136900472782888),(1030,16980025492),(1031,14295474326),(1033,247610980104290664207699984388),(1034,954843394345042004),(1037,1134987379439861884),(1040,1143994578694602878),(1042,1035914782559625239),(1043,5132033964021919664088738756329492),(1044,963850593599782998),(1045,1148545462221480112),(1046,1035908187637710950),(1047,1008886589873487968),(1048,810728206269186100),(1051,3449209),(1052,102763306898245296610058260),(1056,981897982155816976),(1057,31133566489239492302766102),(1059,12839492374438441771036),(1060,107598382910851808959569961),(1062,3416445),(1063,1032473428561865710277509947433),(1064,1026937825176912004),(1067,3383679),(1068,127008694149255),(1070,14295400517),(1076,26296571781038489540403204),(1077,123709957972125),(1078,1026920232118288516),(1080,129757943029936),(1081,1026930674324283433),(1086,93091014622876103306788905),(1091,120958427046042),(1094,1031442526463713481),(1095,1031448024021803144),(1103,14647106643978392584196),(1107,36573991003988746660413476),(1110,1062977069301235887),(1111,711649014467035166),(1123,886458763716739087169086750758),(1124,11364045560524539576356),(1125,1026920232118288521),(1126,31133566403655154316640264),(1127,15101313169),(1128,1035953266741813289),(1129,123314344747336099095494722),(1130,16980385997),(1131,107598235332395619655786537),(1132,36573806527533662142373929),(1133,933433389125461019410175533076),(1134,2109625644956638050465994297081897),(1135,139101979844796),(1138,1117012568181407864),(1146,2515281263158786803703400460992540),(1150,124825059259460919406936086),(1151,125909182521477),(1164,1544768760807047190),(1168,139104127516845),(1170,1072180899449401205105204068390),(1171,13490266278),(1172,1013420430365892744),(1173,107603732466633186743132228),(1174,963886881912594521),(1175,1026937826519195816),(1176,995412079304810661),(1177,1148547662855143593),(1179,232759024658503399257626026015),(1183,9371972920119111884869),(1199,37272083048780572420597276233285205777193980411910),(1214,555397317154977940980453144315886589034562),(1220,32704555890997843541900107150508521062781765599236),(1225,117571947095157761389420610),(1232,1035941177416278159),(1238,103366958043230825345597513),(1239,103366958043227526810714191),(1240,1008923978503233625),(1241,49187358565167906968323662714765377540),(1243,12617996333166656921622),(1245,139103322153108),(1246,3416421),(1247,3383639),(1248,103669226351082535891025928),(1249,3383607),(1250,28318010464902690997973752921244127099424610500612),(1251,11732696745459447185438),(1252,9298185943824139460677),(1253,9371972920119112179817),(1254,837756402579759253),(1255,15101255887),(1256,12617996333166656643094),(1257,1396149973103845398),(1258,11437373172956122226719),(1259,12544200349122673844244),(1260,8707908163810620702888),(1261,15101296735),(1262,140202833797321),(1263,1013428127551529110),(1264,117111478452357),(1265,1022569908321500267456127115302),(1266,1067452076055625780),(1267,1067469668241670228),(1269,13208364209916567396422),(1270,14765695157),(1271,2810197),(1272,1121526062204829820),(1273,1866130252360779871084523250941964),(1274,16711139400),(1276,1148505326489878670),(1277,16980345013),(1278,13023824702788266934294),(1279,15101239453),(1280,1860053722890649650),(1281,2941271),(1282,2548021),(1283,4464391318154217029652),(1284,16711753897),(1285,3416405),(1286,124522938512046053061689376),(1287,139103792046276),(1288,1387175209240657940),(1289,6003850764737136226720433066811409),(1290,8412724170455587283040),(1291,2040009),(1293,954868135906754644),(1294,959379434061930644),(1295,1540265),(1296,1135006070667681844),(1297,15101296841),(1298,139654687866966),(1299,16711139414),(1300,28413151358217949832011796),(1301,102763306749625409194074141),(1302,1116974629257904180),(1303,139103590645948),(1304,1143996227424780340),(1305,262470492037476332793191841836),(1306,140204713042109),(1307,1148557009039982768),(1308,109959216545864),(1310,12752224425),(1311,1148547662922252463),(1312,9408979015856314253487),(1313,17114202271),(1314,3088693),(1315,1148541610709139598),(1316,36573843389496063554945046),(1317,1044947826982305928),(1319,3416373),(1320,1116972980930379896),(1321,2793781),(1322,12580931688989460824084),(1323,1785062519713513823478733091405844),(1324,2109620692289638961272484285153300),(1325,16980025501),(1326,127554691563656),(1327,139102985756733),(1328,15101296721),(1329,1013428126947205270),(1330,3383655),(1331,2941285),(1332,13171443699621292458022),(1333,1139541563179573424),(1334,1139538264443224264),(1335,1819512527466643500),(1336,1044961021591658672),(1337,140202833739935),(1338,1144019321397502110),(1339,14429520007),(1340,123709958095055),(1342,1044934630963486856),(1343,1556649),(1344,1135011022027219100),(1345,12617996333166656897043),(1346,118207634505758),(1347,28413151358217949831938068),(1348,110512261349512),(1349,16979984541),(1350,3121461),(1351,3121509),(1352,15100870713),(1353,10537205893),(1354,110510986133639),(1355,1044961021927170212),(1356,11363568181163262910484),(1357,262468981064678267941168398340),(1358,1783483730447679532),(1359,1387141674337476644),(1360,31058091870267404045425355146334599523536998932486),(1361,1026941673467609245),(1362,103367843486943064869191750),(1364,1396149973103845414),(1365,2109620692288900960889202582781972),(1366,2810167),(1367,732891939054749636707565772838),(1368,102762273731957281459183645),(1369,12617996333166656921670),(1371,11474298200596664598550),(1372,1544765461869412374),(1373,3514697),(1374,130857454403693),(1376,102762421323925919114084425),(1377,38386973855493776128655380),(1378,12617900199),(1379,933434598162037657476048125972),(1381,130857454403665),(1382,8412616116498780954676),(1383,886458763938104537795170598950),(1385,108202919607636520111628361),(1386,117107921592453),(1387,102762273731957281459380292),(1388,6896643234174049970198980449681428),(1389,217903744076384857418759454742),(1390,13909115278344526905380),(1391,114358941221000),(1392,1396146674367512598),(1393,732891031327367257607480066056),(1394,232760535926521445025317101590),(1395,140202833838287),(1396,9933226007),(1397,1121524414547656776),(1398,255046176864326375480163336233),(1400,1228821),(1401,1950092726867640342),(1402,12544457057050414456914),(1403,13490266260),(1404,12617996332616766791711),(1405,1144030861974052948),(1406,1144013269788008500),(1407,26296424243130092059090964),(1408,299612925305010652931699294244),(1409,8412616116501197168692),(1410,9298185943824139755625),(1411,314463369556620914147390177311),(1412,130857454641328),(1413,14295400581),(1414,1144039664711049316),(1415,1022571721747150195846537592854),(1417,102763306745121808962527252),(1420,140200484135007),(1421,1745029),(1422,102763306749625409193877524),(1423,247610980067397176060280905734),(1424,2150128559605231334346751075393563),(1425,136901277958196),(1426,2109625644956490467504556098224148),(1427,9372062948129113825311),(1428,103366958029716727928602697),(1429,103915996954748),(1431,2231322579063421455341686649856038),(1432,1067469673342738564),(1433,15101313231),(1434,314470321470415540720478142508),(1435,13208337187767704928294),(1436,1040455222471213252),(1437,12581075822871382114326),(1438,31133234447846165530722324),(1439,1482885),(1440,136351521906729),(1441,15643410979491829563423),(1442,2576138397908276708165766120521750),(1443,1556655),(1444,1026940575633997924),(1445,123709018448029),(1446,15101173917),(1447,9408911464059450671280),(1448,139103322087625),(1449,11364045560524539576340),(1450,125356473647252),(1451,51177813389013529809865595747207389204),(1452,8302039248048467902494),(1453,123709958086813),(1454,113945095817806883876028424),(1455,139104932503720),(1456,123709756727453),(1457,123709353959581),(1459,1144050653183541345),(1460,3481959),(1461,1144013269854789673),(1462,1008927271132332084),(1463,1144052852273913953),(1464,103670001114336381075226653),(1465,9372081014208897974367),(1466,1144032512986611838),(1467,139103322153156),(1468,2040039),(1469,1228933),(1470,12752117927),(1474,11437553330685112270879),(1475,13909268418326325411862),(1476,855787295844065437),(1477,9371702663459204046949),(1478,1071982620496699568),(1479,8117414171977157157012),(1480,1035937873579024425),(1481,1116994974048518160),(1482,16980418748),(1484,1135023662853726292),(1485,1135017065783959624),(1486,3991977687542609296293890848450006720660520964),(1487,6896633338210444523070281029951570),(1488,16980287669),(1489,855771350442295391),(1490,14295793845),(1491,16980025512),(1493,1482909),(1494,9371792768440791842974),(1495,107598235323386772274356229),(1496,954862087519248519),(1497,2555846082366163931527589801771038),(1499,140204376522854),(1500,3166850113202627131669033295454382120826470417),(1501,1013430327111630998),(1502,13208337187768711561257),(1503,15839396015),(1504,11437233554769597087751),(1505,1144034165945630846),(1506,140200350449823),(1507,14765694997),(1508,968387732626989206),(1509,8560329692229227577479),(1510,16980082861),(1514,103366958002694580072947734),(1515,25390246441303524251942918),(1516,1603340298196131876),(1518,1396146674099150870),(1519,11437233554770134163494),(1520,255046176679795868403822280726),(1521,13208337187768711176199),(1523,9298064316948259307644),(1524,108202698242201286787850313),(1525,103915996545052),(1526,11953868506667541897220),(1529,1148545463832150192),(1530,13134568226422474448964),(1531,2150098843603384418182525842767876),(1532,37480722140567033904218156),(1534,140203236507838),(1535,139104060448981),(1536,107599010100150315084259364),(1537,108312969494662),(1538,1139536062668251304),(1539,89464347826474012186419205),(1540,1396163716999069715),(1541,3088713),(1542,139649856028688),(1544,9298167939327207899284),(1545,3088743),(1546,14295670948),(1548,981902380337037398),(1549,9298064336190585208956),(1551,1612345298226110505),(1552,1117012568382709880),(1553,1026937826451816580),(1554,1026937826452086931),(1555,2941239),(1556,1616826354844975142),(1558,15975623494759893843988),(1559,16711999689),(1560,107598382910851810973065293),(1561,70126110207819738898301060),(1562,16980476077),(1563,1396220891603812374),(1564,93699942342885263777660966),(1565,16980287693),(1566,140201759989950),(1567,1067478469435760772),(1568,11437445227251222364167),(1569,1785062519713513841494781069770772),(1570,1540241),(1571,1121524411594997800),(1572,130857722839121),(1573,15839125585),(1574,62871669684270893469147278),(1575,123709957988553),(1576,123708951306399),(1577,1035950524204638342),(1578,103366958029716727928528918),(1579,36573474445607390108893204),(1580,7416406361532837953576),(1581,16980418741),(1582,139102516641949),(1583,13490364549),(1584,16980418780),(1585,4300366066397728973297321344311428),(1587,64080447947945132453707920),(1588,16980287645),(1589,1134999473597915176),(1590,130307765813436),(1592,125908847075529),(1593,124523196739434889154707464),(1594,136900472651816),(1595,1139540463198052540),(1596,1062977070509400240),(1597,102762421346446116274118676),(1598,15101313225),(1599,19949194611137382822494212),(1600,3088695),(1601,14765695109),(1602,15101288603),(1603,123709353599124),(1604,140202833682591),(1605,1441855),(1606,116561924391109),(1607,125906229469331),(1608,16980418733),(1609,1148541614803345562),(1610,13490266262),(1611,12580949705037439189012),(1612,6937396204549960823247527316365320),(1613,140202632265903),(1615,9408839381174497566870),(1616,140202833739983),(1617,11363757365882515595284),(1618,9298122900031526633561),(1620,14429888659),(1621,1031427680908943508),(1622,99516809379901),(1623,11812593831),(1624,981901280825409620),(1625,123709957988497),(1626,15101296845),(1627,118209647952019),(1628,1148548761964372158),(1629,140202833731774),(1630,1693419987123503145),(1631,140202833797328),(1632,127555094257828),(1633,125906632220841),(1634,113944726882929256834580502),(1635,1400686560898859058),(1636,302086991293749620346058063892),(1637,72241878047169870420320452),(1638,14295867540),(1639,1144052858179297366),(1640,123709488226505),(1641,314468809833471633322033012780),(1642,93090424327065744601137181),(1643,887308094182588581),(1644,15089819494550180372486),(1645,1067452079008948356),(1646,139104060407965),(1647,16979927197),(1648,11342610565),(1649,17114144927),(1650,1212439),(1651,1212425),(1652,110512261218452),(1653,549711270947250233615007760526),(1654,16980344989),(1656,10067443733),(1657,1044947826982289544),(1658,846844682090604492249562021910),(1659,792726454291046533),(1660,14295793811),(1661,93090719587568061933617205),(1662,9371954918371362455710),(1663,113944505517494023913619463),(1664,255046176938117856474140295190),(1665,9371927887426607882361),(1668,1144031963700273247),(1669,107598235323386772274618404),(1670,1693419987324829749),(1671,1144052852139696225),(1672,140203706007647),(1673,1135006620222169185),(1674,139654889152609),(1675,1144037459044016224),(1676,13872496536164938457141),(1678,117111478722729),(1680,959376683940782227),(1681,1135030259923492960),(1682,14295728309),(1684,2576128491667288936085707345477676),(1685,8412679160296561352741),(1686,9298059812248247607377),(1687,7383678546517717019819654160678953),(1688,990909025943101573),(1689,247607956756593339174915981316),(1690,16711139430),(1691,1008926177124515936),(1692,1139541563179376841),(1693,262470492037476332790507159556),(1695,170161456236156128327495548679529095905300),(1696,1697917539571245097),(1697,9335097462319765594288),(1698,93091014604860055328464916),(1699,1044931881915957381),(1700,103367622112502831381028934),(1702,8191322755910046236806),(1703,103367843595028905834700873),(1704,2028486098790218399601680219283477),(1705,1139536613766406320),(1706,119687567288493311217205314),(1707,68917036850270319936274460),(1708,17614096571487847391846150224063021060),(1709,2427757313529580100090913738253577335849842097146458087453),(1710,120960574890117),(1711,139104060448925),(1712,16980475965),(1714,27038940069584979865303311522569000223974852018182),(1717,963883583378350217),(1718,140204644991078),(1719,13355778183),(1720,2150187984958800258232302042628102),(1721,1148556455256752158),(1723,9187527981989809660036),(1724,76170739341910684661153820),(1725,8412706189046654664732),(1726,227056332455986),(1728,462800636147486141472262206144633223823364),(1729,3456788386828252150479423526902751875829907460),(1735,37726427255218218923819748748294928732881879736326),(1737,1031448023216472260),(1740,15053110685878018875453),(1741,9335083947120890716324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267c2848bab1139 0x30c24d8039121a 0xbbc08e88351416 0x7dc04484c90916) (w 0xa34105403980ae 0x1cb40d04057835a 0x1cbc67389b2811f 0x30243c38c070dc2)) (q (w 0x9404484c903c2 0x1dc401c80d303ee 0x29944df883f0e8e 0xe6177811d1066) (w 0x49c07786e71149 0x2ecc22184bd0202 0x138441989bf004a 0x127c36c8505009a))) (q (q (w 0x20e40fb848b0992 0xbbc08e88351416 0x1d6c45e40af8072 0x14cc05789a3113a) (w 0x282c41c81f7009a 0xe4177811d106a 0x139c0be82be815f 0x35946b840c3856a)) (q (w 0x132424580010272 0x7dc0128089009a 0x20cc4df883f0e8e 0xbbc08e883d1576) (w 0x2274077808e8003 0x12f406180011346 0x14cc057810d0a8e 0x26fc41f8771107a)))) (q (q (q (w 0x13427084a11066 0x127c282883903ee 0xbbc08e88351416 0x601c848b0992) (w 0x8aa057c00d1061 0x282c24f84f10002 0x1b64177811d106a 0x14cc04484c90916)) (q (w 0x601c81f7009a 0x417781350139 0x22402684c90916 0x1b4c000c03903ee) (w 0xe40008539013a 0x60fb8089009a 0x5fc25e82690785 0x1ba404c81e30216))) (q (q (w 0x1eac5d98a330f32 0x26663e8acc8073 0x224204ecd57120d 0x27404c8c7d1546) (w 0x3e204ec04d0a66 0xbd435840c38b1a 0x1e1408283450b1e 0x257c2a084e30a7e)) (q (w 0xafc0ed81e11ae2 0xbbc01280051812 0x20fc3a387711066 0x2b0424f86f1109a) (w 0x32f441a8a0b0936 0x110c264848b0002 0x84207cc1f7009a 0xacc17381b10d46))))) (q (q (q (q (w 0x33fc0ef80430076 0x3e40718c7f0e1e 0x126c1bf8869097a 0x94044848b093e) (w 0x1d1c3b882ef03ee 0x26fc41a8a0b107e 0x42648cbd1066 0x28cc19d8bb281f3)) (q (w 0x6c460040fd99a6 0x110c6b8837701fa 0xafc25e81db03c2 0x122c00281071812) (w 0x20fc3b882ef004a 0x26fc41a86f1137a 0x42648cbd1066 0x7dc02684db09fa))) (q (q (w 0x13f4278809c820b 0x3e40fb80890b1a 0x167a04ec00106ee 0x27407c89bd0d52) (w 0x13240008cbd106a 0x12f44c9870c8217 0x42c00f886901c6 0x136c082809d0942)) (q (w 0x224026848b01f2 0x1bc450581f7004a 0x32f441989bf106a 0x2c0200fc0010992) (w 0x2761338a9d03b6 0xbbc2c7861d018a 0x32f441f87471066 0x272071c0250dd2)))) (q (q (q (w 0x32f441f874705de 0x1ac204ec0250dd2 0x166404e86690632 0xbbc02180e30622) (w 0x21344de883f0e8e 0x32f441989bf106a 0xb9c13880b4813b 0x22da071c1db17ba)) (q (w 0x26207cc983178a 0x3e614680f9059a 0x40409180590422 0x55c0ad846b01c6) (w 0x150427186b10616 0x163429980890f56 0x1c1c3a3877105de 0x1b4c0d680d3107e))) (q (q (w 0x35543db884d0b2a 0x2a740ed804d0de2 0x164c06280250dd2 0x37404e81b11066) (w 0x2b0424d8b1d01ae 0x142465e88351416 0x122c26481f7003e 0x9a46ad40e38002)) (q (w 0xbbc358866d05c2 0x2d2082c1db0a12 0xc2c0ab815b01f2 0x151c25e8101020a) (w 0x38c221843f0896 0x1ba46aa8a9d03b6 0x13429980250112 0x1d1c3b882ef0b1a)))))) (q (q (q (q (q (w 0x26fc378883f0e0e 0x3140d881ad01a6 0x165436988330b26 0x2c7406b80dd013a) (w 0x282c24d81f71582 0x213400f85090916 0x42648cbd106a 0xe42a08782816b)) (q (w 0x1ac410886d917ba 0xb9c33684430076 0x43c67f81df097a 0x165406286d3016a) (w 0x37404e81b10b26 0x2c74560849b01ae 0x134245801f0a12 0x1dc417781f7004a))) (q (q (w 0x282c41f87270e8e 0x26fc41a86f1109a 0x132465e883314ca 0x34c656401f8002) (w 0x22742848b1d0d62 0x24345ec81ad0186 0x122c00f860d0c26 0x26f450581f70112)) (q (w 0x132465e8835109a 0x262401f401f8002 0x29ba01cc005020e 0xb9c0d883c304d2) (w 0x10c0f184bd0566 0x1ba40878cff03be 0x35543b987990072 0x1dc417785370a6a)))) (q (q (q (w 0x29944df883f0e8e 0xd6a01cccbd1066 0x35c429f815d17d6 0x12f40f083390886) (w 0x41c60482bf01ae 0x94264848b000a 0x271c1e0400585de 0x16242b781e10182)) (q (w 0x32201fca6505de 0x122c01f815d0e9a 0x20cc2c6853303ee 0x132465e883f0ee2) (w 0x151c2a087aa813b 0xdf40128781013a 0x15043bf809c816b 0xf0c13480fd0e16))) (q (q (w 0xacc17381b10886 0x77c02181e3097a 0x1e64374810f19fe 0x29943a382ef016a) (w 0x941bf8039000a 0x127c560849b06fa 0x26fc24588351416 0x32f441f87711066)) (q (w 0x22400f80010992 0x34a201cc1f7009a 0xacc17381b10682 0x43c67f81df0086) (w 0x14fc2a287ab0dd2 0xdfc1be80050072 0x26fc24f8ac10936 0x20cc3b887471416))))) (q (q (q (q (w 0xbbc65e883f106a 0x22402684c90916 0x7c00081f7004a 0xfc6bd815c800b) (w 0x14e427f88d30f0a 0x224245853b0a6e 0x13c400f858d004a 0x20cc0fb804d000a)) (q (w 0x132465e883f0ee2 0x77425040398002 0x2db44ed804c807f 0x7c00284f10072) (w 0x206a002c1f70112 0x4441640398026 0x1d32021c00d0026 0x2434000804d8b1a))) (q (q (w 0x144cf81f70112 0x191c2f14001803e 0x7e2f1835a800b 0x33fa044c329143d) (w 0x222204ec2ad05da 0x22a447080df0eb6 0x20d45058ac0816b 0x22ac57b8d0d1162)) (q (w 0x30606982a71486 0x2d2061caf712a1 0x4264848b0182 0x22aa05ac6e70a66) (w 0x11468c80c199c6 0x20d4062c001023a 0x1b9c05a849f1416 0xf4205ac4c90916)))) (q (q (q (w 0x3362064c443087e 0x1ff437f40d7813a 0x447d80dd854e 0x282c41a8d1881c7) (w 0x2bdc4a98ac101f3 0x23ec264848b01a6 0x3e424f40fd8002 0x38c48a80fd020b)) (q (w 0x132424580b5118a 0x23c5058af4816b 0x122c022811d106a 0xd62071c0010992) (w 0x29f4224850b000a 0x16153807d0c0a 0xd84085c3270891 0x11241ad413586be))) (q (q (w 0x4d414a829d0bc6 0xffa0aac0e3026b 0x282c378849f01ae 0x23e4470811d106a) (w 0x4264848b008a 0xcb4224415b804a 0xa9c0aec35f06c2 0x41406f889702c3)) (q (w 0x5f6264848b120e 0x5fe50588351a19 0x4340d0c9ef17a9 0x264480890b0936) (w 0x2b020eec4c90916 0x37c448817f82fe 0x1124131893303ba 0x1634264848b0efa))))))) (q (q (q (q (q (q (w 0xd7c1b0834d054e 0x34c57b817d054e 0x200c30c8932840b 0x214c2c6809903ba) (w 0x122c264849f0f82 0x166c15c8d3e8133 0x7764018b570d3e 0xd841858d190131)) (q (w 0x282c41a82a718fa 0x122c0be8205093e 0x26629d85330992 0x34c57b817f12a1) (w 0x122c04c8913020a 0x14cc0aa815b0992 0x26605a85470a82 0x2f5428585ed1331))) (q (q (w 0x1ee40868287137e 0x1ff4560835f0bc6 0x2bdc4a982a7143e 0x23ec2c684c90916) (w 0xa0410f41558002 0x287c1af85e30596 0x3cc410806d054e 0x447d815501ce)) (q (w 0x24fc18581dc82ab 0xa9c63e811d06c2 0x1be4400883510a6 0x1f0c3df8a0b0f82) (w 0x55448a80fd093e 0x26447d89ab1306 0x14cc00084c90916 0x26605a853b0b1a)))) (q (q (q (w 0x2d603e860502cd 0x56e0e485f90b59 0x5f60098011015d 0xd6c1b0829d0891) (w 0x38e29980e282ff 0x2f1432986550b4d 0xd3c36886470c42 0x23b463e88e683bb)) (q (w 0x774454853b0836 0x22241b880250a66 0x38c0eec8e101be 0x282c4df849f0936) (w 0x23bc08e88351066 0x1324245804511f6 0x56a071c0990002 0x34c047420586e2))) (q (q (w 0x1b40fa408f8a66 0x8ae11482211266 0x17e422481c50c4e 0x8b61a682a71212) (w 0x71431385f90455 0xa9c31084491132 0xd7c11680df069a 0x38c04782a706c2)) (q (w 0x189c2d5408f8132 0x178a115c5f9038a 0x2752125c1c91982 0x2314126c83f0ee2) (w 0x229426f8d0d05da 0xce4125891501be 0xa9c2fc835f06c2 0x264047898f0992))))) (q (q (q (q (w 0x8b41af408f81c6 0x20d468c8135054e 0x122c264849f1416 0xdc402c878c84bb) (w 0x99e11582290cce 0x92c138cd191229 0x263c2fc82a706c2 0x127c505883504ba)) (q (w 0x132424580e3011e 0x1d4114408f8132 0x282c4be4099872e 0x343404e883519b2) (w 0x336440688e081c7 0x27ac1be83ab07fe 0x19f431a849b11e2 0x20cc3688a0b14ca))) (q (q (w 0x22a408e834f106a 0x4264848b008a 0x14dc29d80250a66 0x1d9a12ec0d30a6a) (w 0xa3e521817f0646 0x97440680e31156 0x94264848b01a6 0x14d429b853b011e)) (q (w 0xcac1998a3c81c7 0x47402280c504bb 0x38c24f8a0b106a 0x4264848b0a76) (w 0x4c3fa40c5811e 0x11bc3bc80e3801a 0x16045a885850a1e 0x20d45058ac111ce)))) (q (q (q (w 0x122c02288ed023a 0xd7a148c0010992 0xcbc19184490ece 0x314148817f82fe) (w 0x772062c533011e 0x127c24d80d3101a 0x20d44198a0b137e 0x122c02288ef023a)) (q (w 0x23c0bf80010992 0x1ac47d40c5818a 0x27437441dd8002 0x282c24d837d1aaa) (w 0x94264848b106a 0x8a2148c0d901c2 0x2ca149c2a9038a 0xa9417188830d42))) (q (q (w 0xa4c20b8101051a 0x254c03e85ff0246 0x1c0c1b9842100ce 0x1b8437283ff0dfa) (w 0xbb4156809d19b2 0x1c1c505898f0936 0x20fc41a82910ee2 0x36445283311a32)) (q (w 0x122c06980df01c2 0x447d80250992 0x245429a85370a76 0x4142598d0903ba) (w 0x132424581dd122a 0x5bc183876680cf 0xcc42918a8b06b6 0x34c20380df114a)))))) (q (q (q (q (q (w 0x1ac13840b39306 0x2cc24f8a0b106a 0x122c06288fb00ce 0x19e04780010992) (w 0x1662047c3511935 0x33ac0c940c58b12 0x35a052c117014a 0xe206bc4c90916)) (q (w 0x24a201cc00d0022 0xe9425e410580fa 0xa462c4859a84e3 0x1b42149c351193d) (w 0x43c13842a58c6a 0xaa62ba806684e3 0x1d52061c0c311f1 0xae607788870652))) (q (q (w 0x23b2166c17f1225 0x142444b800102c2 0x139a16ac06709fa 0x8c37482bf026e) (w 0xab406b82c50942 0x132424582ed013a 0x20fc37c8771107a 0x4de38b88351416)) (q (w 0x128216ec17f1145 0x153420e87e319b2 0x1f5a17ac4db1766 0xbd442387db026e) (w 0x122c264809d09b6 0x260209bc8351416 0xb5415488ed02fe 0x1cbc0df42d58002)))) (q (q (q (w 0xf4401d82f4837f 0x20d450580c907b6 0x1602064c83d1576 0x14cc03382f589e2) (w 0xc540df42d585aa 0xde467d8a110dc2 0xbb4064849906ee 0x10fc686883f0df2)) (q (w 0x141426d80251766 0x6fe0b088908193 0xffc35680d70585 0xab417684db0a8e) (w 0x343441f86f9004a 0x254a17cc5050992 0x41c06482fd992a 0x26fc22184bd0202))) (q (q (w 0x27417c88331766 0x122c15c89151a1a 0x23ec26d84f10992 0x229427e85050002) (w 0xb5449e80670a12 0x3240ee89aa8193 0x2d4c1ad41dd85aa 0xab44ea83390166)) (q (w 0xbe618586c68573 0x231409b80df0586 0x20fc3b886f90572 0x245468682ed055a) (w 0x3244d582a903ba 0x19c16a88fb127a 0xb32033c0010992 0x2bc424f40c9826a))))) (q (q (q (q (w 0x77630283ec826f 0x136422e80110151 0x4f43d589f9031e 0xaec14d874f06fa) (w 0x14ac3d4835d172a 0x2ac44d788890662 0x203433e88e111e2 0x8437486d911f2)) (q (w 0x122c24f849b01a6 0xd3c4df80250992 0x33b444442a99152 0x13c427e84ff11f2) (w 0x41c0878a0b0552 0x20d44198101021a 0x4022811d1492 0x144e442a980ce))) (q (q (w 0xdc436c891302b6 0x1f1c505849b02fe 0x122c52489b705da 0x338c16c40058992) (w 0x140adc17f0db2 0x164c6cc8a00800b 0x56c52442b98dde 0x1427e80c905da)) (q (w 0xc92002c2a900ce 0x34e435b866704fe 0xae2064c62908f6 0x128416282c3037a) (w 0x4c008801482b7 0xa4c00f427f801a 0x434454855f069e 0x23b44708a490202)))) (q (q (q (w 0x4d400fc001008a 0x2b32154c067000a 0x34c2c6849b15ee 0x1f1c62b822d1416) (w 0xa9c38c810d06be 0x244c44585090182 0x7c154817f02c2 0x1403384c90916)) (q (w 0x12043028664803f 0xe7c09c803e8183 0xfe27c84c90916 0x2922116c0231b01) (w 0xae608082a985da 0x13dc5008593045d 0x128425c80230d4e 0x28441618a2b093e))) (q (q (w 0x26fc4c080d3045f 0x5fc09386f91416 0x343441f88351066 0x122c15c82ed055a) (w 0x447689230992 0xb140ad822c8573 0xb02116c4a1093e 0x19c15c42bb8376)) (q (w 0x4215cc01f000a 0x95c05481710a42 0x4fc1ae823f0542 0x1b4422f8621027a) (w 0xd3c5238293031e 0x4f645488890abe 0x5c66a886910f5d 0x1a6c24d8ac10272)))))))) (q (q (q (q (q (q (q (w 0x4f467481bf073e 0x40408689bf0972 0x292441a88330dd2 0xbb41568d0d013a) (w 0x19c00084c90916 0x38406c80d3004a 0x3e415c801f01be 0x58416e40f9803e)) (q (w 0x2924080810d027a 0x34c06f80f905da 0xae400f80670002 0x282c4df822e81f3) (w 0x20fc41a88330df2 0x122c17682ad1a1a 0x7c00280670992 0x34ca002c0f9004a))) (q (q (w 0x1284011824702b6 0x282c50882c3093e 0x20d441981070df2 0x343404e8a49107e) (w 0x3e400282ed055a 0x19c00084c90916 0x126a002c025003e 0x122c1cf81390d36)) (q (w 0xa7c32f401f8992 0x38a07cc5ed0c7e 0x8144c740e38022 0x231428481550936) (w 0x22406e8a0b114a 0x132424589b70f8e 0x4f64d5800111f6 0x4f408680dd1189)))) (q (q (q (w 0x23ec033891500d6 0xbda09ec0050002 0x127c11684b902b6 0x20cc37c8a0b137e) (w 0x274083883f106a 0x34c17682ad1a1a 0x1b641548101024e 0x19c264848b1306)) (q (w 0x55609e8005127a 0x1a6c00f80fd02e1 0xab449e80e10dd2 0x20d45058107013a) (w 0x20cc4df84b9073e 0xbf424584c91a1a 0x19c09e82a90202 0x7e002800111f6))) (q (q (w 0x128424f84f70271 0x282c4df84b9003e 0x343408388351066 0xbf449e84c90916) (w 0x19c09e82a90202 0x7e002800111f6 0x8c12383771a65 0x282c50882c30942)) (q (w 0x41c41f88350df2 0xbb41568d0d013a 0xbf400f89ab0166 0x5542b982a90202) (w 0x19c264848b027a 0x1449e800111f6 0x44c2a488a8800b 0x152c08087f51492))))) (q (q (q (q (w 0x114069812718be 0x222200fc00111c2 0x132424f84ff1756 0x47441a8a0b0916) (w 0x127a033c001008a 0x282c24584c905ea 0x4022811d106a 0x29240808c588167)) (q (w 0x23b462f80b30a66 0x2384022801f00ce 0x9b40f4401f8002 0x31aa033cc09057e) (w 0x1400080d3101a 0x41c5ea80668167 0xffc39d82710dde 0x114471853f0ee6))) (q (q (w 0x222452d88f880cf 0x41c09c803f09ee 0x19c52484b90082 0x128424f841d06f2) (w 0x7c4738d4f0166 0x20cc3b88a0b137e 0x238408e883f106a 0x132424588e3008a)) (q (w 0x1200fc0050002 0x3745b940418da6 0x1d9c114406780d6 0x2ce0e48cc30bfe) (w 0x1435f84b300cd 0x1372033c01f0082 0x3f61ad8361053a 0xc8c08ec7670dfd)))) (q (q (q (w 0x288409ec0fd065e 0x142a480671156 0x210c4c64067803e 0x7b40d681c9132e) (w 0x323c40d4155843e 0x65c0a8898d00ea 0x55403c806d1102 0xce414088c305b2)) (q (w 0x30c3b3835f0dfe 0x2fac193831f1656 0x19c0208a1f0656 0x87a061c01f0002) (w 0x1d9c0aac1eb00da 0xc7c59582cb1036 0x3cc0208a1f0656 0x30e00f80c301ce))) (q (q (w 0x75a0adc6d7120d 0x5c610f82270bf2 0x24244f285f90cbd 0x5440ac8542837f) (w 0x282c0df858d1582 0xa1c08687190f8e 0xd7c44587050672 0xa9c4558a8b06c2)) (q (w 0x24043698913027a 0x30c264848b15ee 0x546002801f00ce 0x566061815b0009) (w 0x1c141438377037d 0x12841b0835f1202 0x13c450582a71446 0x4344db8c570f8e)))))) (q (q (q (q (q (w 0x244c0ac813d1156 0x30c0a880d30082 0x1324245801f00ce 0x10613781e8803f) (w 0xde4250801907ad 0x30e1bc8d5880cf 0x2aec41a8a0b00cd 0x104c1124067907a)) (q (w 0x154c2ae817c82a3 0x56e15384de82b3 0x6fe4a88cdf1121 0x5420f4c4710c9d) (w 0xde41bb80c30dde 0x1bbc20c83fe82a3 0x2aec061806707a2 0x164c4094067907a))) (q (q (w 0x1284162841d0046 0x239c51188ec83d7 0x19c57881ea840b 0x282c37c8025013a) (w 0x1b043d785450a7e 0x40415f88350916 0x1436282e3096e 0x20fc3b882ad05da)) (q (w 0x4dc00f84c91a1a 0xbb436282e30202 0x20d4505848b055a 0x1324686883f0ee2) (w 0x1b2a033c005003e 0xaea020caa90082 0xcf41ad8a9d0616 0x10420983390682)))) (q (q (q (w 0x106447a86950f5e 0x1ce4678805907b6 0x35c24c86e90dca 0x1be4156800101c2) (w 0x1b4c41e8abb10ae 0xfc1d18d4f0202 0x26fc55988351416 0x41c245809d1066)) (q (w 0x9417680671492 0x343441f87710dae 0x128400f80050992 0xab46a783a302a2) (w 0x282c012848b013a 0x26fc5598005106a 0x41c2648d0d1066 0x7c17680671492))) (q (q (w 0xb0c1858a1e807f 0xfc10282ad15e2 0x20fc37c800109e2 0x132468680050dae) (w 0xbb40338a490202 0x29240808137003e 0x343441a8a0b00ce 0x1324245801f05da)) (q (w 0x1b4c035899e800b 0x2434000800511e6 0x3bc57b401f800a 0x409a88f2807f) (w 0x1400f89a3121a 0x34346be88328003 0xc5c272401f855a 0x7a020ca2b0a12))))) (q (q (q (q (w 0x1426480010916 0x2f5450187c48003 0x11e41c583ea800b 0x19e6b58226803f) (w 0x27648487bb0a85 0x35e089811714a1 0x156c2a8852111c9 0x43429d89b6826f)) (q (w 0x253c62f80d683d7 0x8962438586840b 0x8164a782051929 0x29e2116c55d11c9) (w 0x1924331422f8aba 0x9b62b188e484af 0x68624581a11581 0x2082138c06b134d))) (q (q (w 0x1b440d42a980da 0x1ba46aa42b980ea 0xafe3b88c368577 0x16b42d480331661) (w 0xd8216ac2d3059b 0xbd637f82dd84b6 0xbde28885210025 0x239217ec92b0935)) (q (w 0x217c3d242ff827e 0x12e43e586f316d2 0xc461d485450c6e 0x17f418cc1c905a9) (w 0x43459d849a865b 0xdc41ce88c10a12 0x2d408282051142 0xfe1e4848b007e)))) (q (q (q (w 0x2b044c585f90495 0x4344db87c71416 0x3744d488c10a92 0xfc4a78135143e) (w 0x22445085090916 0x4142408494807f 0x131c4a78089816a 0x9c4000897f007e)) (q (w 0xa5c5c6403f8002 0xe242d540dd8c8e 0x156c47241058c4a 0x4d44d442058aa2) (w 0x9b2125c0010daa 0x13a4296426d8ace 0xb361668caa852f 0x401f824b04e1))) (q (q (w 0x92e3548596807f 0x244201fc59d007d 0xfe000803f0b3a 0x9c6287851f02f9) (w 0x1adc1ad863109b9 0x70608b81c0868b 0xfb41f8844f078d 0xdae1d28d3a86a3)) (q (w 0x20821becba30971 0x126a1c1c1170226 0x17e413343af91a6 0x1be416385911316) (w 0xab43e187b91402 0x37c51585090082 0x1bfc17a88a104c6 0xa9c1b0830b02b6))))))) (q (q (q (q (q (q (w 0x19942398d6a82b7 0x26542f681ed0f12 0x217c17486cb0b72 0x1f1c37987710f5e) (w 0x8cc14389b70f9e 0x15241a982ad021a 0x26a4347815b1182 0xf24000848b0966)) (q (w 0xd7c19c83610606 0x2cf44ca415b854e 0x43406f850901f2 0x112446088a104c6) (w 0xd7c0ad8a4302c2 0x3e6153800106c2 0x4340adcae51141 0xd841af834d0c42))) (q (q (w 0x26a452188c10a76 0x3e44bf84fd0daa 0x25fa07cc2a70002 0xbd64a782678112) (w 0x1f3c3b88c8b05d1 0x14ec156810d136e 0x1b544d48a431182 0x1f454481d905ea)) (q (w 0x415380f9129e 0x3e600089a7007e 0x2392174c47b0ccd 0x131c17a43c18aa2) (w 0x3e600080f9098a 0x4ac06980590e45 0x167407c43c3824e 0xf562fe868c81f3)))) (q (q (q (w 0xb146c080230941 0x4e2011ca4f1416 0x24644db43df89e6 0xbfe17f818e87e7) (w 0xfd652c8671058d 0xfde287851f11c9 0x1614287845311c9 0x25fc4a78b510b02)) (q (w 0x5fc59388c087f3 0x294c1fa43fb827a 0x143c47243f58942 0x253c5a8858118a2) (w 0x41fd80f887fb 0x79c1d58ada880f 0x25fc5a8894e882b 0x106e66f88a08833))) (q (q (w 0xddc17a443f81be 0x1f1c505843f0942 0x3e401f848b136e 0x239221fc001080e) (w 0x2302221cc510aa6 0x114e09e844b821a 0x10fe00080f9087e 0x1f1c5058ab10835)) (q (w 0xfc20dc48b136e 0x10fc203800101f2 0x101e00080f908a6 0x110a1fec3fd12fd) (w 0x25fc4a783fd0832 0x101c630898a87fb 0x56a203c00101f2 0x43420384f10a46))))) (q (q (q (q (w 0x25fc1fd813d1182 0x56e00080f9007e 0x101e460810d0835 0xcc44d480fd0a72) (w 0x14ec514441b82c2 0x37c27f813d1182 0xfc0ad841b1142 0x8c207cc00101f2)) (q (w 0x1bbc209415b848e 0x33241bc83770837 0x26f417e443f9886 0x122c5ea87c71416) (w 0x229217ec58906ee 0x13741ad444381be 0x117e50b88e688a7 0xdfc235ca650701))) (q (q (w 0xf941628aab0eba 0xbac15681b50b12 0x1f0427d849e88db 0xb0c62187651aca) (w 0x11e617582ad0916 0x82c24cc1b31b05 0x11e41858359051a 0xd545528339067a)) (q (w 0x8c3b5873f0f8e 0xab42458107021e 0x11e623682eb03c2 0x80226dcab90975) (w 0xf941078381184e 0x78415681b507a6 0x6cc4e2420185d6 0x844107833d0482)))) (q (q (q (w 0x1dac39f805906aa 0x41c08780230256 0x784156848b0202 0x81a120c46d05d6) (w 0x127c2508003083a 0xea429f8a0b0046 0xb9456d84db0ed6 0x122c2368241082a)) (q (w 0xbac0f082ad004a 0x8e08784148007 0xd84442832f0dfd 0x1d0c108828d1516) (w 0xb9426d876d0a92 0x49c096810100b2 0xbac00180d301be 0x1674245845f03c2))) (q (q (w 0x4041e14003855a 0xe8c24582fd06ee 0x1bfc1508c62840f 0x90619783230662) (w 0x81e3468207188d 0x26fc53286c90971 0x1ae217ec2eb1386 0xb0c24f830b09e2)) (q (w 0x1d743dc8af10787 0xbac56d810105fa 0xc1d1820703c2 0xe156859d0916) (w 0x90430086cd18c5 0x19e40958b7b104a 0x295a103c101024e 0x25e2120c1b506ee)))))) (q (q (q (q (q (w 0x7fc24f42fd8cf2 0x26fc3e084bb03ff 0x1056245875d0eca 0xc2c3e182bf06b5) (w 0x81c20a82c30786 0xab415b848b092e 0xf2417e880b05d6 0xafe1988600840f)) (q (w 0x37c17e86791136 0x4e45524207840e 0x10fc3ae8695137e 0xbf624582c31886) (w 0x2a9424f83df0941 0x1d743b289bf0f82 0x19424c43c38916 0xbac3e187b90ee2))) (q (q (w 0x19d437984b880cb 0xc6c27986970272 0x194558849f0942 0x1bbc37084130eee) (w 0xf0c16282470366 0x14e4083810f05fa 0x122c15682eb0482 0xb0c0ad82c48273)) (q (w 0xcf41a087cf0df2 0x2a1c1f989b709fe 0xbac29c82ad0272 0x32646c783ae8273) (w 0x26fc3d187c1154a 0x122c3ae87630eca 0xf6a0adccd9055a 0x1a546c783ff08ce)))) (q (q (q (w 0x28043d18aa51932 0x122c3dc87bf137e 0x226a123ccd9055a 0x76c31d42fd8cf2) (w 0x216c34a82e10d96 0x126c0a880c30ed6 0x12e20a8c82311a6 0x5441cf84631382)) (q (w 0x164123835b0672 0x14e4156848b0246 0x40406c80d305d6 0xbf4198810f19b2) (w 0x43c66c80df0826 0x32645504151804a 0x1d1450589bf1576 0xa34109873f0e7a))) (q (q (w 0x56c160830b06c2 0xab4245812300b2 0xddc0da80d305d6 0x94080810f02a2) (w 0xd6c24c88c882a3 0x1f3c0ef87710df2 0x26dc26d8339067a 0x4e406c815107e6)) (q (w 0x81c29c880b05d6 0x942ce869d0916 0x252209cc003055a 0x2ac20a8c679142e) (w 0x106c032415b8f82 0x1be416182c50366 0x19617582ad0f86 0xe001813902a1))))) (q (q (q (q (w 0x4e60ef83a515b5 0x1c6a0a8c1b51649 0x17d44c2420788d2 0x1d1c23542478bd2) (w 0x6d42cc88050ff6 0x112217ec2ad0b12 0x1964346431b9922 0x22941988a8b13e2)) (q (w 0xebe06f869d0cee 0x209c1bf861905f9 0x263c2c481b514b2 0x254c5b5868d0bf6) (w 0x122c33b8d3511f6 0x6d41fa43c3856e 0x9f41be43df86ee 0x13743ae835f137e))) (q (q (w 0xc2c19787050586 0x40408688c5068a 0xab40f0898f15b6 0x23ec5b583a302a2) (w 0xebc1e186771a6a 0xc15b859d0916 0x54650b89008007 0x30140a8437d8656)) (q (w 0xf0e2fd868c875f 0x16741be8b95075d 0x2b3446e437d8006 0x27921d7c3c91212) (w 0x242c27883af0b1a 0xb4435b86b911c2 0x121d7c6790d3a 0x16245890919ca)))) (q (q (q (w 0x17d42c689e513b1 0x242c0f0800507eb 0xebc197832b11c2 0x242a002c69d0cf2) (w 0x242456688e111ba 0x13c45ca83c9180a 0x2721d7c6790d72 0x238448581e107ea)) (q (w 0x19e41d7832f0656 0x1a741be800501a6 0x2ac2001c0030b3a 0x2962002c0df14aa) (w 0x6d41bb82410ce2 0x30e1b280c2813b 0x9062a4834307e5 0x1b2a1bec6f90591))) (q (q (w 0x216c25d85c105be 0xb421d7c7c71012 0x13c41958a0b15ea 0x18440a5890d13f6) (w 0x14e41d7848b0c26 0x184430786130916 0x19e44c886771346 0xebc3dc81fe87e7)) (q (w 0xab40a580df1afa 0x184430786130916 0xcac03585a283ff 0x22740ff890d075f) (w 0x26441f9897b057e 0xc33b86791346 0x7fe32085c88007 0x13721f9c32f03ad))))))))) (q (q (q (q (q (q (q (q (w 0xfd635b83590c56 0x742001c0cd0005 0x190433240cd84b6 0x104e20a82c487ff) (w 0x169c2d48c3519ad 0x106e2f284158c46 0x237a120c10d0481 0xd466b8397065e)) (q (w 0x188c2f085a70b52 0x90436388c0887f 0xab400288a10662 0xc24582eb036a) (w 0x117e33e89a8800b 0xc0008995000a 0xc00080f911ee 0x118c3a6891088c7))) (q (q (w 0x1634001800101f2 0x119e27f88a088c7 0x104c06f83091141 0xff446082ad021a) (w 0x44bf81f9129e 0xc1c3a74413836a 0x2a2c291835b02de 0x34c06f88a10662)) (q (w 0x1d344888413013a 0x1634231897f03f2 0x407c88f70916 0xadc20d409d8006) (w 0x2744c5894f01f2 0xc1e0018001132a 0xc1c209cc5b1221 0x4001809d1316)))) (q (q (q (w 0xf2415b843e860f 0x3e41838413092e 0x44ca809d1316 0xab4120409d8006) (w 0x169c21185ac860f 0x101e09e84068827 0x14e4001800511ee 0x262c203841a800b)) (q (w 0x253c15b8995000a 0xc1a002c5390006 0xff446082f51522 0xc00282f592fe) (w 0x16001899508be 0x23dc21f85dd1315 0x30b43e744078792 0x1c144db80df1982))) (q (q (w 0xd8408688a10616 0xfec15388c11516 0x172c1568407027a 0x140018497056e) (w 0x160018995013a 0x16b21fdc06b174d 0x2442203c391039e 0x16001800507f6)) (q (w 0x106e0e788df072d 0xc1a211ca1f11ed 0x10fc439446385da 0x176c4bb446b91ce) (w 0x1204311849b91da 0x13862e586650cbe 0x22e2271c2f10089 0x22a2272c453060e))))) (q (q (q (q (w 0x13942ed845308c6 0xd8427182a3172a 0x1382272c09d000a 0x1c143a786430dae) (w 0x125c23584e50646 0x11ae00282b7013a 0x351c32f862303ad 0x1c1406586430442)) (q (w 0xa9c50f832f0646 0x1d9c11344e1856e 0x172c270846a89cb 0x1b5c4bc446b813a) (w 0x2e54191874f18f2 0x172c47888d10c46 0x4f423188ba89c3 0x274235894909c2))) (q (q (w 0x2e2c4c7446b800a 0x2e54273c67d09c3 0x197c311898e89e7 0x1c1447d86430bb6) (w 0xc8c2e5874f0cfa 0x254a27dc4f309ef 0x32c113807d0cfa 0x287c19783230ece)) (q (w 0x28fa27dc5cb09f6 0x2e5419187050e9e 0x14162e588d10c46 0x2664282817f11e1) (w 0x1404e846b09f6 0x24242ed88e088d7 0x2745ca874d09f7 0x197a29ac46b000a)))) (q (q (q (w 0x1c14311874f0c86 0x14d4191832b09f6 0x11ac002809d0b96 0x139229aca1f09f7) (w 0xcac065890100fa 0x13ec29a832f0646 0x13ee235809d0b96 0x23c229acb9511a1)) (q (w 0x242c195853500d6 0x11ac002809d09f6 0x266428288f088d7 0x169c195841a89f7) (w 0x23bc311843f0b52 0x287c20dc5cb0ec2 0x125c1e485df0bb2 0x1e2422780668a0b))) (q (q (w 0xa9c38286430cca 0x12cc191832f0196 0x197c143835e80cf 0xa9c38285358c46) (w 0x106c2828067130a 0x11ac1e485df0bb2 0x1404e85cb092e 0x2da45d78380800b)) (q (w 0x1dac3b689bd0e86 0x19e15681b50b12 0xbac03387d306a9 0x2746028910813b) (w 0x3e447b8b951316 0x14ec1fc86d0813b 0xfe608684db0a66 0x174420dcb951315)))))) (q (q (q (q (q (w 0xc002809d0846 0x287c5ca88ee813b 0x27400085d50b9a 0x11e45434423800a) (w 0x9417a853909fe 0x266c07c88f701be 0x1d940ad83fc85eb 0xab41fc82c31182)) (q (w 0x37c24581e105d6 0x23dc17a89a90892 0xcbc185800501f2 0xcac48883311142) (w 0x14d20adc0030846 0x172c2e8898b0e9e 0x1f465784e485eb 0x253c17a88f70ece))) (q (q (w 0xc8c002815b0b96 0x56e00184230e0a 0xbd627282830cbd 0x1d9c03e87050c46) (w 0x1a7444481bf1132 0x23b20dfc3310646 0xfe647388ef1a86 0x30432f862312ed)) (q (w 0x11ae03e84e50506 0x4f423584631161 0x172c3a786d707f2 0x108c19187050002) (w 0x56c00085cd0baa 0x290447d43f9800a 0x6b4508446391de 0x2145dc44798452)))) (q (q (q (w 0x252c45884e582ca 0x1e403e819b10ea 0x1c7c4df89af08f2 0x2ac43e187b90df2) (w 0x42e5848b09fe 0x254a23cc26501be 0x4f423c846b02fe 0x17542e5874f08c6)) (q (w 0xc2c38280010b9a 0xfe40df83310646 0x17542e58423004a 0x140ad80010b9a) (w 0x1c143b382f4837f 0x240447089e500fa 0xcac191869d037e 0x17342ea85cb0846))) (q (q (w 0x56e002815b0002 0x13744608549126d 0x25fc5488b470672 0x6fe0fb83a30f5a) (w 0x18c108875f0585 0xa345c981e1055a 0x26a418d835f1682 0x175c1ef898b037e)) (q (w 0x6fe48880df0916 0xd7c4c5828714d5 0x3e43b385cb0b9e 0x1c1445081bf11ee) (w 0xcbc19183310656 0x56c002809d0616 0x174c00040038006 0x140ad8003013b))))) (q (q (q (q (w 0x162408d528007 0x1fe20adcb9512ed 0x6fe009800d0022 0x243217acb95131d) (w 0x190c06043df8296 0xb360e482cc8183 0xd2a0ffc3b503fd 0x11c41ff434b85da)) (q (w 0x18fc3208bc287f3 0x17a42f5894e87ff 0x118e13c865e8847 0x312235c06706a9) (w 0x11e640080c58ba2 0x1052231c28308c5 0x145c35d44158bea 0xac41578b9c8a0b))) (q (q (w 0x17842d442af8ce2 0x14d62e8846c8a2f 0x14de2b18567037d 0x275a29fcaad0975) (w 0x16022a0c7650f82 0x6bc16043c18782 0x17602e82108a87 0x10c209cc10f0271)) (q (w 0x17dc082402f805e 0x7fe2f581fe820b 0x2a6a218c5d111ad 0x9145fc454586d2) (w 0xd961b288128a8f 0xf8a2a6c5d50c15 0xbac1e943e38bba 0xd9e1b38b1e87a7)))) (q (q (q (w 0x1c220d0c4c70341 0xbac1f2457585d6 0x29600780a487cb 0x19a2c5c5f514d9) (w 0x794135406785d6 0x164e2e88d2e84d7 0xbf22cac5d1165d 0x6d41c042fd8ba2)) (q (w 0x25e0cb80968703 0xe6224cc2eb0931 0x1a342d08c83142e 0x146c35a84a9085e) (w 0x166e2e78ad2885f 0xd9a1aac2eb06a9 0xddc57643678076 0x29620580a48b3f))) (q (q (w 0xe02033c5d100cd 0xddc250438185d6 0x11c432486648b43 0x16e61cb85aa8b47) (w 0x1d8a2e0c6791215 0x17ec4c7447988f2 0x332c32e45ff92a6 0x182e50283548c03)) (q (w 0x260c2e5846d12ed 0x19dc4bc868d0786 0x23b44a289070cf2 0x29943a1838088db) (w 0x1d743b1837f0c1b 0x16240da82c51556 0x19dc47d460f855a 0x183c33b89148c3f))))))) (q (q (q (q (q (q (w 0x1a342e58d350c3e 0x131c262846d1522 0x19dc2ff446d8006 0xc263846d0d1a) (w 0xb9425a80ac88db 0x183e0f0876b1012 0x22ec30fc34313a9 0x270c5a8804318a2)) (q (w 0x6d429a82c50eba 0x19e44a44629855a 0x285c47389010a6a 0x11b600184c708da) (w 0x11b450b8415128d 0x170a236c003098e 0x1dac40482e7096a 0x131c50b89448c63))) (q (q (w 0xebc2364641898a 0x154c116446d8b3a 0x192e03783ee845b 0x237c32e86430649) (w 0x169c0e7839708fa 0x195631185e10a2e 0x19a63e189250f71 0x63a336cc270b85)) (q (w 0x9e40f94675827e 0x1a462f581ff07f2 0xc2c20d469390b2 0x1a4c1a18aff0c52) (w 0x253c511850f07ee 0x23044d48a9111ee 0x131c262897f07fa 0xfaa1fec46d0006)))) (q (q (q (w 0x24421cdc12d0736 0xff623683fd174e 0x313a1e0c1a70781 0x10641e083f70ab6) (w 0xff41e0c97f129e 0x11b400184c7098a 0x131c262894f04ce 0xa133c46d0006)) (q (w 0x131c4a243fd8c82 0x13140014419898a 0x1b421fec3fd12fe 0x197c296827b09d2) (w 0x318431185f70192 0x2e541928647066a 0x43429f8b848193 0x175c3e643258a92))) (q (q (w 0x43c172433583c2 0xab403381e10402 0x25242e880d901c2 0x254c4a589471202) (w 0x239a100c4c70612 0x148c33c82011446 0x2402100c4c71522 0x285c236c89101be)) (q (w 0xff41338201098e 0x34c5aa86770006 0xf0c236420184ce 0x80413384c7057e) (w 0x8061d7800307fa 0xc2638309129d 0x99c48880df1142 0x231a100c20107fa))))) (q (q (q (q (w 0x1f3c3e5877116d2 0x34c4068200857f 0x4c057420184ce 0x2be2ad85510e56) (w 0x253a1fec59d0401 0xff400184c715ee 0x80613380d30402 0x23c2133c87311cd)) (q (w 0xff646888ef0b9a 0x11b647685d512f1 0x21cc13385d911dd 0x23ec2ea899884cf) (w 0xf7421283968a5b 0x143c2a985808a7f 0x51623781448c53 0xe10084c90005))) (q (q (w 0x11be28b825b13b1 0x19064c785cd1331 0x1a5648485cd1215 0x252234bca1512f1) (w 0x261234cc5d90b9a 0x1a6634c89470ba6 0x190c0f68d6b0f11 0x1b41b6469f8472)) (q (w 0x23842ee89088d43 0x144c29280e28d47 0x1aa649086b48d4f 0x32c2356c29b06b9) (w 0x2a5a35dc50f0a3e 0x97c0eb46c18bca 0x2392362c2211a8e 0x8fa364c5130a4a)))) (q (q (q (w 0x149413f427b84f6 0x148c44946ef8a26 0xc4c53746f18a36 0x10941cc46fd861a) (w 0x44009836c8e07 0xdaa384c3950726 0xdae1ed83d906ea 0x6d40d2c1af0349)) (q (w 0x2a0a1bac025055a 0x76c554470d8926 0x3d441743418682 0x43c5e0470f81d2) (w 0x4c1b68b768e2b 0x101423e8011001a 0x146c5118587034e 0x1c6606984b08e2f))) (q (q (w 0x1c8e06a80db0dd9 0x1bf209fc13f1961 0x4fc0b746fd8e46 0x1bc4449822f0a56) (w 0xc2c4ae80d30dfa 0x5be156887c827f 0x1dac0a78a4f1a89 0xadc5a089d50302)) (q (w 0x1ae20a7c10d055a 0x7b4364822f8e0a 0x23dc153807d07f2 0xed4325869083db) (w 0x192e28986c91842 0xf741b681f10b91 0x199425584a901d2 0xc8c382874f0c86)))))) (q (q (q (q (q (w 0x7dc3258d5d0d72 0x19e44a7842303da 0x8a20f6c4cb099a 0x31846ae86a903ae) (w 0x1f4302882b0d92 0x6d423c887c83e3 0x318435a898b0c32 0x16240da84888847)) (q (w 0x1864311898b0ba2 0x1914415865d051a 0x23dc15381f088f3 0x122637d863c83e3) (w 0x1d745278a650c1e 0x17dc4c581b510fa 0x308421d84790b96 0x26a421185130d92))) (q (q (w 0xadc5a081e1055a 0x164c53385748847 0xc4c1868b951316 0x228434e84230616) (w 0x1fb43ca81f118d2 0x26a436d886510c6 0x1c120f8c2b70d3a 0x108e1af83610502)) (q (w 0x89a21dc5a30d91 0xa9c03e86050846 0x1b0c318447991ee 0x162443e8a4f0c1e) (w 0x164e0f082ad0ba2 0x1d3c382843b18c1 0x10ee2fb8b950646 0xd0438a86fd1a89)))) (q (q (q (w 0x15d440887710df2 0x6a429488a1061a 0xab41e985930486 0x262c4cd82b71682) (w 0x940f884790876 0x13344ca84cb129e 0x1bc1db41a983da 0x30f406780f514a2)) (q (w 0x12a20f8c57d071a 0xc6c1c681f10d92 0xce43b8835483e3 0xc2c2ba83591022) (w 0x164c189830d051a 0x26f406243b787a6 0x285c0d445938c32 0xbac1db88908c1f))) (q (q (w 0x10544738c69128e 0x252415b859d13ea 0x132c0f681a90c1e 0x2444516880c8353) (w 0x7b60d484cd0006 0x167404ac0950d19 0x7b41dbca171202 0x6f20d4c4cb0352)) (q (w 0xac45eb41ed81b6 0x1adc18582c10592 0x229c0f18619083e 0x1be400188d9036a) (w 0x1a2c4198a65107e 0x12a20f1c2f10baa 0x18bc35a42b18a26 0x9b62b3826d0d92))))) (q (q (q (q (w 0x278a2b3c8371a19 0x23f2307c0ad1632 0x12242b7462f83c2 0x12fc4c583a9036a) (w 0x253c5b486f303e2 0xb9437a876d0ede 0x5fc47b81e105d6 0x265435f82ad021a)) (q (w 0xe020f8c8c10a76 0x1d0c5b48d4501b6 0xab43b5876d149e 0x1d0c1e7448985d6) (w 0x36c0de8aab0ec6 0x122438a8c090dca 0xab40da85d10b12 0x1b220dec2eb03c2))) (q (q (w 0x262c630826d02d2 0xa3c1a788f7037a 0x22844ca893503e2 0x218c433879518d2) (w 0x6a434e86db10ca 0x198a0b4c67d0d7e 0x16d468641f188a2 0x26fc47e8835097e)) (q (w 0x9b6176875d149e 0x17540f08cc50d15 0x23bc6188a32851f 0xea42dd849111e6) (w 0x12ec0f081e50af2 0x26fc47e87eb097e 0x20d4419883d137a 0x13c41fe86190d16)))) (q (q (q (w 0xc3435c8b950d6e 0x94176830b0626 0x6ec06788ee8753 0xe8c4798a6f11ce) (w 0x7840f2833b0dda 0x23f44ea840d097e 0x20cc3b889bf14ca 0x94176868b107e)) (q (w 0x33c1fe41bb821a 0x35406d81bb0ec2 0xea41a582c101a6 0x664086826d02fe) (w 0x6ee17682ad0a76 0xc345ca85751171 0x278a0f2c30b0626 0x1c1445886471a22))) (q (q (w 0x22e40698b95019e 0xce40f2887d0696 0x1dc437c8a6506aa 0x784345883f1066) (w 0x6ec0bf88a90baa 0x26120ddc2ed055a 0xc2c37e8b951a8a 0x36c0d241e59322)) (q (w 0x79443e834b0582 0x1c5438681db0676 0x1be44df88fd13aa 0x1a2c41f88330ee2) (w 0x14ec0bf88f109f6 0x6ec4c888251176 0x9417682ad0d7e 0x5fc1478888834b)))))))) (q (q (q (q (q (w 0x226c442853b021a 0x69663482ed034a 0x158c35c8a350da1 0x30ec07186a70377) (w 0x2d220f2c34f0282 0x30ec35c8b950a26 0x14dc0678b48851f 0xd2c14980d30ac6)) (q (w 0x78c147830b0e0a 0x1be41a781411876 0x20fc3b882e50202 0xbb40f085d50d16) (w 0xe8c30741e3855a 0x1a2c4198a6503c6 0xd3c17685d503c2 0x10c28981ba83c7))) (q (q (w 0x30ec09e81e503c6 0x6960d2834f0282 0x15e20ddc0d30695 0x78e27886b31892) (w 0x144c3598b4f0ad1 0x19f40d242938da2 0x27f20b4c1a902d2 0x19244a781e30746)) (q (w 0x265429c86c908f2 0xea65e38afe834b 0x11e627789cd0955 0xc8c248c74f06bd) (w 0x262c24488a089f7 0x1bd44a7843b18d2 0xd0c47b82eb06aa 0x3a43504537821a)))) (q (q (q (w 0x12a464184ab02e2 0x1c1427d8281034a 0x7dc08682b7065e 0xa9c54588a10332) (w 0x26a429c89950a6e 0x287c46081a902d2 0x14e40d488c10a6e 0x6960b489951352)) (q (w 0x29c33184510325 0x14de36486b30c92 0x64c0c584ed0291 0x12ac074836d0146) (w 0x1242051c4a91906 0xcbc191818b89ba 0x2e541e9898a89db 0x175c2f74569851a))) (q (q (w 0x1bcc4c5843b129e 0x1db43b7848916d2 0x15a41ae833906aa 0x78435c85291142) (w 0x694276813d11ee 0x26540b489a90a72 0x113c23c88e4834b 0x19943c48b090d66)) (q (w 0x78a21dc5ed0cbe 0x27541d4876f0fd6 0xc2c29c834305d6 0x23040cc843b11ee) (w 0x26a42b984b30ad6 0x1d3c19888a1065e 0xea638286430646 0x44c22881490321))))) (q (q (q (q (w 0x1acc29b80a70cc6 0x28a053c5130d92 0x11ba0a4cd5d01ae 0xdaa0c8c6230bc2) (w 0x15e41bd839f09ea 0x18c234820707b2 0x40405142078bba 0xa2c0ec82e50147)) (q (w 0x21fc0ce82068517 0x1fac386828b013e 0x1d944e189bf0f46 0x262c43e875d0ec6) (w 0x29c0a4894f0322 0x4f447b8b41055a 0x1d3c32183a909ba 0xcbc19187051142))) (q (q (w 0x24d415b830b0662 0x27e4d485391336 0x36c24140a7943e 0x18ec40e86e50e16) (w 0xf433586cb04ea 0x61425f84bb088e 0x293c39286f310c2 0x1dbc3b8812f0262)) (q (w 0xbac4ea81810ed6 0xf61568343021a 0x22840cc80a711ee 0x266c49a88c118ba) (w 0x27c2d889a90a72 0x84c3a08578814f 0x253c2ee846900c6 0x1adc0da86590c96)))) (q (q (w 0x2e5443f898b033a 0x13c41fa828d0556 0x4f447b86b91682 0x27c0538c5d1142) (w 0x6a44d48539034a 0x159a04fc169056e 0x78c32f87e90b96 0x14943598bc30c92)) (q (w 0xb0c06984ab0a26 0xab4176810d04da 0xc2c46284b31a12 0xcc438288a50332) (w 0x53c2a7118a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,1139536614907257008),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,8301958181607116439685),(17,31133086873891925446246407),(18,67),(23,108313439338637),(28,1135026966690889852),(30,1416241616779832758060190703702590704389971997),(31,761165517469425716),(32,309521886043736398337828888605),(33,1035947774888738918),(34,11274756136),(35,122060220211335),(38,139100368994405),(43,89467041542035768988737574),(46,732891938021731965830582026247),(50,3802449937406207079913780417732893072515284998),(51,11474338740140002156585),(53,16980025513),(68,15101141161),(69,17114202284),(70,122060220784775),(71,140202632143007),(73,389300641935207681905832873525591345864708),(74,136903493329064),(75,389300641935232441916208542080267184160785),(76,574468258824028433212132106404),(77,16980418653),(78,544992185599828041),(79,76473708635018553075621941),(81,544757999596062313717427306519),(82,999912927401312391),(83,23204159826847681006469340651199376593138219671605),(86,13208364209916567142441),(87,9408852910117267865652),(89,1031434827734524040),(90,123708548612265),(91,860283745827127432),(96,8523409182482702393513),(97,262470492295739760873408970758),(98,13134568225872583925796),(100,77078356084381381119516853),(101,1040433780048076967),(102,851279296895164548),(103,125908377215124),(107,1116980128896811128),(110,9408870925615087607977),(113,981897982156013608),(117,117111143178387),(124,9150346226077474152533),(125,999917328669073543),(126,12617851039),(130,125907840344228),(133,140200551882933),(142,102266125492383),(154,17114243241),(155,77078171598925696362324088),(156,217903744076398368217641590791),(157,138550612836476),(158,16979927199),(159,344403144161635702080384859972414753382406),(160,140201625632927),(162,1013430876330598559),(165,1878068121400131637),(167,337576891395779663369256642672391333601309),(168,136901277843508),(170,792729753027379335),(172,8302039248048468779060),(173,1139533863644332128),(174,17114202269),(176,17114144925),(179,1044958822098567304),(180,77078356169943719007150133),(181,129757741654212),(182,70126110207823587592184006),(183,11363649245956555579433),(184,54408155911284314405404804),(188,703177749932507118923143110676),(190,981897982156111924),(191,17114833065),(195,1044931881915957383),(197,12483657887),(200,9335092958717722132648),(205,711654512695975969),(207,139103590490308),(208,31133566511758590756855830),(209,140203236507807),(211,15101296847),(212,1139527810223382615),(213,11400502217102437531668),(220,1144006672718241832),(221,1387190606967046197),(222,8296478579897978001519542087786525),(223,981897982156275784),(224,1134994527406293116),(230,127558718234797),(238,905332389907341448),(241,58491163853492281105421435150046789664),(242,9408979005406860009512),(244,9372022476213258363054),(245,12618009843965539033119),(246,93091014604860055328366597),(248,1071986468653228208),(252,15099961385),(255,127007486189734),(256,139096274690133),(257,1368199),(258,9408956494009484279928),(260,1441853),(262,125906229297285),(266,123159597981865),(268,118211795378312),(269,128104447385748),(273,574473697957081921931403395206),(274,15101296785),(277,125907236135081),(278,9150598493085333971064),(279,16980345006),(280,37480611392548597035008028),(283,14295302277),(285,589428548463732511108972005698330039754790),(286,14295834757),(287,12483674284),(288,38386641791581349761925151),(291,136904834859108),(292,16980451516),(293,107599010100150317097918532),(294,13909236878833202143263),(299,1062963875161702575),(302,140204712566953),(307,1026930677478531177),(309,108210298305266000912064559),(312,9335065932723052249140),(315,129757876101316),(317,105015844151468),(319,981897982155915292),(327,1139527817539059812),(328,13134550211474074664996),(329,347130055922492080304867793284282065485982),(331,8265145769249046364316),(336,12483698833),(338,140202632265839),(340,9371707178055021658238),(343,487301963811353665401371977905545115148292),(344,139102919499972),(348,1135000024628928636),(349,2150175607069896720337864199553028),(351,103669226418631032005132326),(358,70126147101307335890870441),(362,8560320691077555593380),(364,1134993975838171159),(365,1134999473195065384),(366,11812577445),(372,1062977069167222960),(377,13872496527367905648681),(378,1144053406190518372),(379,1013431426018943123),(380,1302589),(381,990890882390327348),(382,32644797613768524131803140),(383,5030587289350263811487800436637816),(384,129359563983575473029791770),(387,38386641791581349761949727),(388,139103322054813),(392,314468205850222213968555532350),(396,8560320691077555593385),(397,140204712960191),(398,1144053408338002020),(402,38386641791579700494385183),(406,9187509989583680348329),(409,140204712648885),(410,255042247670922662602304987158),(416,11437553313642480787497),(418,139103590383775),(419,139103322087612),(420,12147892357),(421,1387175209710559252),(424,70126184003803232857030790),(426,1396172513494868009),(433,80273342496835),(434,30225949719762040749342724),(435,3689691127350883926025),(438,108311694327940),(439,109411205955716),(442,421967749017621098319069956318987446009860),(446,15975150614599996571668),(448,886454532439467931273647169540),(449,1144001726661034110),(450,11953940565911115702276),(459,954875284611965060),(460,1026932878649892996),(461,8412710707491904209032),(467,123709488234655),(470,212949263467218831024366600196),(471,16980582581),(472,12027736550504854511622),(475,136903492436020),(479,2040037),(480,9408979024645091754056),(481,16711983305),(482,1035941177416278150),(483,1035945575865442438),(487,556753465871342752221904209436245007581190),(489,4685936921012739637289),(490,16711983273),(495,15385395272484083482706),(497,107598198429891477224464425),(498,10957937993567776972841),(505,9335079425928003362948),(506,139100838822047),(507,9335169517714511872120),(508,1044962121036144816),(509,2072757),(510,1035953269896061033),(511,1076487319165960318),(513,112709740839044),(514,139102919499976),(515,1044961021121699973),(516,113809252466820),(518,108211478896886720471162887),(519,120406322233476),(520,13208337187768711503919),(521,76473118411307575420452996),(522,1139547610291798184),(524,1008916273667170389),(525,1139547057784029284),(529,16979984551),(535,139104932864213),(536,13134545706772720951337),(539,13208364209916567396390),(542,98967322140813),(543,76473081517828225436647592),(544,13208337187768711651407),(545,9371648620261259255829),(548,17114325164),(549,1116979577060253719),(550,13490184327),(553,12617875615),(559,136354945024120),(561,129757942767783),(563,9150287688079015387221),(565,257522661737839316826541432873),(566,8486511172590022500448),(577,93089354384378223936118804),(580,11474338740137854574621),(584,1556666),(586,123709018398917),(588,51510160965148391581751650419803832326),(589,8412724196295184293984),(590,2535603289261842429467073706270749),(599,963880279541031001),(621,232759326963785808307466584086),(622,12819202207),(623,11812462749),(624,9371972902526926135401),(625,92367097372725),(626,3166850113202627106908418604445470220431294481),(627,8523422675136286761065),(630,16980091039),(633,76473081333156446492106857),(635,76473081337660046119477353),(637,16980099261),(640,10671497351),(642,1139540462795194525),(645,9298230997419579277484),(651,129757876101284),(661,16980222109),(662,9371981909726180876393),(666,38387195256953955630260244),(671,954878033323925636),(672,11400502216552681644052),(673,93089501971846011145265193),(674,32039670540121858879045636),(675,4575283464424686755886),(677,1212551),(678,10921017483819036778504),(695,1612349146651205673),(698,108202661339683947062591529),(702,125908377215123),(709,1139547610292060360),(713,15385651967217080016932),(714,272377942209133270787797884966),(717,13208364209366677250121),(718,2039977),(719,31133566511758590756855849),(720,102762421305909871135760404),(721,1044948926493753519),(722,8597142115033665544340),(732,584377824689800799288105926788),(735,108202919607636519910301769),(736,136901278089268),(739,13490110599),(753,12685058222),(760,11363739331692796911621),(761,11437553349378890440735),(767,9372067513853228646472),(768,71335183682458898539290820),(771,9372008966515296960686),(772,9150634525732254580777),(773,1391668913867497513),(774,1052373858783932616013489971204),(778,812120101089506725772310945809),(779,117108055801989),(783,11437553330685112393759),(784,12685000861),(788,139103322202271),(791,1022569605757963434225043841046),(793,117658348609669),(798,1648386740299874350),(800,9371981942711529709673),(807,1144045712428351662),(810,76473081517835373067698357),(811,1873563972419649592),(813,954875284611965065),(816,1071984268623061157),(820,103064763508823717417779238),(822,11474343244840013709350),(826,8191340761509711290518),(840,1040445326866317446),(841,1040455222873890984),(842,8486529193585601749044),(843,8486529217774857560160),(844,1035953272043544681),(845,119688268305299409180672066),(847,574474001590633507421867573417),(849,8412526037910505988148),(854,12752224431),(855,9298230997419579539660),(861,9335065932723455115348),(864,1040457422299799716),(866,71637415128336662732808358),(867,1540255),(868,9335169515514951745656),(870,12617769105),(880,1751936540138848260),(881,102762273731957281458987028),(882,1769950938648330244),(883,2089141),(884,1787965337157812228),(885,124824616379946375282081811),(886,1823994134176776196),(887,9335047913926496059420),(889,3514711),(890,255044061096568090691220348950),(891,3514653),(892,3547445),(894,262463237855265752723526688774),(895,11812569247),(897,1026935627428962436),(898,16980091054),(899,3547409),(900,1031444175731146949),(902,1540282755513507859),(903,1008923424519667808),(905,12752167057),(906,11437373169657184591879),(907,16980386005),(908,120960574849045),(909,812120101089506725772176728081),(910,1134989028035821620),(911,3547421),(912,3383583),(914,3514655),(915,3547423),(916,17114300561),(921,3252517),(922,1013429776952918153),(929,3481897),(931,3547433),(932,12148007057),(934,139103523217576),(935,1523889),(936,13208413748962578186278),(937,8043748802220925706372),(939,3910970979345934680080),(944,1035937876733272169),(948,16979435581),(952,3547447),(957,77078319204407881946759340),(961,38085074311364760144543774),(970,3187055),(972,3252551),(976,257522056942897136030431387656),(977,3481929),(979,13208413752811003355174),(980,140200350310545),(981,14610298737421724516418),(983,1878068121400131634),(984,1945622115810689074),(990,123709353992393),(992,3514709),(994,13208332683068834390054),(996,959377233696587923),(1004,11363757331797856657444),(1008,1052294373571513433226658234404),(1013,3514721),(1017,80273342496875),(1019,1026900988382969956),(1020,900800198816596040),(1022,1482925),(1024,3481957),(1025,63140865368410444705342629295335899156),(1027,2941225),(1030,16980025492),(1031,14295474326),(1034,954843394345042004),(1037,1134987379439861884),(1040,1143994578694602878),(1044,963850593599782998),(1045,1148545462221480112),(1046,1035908187637710950),(1047,1008886589873487968),(1048,810728206269186100),(1056,981897982155816976),(1060,107598382910851808959569961),(1062,3416445),(1063,1032473428561865710277509947433),(1064,1026937825176912004),(1067,3383679),(1068,127008694149255),(1070,14295400517),(1077,123709957972125),(1078,1026920232118288516),(1080,129757943029936),(1086,93091014622876103306788905),(1094,1031442526463713481),(1095,1031448024021803144),(1103,14647106643978392584196),(1107,36573991003988746660413476),(1110,1062977069301235887),(1111,711649014467035166),(1125,1026920232118288521),(1126,31133566403655154316640264),(1127,15101313169),(1130,16980385997),(1133,933433389125461019410175533076),(1138,1117012568181407864),(1151,125909182521477),(1171,13490266278),(1174,963886881912594521),(1175,1026937826519195816),(1176,995412079304810661),(1232,1035941177416278159),(1238,103366958043230825345597513),(1240,1008923978503233625),(1241,49187358565167906968323662714765377540),(1243,12617996333166656921622),(1245,139103322153108),(1246,3416421),(1247,3383639),(1249,3383607),(1250,28318010464902690997973752921244127099424610500612),(1253,9371972920119112179817),(1255,15101255887),(1256,12617996333166656643094),(1257,1396149973103845398),(1258,11437373172956122226719),(1259,12544200349122673844244),(1260,8707908163810620702888),(1262,140202833797321),(1263,1013428127551529110),(1264,117111478452357),(1265,1022569908321500267456127115302),(1266,1067452076055625780),(1267,1067469668241670228),(1270,14765695157),(1273,1866130252360779871084523250941964),(1274,16711139400),(1276,1148505326489878670),(1279,15101239453),(1280,1860053722890649650),(1282,2548021),(1283,4464391318154217029652),(1284,16711753897),(1285,3416405),(1286,124522938512046053061689376),(1287,139103792046276),(1288,1387175209240657940),(1289,6003850764737136226720433066811409),(1291,2040009),(1293,954868135906754644),(1294,959379434061930644),(1295,1540265),(1296,1135006070667681844),(1297,15101296841),(1298,139654687866966),(1299,16711139414),(1301,102763306749625409194074141),(1302,1116974629257904180),(1303,139103590645948),(1304,1143996227424780340),(1307,1148557009039982768),(1308,109959216545864),(1310,12752224425),(1313,17114202271),(1314,3088693),(1317,1044947826982305928),(1319,3416373),(1320,1116972980930379896),(1323,1785062519713513823478733091405844),(1326,127554691563656),(1327,139102985756733),(1328,15101296721),(1329,1013428126947205270),(1330,3383655),(1332,13171443699621292458022),(1335,1819512527466643500),(1336,1044961021591658672),(1337,140202833739935),(1338,1144019321397502110),(1339,14429520007),(1343,1556649),(1344,1135011022027219100),(1346,118207634505758),(1347,28413151358217949831938068),(1349,16979984541),(1350,3121461),(1351,3121509),(1352,15100870713),(1353,10537205893),(1354,110510986133639),(1356,11363568181163262910484),(1358,1783483730447679532),(1359,1387141674337476644),(1364,1396149973103845414),(1365,2109620692288900960889202582781972),(1367,732891939054749636707565772838),(1368,102762273731957281459183645),(1371,11474298200596664598550),(1373,3514697),(1374,130857454403693),(1376,102762421323925919114084425),(1377,38386973855493776128655380),(1378,12617900199),(1379,933434598162037657476048125972),(1381,130857454403665),(1383,886458763938104537795170598950),(1386,117107921592453),(1387,102762273731957281459380292),(1388,6896643234174049970198980449681428),(1389,217903744076384857418759454742),(1390,13909115278344526905380),(1391,114358941221000),(1392,1396146674367512598),(1393,732891031327367257607480066056),(1394,232760535926521445025317101590),(1395,140202833838287),(1396,9933226007),(1397,1121524414547656776),(1401,1950092726867640342),(1403,13490266260),(1404,12617996332616766791711),(1405,1144030861974052948),(1406,1144013269788008500),(1407,26296424243130092059090964),(1409,8412616116501197168692),(1410,9298185943824139755625),(1411,314463369556620914147390177311),(1413,14295400581),(1414,1144039664711049316),(1415,1022571721747150195846537592854),(1417,102763306745121808962527252),(1420,140200484135007),(1421,1745029),(1424,2150128559605231334346751075393563),(1425,136901277958196),(1428,103366958029716727928602697),(1429,103915996954748),(1433,15101313231),(1434,314470321470415540720478142508),(1435,13208337187767704928294),(1436,1040455222471213252),(1438,31133234447846165530722324),(1439,1482885),(1441,15643410979491829563423),(1442,2576138397908276708165766120521750),(1444,1026940575633997924),(1445,123709018448029),(1446,15101173917),(1448,139103322087625),(1452,8302039248048467902494),(1453,123709958086813),(1454,113945095817806883876028424),(1455,139104932503720),(1456,123709756727453),(1457,123709353959581),(1459,1144050653183541345),(1460,3481959),(1463,1144052852273913953),(1464,103670001114336381075226653),(1466,1144032512986611838),(1467,139103322153156),(1468,2040039),(1469,1228933),(1470,12752117927),(1474,11437553330685112270879),(1475,13909268418326325411862),(1476,855787295844065437),(1479,8117414171977157157012),(1480,1035937873579024425),(1482,16980418748),(1484,1135023662853726292),(1485,1135017065783959624),(1487,6896633338210444523070281029951570),(1488,16980287669),(1490,14295793845),(1491,16980025512),(1493,1482909),(1494,9371792768440791842974),(1495,107598235323386772274356229),(1496,954862087519248519),(1499,140204376522854),(1501,1013430327111630998),(1502,13208337187768711561257),(1503,15839396015),(1505,1144034165945630846),(1506,140200350449823),(1507,14765694997),(1508,968387732626989206),(1509,8560329692229227577479),(1510,16980082861),(1516,1603340298196131876),(1519,11437233554770134163494),(1520,255046176679795868403822280726),(1521,13208337187768711176199),(1523,9298064316948259307644),(1524,108202698242201286787850313),(1526,11953868506667541897220),(1529,1148545463832150192),(1530,13134568226422474448964),(1531,2150098843603384418182525842767876),(1534,140203236507838),(1535,139104060448981),(1537,108312969494662),(1538,1139536062668251304),(1539,89464347826474012186419205),(1540,1396163716999069715),(1541,3088713),(1542,139649856028688),(1544,9298167939327207899284),(1545,3088743),(1546,14295670948),(1548,981902380337037398),(1549,9298064336190585208956),(1551,1612345298226110505),(1552,1117012568382709880),(1553,1026937826451816580),(1554,1026937826452086931),(1555,2941239),(1556,1616826354844975142),(1559,16711999689),(1561,70126110207819738898301060),(1564,93699942342885263777660966),(1565,16980287693),(1566,140201759989950),(1567,1067478469435760772),(1568,11437445227251222364167),(1570,1540241),(1573,15839125585),(1574,62871669684270893469147278),(1576,123708951306399),(1577,1035950524204638342),(1578,103366958029716727928528918),(1581,16980418741),(1582,139102516641949),(1583,13490364549),(1584,16980418780),(1587,64080447947945132453707920),(1588,16980287645),(1589,1134999473597915176),(1590,130307765813436),(1592,125908847075529),(1593,124523196739434889154707464),(1594,136900472651816),(1595,1139540463198052540),(1596,1062977070509400240),(1597,102762421346446116274118676),(1598,15101313225),(1600,3088695),(1601,14765695109),(1602,15101288603),(1603,123709353599124),(1604,140202833682591),(1605,1441855),(1606,116561924391109),(1608,16980418733),(1609,1148541614803345562),(1611,12580949705037439189012),(1616,140202833739983),(1617,11363757365882515595284),(1618,9298122900031526633561),(1620,14429888659),(1624,981901280825409620),(1625,123709957988497),(1626,15101296845),(1627,118209647952019),(1628,1148548761964372158),(1629,140202833731774),(1630,1693419987123503145),(1631,140202833797328),(1632,127555094257828),(1633,125906632220841),(1635,1400686560898859058),(1636,302086991293749620346058063892),(1638,14295867540),(1639,1144052858179297366),(1640,123709488226505),(1642,93090424327065744601137181),(1645,1067452079008948356),(1646,139104060407965),(1648,11342610565),(1652,110512261218452),(1657,1044947826982289544),(1658,846844682090604492249562021910),(1659,792726454291046533),(1660,14295793811),(1662,9371954918371362455710),(1664,255046176938117856474140295190),(1665,9371927887426607882361),(1668,1144031963700273247),(1669,107598235323386772274618404),(1670,1693419987324829749),(1671,1144052852139696225),(1673,1135006620222169185),(1674,139654889152609),(1675,1144037459044016224),(1678,117111478722729),(1680,959376683940782227),(1681,1135030259923492960),(1682,14295728309),(1685,8412679160296561352741),(1686,9298059812248247607377),(1688,990909025943101573),(1690,16711139430),(1691,1008926177124515936),(1696,1697917539571245097),(1698,93091014604860055328464916),(1699,1044931881915957381),(1700,103367622112502831381028934),(1702,8191322755910046236806),(1706,119687567288493311217205314),(1710,120960574890117),(1711,139104060448925),(1712,16980475965),(1718,140204644991078),(1719,13355778183),(1721,1148556455256752158),(1723,9187527981989809660036),(1724,76170739341910684661153820),(1737,1031448023216472260),(1741,9335083947120890716324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4be176824d1a19 0x18ba053c0a7143d 0x19245e14149821a 0x606289852503c6) (w 0x6164e88bc70585 0x1a2c0d2c1491065 0x29c47d84e30a5a 0x12cc68481a91332)) (q (w 0x1b12053c6d7118a 0x17b4065865f0c46 0xdc40c0871883c7 0x213c37c87eb0592) (w 0x20fc41a883d036a 0x13dc0c8868b161a 0x6640f188fb09c6 0x1c14452874f0c86))) (q (q (w 0xc2c198832f0646 0x342415b81a90ae6 0x29c36b88c50966 0x15e41ff8aca840f) (w 0x93627885130a4a 0x16641e5866f1a91 0x254c58681b51092 0x198c2f585e10c32)) (q (w 0x144c1ff8573049a 0x15e423086d70a4a 0x7fa126c1a909e2 0x2c344a98aaf03b2) (w 0xa346068b9508d2 0x14942bc8bc3049a 0x6a42b984f10a26 0x664452424d8dae)))) (q (q (q (w 0x1fac35c8529049a 0x20f43a389bd137e 0x1a2c41f88351066 0x287c47d84e309e6) (w 0x342446280a7040e 0x29e36b81a90966 0x4f427180a30309 0xcc4191830b0352)) (q (w 0x1c14053832f09ba 0x20cc4df883f0df2 0x220c23b86628147 0x6045e1819d0c92) (w 0x28c28985250d66 0xcc445287050352 0x1fac36b83230e9e 0xe8c30a40a3907a))) (q (q (w 0x11dc238888312a6 0x1acc5e186490cc6 0xc720c0c5130a4a 0x15dc0c082ad10fa) (w 0x20f437c8abb0146 0x2664296868b107e 0x29c09e84e311f6 0xc8c3a7830b0352)) (q (w 0x2a7a051c6d70e0a 0x2c3441f81b50df2 0x28c27b81910d16 0x23ec15b85730616) (w 0x1b5c053813d09c6 0xa3455740a38352 0xd5419c82f506ba 0x20fc3b8874703c2))))) (q (q (q (q (w 0x23ec4cc852d0d16 0x30341fa418189c6 0x26fc3f5824d033a 0x20f43a389bd0d72) (w 0x1a2c41f88351066 0x138c47d818109e6 0x317445281a9027a 0x60636b80a70146)) (q (w 0xb9425b875105e9 0x1dc453282ad03c2 0x14b4345883f1066 0x61627188fb1332) (w 0x1a445868a1312a5 0x2941468c0d172a 0x144c2928bc307ea 0x1a2c41f87470d72))) (q (q (w 0x604299818509e6 0x23ec27180a318ba 0x27c36b80a7027a 0x27e0b481a90ae6) (w 0x28e19184490921 0x12fc0a483a311cd 0x278a053c9bf021a 0x2e1c686416983c2)) (q (w 0x43425f4181821a 0x6161d18833137e 0xd0c0868ab713a9 0x14e40cc803c840f) (w 0x21f44f1875c807b 0x9362e782ad03c2 0x32f4136c17f11c1 0xdc42cb89bd106a)))) (q (q (q (w 0x12a434a85890c32 0xa4c63082fb0d6a 0x1d3c11f84490c8e 0xcac19783231216) (w 0x32f213ac67d0d3a 0x279413682ef034a 0x9d435b869d1156 0x30120d2c4b30ae6)) (q (w 0x2e540d2826d84ba 0x696259857304ea 0x19f40d2826d1215 0x12cc2b98275172a) (w 0x32f431a8d40834b 0x97419988a90da2 0x14ec45588bb1172 0x2e5433e81a50a66))) (q (q (w 0x6a4259857304ea 0x15cc10a41a5813e 0x6945d0891484db 0x33d20d2c6d7013e) (w 0x20fc4198771137e 0xdec37242758d16 0x8fc2b1808e8517 0xcac197832302fa)) (q (w 0x15e2047c34f0282 0x1e4c3688bed0a66 0x15bc3e283cf0c6a 0x29943f58597081a) (w 0x1dc43a389bd137e 0x20d4419883d036e 0x78465e88a7107e 0x16242e6802505de)))))) (q (q (q (q (q (w 0x5f40ce825d03ca 0x1bbc30c88410086 0x1ea414784f10a26 0x50404786b90d6e) (w 0x31a40018c3b0cfa 0xa9c1fa408f869e 0x13417a419d8656 0x23c48a819d0656)) (q (w 0x69436b809f0352 0x8cc11a8352809b 0x1345d08910811f 0x27e33b804d813e) (w 0x1120cec10d0669 0x30fc25441a585d6 0x81a0dbc6b51906 0x22a447381e58746))) (q (q (w 0x22c2147c1a511f6 0x21f4126875d014e 0x23c2053c1a5055a 0x22ec44d8991007a) (w 0x7944a3403d9a6a 0x1ada0f2c98f1172 0x29c0f2424d98da 0x34240d2803d051e)) (q (w 0x13ec12640a78966 0x1adc2c9876a849b 0x7941858355036a 0x69401e80a7051e) (w 0x93419c84b31a12 0x31a43468679004a 0x13b4124403d942e 0xf63468415007a)))) (q (q (q (w 0x1d1c37c8c071a89 0x6d417e80c5100a 0x29e0f082ad0ba2 0x2a743ab805f0dd1) (w 0x1c541a08245067a 0x29c554820f1812 0xf941e985d10912 0x6d401282ad03c2)) (q (w 0x1acc62583d880bf 0x4ac36380590e0a 0x404086879f1156 0x7840db8d0113c6) (w 0x285c2e085cf0746 0x242402681a9076e 0x238404f89150a72 0x1340d48415007a))) (q (q (w 0x1da443e403d813e 0x2b8a04fc2ad014e 0x1ada062c7c5100e 0x1b141108d4707e6) (w 0x1342ce803c8353 0xb94337866c807b 0x14945e141e595b6 0xf404a804c848b)) (q (w 0x2f0a01ec03d04da 0x288c0d3847d080a 0x1364c1851b0b0e 0x25dc4bc81bd112d) (w 0x2194483892311da 0x18ac051424990ce 0x9245ff851b0d72 0x28e026867d18d2))))) (q (q (q (q (w 0x8fc18d8c3d177d 0x2ffc28983231a6e 0x30ec6488c610d6e 0x1b74051804d0c46) (w 0x2512026c03d0d3a 0x28142f940a3899e 0xab445b82498582 0xcbc185835f09ba)) (q (w 0x922126c3230e9e 0x6d41264249855a 0x138c4768977049b 0x22da136c03d0d72) (w 0x53a147c6c70be6 0x15245278d4502ae 0xce43b582ad0492 0x1b1c1ad828f116e))) (q (q (w 0x25fc27181b512fe 0x93448388ed12ee 0x138c1368529112e 0x241c4bf88ed12ee) (w 0x13638b804d007a 0xe8c0318b5d0d15 0x11dc4a28879099e 0x1924331846108e2)) (q (w 0x318428985251a6e 0x1c143a7897908da 0x188c47683230322 0x25fc5ca890709c6) (w 0x1c143a78256829f 0x1c5c0a741578646 0x1f12026c03d009a 0x1d34026414f83c2)))) (q (q (q (w 0x9d2026c04d18b6 0x92608685490686 0x552126c6050b45 0x12ac38780f503ae) (w 0x8541178233054e 0x8be176824882ab 0x8bc267824d1289 0x5fc0f189830d2e)) (q (w 0xa9c11982390c92 0x241c29285131a6e 0x287a126c13d116e 0x93612682578e0a) (w 0x9320a0c34f0281 0x1340aa8215007a 0x34da0aac03d12fe 0x3184126c5130a4a))) (q (q (w 0xa9c456870484db 0x9b4149cb95051f 0xf40aa86230bf2 0xd3465c404d809a) (w 0x81e2a4820682ab 0x16fa026c7170099 0x552136cb290cde 0x6f44bc41558c9a)) (q (w 0x25433c88ed120e 0x219c43289230b3a 0x1a0c34e86df12ee 0x14a444b803d009a) (w 0x10520dbc1b7007a 0x31841268293012a 0xf402685f50c46 0xf60268a17036e))))))) (q (q (q (q (q (q (w 0x7840a78b691685 0x134217803c836f 0x53c6098cbc807b 0xc474867d12b6) (w 0x14ec0c2404d807a 0x256c265813d1166 0x343401e80030cfa 0x13412e89030bb2)) (q (w 0xc36b89650996 0x19f44ad4185807a 0xbee33b89608527 0x69440886f9013d) (w 0x1d344ad8903029e 0x23a44b089590cf2 0x1b1a17ec03d0006 0x2d0c459831d89da))) (q (q (w 0xe8c0a781e116d2 0xbec4b288e912b6 0xf40018959030a 0x255c0c289610cf2) (w 0xc01e894112b2 0x7640868d008667 0x1ac09e81a91166 0xbec4ad89650a72)) (q (w 0x180c26582a70cf2 0x255c0c289610666 0xf4001894112b2 0xb0438a813e830b) (w 0x6d41a082ad1422 0x161209fc0031236 0x240a0d4c4730aba 0x22cc09f82c18e9a)))) (q (q (q (w 0x1be43b888e90492 0x614548868b107e 0x24b402689650bb2 0x25044ac84b312c2) (w 0xf42026c03d0006 0x2fa4220870d0516 0x1f14206826f0c7a 0xa4c1d185890b36)) (q (w 0x20f44df8a651576 0x218c68687951066 0x97436e890310ca 0xc01e891b0d3a) (w 0x4fe2b986bf0bb2 0xc117806b1205 0x8bc09e88b2845f 0xc01e813f12ca))) (q (q (w 0x12cc496804d0bb2 0x25844a08959030a 0xbf2026c03d0006 0xc02689410d06) (w 0x136026859d007a 0x784419853313c5 0x240c32382f30da2 0x2e544ad832b0e0a)) (q (w 0x177c4b2831b0cfa 0x2504265804d0dae 0x13209ec003007a 0x23a409e89610b16) (w 0x4f6001803d12ae 0x279c15385f9146d 0x163434e86d712ca 0x4fc2c58960827f))))) (q (q (q (q (w 0x134001803d12ae 0x195421f413d827a 0x1aec2398156827f 0x4f43118c61172a) (w 0x13601e8003009a 0x4f63a381e10475 0x20fc4198a650582 0x176c4ae82ef197a)) (q (w 0x19f44ad88e912b2 0x1b5c4b2803d0006 0xc01e8957099a 0xc01e82fb030b) (w 0x8ee33c895a845f 0x14ac28284711961 0x186444986670662 0xf4c053805f051a))) (q (q (w 0x23a4026895d034a 0x240c11d803d0006 0x8bc4b28aeb0e9a 0xf244ac818512c2) (w 0x61601e8003009a 0x32442fb80c913b1 0x1a7436b896513ce 0x1052064c58d12ae)) (q (w 0xf44b08b950656 0x1340c280c90006 0x5fc064c03d0006 0x255c4b086d712ca) (w 0x1345048003007a 0x6f448140c98192 0x246c184874d1126 0x19f44ad895911d2)))) (q (q (q (w 0x219401e8003009a 0x1a7435f86dd10ce 0x256a0c2c0c90ae6 0x288c02f86bb0d26) (w 0x1344ae83091126 0x6144b280c91522 0xf400188e912b2 0xf601e80030582)) (q (w 0x1402fc29b0e09 0x13401e8005972a 0x182c04f403d8192 0x324044804c813f) (w 0x1334051403d807a 0x6d45ec813c809b 0x3262f583f88147 0x61605d82611899))) (q (q (w 0x31320decc8106a9 0x1c246cd422f8142 0x1ec1f5425d8a26 0xa4e083889e8517) (w 0xb064cc85d312a5 0xbee48585d31201 0x1712154c0e90551 0xb7e5328b0f05be)) (q (w 0xbf64bf84cb129d 0xcce6a286fd10f9 0x4400680130fe5 0x127a1b5c50f0a3e) (w 0x193c330439f9532 0xea6119840108f6 0x25421dbc1db17ed 0x26044b1898d111e)))))) (q (q (q (q (q (w 0xb0c54686b08797 0xf3e18b80df0a12 0x1d3a1e8c54915f1 0x1b1c37f83f3863e) (w 0x177412543f58ffa 0x1ac2125c3771582 0x142414d83f9957a 0xb44450830b0bc6)) (q (w 0x92c4c58bab0bc2 0x26544888671173e 0x7e419a83070482 0xd0c36a897f0d1e) (w 0x8044d384c7021a 0x21344de8a0b0916 0x2442125c3d10f8e 0x26540e485b30296))) (q (q (w 0x11cc34f8cc10a16 0x197c332835304c6 0xd7c1b085cb0606 0x92c47b82a701f2) (w 0x1bcc42f86cb0c6a 0xd0c2a483d10f8e 0x131c1e4848b1182 0x25fc34786bf0966)) (q (w 0x3e610089a70daa 0x80606f8c971455 0x92e0d9837914ad 0x16021ffc28116f9) (w 0x115c331440d8a1e 0x1d0c41d868a882b 0x4fe09f87608877 0x10c1b687531671)))) (q (q (q (w 0x10fe0088013001a 0x23ac4b885db12d1 0x30640018cb08883 0x3fc03f812c88df) (w 0x11e66408aa888ef 0x32248c1b51199 0x46c08a8477139e 0x143c291851f18ce)) (q (w 0x113c00883c488ef 0x20fc1a18af2896f 0xbcc1568a8503c2 0x2f0c071804309aa) (w 0xfdc13881bf001a 0x13b6080850f0a3e 0x69c2c3847d1961 0x1ad2279c5810a9e))) (q (q (w 0xd2c06f827f0852 0x135423e81be89eb 0xcc427a44f79a1a 0xddc5a444f58616) (w 0x210431184d50e36 0x1af41a381bf01c6 0x20f437c8abb09ea 0x11840d384f7107e)) (q (w 0xd1c09f8266868f 0x4fc23e88e4827f 0x153c0d385870cf6 0x5f209fc4f30b02) (w 0x153c09f826788fa 0x11dc2c38581034e 0x161c0be847f068f 0x11de2c0854f034e))))) (q (q (q (q (w 0x125c23b8225027d 0x19fc34084ec827f 0x11d42bd80111a9a 0x271223bc50f0a3e) (w 0xd2c0ef8103061a 0x6d40d78aa905c6 0x2b1c3b886f90366 0x37c1a18d0d107e)) (q (w 0x135445785df055a 0x34071827f1786 0xdac0df80110026 0xe9c2aa855707ee) (w 0x2a4433d80250b0a 0x143c291851f09e2 0x19ec23b834686d7 0x9c21fbc13f092e))) (q (q (w 0xfdc2c2836b0aaa 0x32cc1a3413f827e 0x4fc28d86bb0aaa 0x9c438b84f284e3) (w 0x4a09fcba7027e 0x3fc09083c51776 0x1c5c0b881e31762 0xffc11c823300d6)) (q (w 0xa541af82871516 0xd2a07fc8d5027e 0x20543b580df149e 0xbb44dd82ad05c6) (w 0x45452880151062 0x3fc093854b0202 0xc2c545806b0cf6 0xa541af833906c2)))) (q (q (q (w 0x33dc670406b827e 0x4fc14a83ff00d6 0x3fe2a7840c80d7 0x273c09f806b04ad) (w 0x12241a18aa880d7 0x2d240f088af02fa 0x2a4407185590e9a 0x31f46c9843f04fe)) (q (w 0x19fc5e183090112 0x4c008875306da 0x1ac5a88cd1001a 0x1b544d3406b81fe) (w 0x12a2090c03d01ff 0xc542a1413f8a32 0x8e601e890483c7 0x17d42d68cdb0b4d))) (q (q (w 0xec06383ac84af 0x10442a682e705c2 0x1dc40f082ef04d6 0x309c0a7403b8e8e) (w 0x9c6311851684d7 0x1a2a13fc4d30dc5 0xbb44e943478baa 0x1d74306876286d7)) (q (w 0x147425843ad855a 0xffe286858087ef 0x46453144118a9e 0x2962ae80a4887f) (w 0x11de07380f31051 0x12c603980691051 0x2f0a276c2ad1555 0x80223fc47508fe)))))))) (q (q (q (q (q (q (q (w 0x34741cc4201862e 0x7240e38ba5199a 0x24544b28a31012a 0x94c12f8606838f) (w 0x169425644f38466 0x71e0e389a889eb 0xb7227bc1e115c1 0x13d407a81d104a6)) (q (w 0x75415b868d0786 0xd425642dd856e 0xb7616e84fb81ea 0x14160f083a303c9) (w 0x49a16ec2dd1351 0xaa61c1812b0552 0xaa2285c0290259 0x96c5d642a989f6))) (q (q (w 0x26a228bc233046a 0x25940e382dd0b3a 0xb7634082c0838f 0x153c384813f1785) (w 0xac4122413f8aaa 0xe3436c89ab111a 0x2dd44ef424598e2 0x14a63de850d1786)) (q (w 0xc429482451305 0x25940e380cf18e2 0x143428c84b6848b 0x130c34085810b0a) (w 0x343426b8983027e 0xb745088a4f106a 0x34c0188b751462 0x254c0e381ad12ca)))) (q (q (q (w 0x2dd4093413f848a 0x259409f84ad006a 0x115c22d84c2827f 0xb761aa8998848b) (w 0x75222bc4fb16e9 0x12de4b2813f10a2 0x12dc01880290249 0x308a22bc96508ae)) (q (w 0xd45ba803519d2 0x4fc22b8a31006b 0x162427644b792ca 0xdc44c781ad1332) (w 0x4fc22b803501a6 0x1a0432084b712ca 0x12da01ac1c7027e 0xd601a81c705da))) (q (q (w 0x190225bc5891555 0xac45b744ed8d02 0xecc23d89831786 0x1f41f683f102ce) (w 0x71c22b80350c0a 0x146465a445792ca 0x13ec2088bc289f7 0x71c36c8983139e)) (q (w 0x2844518452992ca 0x20fc37c80d3035a 0x71c09f84ed0d16 0x2ddc256898309ae) (w 0x115c4a985291356 0x4fe4b281c7006a 0x115e1768ba51229 0x4fa276c6d91305))))) (q (q (q (q (w 0x71c4b2803508ae 0x4fe18783b6806b 0x177c4a9838d04ed 0x23ec27081f70a5a) (w 0x34c1648a3088af 0x1bc41044e1835a 0x14a62be88ff111e 0x14ae4c1803d16dd)) (q (w 0x47a29bc03119c1 0x724093854b184a 0xbb448a8a311a3a 0xd40e389650552) (w 0x270c64589d48a87 0x229418b8a9f0eba 0x348448a84ab0a3a 0x2bdc2a58217023e))) (q (q (w 0xf44d581ad025a 0x159e15488c512ea 0x14dc0e282a702e1 0x145e129851682e3) (w 0x75a2b3c567024d 0x1b410180f702e2 0x145c2b380e91042 0xd44b282a90a6e)) (q (w 0xf44d584ed0a86 0x5c60e3803512ea 0x71c01a852b12e9 0x11fc14c822e8407) (w 0x1464286807f1786 0x20844f681d30afa 0x96c2f183290052 0x28c4692812d0a96)))) (q (q (q (w 0x80c4b28171122a 0xd5c1c18352845f 0x14a44a942a9824e 0xaa21a9c68b099e) (w 0x8cc11a825304b6 0x94e28582b703a2 0x115c2708a4506a5 0x744452825f062e)) (q (w 0x94c01880f103aa 0x80c548822f056e 0x25d401e89ab02e2 0xd64b281c7006a) (w 0xe120b8c85d07b5 0x6d425b41c7882e 0x80e153822083ab 0xb92117c3b91671))) (q (q (w 0x285c4d4417982f2 0x94e26884d312a6 0xaa64fa84cb1449 0xd4e302807d14b9) (w 0x13a4238847b1785 0x263a1abc4a907d6 0xd5c1b8838d03aa 0x28c41dd82ad0986)) (q (w 0x864094882101a6 0x25945ba86811332 0x6d442e88cc86af 0x1f242be8915131e) (w 0x164037882101d2 0x1a044cc852d06ae 0xd4c47d82ef047a 0x135c266895312ea)))))) (q (q (q (q (q (w 0x259401a82a91352 0x1454255425384a6 0x10c40f08a688553 0xeb21a9c5d10b12) (w 0xab443e835306f6 0xd5e07883f686a7 0x25921bdc5591a99 0x10bc4d543838cee)) (q (w 0xe161c186771306 0xafc5b48b370981 0x23e40f085d71686 0xe8c08685491522) (w 0x3141df898c857f 0x254433c899703c2 0xae40378a9111f2 0x164074871d1036))) (q (q (w 0x10bc095812716f6 0xf0c4c643db892e 0xafc17189510912 0xd0c1568a9111f2) (w 0x45c461859d057f 0x19e41ed89970202 0x15cc1c2867b12e6 0x3a440d84970e3a)) (q (w 0x10bc07888a301ea 0x230c15f8912822f 0x13d408985fd05a6 0x228c1f3836d1846) (w 0x321c096854b0202 0x45c1ed84ad132e 0x1a344b98b1b0cf2 0x125c21783850cf6)))) (q (q (q (w 0x18b417441178ae6 0x18942fc8666857f 0x11cc286817c85d3 0x13ec0ac85850b02) (w 0x161c23e8b5882b3 0x1e84482417d8b02 0xefc33d89090d46 0x5f427881591206)) (q (w 0x21bc031846102e6 0x23842408901090e 0x167c48543858b3a 0xefc0a88b791212) (w 0x13c41c283a7120a 0x5640be88e11206 0x5420acc1730b3a 0x7e40f08b8504d6))) (q (q (w 0x19ec4828677122a 0xefc4848b791216 0x564455859d11c2 0x30242498cc682a3) (w 0xa1c11f4159856a 0x9ae3398ac082fb 0xe16591803d1225 0x5f2133c47304cd)) (q (w 0xc0c333866504c6 0x2b41ce843e82fb 0x197414d864e87b7 0x241c33b8afc87cf) (w 0x24440a8c38502a2 0xf9e1f3866687ef 0x137c363829b0c41 0x115e36c8912882f))))) (q (q (q (q (w 0x2e5223fc47b14e1 0x134e14d84b78e0a 0x2452270c62504ed 0x13d636b84ed8cfe) (w 0x241a285c06b0471 0x13d611c850b09ea 0x145e483845788ae 0xd7c181822b066d)) (q (w 0x23841538361191a 0x2c0c2ef82670a22 0x145c27a84271202 0x99a294c5170902) (w 0x145c29482678a1a 0x123c1db82e48a2f 0x99c48345298ce6 0x1b4c276426788ae))) (q (q (w 0x240a276c4f51226 0x13b4482800104ce 0x3102133c3f70a2e 0x1b5c48844ed97c6) (w 0x241a27ac69d070a 0x2b5a27ac4f50a16 0x19fc11c450b86e6 0xfda11cc4f5122a)) (q (w 0x99c2c043f788ae 0x3d456a42678b0a 0x13d607a8d3088af 0x9ea28bc1190255) (w 0xe212ac30304aa 0x5160a2827b8aa6 0x128424f841d06c9 0x1076245820086cb)))) (q (q (q (w 0x14ae4b0800312e1 0x102221cc43d0871 0x38a21ec0e901ea 0xfb229bc50d0a32) (w 0x150e1b7836d0bd6 0x9c21c3c38719e5 0x9de31182771262 0x159e286851911c9)) (q (w 0xbf2126c51b0499 0x154420642fd809a 0x29e17580a6881b 0xd0223fc5f708fd) (w 0x9540be434185d6 0x142e268850a82fb 0xd4a1c0c2ad0701 0x17440ea435385d6))) (q (q (w 0x15a6119869e83ab 0x27a282c5d70a09 0x1744051409f85d6 0x4f62e8813c8147) (w 0x1392125c0e10495 0xbac1ba44e5832e 0xda61b4852886eb 0x2fc05c827d0155)) (q (w 0x25442e989968157 0x265c2e6898c8173 0x9f60448a90817f 0x15a42f182ed1605) (w 0xd7c1b0817d08e6 0x172c13e8699054e 0x264115427d9522 0xbb417d4529838a))))))) (q (q (q (q (q (q (w 0x11f4294823f0ad2 0xd840be830308e6 0x2a442e582a706be 0x2a442e5831904fa) (w 0x12cc548808904fa 0xf7a13ec001092e 0x80a18cc6130c22 0x7340e48cc30196)) (q (w 0x189421c81048197 0x5160a2857e839b 0x284403281fd1811 0x1f0c3b887150df2) (w 0x9ec63e4065855a 0xc1c461838918a2 0xc489827d0992 0x161c17b881a83fb))) (q (q (w 0x23fc42c88a318a2 0x122c000806501be 0x942d8858d0902 0x230c4cf808911f2) (w 0x244c13e84c9060e 0x512032c6d30006 0xed417b8145839a 0x21646c988a31036)) (q (w 0x244c24080df11fe 0x13c40a241cd9186 0x7f403281cd093e 0x1b4c48983071186) (w 0x9f4264848b0006 0x49a032c0890902 0x15c2089c0e70226 0x7fc63e8a2309d2)))) (q (q (q (w 0x44c461832503b2 0xc25988591036 0x1afc13e84c90916 0x5161c484e08227) (w 0x42e584070225 0x2f0a032c6d300ca 0x19404486930cfa 0x13a45114065828a)) (q (w 0x196032811398fa 0x51600080890a59 0x1b4c47c85d5132d 0x19400180010112) (w 0x31f20a2c065028a 0x23e20a2c1450aa2 0x1944cb85d50112 0x14c20e6c0030002))) (q (q (w 0x189430041fd8802 0x156c07142038712 0x31f410180890a5a 0x172c25985d50da6) (w 0x51403284810002 0x156c4cc427b839a 0x31f410186d30086 0x1940a281cd04f6)) (q (w 0x120400085cb0966 0x404483fc80cb 0x176c47c414580ca 0x22427341cd931a) (w 0x1b4c04481cc8407 0x19400080030406 0x11f404c4065828a 0x189c11581c50cce))))) (q (q (q (q (w 0x19f43b08699053e 0xa9c17440998b96 0x80e021814588fa 0x42e98145037d) (w 0x1d8434c820300ca 0x154433e80650002 0x6ac50842038ab6 0x10c2e981be8357)) (q (w 0x80c22486d0837f 0x403284970132 0x22442e9889a8457 0xbde275858284f7) (w 0x14440d580df04f5 0x194417b8c9309e2 0x72c17d83970b4e 0x132424581ad0392))) (q (q (w 0x6fc34c87610b96 0x125c33e822b0c8a 0x6fe00080650406 0xac32980090445) (w 0x6fc2d685a9072e 0x19f434c87610b96 0x191c0328001092e 0x51434c41bf8456)) (q (w 0x433e8761037e 0x177c47c414580ca 0x1b4c4e541bf92a2 0x5140018001160a) (w 0x14a411f41cb80ca 0xc0c239847d0ad2 0xa9c1b0835f02fa 0x1b4c4a985df11f6)))) (q (q (q (w 0x424b84b30b96 0x80e0e58065028a 0x1bfc0be847d0a51 0xc1c46180fd06be) (w 0x6fc06582a71226 0x125c0e582031356 0x42e584c90006 0x32e13e8065028a)) (q (w 0x72e16086d30171 0xc03281450196 0x2f7c10540658002 0x45408d882e8197) (w 0x80e26a868a828b 0xeb400d80191555 0x7841f28a9f041e 0x660da8589055a))) (q (q (w 0x172c4a4830b128e 0x1a345bc86c7077e 0x2402105c8e71522 0x2242105c20b07ea) (w 0x2eac537869b093a 0x170c1d586ed0dd2 0x1ebc5b48baf0566 0x1db431b8639137a)) (q (w 0x15245c28b450ed6 0x5644588343021a 0x122c4a8868f0416 0x25042e585890006) (w 0x28e4346894703c2 0xefc54888e7012a 0x1a0c48b894b0b3a 0x19e44a4867712a6)))))) (q (q (q (q (q (w 0x12c1bd41599202 0x82e08c843f0256 0x71e1ec81c707ad 0xffa111c5630ce9) (w 0x109c2c2422b8aa6 0x167447c423f8b02 0x122c26385a084f7 0xbde33c899684fb)) (q (w 0xbee263848b066a 0xc1e23e84730071 0x18c1df87a11319 0x2544230827b1102) (w 0x37c2a082c2864b 0x1b34489830b055a 0x1a342e583250e92 0x25cc13d81f912a2))) (q (q (w 0x258c5ad88a30cf6 0x154c2c084f10456 0x265a183c481060e 0xf0c617898d0a6a) (w 0xc9633b89ab04f6 0x3294543810118cd 0x7dc48980df064a 0x14cc33d897304f6)) (q (w 0x228c28c896309e2 0x154c2ae80390a42 0xfd418385870b0a 0x2ca42f48996864b) (w 0x37c4eb87b9137e 0x148445184f10a66 0x1a344b989630916 0x146433d8ca512a2)))) (q (q (q (w 0x16142a9855d0072 0xe121bdc3070b0e 0xdee192837b0e92 0x30bc03d8c530735) (w 0xc94280837b0786 0x19ec18385850b0e 0x13a40fe8570860f 0xbea0fec5850b0e)) (q (w 0x25cc46182d90686 0x19dc4d5827b0cf6 0x254408b8963060e 0x2da41c04117942e) (w 0xbee24a816684f7 0x2542183c1e10b29 0x1944d34325942e 0x343c4d3437b822e))) (q (q (w 0xb621c2c37b1302 0xd2c172830b01fa 0x2fa07ec2ed055a 0x206c11481ef0392) (w 0x244c07980e70572 0x34c2e581d901fa 0x39c0d5891281fb 0x351c110881b035a)) (q (w 0x1dc437c80fd030e 0x228c27f827f0f86 0x2604262848b02ba 0x269c00085cb06f6) (w 0x3f615380d3070a 0x6ae07980e71035 0x7d40ae8a811589 0x249c05982a700a2))))) (q (q (q (q (w 0x19f405c80bf00fa 0x49c4d38001070a 0x17546b640fd81fa 0x41c280fd11f2) (w 0x9fe33c80fd934e 0x9fc4cb85d70649 0xeb21c2c8f901fa 0x6c1b2437f86fe)) (q (w 0x1d0c3e08c09041e 0x1d743b187651386 0x8c0f08a57058a 0x26aa1b2c48b055a) (w 0x136c29c83978cee 0xdec4c084c50916 0x3f21d5c1e101fa 0xcf44e243b5864a))) (q (q (w 0x267c1aa86771356 0x6cc0da81af055a 0x35544d641af9272 0x1dbc50586f30a16) (w 0xa4c1da81af0ed6 0x24e44cf83ab020e 0x260426282ad0046 0x3f40d9848b06f6)) (q (w 0x6be48981a511f2 0x34c02c8ae90755 0x293c3a182c5041e 0x7841c2876b0eda) (w 0x244c15681a511f2 0x1f843b143ab835e 0xed606982f9153e 0xde41b982bb13c5)))) (q (q (q (w 0xd9400d83808577 0x29943a182bb041e 0x295c162875d0ec6 0xb9408082d9076a) (w 0xe1449c899f0756 0x69401188f903c2 0x26042628913055a 0x6e0d7848b06f6)) (q (w 0x364282806706c9 0x6bc00d81071812 0xdec4c084c503c2 0xab40d2838511f2) (w 0x6e07e82f71226 0x35e2011c27f132d 0x2b620d7c4f109fe 0x2f9a13fc0d301de))) (q (q (w 0x167c19242bb80ee 0xdec4c0898d035e 0x6c07e88f90046 0x17ec2038c1a835f) (w 0x4040d7801b01fa 0xf643a48d2c85ef 0x9fc192c12300b2 0xe8c4f1879f0f72)) (q (w 0x40416c82f712a2 0xdec4c084c50916 0x23e401181e1070a 0xc944a842f78036) (w 0x230c1a18396864b 0x73c16a4325864a 0x2c1c46185f50382 0xcd416b8325072e))))))))) (q (q (q (q (q (q (q (q (w 0x125c4a886f50746 0x23e40f083850916 0x1e8c0d7801b01fa 0x8c17b89b70f96) (w 0x9fc1bd8981098a 0x6c07e848b0786 0x26dc3e38a0b035e 0xdec4c084c505ee)) (q (w 0x8c29c813a8047 0x6e1bd89810036 0x4b2011c0fd0b3a 0x8c4b18d210572) (w 0x3f601189631a3a 0x269a09dcd131301 0x17ac1e341af812a 0x11d405080ba8383))) (q (q (w 0xbc09d850d0e12 0x1fc4f680eb0532 0x3f44658b3f1036 0x34941938b2b0a96) (w 0xbe096802312c6 0x1f2462f854b1035 0x28401781ae8143 0xbe07e802312c6)) (q (w 0xbb454f86fd1421 0x1cc034881a8143 0x206c01880ce80d3 0x15f415d83ed077a) (w 0x8c4b1838d0d82 0x6fc47c85d5132e 0x25ca039c5cb039a 0x17544cb80730d02)))) (q (q (q (w 0x45440d407391f2 0x14344f640bb8236 0x25cc5d5802e81d7 0x49c09684570176) (w 0x32a415c402f81ee 0x258c0118973025a 0x19ec4d340fd805e 0x123424780c28277)) (q (w 0x2ec15c812a8187 0x25cc07e80f301ce 0x3f601789630046 0x30e25280c3093d) (w 0x1194365844507b1 0x127c06183430cd6 0x282c42b8abb1186 0x20f429985591102))) (q (q (w 0x1a406988351066 0x49c3458059008e 0x344c4c08a910256 0x1cc4cf895109aa) (w 0xdc00789ab01fa 0x258c01189730236 0x46c2e341af805e 0xec40f089b2837f)) (q (w 0x1c6c1ec837706f2 0x7363d587330f32 0x111c05881530305 0x65c53083d9039a) (w 0xd0c451850709f2 0x11c46180ef0a66 0x1c9c3838abb024e 0x20fc41e843f0e8e))))) (q (q (q (q (w 0xbbc36b868b1302 0x164034804b1102 0x6bc26a84f10256 0x24e44cf81bf12a2) (w 0x3f403988f9056e 0x46c01b800f1356 0xbc4b1802312e6 0x26340d88d0a80d3)) (q (w 0xad4159820d076e 0x26f417182e70ce2 0x80c41f88350ee2 0xd0c15d801712a2) (w 0x4b465481010176 0xbbc1fa81271186 0x8c4b98939133e 0x1cc47c802f12c6))) (q (q (w 0x1a40d589ab01fa 0x8c4b9813b0dce 0xe6a00bc02f12c6 0x2bc133402f8bee) (w 0x2d40e8406989f6 0x4141c488ff0752 0xfdc48340af8bee 0xa9c2f68bf28163)) (q (w 0x1a603480b0816b 0x194482855704cd 0x54448880691206 0x1240fa40698162) (w 0x17e40e282210452 0x11f41744049853e 0x8e451089148163 0x1a60a8891100d2)))) (q (q (q (w 0x268205dc1190249 0x10ac04840fd88b2 0xa14048c0b7017a 0x2f62f1832704aa) (w 0x24611982990121 0x39c25880bd1889 0x2f638980ef01e6 0x4961ad83f306bd)) (q (w 0x25c437386d312e9 0x4ee1fd80170b3a 0x76c3b887470195 0x2d443148c188197) (w 0x1b4c644897482a3 0x546628815112e6 0x161c0d3847d1831 0x60e2ad8b3282a7))) (q (q (w 0x25cc60c86d312ea 0x54e0a9851b0a32 0x25d4369840512e5 0x54c2868c851926) (w 0x6ae257892d12ce 0x7520d7c11302a5 0x12ac1b8896901a6 0x6c628982b118c2)) (q (w 0x25a20e6c1570d6d 0x73430c8623014e 0xab40d88c1908e2 0x1a433e88eb12d6) (w 0x25cc1fd817f1876 0x259c36b86d912ea 0x6be0d58689035e 0x270c37b817905c1)))))) (q (q (q (q (q (w 0xab41a5875d0eca 0x1a406f831703c2 0x25cc4b588950dce 0x306428f867d0a42) (w 0x13c40898c7d0ab6 0x5e604488eb1446 0x5b423585eb12d5 0x1a41a1800512d2)) (q (w 0x100422a897307f6 0x5e44ba85710da6 0x224089848111d6 0x2554344868518fa) (w 0x6bc4d88151116a 0x103460c40898356 0x2ffc2c381a70852 0x9ac4b441518a36))) (q (q (w 0xd6c19c831b05c2 0x147c60c81550e0a 0x78454884f10a1e 0x25aa0aac17f11d6) (w 0x31844b4416d8cfa 0x282c4de83e302aa 0xd1c41f88350ee2 0x23ac548806912aa)) (q (w 0x250c0bf83fb0e2e 0xec31e415582da 0x2ebc60f87510ade 0x20d441989bd14ca) (w 0x2a440f08347107e 0x5fc2c4891f11d6 0x544002895512d2 0x5b435f81550792)))) (q (q (q (w 0x250c06e84b68077 0x17542e9896911d6 0x1e540b6803b0b9a 0x1afc04486dd10c6) (w 0x1a201dc69d0ae6 0x29fc54840dd8dce 0x5562a8858082a3 0x5e665a8ae71832)) (q (w 0x2a441a38c0b0e35 0xc5c46d41ab91d6 0x1a468682ed01be 0x22541bb81ab026a) (w 0x19f4288895512d6 0x306443b85d90a1a 0x11cc21384871286 0x30620d5c4610902))) (q (q (w 0x146428681af9942 0x5860b085308363 0x5820e6c0df1945 0x73444a85210a22) (w 0x20fc37c81b112aa 0x25ac03485cd1a1a 0x25cc0d580b5026a 0x148428881ae816b)) (q (w 0x37c563868a82c3 0x6ac2788161112a 0x6c44aa41619522 0x11040d58d2b02c2) (w 0x25cc4b48179016a 0x37434180890076 0x41402b847e816b 0x88c4358c1880af))))) (q (q (q (q (w 0x1ba20b0c1410abe 0x40c0848a9d0be2 0x58445a833b067e 0x7340f18101112a) (w 0x1dc437c835505ca 0x25b41a381e1107e 0x1a415682ed123e 0xd1a0b0c16d0dce)) (q (w 0xce433e896b037a 0x1b9c03482ed02c2 0xd34024844882c3 0x584475867d14fe) (w 0x58628681548093 0x2d4024895502a6 0xee044803b12e6 0x2f32024c5e300d1))) (q (q (w 0x2d61a684490e0a 0x25520a9c4791a19 0x366c2748c3d0e12 0x6b4368866301be) (w 0x2a7c1a58647112a 0x2e5418587050662 0x25a431184d318c2 0x1be44de8a650146)) (q (w 0x343441f88351066 0x175417783fb00d2 0x2d4475867d12d6 0x259c36c897302fe) (w 0x318201dc0890076 0x2c41478c190a1e 0xc8c3a786230bf2 0x37c38b89548147)))) (q (q (q (w 0x3044a140b1912a 0x25a42e685d912d6 0xc8c3a787050146 0x6440028b908147) (w 0x1a2c051844111d6 0x2c41a58a4f106a 0xadc341830b0662 0x7840a940a385da)) (q (w 0x9dc19c85df12d6 0x28bc63b835d1286 0xbb431184d3000a 0x288c4a140058146) (w 0x2124634895506ee 0x2c42918d5f0c32 0x20d437c89bd1a8a 0x25a42208cbd107e))) (q (q (w 0xbb434188eb000a 0x160518a1f055a 0x14051c3fb00d1 0x1b5c369896712e6) (w 0x16044803b12ea 0x128a01dc32b00d1 0x1b644b140899416 0x1b5401140b1807a)) (q (w 0x82400c40b58006 0x5b61e980c1851a 0x3020acc1f902b2 0x30647383d3034a) (w 0x2d7c4a886d51289 0x25240ac80c100d2 0x180c47385cb16f2 0x27d434685f5128e))))))) (q (q (q (q (q (q (w 0x8c4b140c1942e 0xdfc0ea415992e6 0x127a0bcc2ad1a8a 0x19ec4aa417f89fa) (w 0x1a9406587b08323 0xeb4086887d0f06 0x11ac30e80e105ca 0x1744053817900ce)) (q (w 0x122c0da81e10b12 0x12c0b341ab855a 0x12e240849518a6 0x197a0d7c28103e9) (w 0x6aa0d8c66703d2 0x1f405941ab834a 0x6f615182be8167 0x1dc0b381c1003d))) (q (q (w 0x7e1c584010012 0x59e2c284e90b0d 0x7064ba806512c9 0x73644a80651125) (w 0x73e60c80651961 0x76e4b5806512b5 0x199a0f4c6d312a5 0x8362f0862309a6)) (q (w 0xa6c3a78621171d 0x13f428188928447 0x8e601e80048467 0x259a12ac0270811) (w 0x45c4c04267807a 0x9de24082fa84d7 0x8c24584c502fd 0x6d4555417f8006)))) (q (q (q (w 0xe9425f427f855a 0x1c54199410f821e 0x943b886f90196 0x4fa140c1b5055a) (w 0x2f2209fc025062a 0x42c389428f8232 0x38409f410b8e52 0xb4403440d981b2)) (q (w 0xa6628684a8827f 0x8a13ec0df04f9 0x22a214fc0031626 0x23ec0228207082e) (w 0x2de447883a30cee 0x2eac0344207898e 0xd42103c2070563 0xca403442b5871e))) (q (q (w 0x276427985a88573 0x6e215dcb790bea 0x31d20dcc8ed0cee 0x6e60dc88f9007a) (w 0x8ac27d81a901c5 0x34c57f41a99152 0x2c6c0348c23062e 0x69c28e8889012a)) (q (w 0x3041a183c9008a 0x19ec475867711f6 0x10bc47c83bf0352 0x1c0c25441a98372) (w 0x6a429b85871906 0x6e41df80c10792 0x22245b88b288353 0x131c10385490916))))) (q (q (q (q (w 0x2de447880030036 0x2cd4365401b86ee 0x23ec00d8c74840f 0x23a41df88ef0cee) (w 0x82a00dc0c10352 0x9f447582bf939e 0xab416187650f82 0x1b1c18583c9008a)) (q (w 0x1a420b888901be 0x23bc00d88a907ea 0x6a447481b9077e 0x254034401b8182) (w 0x25633f88ea808b 0x6c47b82db007a 0x46409341a991f6 0x9f63a78bc48373))) (q (q (w 0x16142c3855b0a6d 0x42e085806885a3 0x11cc29b815501c5 0x6a447684fb05a2) (w 0x19404a40e391f6 0x6c47b80e311d2 0x25647d81a911da 0xd6a071c3b3051d)) (q (w 0x25202fc35f00be 0x1b4c04a41a98dae 0xb5600d88f685a3 0x23dc04a806b18d5) (w 0x23e401e88eb0036 0x6e00d88f705a2 0xb5400d81a911d9 0x25607780688037)))) (q (q (q (w 0x1a2077c5e70599 0xb3c03441a98386 0xb3616980688387 0x1a2167c31f00d1) (w 0x3dc03442d1864e 0x39e073806881ef 0xcda079c0f300d1 0x72403442d3856e)) (q (w 0x74615b81d08393 0x1a20ebc2b703ad 0x1ff403442cb8596 0xb5e5d2806885ab) (w 0x1a216dcb9f00d1 0xadc54042e98e26 0xbee406806885ef 0x1a218dc7c900d1))) (q (q (w 0x32dc034431f8e92 0xc9e60a8068864b 0x1a2194c9ed00d1 0x32a40344215842a) (w 0xcce1a480688657 0x2ec219bcd2100d1 0x34740344349856e 0x4d609a806886a3)) (q (w 0x1a2196c32d00d1 0xadc209435d875e 0xdee497806886cb 0x95a1bfc3f500d1) (w 0xadc0664257856e 0xe164368068819b 0x1a218cc2b70631 0xadc05740eb81d6)))))) (q (q (q (q (q (w 0x5e00b8068815f 0x1a2092c12500d1 0x2f4034438b88ee 0x4ee09d8068817b) (w 0xaea059c0b300d1 0x3bc03442b7856e 0x3be11d896080d3 0x25c44d480f9129d)) (q (w 0x8ee1568cd481f3 0x1204511802f07dd 0xcec19f8a6e805f 0x1c37687110222) (w 0x44619e8498800f 0x189433384250b55 0x784614856e8577 0x51e2758146872f))) (q (q (w 0xe6e06f831715fd 0x1761db805d0dd9 0xe96274842711c9 0xea65fa8a8f1005) (w 0xeec4ef8bbb0021 0x3a4254836d0236 0xeae25587bd1aba 0x1434009811513bd)) (q (w 0x9521d7c3ab0a32 0x95625383eb008e 0xecc12a89e10811 0xebc1d58555011a) (w 0x19fc68142558902 0x19ec12a85670072 0xeac28d850d0a32 0x95624083a68073)))) (q (q (q (w 0x299417086711779 0xe9e41f88330ee2 0xb921d5c59d12c1 0x26021d7c2ad05da) (w 0xc011415b82b6 0xe742de8c388047 0xe9e0f083a68763 0x299419c82a50159)) (q (w 0x2282152c833074e 0x4844d441cd839a 0x293c505839e8767 0xda40bd8aa8873f) (w 0x94400e8131076e 0x1bdc06f816502be 0x76247823b0eca 0x5d60ba817705c5))) (q (q (w 0x5de0ef810905c9 0x94404386e90e01 0x65c0ba816302ee 0x129400e837906e6) (w 0x804335848f0d62 0x142406f839f0ed6 0x1d943e086f7055a 0x7611d86f910aa)) (q (w 0x10042058531034d 0xe24312816a810f 0xc5c1a2897282c7 0x1dac52782c30616) (w 0xf5447581e105ca 0x5ae1568b7912d6 0x25a40bc859d11d5 0x5ae5bc896b02d6))))) (q (q (q (q (w 0x5ac0bac59d0349 0x3d41c5889512aa 0x40431980d301da 0x3b60048b7b025a) (w 0x255469583771199 0x2de44b584ad059a 0xac014802700b2 0x250c03a8a9111d6)) (q (w 0x3b41df896900ee 0x20243398088804f 0xc02015c56f072e 0x2c8427282b30dee) (w 0x13640158637166a 0x127460c82650c36 0x21dc18580490752 0x70c1bb850908fa))) (q (q (w 0x21c0fe80d3017a 0x22d40e9833912aa 0x23ac5488045070a 0x4ec1bf82d5024a) (w 0x1a3c15880c1112a 0x247c4b6835d12e6 0x25ac4b48589004e 0x1afc34685cb16f2)) (q (w 0x23ac548816c804f 0x2de44b580270b3a 0x25c434685cb12d2 0x25c41df8971144e) (w 0xae4008290804f 0x259a044c59d12e1 0xada05ec0270daa 0xd5424489690c46)))) (q (q (q (w 0x23ac5bc896b0146 0xe02076c9710112 0xab46a284310042 0x19dc05e89748043) (w 0xce402f40bd92e2 0x25cc33b80ed0277 0xd5205ec971017a 0x84419c873d1386)) (q (w 0x21dc190806306b6 0x175c14682ab0e9e 0x57466740ed83c2 0xac40d280ed1516) (w 0x259c5bc896b0182 0x25c404488eb004e 0x14013c0bd112a 0x9bc13981528113))) (q (q (w 0x3c406740bd85da 0x5ae01e897081db 0x2f2a0b6c03d004d 0x1bc1b741778bca) (w 0x95a0bdc3f107d2 0xdbc52883ed00fa 0x8f41c682d70afa 0x35bc1f641a78bee)) (q (w 0xe342fb81a700de 0xfb402a8926834f 0x77e1c6806f0bee 0x1cc4d582a5068d) (w 0x1b5c36c84cd132e 0x138c1ce80050036 0x1d744e183ae80e7 0x22dc0f0834b021a)))))))) (q (q (q (q (q (q (w 0xc5c369898313f2 0x23b41e58979112e 0x13c0ef807312ce 0x13ac28983bb00a6) (w 0x440bb83ed09d2 0x125c1e4858d00de 0x109c06780d301da 0x5ec238848118e2)) (q (w 0x69c2be823d0bee 0xd92027c38d05ae 0x103c1f6852f00fa 0x109c240804f06de) (w 0x31c411e85f702f6 0xe342be82d701da 0x345468b8980809f 0x1ce2248a3c80df))) (q (q (w 0x2842067c6f90475 0x25c2076cd0d148a 0x8e20bbc94f18aa 0x1ac0b6417b80d6) (w 0x1c5c29541a782f6 0x9402e8a6e83bf 0x7f619d89d480bb 0xddc2e7802b0f7d)) (q (w 0x4640c7402b98f6 0x95e1d68a9e84a3 0x9be1a8804f06f5 0x3dc139cb0b1845) (w 0x51c192426f84de 0x4fc1b682b9059e 0x3dc0dc82d70652 0xace07b854a8523)))) (q (q (q (w 0xacc148839504dd 0x25fa137c08905ae 0x19ec4bf42918da6 0x8a6114801a8567) (w 0xb3215bc0f30259 0xade07982b70052 0x258216ac6d31149 0xc064b282d78da6)) (q (w 0x2082190c6d3002d 0x294406e83258da6 0x19ec035832b002e 0xcae06e89828653) (w 0xbec1a2c0170da6 0xadc194882f01ce 0xadc19482b30112 0xe9c10142b38112))) (q (q (w 0x25da15bc5d305de 0x17644bc801b00d2 0xd12034c5d30bbe 0x19ec4bf835b0076) (w 0x83c283836685f7 0x6b406185a10942 0x25ec09f81c301a6 0x282c41f874709aa)) (q (w 0x225a061c203106a 0x31c33980c30562 0x20fc3b882e705c2 0x78415b82030742) (w 0xdc50f801b05de 0x25fc19c81bf128a 0x1a044bc40378cf6 0x251403480370187))))) (q (q (q (q (w 0xbec33d897f037e 0x22413782b312ae 0x5c2248d16806f 0xbec01b803b05a2) (w 0xde044867b12fe 0x1cd42c38433177d 0x1a041f340698092 0xf3425140c78b96)) (q (w 0x19c43398bbd05b6 0x282c4e18a6505c2 0x784109873f0e7a 0x1a040e18995035a) (w 0x254450850901a6 0x161c1468433018e 0x26a41a1873506c2 0x19ec4b0894f1182))) (q (q (w 0x1a4548801b00b2 0x153c2ab85550022 0x4ac03680470ab2 0x6fc00b854b0236) (w 0x1a044cc40c780d6 0x135421d854d0387 0x164369896512a6 0x2e42101c06d0036)) (q (w 0xd8414682030d02 0x440348a910036 0x11c2a785570aaa 0x5c08d812b00da) (w 0xdc063806b037e 0xde044826f0566 0x28c00b40478db2 0x5a023c04700d3)))) (q (q (q (w 0x1b5403440a38db2 0x22433d89a900d3 0x2ef201bc047006e 0x46c5284047984e) (w 0x37401b40c7822a 0x126c0d48072806f 0xdc05189570002 0x28e36c895680e7)) (q (w 0x7020d4cb6712fd 0x2582101c4b30da6 0x80e259820301f2 0x84e4bb80b5131d) (w 0x260a137c3351331 0x21c2b842918522 0x47c18d80dd0563 0xae401d80370966))) (q (q (w 0x49c1bf811318fa 0xace57b854b027e 0x4b416680291aed 0xa609f82d10d1a) (w 0xade01a83271435 0x333438484750309 0x3ac19381d3095a 0xb5c15b40eb8666)) (q (w 0x61601d801705a2 0x6140e9c06501f1 0xa84174828501d6 0xdc25980490216) (w 0x4fc16782d10572 0xd7a075c0290566 0x3ac46782ab0312 0x3744b240eb824e)))))) (q (q (q (q (w 0xec00b82d70217 0x1fa0c2c029027e 0x1fe09684570a96 0x61403280dd01f1) (w 0x1fc01b84b30052 0xa61bf82b301d6 0x47403fc4b303a5 0x3ae01b82cf05a2)) (q (w 0x3e6346821b0599 0x1bfc08f83370601 0x47616884b3042e 0x80a024ccc10091) (w 0xdc259811f066e 0xd7c26e803b002e 0x49c08e8049043a 0xb4401b854b025a))) (q (q (w 0x3e4075803b002e 0x4d409f82b30052 0x11a450640298052 0x65c43c4049937e) (w 0x3ae0cd88b7112e 0x255c10a80450521 0x1b5436c89a881f3 0x47e03c812c823b)) (q (w 0x47c57d80450239 0x4fc01d801701f2 0x30207cc0dd0052 0x1b644d48b7904de) (w 0x260c12988c5021a 0x106419a411d8916 0x2de450b80c112f2 0x22dc08686d312fe)))) (q (q (q (w 0x47c00d811d0daa 0x5c155835f0672 0x374014813f0076 0xc7c01b80f90916) (w 0xb3c168818a81f3 0x1b6468b411d827e 0xa406e803b002e 0x13c4a2411f827e)) (q (w 0x47c0d4413592ae 0xa409f803b002e 0x854022411f81ba 0x231402481ea808b) (w 0x8cc36a89651106 0x1262598d090996 0xcd4109832d0035 0x131c1a1810d0342))) (q (w 0x22dc4bc85090916 0x1244c1889712ae 0x2de40608a17008a 0x3e408e80eb023e) (w 0x5c15c803701ba 0xa6014813f0076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,14362288214),(3,2150148363623434661911389267869700),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16912449588),(12,314468205850280745918559330345),(13,1376296),(14,1393940869254970563464071082352667924032118813),(15,1013427577661497477),(16,7261984144513478249273217358667817),(17,8322211925),(18,67),(19,14362280022),(20,1212468),(21,255046177048816334215395442708),(23,123708548628616),(26,139649050722388),(27,704564),(28,123709488275657),(29,16980090932),(30,2072663),(31,761165517469425716),(32,309521886043736398337828888605),(33,1035947774888738918),(35,11474343244840013709353),(37,70126184053354924594503879),(38,1008916275814670423),(39,15369674953),(43,732929721824188411184914178086),(46,3300654586387551407578738984549286053322833924),(47,2072766),(50,123703179010133),(51,11474338740140002156585),(52,8523620404),(53,16980386007),(55,139654889996409),(57,5172638439628012604010469243428916),(63,76775940144009390456496213),(67,1135030815384264860),(68,1753174),(69,17114202284),(70,122060220784775),(71,139650795937950),(72,57732664949665607428669572),(73,389300641935207681905832873525591345864708),(74,10537312308),(75,389300641935232441916208542080267184160785),(76,77077322990138862961893481),(77,16980418653),(78,544992185599828041),(79,9334516427588150665257),(80,6247281771453190981323753208913926),(81,1008922873153134676),(82,1013423726283423879),(83,486445391383273513),(85,62871743390167550533894278),(86,13208364209916567142441),(87,76775276079250882472517685),(88,954829647966298196),(89,125907571646516),(90,69825498636373),(91,860283745827127432),(92,9298194951023394496617),(93,118208171507848),(94,4464612022576860274735),(95,9298194966416557285481),(96,2039880),(97,123159731552352),(98,2089338279360887753965761592606728),(99,1117010915222388856),(100,127007486189744),(101,130870057148280009826574372),(102,851272699623800885),(103,15975263206789905555485),(107,1116980128896811128),(108,309517049491786097645614063637),(110,2089012),(113,118211393167519),(115,10000425012),(118,4464580488581026709524),(119,116556286443604),(121,10000310324),(123,14295408692),(125,999917328669073543),(126,126457260597391),(127,1135043454063018081),(130,125907840344228),(133,116556688949300),(135,12617996333166656823303),(136,51510160965148391766219091156899348486),(137,15101288649),(139,138555177050236),(144,1116962534630105175),(146,1556532),(151,36573843362474464247193631),(154,1031447466413293640),(155,77078171598925696362324088),(156,217903744076398368217641590791),(157,2072639),(158,1072164276793168497290917617705),(160,17114456223),(162,1008924524165496928),(163,995397782834741403),(164,1022569605757963434225043841055),(165,1878068121400131637),(167,13208332683068834390057),(168,15101050937),(169,36573843362460719949193254),(170,140202833838299),(171,1139540462057152701),(172,138552828133500),(173,1008909678946320480),(174,17114202269),(176,140202833830101),(177,15369609417),(179,15101288656),(180,1022569908321500267456127115305),(181,139104865665144),(182,16980295800),(183,11363649245956555579433),(184,812153046531808607900533334024),(186,16710574133),(187,6937198167393267421107041015103510),(188,31133566480216348787286036),(189,16980385913),(190,127557309030589),(191,1531277205459083284),(192,299612925046756257342188593183),(193,17114603727),(195,1044931881915957383),(200,136903425441876),(206,255042247670922662602304987167),(207,139103590490308),(208,31133566511758590756855830),(209,140203236507807),(210,11274756149),(211,2072801),(213,27916343804610343597502412598452592681),(215,126456656355462),(216,76775497453693314379677870),(219,314467903544975822719409266719),(220,14429708436),(221,1387190606967046197),(222,127557107785901),(223,14430052487),(224,9371959417022582866041),(225,139652406165606),(227,54504919585414888494128210767748595716),(228,125905424130100),(229,9372081023007809544297),(230,9150598488138068492316),(231,68010121097625910757654649),(232,774711505958502453),(234,255046175978743030759926603796),(235,1026915284114505781),(237,8486515701484524347494),(238,905332389907341448),(239,1139547060267827320),(241,93091900048575593386975273),(242,2109625641027444592700574256119830),(244,1144024264904482888),(246,93091014604860055328366597),(248,1071986468653228208),(252,15099961385),(254,11437373171306854785055),(255,127007486189734),(256,309511609325692409056575504413),(258,9408956494009484279928),(259,519972560624336073418192845337930704044076),(260,1441853),(261,1013428127484412063),(262,139103724937424),(268,118211795378312),(273,990889235472162964),(274,15101296785),(276,1044931881580167208),(277,123709756711071),(278,9150598493085333971064),(279,1040455223410761924),(280,37480611392548597035008028),(281,954848891298914397),(283,14295302277),(284,16980295801),(285,11363577188362517651485),(286,14295834757),(287,15101313229),(288,38386641791581349761925151),(290,131406069620886),(291,136904834859108),(292,38387859353253059605495839),(293,1785062519713698290919470186962949),(294,1139532216055480416),(296,999917327528222874),(297,139646433239129),(298,123709488177311),(299,255046175683595125579969757188),(302,76473007694823683738017956),(307,139103255052384),(309,138555176222816),(310,7261949422343466637973225424478281),(312,139103724937380),(313,125358621393044),(314,299612925046756257341651746838),(315,1044958822098591880),(317,128459289270472276380557316),(318,140200350531743),(319,257522057164172480577295163412),(320,8782545833105299738314643756883997),(325,936859236700815505),(327,118211393142943),(329,1787976885251268612),(331,8265145769249046364316),(332,123709756711108),(335,12544177830024219697172),(338,933483866832999959601661542441),(340,120410818715796),(343,487301963811353665401371977905545115148292),(344,5152356029117629702423297261813916),(346,574473699359210129509103747205),(349,1044961021390094500),(351,123709488169119),(352,9371981927318366920809),(357,103914923008052),(361,9298010295745312423989),(362,1144000075648671772),(364,1134993975838171159),(366,93701123002020393180897321),(367,1022571721747150195846537592895),(377,13872496527367905648681),(378,1144053406190518372),(379,1135011021691519029),(380,1302589),(382,1117015866312695895),(383,5030587289350263811487800436637816),(387,33249260523575838719213609),(388,139103322054813),(392,314468205850222213968555532350),(396,229255355711541),(398,2072735),(400,138546988916788),(402,9371603588666186768505),(405,123153758814260),(416,1396185707030372393),(419,13872496535615249514537),(420,954848892909838389),(421,1387175209710559252),(425,31133566426180850310094889),(426,1396172513494868009),(427,123709353918621),(430,16980582452),(433,80273342496835),(434,76473118411307574614851637),(437,1396182409099517974),(438,108311694327940),(439,109411205955716),(442,51509734987502575367690101888523583492),(446,15975150614599996571668),(447,1302580),(448,108209781791927237704228868),(449,136903425769556),(451,1044952225297277064),(460,1026932878649892996),(461,309511307094147433406734262301),(463,1032469801304868081667202785300),(466,9150589484786903531640),(467,113945095885355379990134825),(469,116559574925396),(471,1396182408495415318),(472,767589927672524290240012599352),(473,1144050652847808599),(475,262463237744544753136515039236),(479,2040037),(480,9408979024645091754056),(482,1035941177416278150),(487,309521886043722871594081992733),(488,12618144951404470018079),(489,4685936921012739637289),(493,886433078138501684234828963881),(497,107598198429891477224464425),(498,10957937993567776972841),(499,9372008966515297222862),(508,940906369503238031822543355964),(513,112709740839044),(514,139102919499976),(516,113809252466820),(519,120406322233476),(520,123709756727509),(522,1062963875161890992),(523,1302685),(524,1008916273667170389),(525,1139547057784029284),(526,309511609399492896150295822365),(529,16979984551),(539,13208364209916567396390),(542,117111881113734),(543,123709488152735),(545,9371648620261259255829),(548,17114325164),(549,1116979577060253719),(550,13490184327),(553,12617875615),(555,14295310469),(559,136354945024120),(561,129757942767783),(563,9150287688079015387221),(565,257522661737839316826541432873),(566,8486511172590022500448),(567,9335034403677772824780),(575,125907840344240),(577,93089354384378223936118804),(580,11474338740137854574621),(584,31133566403655155121987592),(617,16980418737),(621,232759326963785808307466584086),(623,11812462749),(625,92367097372725),(630,886458763716739102561846837255),(634,120960574365829),(635,11437445227251423846422),(637,15101239501),(642,255042247670882120859004510230),(651,14429708424),(661,1139547059529613432),(666,38387195256953955630260244),(671,954878033323925636),(673,8523301065852391047300),(674,32039670540121858879045636),(675,4575283464424686755886),(691,9150598491986426708088),(698,108202661339683947062591529),(718,2039977),(719,31133566511758590756855849),(732,584377824689800799288105926788),(767,9372067513853228646472),(772,9150634525732254580777),(779,117108055801989),(783,11437553330685112393759),(784,12685000861),(798,1648386740299874350),(800,9371981942711529709673),(811,1873563972419649592),(813,954875284611965065),(820,103064763508823717417779238),(843,8486529217774857560160),(844,1035953272043544681),(845,119688268305299409180672066),(854,12752224431),(855,9298230997419579539660),(867,1540255),(868,9335169515514951745656),(880,1751936540138848260),(885,124824616379946375282081811),(886,1823994134176776196),(889,3514711),(891,3514653),(892,3547445),(898,16980091054),(900,1031444175731146949),(902,1540282755513507859),(903,1008923424519667808),(906,11437373169657184591879),(911,3547421),(912,3383583),(914,3514655),(916,17114300561),(929,3481897),(931,3547433),(935,1523889),(936,13208413748962578186278),(939,3910970979345934680080),(944,1035937876733272169),(952,3547447),(957,77078319204407881946759340),(979,13208413752811003355174),(980,140200350310545),(990,123709353992393),(992,3514709),(1004,11363757331797856657444),(1017,80273342496875),(1019,1026900988382969956),(1020,900800198816596040),(1031,14295474326),(1034,954843394345042004),(1037,1134987379439861884),(1040,1143994578694602878),(1044,963850593599782998),(1045,1148545462221480112),(1046,1035908187637710950),(1047,1008886589873487968),(1062,3416445),(1067,3383679),(1068,127008694149255),(1077,123709957972125),(1080,129757943029936),(1111,711649014467035166),(1127,15101313169),(1138,1117012568181407864),(1171,13490266278),(1174,963886881912594521),(1240,1008923978503233625),(1246,3416421),(1247,3383639),(1249,3383607),(1250,28318010464902690997973752921244127099424610500612),(1255,15101255887),(1258,11437373172956122226719),(1259,12544200349122673844244),(1262,140202833797321),(1273,1866130252360779871084523250941964),(1276,1148505326489878670),(1279,15101239453),(1280,1860053722890649650),(1282,2548021),(1283,4464391318154217029652),(1285,3416405),(1287,139103792046276),(1288,1387175209240657940),(1291,2040009),(1294,959379434061930644),(1297,15101296841),(1301,102763306749625409194074141),(1302,1116974629257904180),(1313,17114202271),(1317,1044947826982305928),(1319,3416373),(1320,1116972980930379896),(1326,127554691563656),(1327,139102985756733),(1330,3383655),(1335,1819512527466643500),(1337,140202833739935),(1338,1144019321397502110),(1339,14429520007),(1343,1556649),(1347,28413151358217949831938068),(1349,16979984541),(1352,15100870713),(1353,10537205893),(1354,110510986133639),(1358,1783483730447679532),(1359,1387141674337476644),(1364,1396149973103845414),(1367,732891939054749636707565772838),(1368,102762273731957281459183645),(1373,3514697),(1377,38386973855493776128655380),(1383,886458763938104537795170598950),(1390,13909115278344526905380),(1391,114358941221000),(1394,232760535926521445025317101590),(1407,26296424243130092059090964),(1414,1144039664711049316),(1420,140200484135007),(1421,1745029),(1428,103366958029716727928602697),(1438,31133234447846165530722324),(1445,123709018448029),(1446,15101173917),(1453,123709958086813),(1456,123709756727453),(1457,123709353959581),(1459,1144050653183541345),(1460,3481959),(1467,139103322153156),(1468,2040039),(1476,855787295844065437),(1480,1035937873579024425),(1482,16980418748),(1484,1135023662853726292),(1485,1135017065783959624),(1499,140204376522854),(1502,13208337187768711561257),(1506,140200350449823),(1520,255046176679795868403822280726),(1534,140203236507838),(1537,108312969494662),(1539,89464347826474012186419205),(1544,9298167939327207899284),(1545,3088743),(1552,1117012568382709880),(1553,1026937826451816580),(1555,2941239),(1561,70126110207819738898301060),(1574,62871669684270893469147278),(1584,16980418780),(1588,16980287645),(1593,124523196739434889154707464),(1596,1062977070509400240),(1597,102762421346446116274118676),(1598,15101313225),(1601,14765695109),(1604,140202833682591),(1629,140202833731774),(1630,1693419987123503145),(1631,140202833797328),(1636,302086991293749620346058063892),(1640,123709488226505),(1646,139104060407965),(1660,14295793811),(1662,9371954918371362455710),(1670,1693419987324829749),(1681,1135030259923492960),(1686,9298059812248247607377),(1691,1008926177124515936),(1698,93091014604860055328464916),(1702,8191322755910046236806),(1712,16980475965),(1718,140204644991078),(1721,1148556455256752158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11663e81130561 0x702024c1a70641 0x126259804901ba 0x3ae01b802901ee) (w 0x3e607b83831459 0x142400d859f131d 0x22942ce83bf0182 0x3e401180951352)) (q (w 0x37401b802901d6 0x2cf408688b881f3 0x674442411d8b3e 0x122c263811d0a12) (w 0x22cc0db8958823b 0xefc19c801b023a 0xe8c1bf81250b3a 0xdc1ae81170182))) (q (q (w 0xa407b809501a6 0x11403f411781f2 0x45c2958a2d06fe 0x3dc04a80370966) (w 0x3e435f80eb0052 0x25fc06e8b66808b 0x8c02283c90182 0x175400040eb806e)) (q (w 0x3e600d803701d6 0x2c651680b112ad 0x3dc01b80c101f2 0x3e61e480450052) (w 0x11407b80b1006d 0x2c61e480290182 0xfc03986d30c81 0x2c4011800301d6)))) (q (q (q (w 0xdc3028a5d0596 0x1142d8802901ee 0xfe07c80b300fa 0x3dc022806912ad) (w 0xa407b810b0052 0x8c1198ac280d3 0x15241bf88b680e7 0xa7c3dc89bf1652)) (q (w 0x2540698073112e 0x1064245802901ee 0xe8c022803f00d2 0xcaa039c0370182) (w 0xdfc46240b1808a 0x26fc594853b01ba 0x1cc058817f0f72 0x1064245802901a6))) (q (q (w 0x11401b803f00d2 0xb0400040738182 0x72452e40b19352 0x172c34c876100da) (w 0xdc4a787f90002 0x16c401480e701e6 0x2ce0398069007e 0x16c405a80dd0161)) (q (w 0x1cc01b803f00d2 0xfc04e897e807f 0x11403480730166 0x1b644bc403f806e) (w 0xdc0328023007e 0x1a633e806e808b 0x11401b80650006 0x116036801a8007))))) (q (q (q (q (w 0x26a2036c6d9105d 0xc01b812101ba 0x1cc42c897e80e7 0xa407380f314a2) (w 0x1ce01f8003132a 0xdc1bf80dd00fd 0x2d422f407380e6 0xc4ca807312fe)) (q (w 0xda001c037007e 0x3dc00180ef0092 0x5c051803f0052 0xfc01b80ef007a) (w 0xe001802901ee 0xdfc45d4049942e 0x26fc33b899907a2 0x1244a4829f0f72))) (q (q (w 0x226c07b895b01a6 0xa404a800316f2 0x1412001c037007e 0xa6156801b034a) (w 0xab424581750401 0x6ac00d40378006 0x2de44cc859d0bfe 0x1674014403f9346)) (q (w 0x229420b88c5021a 0x1a3401f84c7006e 0x19dc5bc80031332 0xb140888354806f) (w 0x1cf452783191386 0x34c02c82110e7e 0x40408381270256 0x172c01281e10052)))) (q (q (q (w 0x69424581390d1a 0xfe00d8003055a 0xc44334869b13ad 0x49c1af80d30672) (w 0xfc0808293051a 0xfe0f080290746 0x2de4012889b113a 0x1a342e58201006e)) (q (w 0x694156801b0496 0x126001848b0b3a 0x105c45d88bd007d 0x2de4012824b0092) (w 0x694120801b0916 0xdc00182ad0b3a 0xde060868d0b96 0xde01b84c70181))) (q (q (w 0x9a00ec3170039 0x1a0c01b803f8cf6 0x3845328380806f 0xf8c29a83e50ff6) (w 0xdc011803e8093 0xbe416c40378d06 0x6c014898d06a6 0xe8c265859d0bea)) (q (w 0x9ac3468a1712a2 0x9c5bc8003132e 0x5b2014c6830cf6 0xa601486830cf6) (w 0x1ce34180370755 0x1d1c065875700b9 0x41c0308063061e 0x2f8406283531022)))))) (q (q (q (q (q (w 0x173c15683a3029e 0x29c30e81b503c2 0x18601b819080bb 0x6c04ac1a500b9) (w 0x2574014800300e6 0x184060868301de 0xefc4ac4061806e 0xa201bc03700c2)) (q (w 0x270c30f40618daa 0x3514052875d1176 0x33e40698043105a 0xe6461183570532) (w 0x3041e484fb1636 0x9c2ce801b05d6 0x91c2fa86830cf6 0x2de401b82ad0d1a))) (q (q (w 0x1b544bc40738006 0x1ce0148b7900e6 0x1a342fa80f104e5 0xd4c3fb409d806e) (w 0x8ac05280108147 0xd4c4bb40a589f6 0x22e41a18afe8163 0x34c05180a50032)) (q (w 0x2c6c1cc8c2319f2 0xc05884fb1522 0x6c1e4809d00c2 0x1a342fa85cb0b3a) (w 0xdc33d80270746 0xde06080730d06 0xc5c44c889d0129 0x6c01385f5006e)))) (q (q (q (w 0x167404e867b0d1a 0xf2401486830006 0x2ef2013c0730182 0x1744c740378cde) (w 0x1a3400d81a50bea 0xa400180c10b3a 0x2de401389991346 0x9e341803f0cee)) (q (w 0x42014c6270cc5 0x2aba01fc5250a26 0xcec19f87430a8e 0x281c34e841f0ec6) (w 0x3c429781d51a8a 0xab425684a901a6 0x29c0da85cd05da 0xfb4302801b03c2))) (q (q (w 0xdb41b78403081e 0x1fdc4578543105a 0x13c01c821914ee 0x77202ec5170006) (w 0x6a030c36d06de 0x1a44bc407394fe 0x25634e83a300d3 0x260c5fe82a512f1)) (q (w 0x7ec0a983390222 0x41c370878b038e 0x25425c84bd0a66 0x25ec01281b3036a) (w 0x2aec41989bf0bbe 0x20fc3b88715107a 0xbb415684cf05e6 0x14146038292813b))))) (q (q (q (q (w 0x2a74034802503c2 0x25ec50880cb0fb2 0x78c3a385df0d3a 0x133c179883f0df2) (w 0x260a034c2ed055a 0x54c08880a38cfa 0x2ef40e3897903f6 0x124c37080950f16)) (q (w 0x6cc0da809d0cde 0x299455d871500d2 0x20fc419883d0ee2 0x94267800105e6) (w 0x177c17682ad12f6 0x2044067813480d3 0x6c00c80ad12ee 0xbb44c18945124e))) (q (q (w 0x318412e85b8812b 0x6c05882bb0c46 0xf140048187019a 0xec18580950792) (w 0xcc444b83230e9e 0x25e432482830c6a 0xee1ce87050c86 0x174c23689271289)) (q (w 0x190c4bc82830076 0x158469b403b8e0a 0x8ac04740958aca 0x283a04ec50d02aa) (w 0x1f403040a58bf2 0x3846b0825680c3 0x10c05381790c32 0x102401e88290d02)))) (q (q (q (w 0x1fdc0da8403081e 0x94a021c4e30036 0x34c07686d70cfe 0x20545bb84ad105e) (w 0xf441481b50086 0x6c3fb85db06da 0x2b6242828a8087 0x20fc37c82090585)) (q (w 0x1fe426b85d91a1a 0x1fdc0218061054e 0xbb440d81a7105e 0xc156802714a2) (w 0x135c076404381a6 0xd943fc81ad0b96 0x2940cf86230b5e 0x294425680d30086))) (q (q (w 0x69c4178003004e 0x6a021c81b06da 0x19fc41040618c0a 0x10c23786d7014b) (w 0x1024201881b081e 0x2c40d3882e8163 0x19ec47240b19036 0x103c021846f0162)) (q (w 0x10e20484031036 0x3ea058c6d70241 0x11441d240b38aca 0x2562ac8094816b) (w 0x1ab2060c2eb02dd 0xbac18340c5869a 0x33e1758178819b 0x5a206ec2eb08d5))))))) (q (q (q (q (q (q (w 0xbac13f40e18bae 0x246142809081cf 0x4f2075c39b0045 0x174400c40ef85d6) (w 0x8617580208033 0x1a079c1b306e9 0xa7400d4007804a 0x3e614a801a81ef)) (q (w 0x6a07dc2a70035 0x17b400d41078bf2 0x1e603c801a8217 0x6a03ec07d0035) (w 0x1c400d407580ea 0x4460f7801a80e3 0x6a08bc1c50035 0x87c00d411d8442))) (q (q (w 0x6e113801a823f 0x742090c1f703e5 0x1b64021412583ee 0x10c36980a4826b) (w 0x4e633d8a50814b 0x16b42d3825f0249 0x2960528138827b 0x18409cc07d07d9)) (q (w 0x53e08385ac827f 0xb4a0aac0fb02b9 0xd841af81698606 0x3ec036816d86ae) (w 0x1a741b6814f022e 0xce409741178086 0x22bc1a78324829f 0x53e02184cf029e)))) (q (q (q (w 0x20a421f867f011d 0x3ec0b6835f029e 0x1fe42ec8135105e 0x45c3fb836f027e) (w 0x45e021869d06da 0x10c192867f1051 0x1fdc02787f8829f 0xaba0b6c5db0bbe)) (q (w 0xb2416184830366 0x54256831701a6 0x299409a882f06ae 0x20fc41983a30df2) (w 0x133c2f0868b105a 0xd8c02787f9027a 0xbc4021836d0fe6 0x4f60a7811702da))) (q (q (w 0x133c3458281107d 0x45c0b682f10fe6 0x5409e87f7029e 0xeba0b6c36d06ae) (w 0x22bc416810d03c2 0x1b4c4108a730cfa 0x10c0b687f90902 0x1b44e18117029e)) (q (w 0xc5c54f406d8086 0x1b644178357002a 0x1fdc0da806d0eba 0xdb408b82f1027a) (w 0x20a200ac0030086 0x4d44178065014a 0xdaa00ac015102a 0x9c52840438686))))) (q (q (q (q (w 0x304c3d34015802a 0xad2036c98d0d16 0x1841f740a58012 0x41c333411780fa) (w 0x4d623e862501f6 0x8da09ec2ed0005 0x11453b414f80ea 0x5be074801482db)) (q (w 0x1ba021c1010085 0x5142618cfd18c2 0x45c09f84710722 0x225a0bac1730d7e) (w 0x56c18583310476 0x1dac527806f0da6 0xbb41a1817506aa 0x163434089790d7e))) (q (q (w 0x34da0adc04f12ae 0x5d60788a1d0552 0x5e6078807d0259 0x1aac1d78a050181) (w 0x22dc05381e1021a 0x5e433e89790282 0x26044b3804f12ee 0x5d60ba867f04ce)) (q (w 0x19fc4d841798006 0x259a0bcc17902ff 0x1360bc804d0cfe 0x1340bcc02712fd) (w 0xb9425a8bbc809b 0x6160f089c314ca 0x19dc33f82fd12cd 0x6143ae41878792)))) (q (q (q (w 0x17442c482ad0182 0x13c4bb82f1030b 0x251433e897912ce 0x225c4c08317030e) (w 0x9c4bf8267009a 0x5e40bf80030cfe 0xef408885c8809b 0x5e603a86168223)) (q (w 0x10dc1768c271551 0xd6432f83390c6a 0x75c0ec825b04be 0x1a5c052801b0452) (w 0x19f407d806112f2 0xbf4027807d12ee 0x13400189671362 0x13633f802712fe))) (q (q (w 0x4820bfc3950959 0x1494037412184f2 0x159404a87090952 0x9c4bf804d0ac2) (w 0x626022812a830f 0x12aa0c5c07d0255 0x1340a28d4d19fa 0x93403741918e1e)) (q (w 0x255c026819109ea 0x9c4bf894509aa 0x135422b89568323 0x51a0cdc02712fe) (w 0x308c0688b95060a 0x20bc40784ab1822 0x644205819b028a 0x13544ab870f0372)))))) (q (q (q (q (q (w 0x346013897f128a 0x13544ab870f0259 0x2514068802712fe 0x93c031875681a3) (w 0xf4c05383e5041e 0x4b60f081b50032 0x61c26180fd0325 0xce419e812d12ee)) (q (w 0x260c4bd834106aa 0x46c00182ed009a 0x34434089790ba6 0x25fc4a284d512ae) (w 0x3182096c8b7004e 0x844bb806f007e 0x293c4de874316d2 0x624096876b0eda))) (q (q (w 0xc02688b70166 0x34434089790236 0x25fc4a284d512ae 0xfc35a40b3804e) (w 0x116c0f8403f811a 0x188c269803f0ada 0x844bb806f080a 0x293c4de874316d2)) (q (w 0x5b41aa876b0eda 0x25e405981730686 0x13544ab80d10d02 0xc0268983128a) (w 0x6fc01fc02712fe 0x2ce05d88b6811b 0xd0c06e80fb0451 0x255c4bb86970166)))) (q (q (q (w 0xe3c1c880331806 0x260c005807707da 0x9c4bf8003009a 0x1a044bc808d007e) (w 0x1f402e8c328017 0x25dc3698981013e 0x1344c1834302b6 0xfc013897f0006)) (q (w 0xce005868112f2 0x1644bb83710921 0x11ec525816307d2 0xcc45b818b012a) (w 0xbb400581450986 0xfc013897f0006 0x255a005c68112f2 0xce069870f0a6a))) (q (q (w 0x281c3b68c0704f5 0xcc059834306aa 0x6d41f2820f00b2 0x1842fb81e112ee) (w 0xbb402689830b96 0xfc013897f0006 0x1de3408979011a 0x1d42023c04706a9)) (q (w 0x6c0ec82e1184e 0x17342c4804701f6 0x25600182ad05da 0xe4429f803b0cb9) (w 0x1bc0cf8b950c46 0x13404a8977009e 0x25e401f802712fe 0x1dc005839d0d02))))) (q (q (q (q (w 0x1bc0cf8976812b 0xf842ea80470b12 0xc026809500fa 0x25e401f802712fe) (w 0x1dc005839d0d02 0x134c01d865e808f 0x2c0378b950c46 0x9c4bf804d00ee)) (q (w 0x83c02c80b28017 0x25dc0da83e50066 0x62c2ea81e10016 0x11c1a188b70232) (w 0xfc046868112f2 0xc026898305da 0x1ba005c02712fe 0x9c4bf800b04ce))) (q (q (w 0x99c691400b809a 0xce013897f0966 0x1a1c1be403f8146 0x1a44a240478f86) (w 0x255c0108977009e 0x1be43a385d50002 0x299441a89bd107e 0xc17883471066)) (q (w 0x260401f89790016 0x9c4bf84b304ce 0xb7c58c84be809b 0xcc4c182e30672) (w 0x20fc3b882ad027a 0x25fc6868833137e 0xe8c001800b004e 0x290a034c03f12f2)))) (q (q (q (w 0x37c023407781f6 0x225c0d68a2b062e 0x255c0ae82290916 0x172c34b804f01f6) (w 0x25fc13389810016 0xcc4c184b3004e 0x13403e803f0006 0xc5c0d68adc808f)) (q (w 0x8a409e82ad1a1a 0x5d407d8061112e 0x1f4023800112ae 0x99c4c0800b128a) (w 0x260c013897f0966 0x602680030066 0x1dc45b810d00d1 0x174c02680331306))) (q (q (w 0x25fc01f89790002 0xce4b38001804e 0xfe311867f00dd 0x1401f86810d2d) (w 0x3ec2e586670002 0x19f4106806e8003 0x17542ed897912ee 0x11e1dc8138807f)) (q (w 0xca000c03f0001 0xec09c40338cfe 0x1a5c3118b950cbe 0x1ada01dc0fb0b96) (w 0xfe32886430e0a 0x1bc13380470075 0x1ba01dc5cb0066 0x25e44bb867d033e)))))))) (q (q (q (q (q (q (q (w 0xee01d85d50bb6 0x11e037868104cd 0x318427481450985 0x99c02386970722) (w 0x11c423d8d3700de 0xcc000803b07ba 0x188c01f865e8003 0x19f4037803b841a)) (q (w 0x176407d897912ee 0x44a285df0ba6 0x113c20a40018b96 0x11e07d8a8a807f) (w 0x99c02380210185 0x26f441f86f90e8e 0x25dc4198a65106a 0x2c0008d0d172a))) (q (q (w 0x16c3ab40218006 0x3541db8aaf041e 0x32c189830d0142 0x1d1c06081b51a8a) (w 0x13615686f903da 0x13402dc0fb06c1 0x2e544bb8021112e 0x248c09e8d0d107e)) (q (w 0xc000800b12f6 0x22dc02184c28043 0xfc0ab828f08a2 0x255c25586b3049a) (w 0x1be41a5823b01a6 0x4f4686883f0ee2 0x225c14d867f1306 0x8418583310e0a)))) (q (q (q (w 0x400582670006 0x6cc60380ec8003 0x7841aa81e3000e 0x1d1c3b882ed055a) (w 0x424686883f0df2 0xcc03740078206 0x19fc00240018002 0x3ba010c03d0017)) (q (w 0xce41f883314ca 0x125c01ec67f02b1 0x8400086d90087 0x224149881e80d3) (w 0x2f4222867f0c7a 0x76403683af0ea2 0x1be453281ed0036 0x343441f88330ee2))) (q (q (w 0x1c449c82ad05da 0x26342e680fb00c2 0x13340b6800480db 0x1b40ae88a280e3) (w 0x18fc088406d81f6 0x1b400b407780c2 0x1b60278077132e 0x5c1d1853b0301)) (q (w 0x25442e9816d0112 0x3ec6b9896300da 0x35b436c86d700e2 0xcc00b406d8db2) (w 0x38200bc99f197a 0x20cc038c2a50a66 0xe8c17780031a1a 0x5c4c6804f12a2))))) (q (q (q (q (w 0x258c33f8089099a 0x265c03685d50db2 0x8436c80690cfa 0xe8c03840698002) (w 0x13c4c6406d9066 0xd1c036801712a2 0x35b417884cd0baa 0x8404489630006)) (q (w 0x10c33f80010db2 0x5e00080210db2 0x10e05f804f0171 0x16a036c2f70189) (w 0xe8c005405b802e 0x343441e8abb07b2 0x265c02c80791a5a 0x2e36c895109ae))) (q (q (w 0x18400581f5023d 0x57403685cb0216 0x10c005407181f6 0x8a432f807d0c7e) (w 0x3ec36c826300e2 0x1ca005c0fb0116 0xc005825b0892 0x8402d8069002e)) (q (w 0x1b64010803d0002 0xcbc1b0400b8002 0x31ec18582f4802f 0x343441a8a0b073e) (w 0xbb412982c112a6 0x188c23181b08043 0x8a40d680ed0c82 0x84030807d0036)))) (q (q (q (w 0xc129844309fe 0x8602388a501f6 0xf603e823d00b9 0x7640bc8101075d) (w 0x10e10c811f002a 0x220c074846902e1 0x16403a8079002a 0x20f43b88abb0086)) (q (w 0xb044a98d0d107e 0xd44b2816d007a 0x94c07d86810042 0x13441f40218006) (w 0xf617885db197a 0xb040f0813b02a5 0x263c138804f1332 0x259463488a5007a))) (q (q (w 0xbc44d1893d006a 0x8ec45240438006 0x1be45ca830b0662 0x70a026c00305e2) (w 0x20fc0268b0d0066 0x10c00189a31a1a 0x94c03782390042 0xce00086d70016)) (q (w 0x26644c784d30075 0xcc2e585d50bb6 0x2c03782390042 0x2b3a000c0010dae) (w 0x299441f877103c2 0x4c00a400b9066 0x2006c00d0022 0xec4005401182f6)))))) (q (q (q (q (q (w 0x20fc3b88343074e 0x19409788b28017 0x19fc0008005125a 0xce4224834f0132) (w 0x22ca009c00100e6 0x1414152810d0abe 0x1a2c15689410746 0x140ed892d00ca)) (q (w 0x4c0fc8b910cfe 0xa430440138002 0x8623986450cca 0x32009c0130005) (w 0xc0c169809d0306 0x5741b0835f09f6 0x4019c0fb0006 0x3201dc0130022))) (q (q (w 0x32ec021c4fb02c2 0x10a026c0010026 0x13422482a30042 0xec00980010d06) (w 0x13ec00640138cfa 0x4c00881ca8043 0x265c00588c28077 0x74462400b9356)) (q (w 0x1b4c4d18965114a 0x1a2c01280110016 0x4400581e9003b 0x944009803b0d16) (w 0x562005c00102a2 0x4400081c10da6 0x445cc8964809b 0x445cd895280b3)))) (q (q (q (w 0x13ac005405b8026 0x160411f800d16b6 0x13540268001139e 0x3ec02d801300b2) (w 0xd0c1aa400b86be 0x1764d589971186 0x13da034c3170475 0x268c4cc88c5000e)) (q (w 0x20fc3b8805d0da6 0x156403981f905e6 0xec00880010016 0x16426a804d0966) (w 0xb4a003c05b0026 0xc0c006808f16b6 0xd844e7823f057e 0x4c02680110002))) (q (q (w 0x1be003800b81f6 0x10fc08c80fd0319 0x345ad84eb003a 0xec4e78581047e) (w 0x4c02c84d5009a 0x403781f900b6 0xc0c29082d2803b 0x4407d83610b0e)) (q (w 0x11f40038559011e 0x742aa854f001a 0x1be0008013009a 0x1dc402e86d305b9) (w 0x156403782f3107e 0x13540038339003a 0x44000804d00b2 0x82003c01300b6))))) (q (q (q (q (w 0x3200ec5550a9e 0x13ec2c084730a1a 0x6ec093406f8b0a 0x9d441f81010df2) (w 0x2038c2ed1a1a 0x9b203bc00700de 0x26ac4cb83550d86 0xe8c01b8b288113)) (q (w 0x299404486d31332 0x20fc4198771137e 0x4c00884cf1a1a 0x1201bc03b00b6) (w 0x40398037003a 0x1ce03b8533000e 0x3ec1b0830b00e1 0x7400284cf006e))) (q (q (w 0x1dc29980730672 0xec02d8001000e 0x104401040078006 0x153c005401d939e) (w 0xd7c0be847d001a 0x408580fb06c2 0x2e009804d000e 0x4c0268681000d)) (q (w 0x2744ff82d28043 0xc0c0be8473001a 0x42c07d836106be 0x400884fb000e) (w 0x8ac2ae800c806f 0xec12488c28077 0x133c01b81f90bbe 0x1bc00e84fb000a)))) (q (q (q (w 0x16c00889ab0042 0x32010c0010026 0xde4e78b61169a 0xc5c284839f0cad) (w 0x177c01b88a50886 0x273c26a800b03f2 0x4c02d804d00b2 0x2e01086d30002)) (q (w 0xd8408e8a7506bd 0x13ec01d810b01f6 0x27fc452407180de 0x1c3419f80f30142) (w 0x268c09781fd021e 0x1be43b885df03f2 0xbcc41989bf107e 0xec4628071099e))) (q (q (w 0x13ec01a8533000a 0x2c24b806f003a 0x401280210da6 0xc003805b0026) (w 0x1840258116800f 0x27742408c7d0cfa 0x2562005c001000e 0x1db4244874300ae)) (q (w 0x43429083af039a 0x22cc0e781e10baa 0x3224089855b03b6 0x1a0c5118c7d0cfa) (w 0x1c4ee800500ca 0x2e000800b03f2 0x4e63e855b0085 0x2e00580070002))))))) (q (q (q (q (q (q (w 0x59c2c384330019 0x116c006402199a2 0x1343de8c7d02ce 0x3ec3328c790042) (w 0x1c000848100c2 0x265c033898c806b 0x33c4cc404380ba 0x10c3698443131e)) (q (w 0x10b411783e70bee 0x59c2c3800d0a42 0x16412a8cd10042 0x40088481009a) (w 0x860058035000e 0x1744cb84891319 0x61401e40439146 0x268c4c78999062e))) (q (q (w 0x17ac02186d305aa 0xec006845b0d5e 0x2d8c027800502ce 0x8401c87bd18fa) (w 0x120401282ed006a 0x1c00880010016 0x1d400a40018006 0x97c1144005808a)) (q (w 0x9dc017400784b2 0x78a005c06100fa 0x3d400a4011855a 0x18403e83868043) (w 0x29c52f8018804b 0x320c0b6816e805f 0x119c01ac9610956 0x39a01dc4f1008e)))) (q (q (q (w 0xdc44ca85890ba2 0x12ac25480d30d02 0x265201ec4f112c2 0x337430c80a70d02) (w 0x262c01e84ff1142 0x13c44d3803b0136 0x3c4255403b92fe 0x13f428189611142)) (q (w 0xee278897f0076 0x269c284801d12c1 0x228201ec03b00d6 0x9c01d803d006e) (w 0x188c43886c88077 0xf607d8c61020e 0x3629385150019 0x8a2021c3311729))) (q (q (w 0x5fa023c5ab0cb6 0x8f400a404b81ea 0x1f44b0816d0432 0x1b2421e8272802b) (w 0x25840b68035007a 0x12a41c9898a806b 0x198a01ec525005e 0x1ad412284c3016a)) (q (w 0x134c31180c7007e 0xd54244898b0096 0x239418e88c10686 0x101401a82eb007a) (w 0x3fc4b089951142 0x19ac103403592fe 0x4cc09884210106 0x57c0b284a51562))))) (q (q (q (q (w 0x1f9438f8a0b10ae 0x11a42bc87ef0fce 0x14f40cc84d101be 0x1c140188090807b) (w 0x17c1b08123023e 0xc607d80790846 0xc2c15e802b0835 0xae45080df12fe)) (q (w 0x47c382802d016d 0x108c02f8361018e 0xb607d80790062 0x79c08183791389) (w 0xb8c16284a518f6 0x1dc437c8a0b05c2 0xc3401587ef0fce 0x11a401e85790626))) (q (q (w 0x14f41a1802d10fe 0xec18e88c10332 0x37c15689351336 0x3fc4bf84d11142) (w 0xe842a2402b92fe 0xdcc33784ed0b86 0x1f042528ab106f2 0x8ec3b588090eca)) (q (w 0x134406f82ad073e 0x2e5418b89a68063 0x175c4c580310616 0xac175804903c2) (w 0x22844cd803b006a 0xae4ca897f129e 0xae015867f1351 0x474114804503e9)))) (q (q (q (w 0x20c04083b68063 0xae340802a806b 0x82c1b0808f02d1 0x273c03580fb06be) (w 0x1b0c1ed88c0807b 0x270c53283550686 0x7e42eb823b0eba 0x228418b894f007a)) (q (w 0x26a44ca801d12c2 0xac03589a70cfe 0x9940fa401d8d02 0x4a4376834914de) (w 0x40408481030262 0x1c8437b809702be 0x1d9404180850102 0xab416389f30eba))) (q (q (w 0x75c00481ae8057 0xac1858b9506b2 0x5c24b80df10fe 0x1b544d38015005a) (w 0x266c49a803b0686 0x3ec11481ad0036 0x14f4450819900c2 0x1f428b88c11352)) (q (w 0x2302004c67f003a 0xd54364834301c6 0x13c4c58489005e 0x56175801d1142) (w 0xd0c08081951181 0x13ac14b835509ee 0x8ec3ae8c611386 0xc2c6108289050e)))))) (q (q (q (q (q (w 0x199c32f81b108fe 0x17dc2698623172a 0x258406f85351316 0x26a400e88a1002a) (w 0x25fc00482eb132a 0x19fc4d4897f01fe 0x33c4c540098d02 0x273c472800b015e)) (q (w 0xe44b080df0226 0x2654450801d0012 0x740048481197e 0x39400240098d02) (w 0x2a4a00ac12b024e 0x5408a80c7000a 0xcf411840058012 0x37400c82690486))) (q (q (w 0x10c4c583d30ba2 0x266c4d38c6912c2 0x1400482eb029a 0x26544d4897f0daa) (w 0x1a0400480370cfe 0x137c07b8452800b 0x1601380048013 0x159a00ac86b05fd)) (q (w 0x5ac4d3401788ba 0x140b54019800a 0xbac0f081e4803b 0x3e4310402b855a) (w 0x25c2004c4df0012 0x290c016c0050766 0x984224402f81f6 0x21fc3948adf06be)))) (q (q (q (w 0x1f942bc846108d2 0x19f44ca8177137e 0x25c417e894f01f6 0x18fc1fc40378ae6) (w 0x12ec4ca866b0216 0x1f9442689bf02ee 0x21fc23485790fce 0x664016803700f2)) (q (w 0xbf44a780fb0a06 0xbc460853b0ae6 0xeca01bc00512e2 0x25c401b88a102aa) (w 0x290c1d94037800a 0x1dec003865e8073 0x13ba01dc0fb0c7e 0x50c094813f094e))) (q (q (w 0x7d4007805100aa 0x96c32f83590d9e 0x2940eb8235000e 0x13c01288e50076) (w 0x1f4114801b000a 0x1b403080fb1056 0x1314572400782aa 0x2284281800712c2)) (q (w 0x230429d802d02aa 0x25c407d80370072 0x1e00c869d000a 0x3e4c5804f12c1) (w 0x14cc29c81a31351 0x962828bb68037 0x253c0028971055a 0xe8c2eb802a806f))))) (q (q (q (q (w 0x144b882fd129e 0xbac01b402b8ae6 0x25c417e80b11352 0x3a01bc573000a) (w 0xa3415680cd083a 0x105c52188a105d6 0x6c36889950c6a 0x14ec4d488c1069e)) (q (w 0x144b885330a72 0x122c007401b806e 0x7843ae84db0182 0xab400289710292) (w 0x1224007403985d6 0xab417584f7083a 0x105c450800512e2 0x26a401b867d132a))) (q (q (w 0x3e00289710162 0x3c46080391329 0x26a433e80370036 0x3e00289710162) (w 0x25c44ca82eb0309 0x2584027898b000a 0x3c262802d0cfa 0x25c400c8007006e)) (q (w 0x4344b84007800a 0x1c01788c1000a 0x175c0708c72801f 0x6e23480630746) (w 0xc144ca818f0a66 0xaac3a7867d10fe 0xb4521834f0d8e 0x253c080810d1182)))) (q (q (q (w 0x15cc002897105fa 0x2a2007c00f000e 0xa6c18289f9089a 0x50436382ab0e9e) (w 0x3c016844b1486 0x144b880070202 0xd3c5c4827c800f 0xbe29d88c1001f)) (q (w 0x19f443f801b1329 0xac5db401b8f52 0xbc00d88c1021a 0x6418b88a102aa) (w 0x25c44a782fd005a 0x1c1858573000a 0x2a1c06c84da8037 0x15d461384f68057))) (q (q (w 0x34111403785d6 0x2eda006cbc50282 0x34460810d006e 0x25c402780f11316) (w 0xaa006c00502aa 0x13f400788c1021a 0x344b0848b098a 0x55401782eb055a)) (q (w 0xc3c18a88a1005a 0xc2c00d8019062e 0x144b8899b000e 0x49c0748020800f) (w 0x360a780d70312 0x1fa007c9ff12fd 0x41c023401982aa 0xb1c2c8898b026a))))))))) (q (q (q (q (q (w 0x1f0c3dc86f91402 0x37c26380411456 0x1a3c00689610916 0x144b889a9011e) (w 0x2c4a789a7055a 0x96c13188a10616 0x69c1af830305a6 0x1c4bf80fb06c2)) (q (w 0x4340d0898a801b 0x258446081070a12 0xcc52189950062 0xb4c12d800d0cfa) (w 0x144b888a105ee 0x2c4a781a7134e 0x3ec1b0835f0606 0x2582006c00712fe))) (q (q (w 0x3400780090032 0x25fc00289710016 0x5c6264009800e 0xaac24382250052) (w 0x1b2c4c5887f0c6a 0x218406080110126 0x1dc406d8a4f0e4a 0x275457f876b0ede)) (q (w 0x8b4460810d0686 0x1bc34783170a66 0x24d40d384fb134e 0x7e400289711336) (w 0x2284003897f0012 0x1c4bf89ff0017 0x13ec102806e801b 0x344d4800712fe)))) (q (q (q (w 0x228420b807e801b 0x7e44a784c7083a 0xab4003897f0012 0x25c400689610046) (w 0x50400a400f800a 0x92008c55f069e 0x7e4156894f098e 0x344b0800712fe)) (q (w 0x3c004800512e2 0x43400888c0802b 0x107445080150202 0x240fc894f098e) (w 0x344b08023055a 0x1c4bf800512e2 0x814467400d801e 0x6f4092400f89f6))) (q (q (w 0x163c4c585f7020a 0x33243b287c10946 0x122c06f8069079e 0x288c4b0801f09e2) (w 0xab463e800b045a 0x25c4006800903f2 0x269c34788a1062e 0x14003897f03be)) (q (w 0x2c04340119352 0x31f400e81130ae2 0x1c4bf800d0022 0x25fa005c0051352) (w 0x46006800718fa 0x12040088b4b0459 0x34003897f0016 0x7fc09080c88023))))) (q (q (q (w 0x1b2c2db899510b2 0x52c37988610982 0x122c3b5876f0ee2 0x2584086834313aa) (w 0x31f40898b630ae2 0x1a3c00888c10a92 0x7e40058309134e 0x34003897f0012)) (q (w 0x2e00289711352 0x1bdc172803502c9 0x1d9419d89c30dd6 0x142403480eb0eba) (w 0xc5c4b0848b01be 0x4340d389a70026 0x25c44cd8935055a 0x25fc00481f9000a))) (q (q (w 0x65c005800d000e 0x340058c891182 0x16450800712fe 0x2b41a480531529) (w 0x81421a842d0156 0x288c46783c1010e 0x1443f807b001e 0x3464484810792)) (q (w 0x16003897f0016 0x14511813718f9 0x1c4bf800d0016 0x18001004e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h27 h58 h64 h76 h80 h81 h92 h96 h108 h120 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,(R u101 Z1889 101),(R u120 Z2690 120)⟩,⟨⟨Z258,Z3916,Z258,Z258⟩,(R u85 Z1166 85),(R u120 Z2054 120),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1470,Z2344,Z3375⟩,⟨⟨Z747,Z4139,Z747,Z747⟩,Z1734,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3609⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u37 Z1912 37),(R Z2777 u56 56)⟩,⟨⟨Z336,Z3958,Z336,Z336⟩,(R u96 Z1222 96),(R Z2141 u58 58),(R u64 Z3161 64)⟩,⟨⟨(R u76 Z593 76),Z4084,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u96 Z1529 96),Z2370,Z3460⟩,⟨⟨(R (R Z800 u12 12) u32 32),Z4159,(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1771,Z2579,Z3653⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),Z3978,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1310 u58 58),(R Z2196 u59 59),(R u64 Z3214 64)⟩,⟨⟨Z656,Z4103,Z656,Z656⟩,(R u27 Z1571 27),Z2395,Z3510⟩,⟨Z908,Z1811,(R Z2616 u59 59),Z3713⟩⟩,⟨⟨⟨Z157,Z3886,Z157,Z157⟩,(R u85 Z1110 85),Z2011,(R u120 Z2908 120)⟩,⟨⟨Z479,Z4017,Z479,Z479⟩,(R (R u27 Z1363 27) u59 59),(R u37 Z2287 37),Z3317⟩,⟨⟨Z695,Z4121,Z695,Z695⟩,(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),Z2421,Z3566⟩,⟨(R u27 Z945 27),Z1848,(R u120 Z2674 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1007,(R u101 Z1894 101),Z2697⟩,⟨⟨(R Z272 u5 5),Z3943,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1171 85),Z2059,(R u64 Z3071 64)⟩,⟨⟨(R u27 Z529 27),Z4042,(R u27 Z529 27),(R u27 Z529 27)⟩,(R (R Z1496 u89 89) u125 125),Z2348,Z3401⟩,⟨⟨Z769,Z4143,Z769,Z769⟩,Z1750,(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u101 Z1934 101),(R u120 Z2793 120)⟩,⟨⟨(R Z349 u69 69),Z3963,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1227 120),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u64 Z3172 64)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4088,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u96 Z1538 96),Z2374,Z3469⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4166,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1782,(R (R Z2589 u113 113) u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3872,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1082 21),(R u37 Z1972 37),(R u120 Z2842 120)⟩,⟨⟨Z429,Z3983,Z429,Z429⟩,(R Z1314 u58 58),Z2226,Z3231⟩,⟨⟨(R Z669 u69 69),Z4107,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1583 96),Z2401,Z3517⟩,⟨Z924,Z1818,(R Z2643 u113 113),Z3719⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3896,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1131 21),Z2029,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z489 76),Z4023,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2304 101),Z3322⟩,⟨⟨Z707,Z4125,Z707,Z707⟩,(R u37 (R u1 Z1677 1) 37),Z2430,Z3572⟩,⟨Z959,(R Z1865 u108 108),(R u120 Z2678 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1014,(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3949,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨(R Z534 u12 12),Z4047,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1510,Z2359,Z3427⟩,⟨⟨(R Z774 u80 80),Z4148,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1754,Z2548,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z2797⟩,⟨⟨Z375,Z3969,Z375,Z375⟩,(R u57 Z1245 57),(R (R Z2169 u108 108) u122 122),(R Z3183 u58 58)⟩,⟨⟨Z621,Z4093,Z621,Z621⟩,(R u96 Z1542 96),Z2380,Z3489⟩,⟨Z896,Z1791,Z2594,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1086 21),(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3997,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2234,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z678,Z4112,Z678,Z678⟩,Z1599,Z2411,Z3524⟩,⟨(R Z930 u81 81),Z1839,Z2651,Z3733⟩⟩,⟨⟨⟨Z177,Z3904,Z177,Z177⟩,(R u21 Z1143 21),(R u120 Z2043 120),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z498 76),Z4027,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1409,Z2329,Z3328⟩,⟨⟨(R Z723 u80 80),Z4130,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1712,Z2434,Z3579⟩,⟨Z981,(R Z1870 u108 108),Z2682,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,(R u37 Z1907 37),Z2753⟩,⟨⟨Z317,Z3953,Z317,Z317⟩,(R u96 Z1216 96),Z2135,(R u57 Z3124 57)⟩,⟨⟨(R u76 Z545 76),Z4080,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1520,Z2366,Z3451⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,Z1761,(R Z2563 u58 58),Z3645⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),Z1957,Z2824⟩,⟨⟨(R Z401 u80 80),Z3973,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1290,(R Z2191 u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4099,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1553,Z2388,Z3500⟩,⟨Z900,Z1799,Z2607,Z3707⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u120 Z2898 120)⟩,⟨⟨Z469,Z4006,Z469,Z469⟩,(R u27 Z1344 27),Z2276,(R u64 Z3276 64)⟩,⟨⟨Z684,Z4116,Z684,Z684⟩,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2415,Z3546⟩,⟨Z936,Z1843,Z2661,Z3746⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3909,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1156 85),Z2048,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z502,Z4032,Z502,Z502⟩,(R u21 Z1456 21),Z2336,Z3339⟩,⟨⟨Z730,Z4134,Z730,Z730⟩,Z1727,Z2457,Z3601⟩,⟨Z991,(R u37 Z1879 37),(R u120 Z2686 120),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1000,(R u101 Z1890 101),(R u120 Z2691 120)⟩,⟨⟨Z261,Z3917,Z261,Z261⟩,(R u85 Z1168 85),Z2055,Z3052⟩,⟨⟨(R u27 Z524 27),Z4039,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u85 Z1475 85),Z2345,Z3384⟩,⟨⟨Z748,Z4140,Z748,Z748⟩,Z1735,(R (R Z2485 u80 80) u128 128),Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u37 Z1913 37),(R u120 Z2790 120)⟩,⟨⟨Z343,Z3959,Z343,Z343⟩,(R u120 (R u96 Z1223 96) 120),(R Z2142 u58 58),(R u64 Z3162 64)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4085,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1530 96),Z2371,Z3463⟩,⟨⟨(R (R Z802 u12 12) u32 32),Z4160,(R (R Z802 u12 12) u32 32),(R (R Z802 u12 12) u32 32)⟩,Z1773,Z2580,Z3656⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z414 1),Z3979,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1311 u58 58),(R (R Z2218 u105 105) u108 108),(R u64 Z3220 64)⟩,⟨⟨(R Z665 u69 69),Z4104,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1572 27),Z2398,Z3512⟩,⟨Z920,Z1813,(R Z2618 u59 59),Z3715⟩⟩,⟨⟨⟨Z160,Z3887,Z160,Z160⟩,(R u85 Z1111 85),Z2016,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z480 u12 12),Z4020,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R u27 Z1364 27) u59 59),(R u37 Z2290 37),Z3318⟩,⟨⟨Z696,Z4122,Z696,Z696⟩,Z1659,Z2424,Z3568⟩,⟨Z946,Z1854,Z2675,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1011,(R u101 Z1895 101),Z2700⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1180,(R u57 Z2067 57),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z530,Z4043,Z530,Z530⟩,Z1500,Z2353,Z3408⟩,⟨⟨(R Z771 u80 80),Z4145,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1751,Z2511,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1935 101),(R u120 Z2794 120)⟩,⟨⟨(R Z352 u69 69),Z3964,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 (R u96 Z1228 96) 120),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u64 Z3173 64)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4089,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1539 96),Z2375,Z3470⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4167,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1785,(R Z2590 u113 113),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1083 21),(R u37 Z1973 37),Z2850⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,Z2228,(R Z3237 u59 59)⟩,⟨⟨(R Z670 u69 69),Z4108,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1587 96),Z2402,Z3519⟩,⟨Z925,Z1819,Z2647,Z3721⟩⟩,⟨⟨⟨Z173,Z3897,Z173,Z173⟩,(R u21 Z1133 21),(R Z2032 u56 56),(R u57 Z2924 57)⟩,⟨⟨Z495,Z4024,Z495,Z495⟩,(R u27 Z1396 27),(R u101 Z2311 101),Z3323⟩,⟨⟨(R Z718 u80 80),Z4126,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2431,Z3574⟩,⟨Z968,(R Z1866 u108 108),(R u120 Z2679 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1015,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z305,Z3950,Z305,Z305⟩,(R (R Z1206 u32 32) u56 56),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z539 76),Z4048,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1517,Z2361,Z3445⟩,⟨⟨(R Z775 u80 80),Z4149,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1755,Z2551,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z2804⟩,⟨⟨Z376,Z3970,Z376,Z376⟩,(R u57 (R u27 Z1248 27) 57),Z2170,Z3204⟩,⟨⟨Z622,Z4094,Z622,Z622⟩,Z1544,Z2382,Z3491⟩,⟨Z897,Z1796,Z2595,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u120 Z2889 120)⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2235,(R u64 Z3265 64)⟩,⟨⟨Z680,Z4113,Z680,Z680⟩,(R Z1605 u91 91),Z2412,Z3525⟩,⟨(R Z932 u81 81),Z1840,Z2655,Z3737⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3905,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1144 21),(R u120 Z2045 120),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z499 76),Z4028,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1447,Z2330,Z3331⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,Z1723,Z2435,Z3589⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1873 37),Z2683,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1031,(R u37 Z1908 37),Z2770⟩,⟨⟨(R Z326 u5 5),Z3954,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 (R u96 Z1217 96) 120),(R Z2138 u58 58),Z3129⟩,⟨⟨(R u76 Z547 76),Z4081,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1524 u32 32),Z2367,Z3454⟩,⟨⟨Z786,Z4156,Z786,Z786⟩,Z1763,(R Z2565 u58 58),Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),Z1958,(R Z2829 u56 56)⟩,⟨⟨(R Z403 u80 80),Z3974,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1296,(R Z2193 u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,(R u27 Z1565 27),Z2389,Z3505⟩,⟨Z901,Z1800,Z2610,Z3708⟩⟩,⟨⟨⟨Z147,Z3882,Z147,Z147⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u120 Z2904 120)⟩,⟨⟨Z476,Z4011,Z476,Z476⟩,(R u27 Z1349 27),(R u37 Z2278 37),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨Z688,Z4117,Z688,Z688⟩,(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),Z2416,Z3547⟩,⟨(R u27 Z941 27),Z1844,Z2662,Z3749⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3911,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1157 85),(R u120 Z2049 120),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,(R u21 Z1461 21),Z2340,Z3341⟩,⟨⟨Z736,Z4135,Z736,Z736⟩,Z1728,Z2463,Z3602⟩,⟨Z992,(R u37 Z1880 37),Z2687,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u101 Z1891 101),(R u120 Z2692 120)⟩,⟨⟨Z262,Z3940,Z262,Z262⟩,(R u85 Z1169 85),(R u120 Z2056 120),(R u64 Z3069 64)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,(R u85 Z1481 85),Z2346,Z3385⟩,⟨⟨Z749,Z4141,Z749,Z749⟩,Z1737,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3612⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),(R u101 Z1932 101),(R u120 Z2791 120)⟩,⟨⟨Z344,Z3960,Z344,Z344⟩,(R u96 Z1225 96),(R Z2143 u58 58),Z3167⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4086,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1533,Z2372,Z3465⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1774,Z2583,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3870,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z417 1),Z3980,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1312 u58 58),Z2224,(R u64 Z3221 64)⟩,⟨⟨(R Z666 u69 69),Z4105,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1577 u32 32),Z2399,Z3514⟩,⟨Z922,Z1814,(R Z2619 u59 59),Z3716⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3888,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1129,Z2018,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u76 Z486 76),Z4021,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R u27 Z1365 27) u59 59),(R u37 Z2296 37),Z3319⟩,⟨⟨Z697,Z4123,Z697,Z697⟩,(R u37 (R u1 Z1666 1) 37),Z2426,Z3569⟩,⟨(R u27 Z954 27),Z1857,Z2676,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1012,(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,Z1182,(R u57 Z2070 57),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u27 Z531 27),Z4044,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1506,Z2356,Z3412⟩,⟨⟨(R Z772 u80 80),Z4146,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1752,Z2541,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3840,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨Z353,Z3967,Z353,Z353⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u64 Z3174 64)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4090,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1540 96),Z2377,Z3471⟩,⟨Z883,Z1787,(R (R Z2591 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1084 21),(R u37 Z1974 37),Z2852⟩,⟨⟨(R u65 Z437 65),Z3993,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1335 u89 89) u92 92),Z2229,(R u123 Z3256 123)⟩,⟨⟨Z671,Z4109,Z671,Z671⟩,(R u96 Z1588 96),Z2406,Z3521⟩,⟨Z927,Z1820,Z2649,Z3722⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3900,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z496 76),Z4025,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u27 Z1398 27),(R u101 Z2317 101),Z3325⟩,⟨⟨(R Z719 u80 80),Z4127,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2432,Z3577⟩,⟨Z969,(R Z1868 u108 108),(R u120 Z2680 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3811,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1018,Z1905,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3951,Z308,Z308⟩,(R u96 Z1213 96),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z542 76),Z4049,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1518,Z2362,Z3446⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,Z1758,Z2560,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u101 Z1940 101),Z2806⟩,⟨⟨Z377,Z3971,Z377,Z377⟩,(R u57 (R u27 Z1251 27) 57),Z2179,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4097,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1545,Z2383,Z3495⟩,⟨Z898,Z1797,Z2604,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R u120 Z2892 120)⟩,⟨⟨Z465,Z4001,Z465,Z465⟩,(R (R Z1339 u89 89) u122 122),Z2237,(R u64 Z3267 64)⟩,⟨⟨Z681,Z4114,Z681,Z681⟩,(R u96 Z1634 96),Z2413,Z3543⟩,⟨(R Z933 u81 81),Z1841,Z2656,Z3742⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3906,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1145 21),Z2046,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u76 Z500 76),Z4029,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1449 21),Z2333,Z3335⟩,⟨⟨Z725,Z4132,Z725,Z725⟩,Z1724,(R u64 Z2438 64),Z3595⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1875 37),(R u120 Z2684 120),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1034,(R u37 Z1910 37),Z2771⟩,⟨⟨Z331,Z3955,Z331,Z331⟩,(R u96 Z1219 96),Z2139,Z3158⟩,⟨⟨Z556,Z4082,Z556,Z556⟩,(R Z1526 u32 32),Z2368,Z3456⟩,⟨⟨Z792,Z4157,Z792,Z792⟩,Z1765,(R Z2566 u58 58),Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R Z2830 u56 56)⟩,⟨⟨(R Z404 u80 80),Z3975,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1299,(R Z2194 u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z647,Z4101,Z647,Z647⟩,(R u27 Z1566 27),Z2392,Z3508⟩,⟨Z903,Z1801,Z2613,Z3710⟩⟩,⟨⟨⟨Z151,Z3883,Z151,Z151⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z477,Z4013,Z477,Z477⟩,(R u27 Z1355 27),(R u37 Z2284 37),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩,⟨⟨Z692,Z4118,Z692,Z692⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2417,Z3563⟩,⟨Z943,Z1845,Z2663,Z3752⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3913,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1158 85),(R u120 Z2051 120),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z505,Z4036,Z505,Z505⟩,(R u21 Z1462 21),Z2341,Z3351⟩,⟨⟨Z740,Z4136,Z740,Z740⟩,Z1729,(R (R Z2482 u108 108) u128 128),Z3604⟩,⟨Z993,(R u37 Z1885 37),Z2688,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1006,(R u101 Z1892 101),Z2693⟩,⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),(R u120 Z2057 120),(R u64 Z3070 64)⟩,⟨⟨(R u27 Z528 27),Z4041,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1487 85),Z2347,Z3399⟩,⟨⟨Z763,Z4142,Z763,Z763⟩,Z1749,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),(R u101 Z1933 101),(R u120 Z2792 120)⟩,⟨⟨Z346,Z3961,Z346,Z346⟩,(R u120 (R u96 Z1226 96) 120),Z2161,Z3168⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4087,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u96 Z1537 96),Z2373,Z3467⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1775,(R (R Z2588 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3871,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u37 Z1971 37),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z420 1),Z3981,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1313 u58 58),Z2225,Z3227⟩,⟨⟨(R Z668 u69 69),Z4106,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1582 96),Z2400,Z3515⟩,⟨Z923,Z1817,(R Z2620 u59 59),Z3718⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3892,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u21 Z1130 21),Z2022,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u76 Z488 76),Z4022,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R u27 Z1366 27) u59 59),Z2299,Z3321⟩,⟨⟨Z704,Z4124,Z704,Z704⟩,(R u37 (R u1 Z1672 1) 37),Z2428,Z3570⟩,⟨(R u27 Z956 27),Z1860,Z2677,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1013,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z532 27),Z4045,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1507,Z2358,Z3415⟩,⟨⟨(R Z773 u80 80),Z4147,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1753,Z2547,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1050 21),(R u101 Z1937 101),Z2796⟩,⟨⟨Z370,Z3968,Z370,Z370⟩,(R u57 Z1242 57),(R (R Z2168 u105 105) u122 122),Z3178⟩,⟨⟨Z619,Z4092,Z619,Z619⟩,(R u96 Z1541 96),Z2379,Z3488⟩,⟨Z894,Z1788,(R (R Z2592 u113 113) u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R u101 Z1985 101),Z2858⟩,⟨⟨(R u65 Z443 65),Z3995,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2231,Z3257⟩,⟨⟨Z677,Z4111,Z677,Z677⟩,(R u96 Z1589 96),Z2409,Z3522⟩,⟨Z929,Z1822,Z2650,Z3724⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3901,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1142 21),Z2042,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z497 76),Z4026,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u27 Z1403 27),(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨⟨(R Z720 u80 80),Z4128,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2433,Z3578⟩,⟨Z972,(R Z1869 u108 108),Z2681,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,Z1027,(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,Z3952,Z309,Z309⟩,(R u120 Z1215 120),Z2117,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z543 76),Z4079,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1519,Z2365,Z3449⟩,⟨⟨Z779,Z4152,Z779,Z779⟩,Z1760,(R Z2562 u58 58),Z3644⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,(R u85 Z1064 85),(R u101 Z1941 101),Z2823⟩,⟨⟨(R Z400 u80 80),Z3972,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1288,Z2188,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4098,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1551,Z2387,Z3496⟩,⟨Z899,Z1798,Z2606,Z3691⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R u120 Z2897 120)⟩,⟨⟨Z466,Z4003,Z466,Z466⟩,(R u27 Z1342 27),Z2240,(R u64 Z3270 64)⟩,⟨⟨Z683,Z4115,Z683,Z683⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2414,Z3545⟩,⟨(R Z934 u81 81),Z1842,Z2657,Z3745⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3908,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1154,(R u120 Z2047 120),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u76 Z501 76),Z4031,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1452 21),Z2335,Z3337⟩,⟨⟨Z727,Z4133,Z727,Z727⟩,Z1726,(R u64 Z2443 64),Z3598⟩,⟨Z989,(R u37 Z1876 37),(R u120 Z2685 120),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),(R u37 Z1911 37),(R Z2776 u56 56)⟩,⟨⟨Z334,Z3956,Z334,Z334⟩,(R u120 Z1221 120),(R Z2140 u58 58),(R u64 Z3160 64)⟩,⟨⟨(R Z564 u91 91),Z4083,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1527 96),Z2369,Z3458⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4158,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1770,(R Z2567 u58 58),Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1960 37),(R u120 Z2837 120)⟩,⟨⟨(R Z405 u80 80),Z3976,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1305,(R Z2195 u59 59),Z3211⟩,⟨⟨Z648,Z4102,Z648,Z648⟩,(R u27 Z1570 27),Z2394,Z3509⟩,⟨Z906,Z1809,(R Z2615 u59 59),Z3712⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z478,Z4015,Z478,Z478⟩,(R u27 Z1358 27),(R u37 Z2285 37),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z2418,Z3564⟩,⟨(R u27 Z944 27),Z1847,Z2667,Z3754⟩⟩,⟨⟨⟨Z190,Z3915,Z190,Z190⟩,(R u85 Z1159 85),Z2052,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z510,Z4037,Z510,Z510⟩,(R u21 Z1467 21),Z2342,Z3372⟩,⟨⟨Z745,Z4138,Z745,Z745⟩,Z1732,(R (R Z2483 u80 80) u108 108),Z3608⟩,⟨Z994,(R u37 (R Z1888 u5 5) 37),Z2689,Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
