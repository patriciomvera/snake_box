import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2612643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (lf 53328528777233) (lf 140200551768223) (lf 15839592644)) (node (node (lf 40134926016521) (lf 10940039198) (lf 40134926016521) (lf 40134926016521)) (lf 1384489) (lf 57729259986953) (lf 140203907735727)) (node (node (lf 86321931657363) (lf 12886376512) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 1712209) (lf 3227907)) (node (node (lf 119309428007063) (lf 131954818023496) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974297) (lf 1794139) (lf 3440961))) (node (node (node (lf 873787397950718084) (lf 117657408552976) (lf 873787397950718084) (lf 873787397950718084)) (lf 88521223381137) (lf 141300197728433) (lf 62129454243881)) (node (node (lf 92919001391241) (lf 139648580960286) (lf 92919001391241) (lf 92919001391241)) (lf 128105521225897) (lf 8560262142083443769480) (lf 13577312605488242360368)) (node (node (lf 6641530511650192507012) (lf 109963377180726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446957) (lf 114912858284177) (lf 3293453)) (node (node (lf 120407194820755) (lf 16913186902) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 16980287693) (lf 3244363))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 1315075282931302404) (lf 13758963909) (lf 132506789159081)) (node (node (lf 9961593105863934074886) (lf 1736867) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 1679437) (lf 1761463)) (node (node (lf 84023517546408279781031942) (lf 126456722931776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030833321) (lf 8855446076609906966672) (lf 3490079)) (node (node (lf 10537361549) (lf 17046683755) (lf 10537361549) (lf 10537361549)) (lf 139101174472861) (lf 69825364418639) (lf 3514795))) (node (node (node (lf 11208351879) (lf 12080873500) (lf 11208351879) (lf 11208351879)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 16980484269)) (node (node (lf 7674566190327676371080) (lf 12080971816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 7449747535) (lf 141304359002305)) (node (node (lf 118209782145159) (lf 876611) (lf 118209782145159) (lf 118209782145159)) (lf 101167217803412) (lf 999917878962077846) (lf 3309867)) (node (lf 8191210140077751713934) (lf 69823216672799) (lf 9371954918371161129118) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 85771570872336) (lf 548871) (lf 548871)) (lf 53330676293657) (lf 35738356260913) (lf 129757942939812)) (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128457) (lf 12101532526851584983048) (lf 9372026984762366017710)) (node (node (lf 117108525670547) (lf 1736884) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 53331750412305) (lf 3326211)) (node (node (lf 119309428007049) (lf 15034122336) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703145) (lf 14967070875) (lf 3178821))) (node (node (node (lf 2483101701) (lf 15771762704) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 9445602264933595545776) (lf 7584161865)) (node (node (lf 6198790635083801870468) (lf 1474723) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560081976655523119240) (lf 745551) (lf 132506789224625)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446929) (lf 123709085556937) (lf 3522833)) (node (node (lf 981886983952629915) (lf 15772418144) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 1008926177527169180) (lf 3211601))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 99517145063557) (lf 14295867589) (lf 909419)) (node (node (lf 113810124972175) (lf 15033720928) (lf 113810124972175) (lf 113810124972175)) (lf 1053944579064430754) (lf 1712333) (lf 16980484285)) (node (node (lf 87421443301511) (lf 16913006656) (lf 87421443301511) (lf 87421443301511)) (lf 106114751733905) (lf 14295802005) (lf 3227941)) (node (node (lf 1302559) (lf 17047715966) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 123710025162959) (lf 3457383))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 100617059377319) (lf 127008023060679) (lf 62129856897103)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 7449862223) (lf 141304224686305)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 123709622509769) (lf 3211569)) (node (lf 35736342749213) (lf 106115691405471) (lf 1585320401457250336) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 88521357631633) (lf 1441187619047604256) (lf 1612349146718330918)) (node (node (lf 92919001325703) (lf 14228373534) (lf 92919001325703) (lf 92919001325703)) (lf 10920940892388331913224) (lf 119310502125765) (lf 62129856946257)) (node (node (lf 117108525703317) (lf 1474667) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715618958) (lf 53331750395921) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 16107864176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845495992488) (lf 16980336853) (lf 3227975))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 8264866511433774596240) (lf 9445602263833815416992) (lf 16175145191)) (node (node (lf 86321394720901) (lf 12886237248) (lf 86321394720901) (lf 86321394720901)) (lf 385069) (lf 1794253) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 16912924726) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 123709085556881) (lf 3227927)) (node (node (lf 33537319477275) (lf 15772467302) (lf 33537319477275) (lf 33537319477275)) (lf 139101174472891) (lf 69825498701915) (lf 3490135))) (node (node (node (lf 2617434119) (lf 15771828248) (lf 2617434119) (lf 2617434119)) (lf 12148121765) (lf 47834058006599) (lf 62129722466349)) (node (node (lf 113811198828687) (lf 1335403) (lf 113811198828687) (lf 113811198828687)) (lf 7315267629) (lf 15906480325) (lf 210015244632158)) (node (node (lf 118207768879239) (lf 1736771) (lf 118207768879239) (lf 118207768879239)) (lf 7084346957107568115856) (lf 188022797295686) (lf 3375401)) (node (lf 105014032031887) (lf 69823350956091) (lf 140202833862815) (lf 3342701))) (node (node (node (lf 40133852209159) (lf 123155772080156) (lf 40133852209159) (lf 40133852209159)) (lf 127004935774343) (lf 118211393151111) (lf 69826438291503)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 16040730831) (lf 1157564759124345056)) (node (node (lf 1261025489527685140) (lf 17046683715) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 170427993604118) (lf 123709622493337) (lf 3473719)) (node (lf 53328528793625) (lf 140200686117047) (lf 193520556703776) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 106115691389105) (lf 1071984270166769830)) (node (node (lf 92918464454789) (lf 10604077086) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222821) (lf 8560262142083443769540) (lf 62129722499121)) (node (node (lf 99516339626117) (lf 17047126142) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446959) (lf 62128917192721) (lf 3211529)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 16980386005) (lf 3457353))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (lf 319523) (lf 1614019) (lf 128108608430249)) (node (node (lf 918828892453732493) (lf 1597603) (lf 918828892453732493) (lf 918828892453732493)) (lf 1417379) (lf 1925327) (lf 2089175)) (node (node (lf 47832446984211) (lf 109964048269376) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 132505178546321) (lf 3473689)) (node (node (lf 10478020867438799962124) (lf 16107044971) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 106115557138589) (lf 53332690001951) (lf 3375457))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (lf 30239724216359) (lf 56629748359175) (lf 16175177901)) (node (node (lf 44533509398543) (lf 2064419) (lf 44533509398543) (lf 44533509398543)) (lf 7315234829) (lf 15906480269) (lf 141304358756543)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 101716973625493) (lf 1540282755446259734) (lf 3162411)) (node (lf 8191075032088930599054) (lf 69823350956079) (lf 140202699579551) (lf 3309935))) (node (node (node (lf 40133852209157) (lf 131951865233436) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 140203907735783)) (node (node (lf 15944596496403) (lf 131952670539816) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 16040845519) (lf 1157563658807279808)) (node (node (lf 88520954929289) (lf 123158724870216) (lf 88520954929289) (lf 88520954929289)) (lf 12282290327) (lf 1008925627905638552) (lf 3277117)) (node (lf 18143888220177) (lf 105015911309471) (lf 15906709701) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 53330676293661) (lf 7084410014100092207262) (lf 15839592612)) (node (node (lf 40134926082057) (lf 92369580261406) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663433) (lf 57729796874249) (lf 132507191861423)) (node (node (lf 99516071190675) (lf 1474627) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 53331750412361) (lf 3252619)) (node (node (lf 119307817394325) (lf 16913072200) (lf 119307817394325) (lf 119307817394325)) (lf 106115288719529) (lf 190221820583962) (lf 3506497))) (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 141300197695665) (lf 7047274569)) (node (node (lf 110511187435657) (lf 11274616867) (lf 110511187435657) (lf 110511187435657)) (lf 128104984289417) (lf 8560262142083443753096) (lf 13577312604388730732592)) (node (node (lf 7822122132367603810436) (lf 14228570166) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416572945) (lf 132506252353743) (lf 3211535)) (node (node (lf 120409073901723) (lf 139652339056726) (lf 120409073901723) (lf 120409073901723)) (lf 12819325083) (lf 14295867549) (lf 3293515))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 14295834821) (lf 1080992019110232232)) (node (node (lf 87420906365063) (lf 14362001443) (lf 87420906365063) (lf 87420906365063)) (lf 1925295) (lf 5436448837) (lf 3080296)) (node (node (lf 87421443301523) (lf 12885778496) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 14564368581) (lf 3522847)) (node (node (lf 12684894365) (lf 17047576702) (lf 12684894365) (lf 12684894365)) (lf 103915996946589) (lf 69825364418591) (lf 3539297))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (lf 56628540137479) (lf 118211393167559) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 100066832859176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992677) (lf 6375989319) (lf 141304358904033)) (node (node (lf 6715326495144419672198) (lf 1925187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 123709622509781) (lf 3326251)) (node (lf 1318945) (lf 96114251527134608856825886) (lf 1843297) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 86871082516496) (lf 548883) (lf 548883)) (lf 53330676293649) (lf 35738356162593) (lf 1892455)) (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929636) (lf 12101532530700077023240) (lf 8855513644349823500462)) (node (node (lf 117110136283283) (lf 14362771542) (lf 117110136283283) (lf 117110136283283)) (lf 12819226767) (lf 53331750395977) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 15436775526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 15101288661) (lf 3227973))) (node (node (node (lf 4630585349) (lf 131951059927056) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 9445602264933595545760) (lf 7584161833)) (node (node (lf 7379454313395251101828) (lf 12214255651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 12214689846) (lf 47830433718291) (lf 47830433718291)) (lf 91880723694654925561987088) (lf 132505178579145) (lf 3227925)) (node (node (lf 981886983818403986) (lf 131956428636256) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 1135030266031079580) (lf 3359063))) (node (node (node (lf 1543577607) (lf 123155503644696) (lf 1543577607) (lf 1543577607)) (lf 12148088997) (lf 14295801989) (lf 1941739)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 1417261) (lf 15906513101) (lf 140754468831420)) (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 118761551593620) (lf 3309861)) (node (lf 86441664369572614550798358) (lf 9298023808194401632412) (lf 123710025162911) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 109961632350236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218610196615) (lf 118210990497927) (lf 62129856897071)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 100949364644900102929432590) (lf 141304224686273)) (node (node (lf 18143619768341) (lf 16107724912) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036613654) (lf 123709622509721) (lf 3309873)) (node (lf 53328528793629) (lf 140200686117051) (lf 193520556818464) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 12080775184) (lf 1335429) (lf 1335429)) (lf 106113677910173) (lf 1441187618913386528) (lf 1612345848116068390)) (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (lf 97318121824421) (lf 110514274869385) (lf 62129856913489)) (node (node (lf 99516071190661) (lf 1925300) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 62128917192777) (lf 3547567)) (node (node (lf 7969822190145161576584) (lf 2064596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 833265998702641304) (lf 14698586269) (lf 3342663))) (node (node (node (lf 9463472261) (lf 86871619387416) (lf 9463472261) (lf 9463472261)) (lf 8265006124671490523280) (lf 1597507) (lf 15638257865)) (node (node (lf 95118293082253) (lf 548899) (lf 95118293082253) (lf 95118293082253)) (lf 385059) (lf 1925325) (lf 9445818464106941382832)) (node (node (lf 30238247673863) (lf 139650191573046) (lf 30238247673863) (lf 30238247673863)) (lf 97318524493969) (lf 132505178579089) (lf 3277079)) (node (node (lf 33537319477269) (lf 131956831289446) (lf 33537319477269) (lf 33537319477269)) (lf 103916399665309) (lf 53332690034719) (lf 3539287))) (node (node (node (lf 4764917767) (lf 131951596797976) (lf 4764917767) (lf 4764917767)) (lf 12148056197) (lf 56630151028807) (lf 1639370194860736556)) (node (node (lf 927837190414786694) (lf 1925283) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009381) (lf 13758931085) (lf 210015244632126)) (node (node (lf 118209782161559) (lf 1736899) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497320616) (lf 188022797295638) (lf 3424553)) (node (lf 122608365592731) (lf 35738356211759) (lf 122610245099679) (lf 3211631))) (node (node (node (lf 40134925950983) (lf 126454307012636) (lf 40134925950983) (lf 40134925950983)) (lf 100617059360903) (lf 8486466157489772093634) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 14966972615) (lf 1157564759124345024)) (node (node (lf 1261021641035644936) (lf 17047249022) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036613654) (lf 119311307448473) (lf 3506487)) (node (lf 35736342749201) (lf 106115691307167) (lf 15101321377) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 141300197744825) (lf 1908841)) (node (node (lf 110510650499205) (lf 15771877406) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 7969930299079227113608) (lf 62129454063665)) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605737) (lf 101553310987325458780586000) (lf 3227913)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 4228341787) (lf 15101239453) (lf 3490121))) (node (node (node (lf 10000375941) (lf 12080840728) (lf 10000375941) (lf 10000375941)) (lf 1351843) (lf 1630403) (lf 16175145161)) (node (node (lf 918828892453707908) (lf 13422362659) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532077) (lf 1794243) (lf 2089143)) (node (node (lf 47832447049751) (lf 14228652096) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849681) (lf 132506252353681) (lf 3490073)) (node (node (lf 10478020867438799912972) (lf 16108052592) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 139101174472885) (lf 69825498701903) (lf 3440993))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 30239321546759) (lf 56630687948871) (lf 139104396091597)) (node (node (lf 82209907429036952849072136) (lf 2064547) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686309) (lf 1695823) (lf 1153061708313116862)) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (lf 103915996881045) (lf 14967054551) (lf 3195179)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 140202699514015) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 16912711708) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707362447522) (lf 1646665) (lf 132507192058063)) (node (node (lf 15944596496389) (lf 16912810024) (lf 15944596496389) (lf 15944596496389)) (lf 7449600047) (lf 14966972559) (lf 3162371)) (node (node (lf 101715631349911) (lf 126457259802696) (lf 101715631349911) (lf 101715631349911)) (lf 855785096552431766) (lf 977398781112287384) (lf 3326271)) (node (lf 35736342732825) (lf 140200551866527) (lf 15906709669) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (lf 35736342700049) (lf 9371810785588751548590) (lf 15570862244)) (node (node (lf 79790579942186610048679940) (lf 12080889886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 57727649128487) (lf 12101532530700077023300) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 1597620) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 62127843434569) (lf 3260675)) (node (node (lf 119307817394313) (lf 139651399532616) (lf 119307817394313) (lf 119307817394313)) (lf 106115288719513) (lf 1827035) (lf 3522881))) (node (node (node (lf 872488965) (lf 126453501706256) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 141300197695649) (lf 7047274537)) (node (node (lf 110512261177481) (lf 11275624488) (lf 110512261177481) (lf 110512261177481)) (lf 6789194545579406164104) (lf 630851) (lf 141303419363561)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446953) (lf 123709085573265) (lf 3293455)) (node (node (lf 837756402579759250) (lf 126458870415456) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 16980287645) (lf 3342667))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 117111478853765) (lf 1925227)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 1532067) (lf 7315529805) (lf 17249050861)) (node (node (lf 100615582834835) (lf 15772155968) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 14564368533) (lf 3244321)) (node (node (lf 10537312397) (lf 16913399920) (lf 10537312397) (lf 10537312397)) (lf 139100905971885) (lf 123710025195735) (lf 3359079))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 88859811084653856798556166) (lf 127007486189767) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 7449731143) (lf 141304358904001)) (node (node (lf 7895918115861830975622) (lf 1597547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 119311441764553) (lf 3522863)) (node (lf 18144022470681) (lf 96114251522628260181950494) (lf 53332689952801) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87046200935750735069642768) (lf 1441187619047702576) (lf 61029808136231)) (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (lf 10920940888539839889416) (lf 12101532530700077006856) (lf 9372022478413690945710)) (node (node (lf 86321931657349) (lf 15033860192) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 62127843418185) (lf 3449251)) (node (node (lf 7969714099905612644488) (lf 1736811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 16980386011) (lf 3293509))) (node (node (node (lf 2483200005) (lf 16912613392) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 9445602264933595480224) (lf 62129453998121)) (node (node (lf 7379454317793297612932) (lf 12215148598) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8560118009301034123400) (lf 1695949) (lf 9445818464107210014896)) (node (node (lf 17044108140551) (lf 15772074038) (lf 17044108140551) (lf 17044108140551)) (lf 91882494582086001678942224) (lf 114912724066449) (lf 3277077)) (node (node (lf 1286173) (lf 16913268832) (lf 1286173) (lf 1286173)) (lf 1423171021246398492) (lf 1826911) (lf 3424599))) (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 11342749829) (lf 7822338331541218279556) (lf 1958123)) (node (node (lf 96217938911367) (lf 15436374118) (lf 96217938911367) (lf 96217938911367)) (lf 3288703013) (lf 14027432077) (lf 2089087)) (node (node (lf 118208171548823) (lf 13422362691) (lf 118208171548823) (lf 118208171548823)) (lf 132503030800529) (lf 1761367) (lf 3227943)) (node (lf 86441664369572614550798350) (lf 1564735) (lf 140202833862863) (lf 3178861))) (node (node (node (lf 1122313) (lf 14228357148) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 127007083520135) (lf 69826572574799)) (node (node (lf 1812111379) (lf 14228455464) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 14027448519) (lf 141304224555201)) (node (node (lf 13745439023113) (lf 2064451) (lf 13745439023113) (lf 13745439023113)) (lf 170428463505446) (lf 119311441666201) (lf 3359031)) (node (lf 18144022437905) (lf 106115691372719) (lf 1585320401457250336) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 100065222246416) (lf 1597573) (lf 1597573)) (lf 88521357598865) (lf 106115691421873) (lf 13208364209916567142438)) (node (node (lf 110512261111943) (lf 123155906297886) (lf 110512261111943) (lf 110512261111943)) (lf 97318121824393) (lf 128106595147913) (lf 62129856913457)) (node (node (lf 117108257235077) (lf 16107602032) (lf 117108257235077) (lf 117108257235077)) (lf 35737416622121) (lf 53331750363153) (lf 3383707)) (node (node (lf 7969822190145161560200) (lf 17047388286) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845495894168) (lf 16980336797) (lf 3375433))) (node (node (node (lf 10000343173) (lf 10200834072) (lf 10000343173) (lf 10000343173)) (lf 1335331) (lf 565315) (lf 15638257833)) (node (node (lf 112710479126669) (lf 1597475) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318609442) (lf 1695939) (lf 9445818463007429755056)) (node (node (lf 47830433718279) (lf 12885450816) (lf 47830433718279) (lf 47830433718279)) (lf 132503030849705) (lf 132506252353737) (lf 3375385)) (node (node (lf 85835946946058649289785356) (lf 16913317990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100906021045) (lf 53332690001999) (lf 3440987))) (node (node (node (lf 4765048839) (lf 16912678936) (lf 4765048839) (lf 4765048839)) (lf 6641602578041397330052) (lf 56630687899719) (lf 16980517101)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234853) (lf 1941709) (lf 210015244501054)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 8855234388183685070992) (lf 188022327394326) (lf 3457321)) (node (lf 122606218043535) (lf 35738356211743) (lf 140202699612319) (lf 3244399))) (node (node (node (lf 13745036271621) (lf 10469859356) (lf 13745036271621) (lf 13745036271621)) (lf 127005338427527) (lf 7896134315035445444742) (lf 110621361578709332567638062)) (node (node (lf 84672462880915) (lf 11275165736) (lf 84672462880915) (lf 84672462880915)) (lf 3288719375) (lf 16040714439) (lf 1157564759124213952)) (node (node (lf 1261025489527685128) (lf 14228717640) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12819292327) (lf 123709622395033) (lf 3522871)) (node (lf 53328528793617) (lf 140200686117039) (lf 17248821457) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 109960827043856) (lf 1335443) (lf 1335443)) (lf 123705863954577) (lf 141300197744817) (lf 7584161895)) (node (node (lf 92919001325701) (lf 131951999451166) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 8560226109437932765320) (lf 13577312605488510992464)) (node (node (lf 117110136348821) (lf 12214362166) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 123709085573321) (lf 3326217)) (node (node (lf 120407194837147) (lf 15772336214) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 16980385997) (lf 3162443))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 1368227) (lf 1613893) (lf 16175145129)) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (lf 1925293) (lf 1925339) (lf 1892567)) (node (node (lf 47832446984199) (lf 117660629778496) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766697) (lf 8855446076609906966728) (lf 3522841)) (node (node (lf 88521223397517) (lf 2064491) (lf 88521223397517) (lf 88521223397517)) (lf 106115557073053) (lf 69825498701855) (lf 3473761))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 56628540153895) (lf 56630687883271) (lf 139104396091565)) (node (node (lf 114910844690577) (lf 17046683683) (lf 114910844690577) (lf 114910844690577)) (lf 12685025453) (lf 5436465223) (lf 141304359002353)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 103366442524836) (lf 14564384967) (lf 3244331)) (node (lf 8191210140627843104910) (lf 69823216705591) (lf 9371954918371161194702) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 57729796874311) (lf 132507192058031)) (node (node (lf 1243006692703223812) (lf 139649252048936) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 91277957943850287122137102) (lf 16040714383) (lf 3187075)) (node (node (lf 119307817394327) (lf 13422649416) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719541) (lf 1008925627905540248) (lf 3350935)) (node (lf 53328528777241) (lf 105015642808479) (lf 15637979301) (lf 3383707))))) (node (node (node (node (node (lf 286727) (lf 83572547584016) (lf 286727) (lf 286727)) (lf 53328528744465) (lf 1581121) (lf 15839297700)) (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57727112241161) (lf 12101424440460528091144) (lf 140203773255855)) (node (node (lf 99516339626131) (lf 13423247432) (lf 99516339626131) (lf 99516339626131)) (lf 11745419407) (lf 62128917192783) (lf 3293443)) (node (node (lf 119309428072601) (lf 14363033686) (lf 119309428072601) (lf 119309428072601)) (lf 101717107875993) (lf 1794203) (lf 3547567))) (node (node (node (lf 1409359877) (lf 9664552976) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 7121298999747529801888) (lf 57731273269289)) (node (node (lf 110512261243017) (lf 1474595) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 647235) (lf 141303419314353)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 62125695639569) (lf 132505178595473) (lf 3440913)) (node (node (lf 981871590655615122) (lf 15033262176) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 16980222109) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 14228324376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611218085) (lf 13490495621) (lf 893035)) (node (node (lf 96217938927759) (lf 15033172003) (lf 96217938927759) (lf 96217938927759)) (lf 1925307) (lf 7315497029) (lf 17249050813)) (node (node (lf 118207768879251) (lf 131954281152576) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833297) (lf 119311307415701) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 139654083887216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 140202833862875) (lf 3424615))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 88859811120685952352403462) (lf 113812943986823) (lf 69826572574823)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 5302181903) (lf 141304358772929)) (node (node (lf 7896026202252887867526) (lf 1925315) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 119311441764505) (lf 3178801)) (node (lf 18144022470673) (lf 106115691405495) (lf 193520556818512) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (lf 88521357631641) (lf 1441187619047702560) (lf 1612349146718330950)) (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 10920940892388331929608) (lf 114912455614661) (lf 1974385)) (node (node (lf 99516339658901) (lf 15436513382) (lf 99516339658901) (lf 99516339658901)) (lf 16040452239) (lf 62128917192781) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 1925332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 15101288605) (lf 3342661))) (node (node (node (lf 4630683653) (lf 139647641436176) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 9445602264933327044768) (lf 7047028777)) (node (node (lf 9887797121270329483268) (lf 12885426211) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034107016) (lf 1679555) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 91882494649641645491191824) (lf 132506252353741) (lf 3293461)) (node (node (lf 18143888236565) (lf 139653010145376) (lf 18143888236565) (lf 18143888236565)) (lf 106115557187765) (lf 53332690034775) (lf 3473751))) (node (node (node (lf 4764803079) (lf 10201423896) (lf 4764803079) (lf 4764803079)) (lf 99517413499013) (lf 1630279) (lf 1941613)) (node (node (lf 113810124955783) (lf 1925155) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 1679557) (lf 69826438225983)) (node (node (lf 100615582834823) (lf 13423370312) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 52232641372183) (lf 3326247)) (node (lf 87421577519247) (lf 35738356244535) (lf 123710025097375) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 117658213859356) (lf 22541666164743) (lf 22541666164743)) (lf 100616656707719) (lf 127008023109831) (lf 69826572574767)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 14966989007) (lf 141303419248833)) (node (node (lf 10330320810210796666888) (lf 2064579) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170428463505430) (lf 123709622493385) (lf 3424567)) (node (lf 35736342749209) (lf 106115691372703) (lf 1585320401457250336) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 106113677910169) (lf 106115691421857) (lf 1612349146650951718)) (node (node (lf 84122371432581) (lf 126454441230366) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 128107668971721) (lf 62129856716849)) (node (node (lf 117110136316053) (lf 2064564) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688745) (lf 62127843385361) (lf 3178761)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 15101239501) (lf 3424585))) (node (node (node (lf 11074084997) (lf 10939990040) (lf 11074084997) (lf 11074084997)) (lf 303139) (lf 581699) (lf 132506789404873)) (node (node (lf 918828891648401540) (lf 1335363) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433773) (lf 1794255) (lf 2089191)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783057) (lf 123709085524113) (lf 3424537)) (node (node (lf 10477894764999764770828) (lf 139653412798566) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115557138605) (lf 69825498701911) (lf 3318163))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 47833655336967) (lf 16175177933)) (node (node (lf 1187857) (lf 16107462768) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 1679501) (lf 1720444884026638398)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320592) (lf 1540282755446259734) (lf 3522857)) (node (lf 7010483411371519295630) (lf 69823350956087) (lf 122609976598687) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 15771861020) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298439) (lf 8486430125394151096454) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 15771959336) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 13893165199) (lf 1157564758318907584)) (node (node (lf 1261025489527668744) (lf 117661166649416) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12819292311) (lf 1008925627905638600) (lf 3391803)) (node (lf 53330676293663) (lf 140200686117023) (lf 9445746397715736690848) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 14228258832) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 106115557105825) (lf 62129454243913)) (node (node (lf 110511187370117) (lf 16912728094) (lf 110511187370117) (lf 110511187370117)) (lf 101716168319113) (lf 8560262138234951729288) (lf 13577312605488510992432)) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (lf 35737416605713) (lf 132505178595529) (lf 3178765)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 16980385949) (lf 3195211))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 1459208065340948484) (lf 15638012073)) (node (node (lf 9961593097067841052678) (lf 1736739) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1433763) (lf 1053962173398220994) (lf 1892535)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318390276241) (lf 8265082710607389065360) (lf 3522845)) (node (node (lf 86322065875085) (lf 2064619) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472877) (lf 69825364451415) (lf 3490145))) (node (node (node (lf 10134610055) (lf 92369446043676) (lf 10134610055) (lf 10134610055)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 16980484301)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 6376005711) (lf 141304359002337)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 103366442524820) (lf 14564384919) (lf 3260715)) (node (lf 8191210140627843072142) (lf 69823216672815) (lf 8265145767599913156766) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 8486322024707295297670) (lf 44535120453641) (lf 140203907735759)) (node (node (lf 1243008891726479364) (lf 12215287862) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11879702695) (lf 8781650092566125265038) (lf 3195139)) (node (node (lf 101715094462601) (lf 15772221512) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974313) (lf 1008925627771322520) (lf 3375425)) (node (lf 35736342732817) (lf 140200551833759) (lf 15906414757) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a24bc4970a79 0x27360f489cb87aa 0x24ba4e7c4550aa1 0x1eea4e8c9290c3a) (w 0xd9239bc7370fda 0x1b524e9c1190492 0xfd416449d587c2 0x1eac2ab43eb87d6)) (q (w 0x275e0ba87350e2a 0xe2c1af49d98b72 0x1eaa4eec3b913b7 0x27863ca89df8ffa) (w 0x115431384890aae 0x1c3c3e4861293c7 0x9742ab870f8f5e 0x1db24f2c4550c4e))) (q (q (w 0x27a639a89e78ffa 0x27b60b889eb86de 0x5c24f7c5bd13a9 0x199c36949f1826e) (w 0x27d6125836293e7 0x12fc05d80c501c5 0x27e64ef873493ef 0x27f60ba89fb8aa6)) (q (w 0x1eb438687ff0da9 0x27fe09d836e8e1b 0x71a500c7fd0ff5 0x82501c199020e) (w 0x1552502c1430292 0x1c342a94a078276 0x282e09d85c31413 0x28362e484630ac1)))) (q (q (q (w 0x283e08f84450a95 0x2454508c655122d 0x264432a89929427 0x252410f889e942b) (w 0x8640c94a17935a 0xe341c588e49433 0xfa41f982c89437 0x287e10b8192943b)) (q (w 0x2422510c24b0555 0x2882511c9070ae6 0x1ff43dc4a258712 0x17bc514c7fb144f) (w 0x25e42b989889457 0x15d42b88974945b 0x1ae448c4a2d945a 0x28c630e86a0945f))) (q (q (w 0x1802519c443093d 0x28de2218a358caa 0x28e649c85731275 0x1544513ca270f55) (w 0x1efe3e087be9477 0x1aec48d47838f06 0x20fa51fc94b147b 0x290650d88390712)) (q (w 0x248a521c46b0ac1 0x1b52522c9210ae6 0x1ff43bf4a4787ae 0x292e4f3877e9493) (w 0x21b2526c20f03ad 0xb22527c861022e 0xfac4ca4a51867a 0x762529c8c1131e))))) (q (q (q (q (w 0x45c4704a55841e 0x45c4834a5791da 0x1ff43ee4a5992ea 0x23fc08b89228fbb) (w 0x24041c788e094b7 0x45c4ca4a1b9436 0x92c1ae4a5d9232 0x245408b899094bf)) (q (w 0x1d843db87a294c3 0xd7a531c2b50956 0x139c2a84a658216 0x299e1a5842889cf) (w 0x10ba534c24306c9 0x1d8a535c21707ee 0xdea3b1c2b50e16 0x29be1f78a6d84de))) (q (q (w 0x1cc2538c26f00d5 0x44448447318fca 0x293e5278a73821e 0x29d6470838711fd) (w 0x29d41c6838111c5 0x29de16d82c894eb 0x47453cc3c706bd 0x29f6134837a94f7)) (q (w 0x29262088a490ff5 0x29fe4c4822d1275 0x92c540c34b055d 0x8ec11e82aa9507) (w 0x1fae3f687ea950b 0x17145214a878f02 0xd2c37584309513 0x2a362e585609517)))) (q (q (q (w 0x1aaa3e2c7fd0f89 0x190446b4a8f8caa 0x19543564a91950a 0x1d863b082b49527) (w 0x2a5610c85d10bed 0x28c43eec7dd0ff5 0xab23fdc6670dae 0xaa254bc63904e2)) (q (w 0x1eac2a94a998496 0x2a763dc8a9b8e2a 0x43c0ca4a9f8bde 0x22340104aa18446) (w 0x5440a3888d9102 0x28144494aa3829a 0x2a9655188c512ae 0x254c4608a051121))) (q (q (w 0x2a9e2db8a9e940b 0x2aa6320834b0559 0x152a555ca4b081d 0x28c0c64aad8886) (w 0x2ac6225854a955f 0xdb21b5ca4b06d5 0x2aac1b64ab387ae 0x4340ca4aab87ae)) (q (w 0x1d4c3f68780956b 0x2ae62c485dc956f 0x2aee0ef81d709e6 0x20ca55ec4430c09) (w 0x1ec42a84abf83ee 0x16dc1b687730e22 0x8fc3014ac187ae 0x1eb63f687ac9587)))))) (q (q (q (q (q (w 0x2b1e2a88ac58ffe 0x2b260fb83db0821 0x2b2e38a87ab0aa1 0x1eec3cbc7ed0f2d) (w 0x2b3e2f7848b159b 0x1dbe3ff87ed0edd 0x10fa568c6d506da 0x12ac3ce86fd0f12)) (q (w 0x1814173866295a7 0xf141644ad58c02 0x1d4e3f6875295af 0xdc256bc3b515ad) (w 0x154256cc7150eda 0x197c3004adb8b6e 0x2b7e32f860295bb 0x180a570c25106b9))) (q (q (w 0xe8c2024ae38496 0x1c22572c1df03b2 0x1f043d847098e16 0x2b9e083835e8e17) (w 0x2ba62de83e115a1 0xdb251dca3b0bd5 0x8242f54aeb879a 0x2bbe28985f095db)) (q (w 0xdc2513ca270bd5 0x1c463d887110ee6 0x1e6a3d8c13113b1 0x1c4c39e479b8f82) (w 0x276628c85ee8e7b 0x32578c5010be1 0x10a2380c7030e02 0x76a381c30505fe)))) (q (q (q (w 0x1f40ba4af38336 0x2bde3b187da95eb 0x1dd23abc7130ead 0x1dd61b687138e26) (w 0x2be62f88acd090d 0x122a57dc26d0591 0x20c57ec5130c5a 0x2c061a4842695ff)) (q (w 0x2be2581cacd0be1 0x144c2424af98a2a 0x1d763ae82b4960b 0x12aa583c0830911) (w 0xebc16447a18f42 0xf0c1d982c89613 0x1f863f187e09617 0xb8c1af47bd8f7a))) (q (q (w 0x1e663f18798961b 0xdca587c6610c05 0x7f44324b11825e 0x1bec0064b138412) (w 0xf8458846fb8dfa 0x2c461f784268dfb 0x1d5258ac7110aa9 0x2c5e39c87558fc6)) (q (w 0x27e64f889f90aa9 0x208258cc1fd0bd5 0x4cc0ba4b1b80fa 0x2c7e10d8426963b) (w 0x1ec2590c13706e1 0xf341b947b183e2 0x2c9609888869647 0x2b6a593c07902ed))))) (q (q (q (q (w 0x17bc3dc87150f56 0x1eae2278ada8e2b 0x1552594c44b0c09 0x4bc56c4b2b824e) (w 0x2cbe05980e4965b 0x128a149c2930c05 0x16dc47e4b318886 0x66407a4b3391de)) (q (w 0x21e259bc109166b 0x1e0c2f84b39864a 0x2cf604b80e09677 0x1db63b687fd0ea1) (w 0x762505c3e11415 0xf541b64b3f81e2 0x2cf60588b3c9683 0x104a5a1c30701a5))) (q (q (w 0x50c0d54b458646 0x2c225a3c1df03ba 0xb8c1e54b09876e 0x2d2e12983609693) (w 0x10425a6c07d1045 0xf6c36a436b86d6 0x132c3564b4f8b86 0x20c14744cb8d66)) (q (w 0x2c225a9c62d16a3 0x2d56217842b066e 0x1b2c215866107d5 0xb843654b578776) (w 0x2d6606380e685c3 0x1a825adc6670da1 0x1fb43ff47dd8fba 0x10c416d836496bb)))) (q (q (q (w 0xeec4df8b0896bf 0x27864f0848896c3 0x64a5b1c5870355 0xdc1b04b6580b6) (w 0x10ba5b3c113032a 0x193c3654b698672 0x2d765ae87c696d7 0x10ac21883451439)) (q (w 0x1f263f187c896db 0x17da3f1c5cb0bed 0x152a5b7c5230b92 0xe7c5a44b718bfa) (w 0xd925a4c36106be 0xbfc2174b73821e 0x2dd61db8b09143a 0x10ac21883431439))) (q (q (w 0x2de6063831096ef 0x2c245ba8a1d066e 0xb225bacb77076e 0x10c41f383ed068a) (w 0x277c3f34b7b8856 0x14d431d86b296fb 0x2e065be855296ff 0x5c2cc859f0245)) (q (w 0xf9c1644b83801e 0x2e1e0cd83a4970b 0x25ea562cac50aa5 0x1b2a5c4c62f0c4a) (w 0x1b2c4df4b8b8caa 0x199c4c54b8d8c96 0xc0453b4b8f9322 0x2e4608b854a94ef))))))) (q (q (q (q (q (q (w 0x2ea5c9c42116b1 0x1c240064b9589b2 0x2e5e040848c8e13 0x2e66497813b1139) (w 0x77a5cdc25306c9 0x18ec35a4b9d818e 0x2e8616083ca973f 0x1a7a586cb0d06c1)) (q (w 0xc8c4154ba38cce 0x44c5a54ba5864a 0x1e163c38784974f 0x2b162e18ac5169d) (w 0x2ea6403832710a5 0x27125d5c0c909fd 0x20925d6c82d064e 0x26425d7c9b3064e))) (q (q (w 0x10ba5d8c81f064e 0x1f1a5d9c21f143a 0xec416447c78fda 0xe42a547ed877e) (w 0x2ede1f7837a976b 0x10423a1c7870e85 0xf6c5244bb9950e 0x18ac4c04a49969e)) (q (w 0x4ec4984bbb8c5e 0xd142184bbd913e 0xeec1af4bbf876e 0x2d0e0308b429783) (w 0x1a3213dc23d04f5 0x10ec23c468d8c9a 0x1a2e326868a88f3 0x11ca344c64d0d11)))) (q (q (q (w 0x10ec23b44738876 0x11d621d847488ef 0x2832226c4390899 0x8f413c4a0d8ad2) (w 0x9fe11e827e84f3 0x198a13ec23d04f9 0x8ec12a46638c96 0x2f0e2b38b9084ab)) (q (w 0x277253bc23b14ed 0x191c32949dd821e 0x99e11c82668ca7 0x10fa132c23904c9) (w 0x10dc230443f886a 0x117e21b845e88c3 0x19da33ac6490ce9 0x192433946778c92))) (q (q (w 0x90611b82408ce7 0x2a82537c15b14dd 0x25454b4aa18716 0x2cf61108b3c952f) (w 0x2dda170c3c505c1 0x17042734b778436 0x2dd610d8b7489cf 0x324fbc01b13ed)) (q (w 0x1bfc00647078e0e 0x36382800c8dff 0xad2382c7590569 0x1d7c15a47598eb6) (w 0xbf63b282fc856b 0x12aa1cec7770739 0x1e7c255475b8f3a 0x1d963d184aa8ebf))))) (q (q (q (q (w 0x13aa255c7a50955 0x1ed42c144eb8f4e 0x13ae3fe84ea8b07 0x1cea1cec7f90739) (w 0x1f043a0473b8f82 0x1cfe3c3873e8e83 0xbf2394c7870e51 0x1fd438242fd8f0e)) (q (w 0x1d6e3fa875a8e0b 0x1d6237fc7f70dfd 0x1fdc3af47598fee 0x1c6e3f2871a8ebf) (w 0x1d22395c7e50e55 0x1f943a647498fca 0x1dde3f2878a8e9b 0x323c3c7e50f21))) (q (q (w 0x1f5c15a400d8fae 0x1c863db8720856b 0x1cba392c7b70e49 0x1edc3c6472f8f6e) (w 0x1c1e3db87068f17 0x1dea3b2c7b70ec9 0x1df43a7477b8efa 0x1c763be871c8e9f)) (q (w 0x823bec9670041 0x10e401044b5896a 0x1e3645a80208873 0x823c8c9650041) (w 0x10ec01044338866 0x12be25780208877 0x8225dc4bb0041 0x253c010479d91d2)))) (q (q (q (w 0x1e8e4a980208f3f 0x823d2c9370041 0x25cc01047a792de 0x1ede4b580208f6b) (w 0x823e0c9570041 0x257c01047d7923e 0x1fd642180208fcb 0x823fbc95b0041)) (q (w 0x206c01047f9920a 0x8643480208ffb 0x12fa00fc01f097d 0x5425f481b9172) (w 0x6e00d84be802b 0x1df225fc8d31035 0x8d43c6477d91a6 0x1e4646887908f1b))) (q (q (w 0x29ba219c8b70865 0x22943ce481b8706 0x1e7e45e879e8f3b 0x1e923d1c8c10f45) (w 0x236c3d347a59162 0x1ed646f87b48f4f 0x1f023dbc8d70f6d 0x22b43eb47c1918a)) (q (w 0x1f9646687e48faf 0x1fda3fac8370fe9 0x22a43fc47f79192 0x1ff640787fc8ff3) (w 0x2d5a010c85d0041 0x3c4fb480f8dc2 0x14d431d8b309087 0x22b61ea89fe90d3)))))) (q (q (q (q (q (w 0x201445ac71306dd 0x234612583609173 0x1e72474ca87081d 0x243a482c105022a) (w 0x243a48fc90708aa 0xd8249bc9150cce 0xd0c5c2494f8492 0x254e218842b066e)) (q (w 0xcdc4abc3ed085d 0x2bba4adc9530fda 0x15942a5495f8412 0xc0418580de92cb) (w 0x25ae020835c92cf 0x12324b7c5130919 0xcdc16449739606 0x4a438043438686))) (q (q (w 0x27fe2d886d493ef 0x29be283850f0955 0x5da581c1070f45 0x2e1c1a14b3181f6) (w 0xc942094b57885a 0x191c324869e970b 0x8e411b828a978b 0x2f260ab80f4978f)) (q (w 0x1cca5e5c1070332 0xdba0a0c141001a 0x1f3c329473382d6 0x28a42f547cf8eca) (w 0x2f3e094836e979b 0x17aa5e8c7550fdd 0xfdc4434bd38b62 0xfc44504bd59266)))) (q (q (q (w 0xd721f8cbd507de 0xad43bc4bd586fa 0x3439642b5875a 0xeb626980ba801b) (w 0x10ca396c25d0c25 0x126a3bcc10b023e 0x3e43834bd788ce 0x6c00f87a497b3)) (q (w 0x96c1b84bdb802a 0x5400d87b497bb 0x26c0744bdf9386 0xfdc2164be18162) (w 0x30c05980de97c7 0x2f9e28785f097cb 0x2fa632386490d39 0x5d24fbc13313ed))) (q (q (w 0x4bc1b74beb8106 0x290e0ae8a4297db 0x1b525f7c7430395 0x175c2b04bf19402) (w 0xbcc17b86d297e7 0xbcc17b86d697eb 0x2fe637086ca97ef 0x5da5fdc0b31439)) (q (w 0x84c5f14bfd81ee 0x2f8e3728be297ff 0xcbe19787050ecd 0xd7a600c3dd06d9) (w 0xff45bc4c0386fa 0x2f8e10d8be296f3 0x21ea006c00d01fd 0x300a602c3bb0772))))) (q (q (q (q (w 0x1cf43f94c078776 0xa32605c1751813 0xeec3654c0d8106 0xdf41dd835c981f) (w 0x25a437589349823 0x11842454c1392da 0x305e32486d0982b 0x251a60cc3d10da9)) (q (w 0x271a60dc6dd0dc2 0x307660d894b0dd6 0x27144a486e51391 0x30243614c1d983a) (w 0x122a60fc1751813 0x13843684c218106 0x32611c5bb0bde 0x11421c4c2581d6))) (q (q (w 0x30a628a848c984f 0xa3258ec06f1639 0x47c3d34c2b805a 0x1d543f786c2985b) (w 0x5dc58b8290985f 0x30c63cd87f0962f 0x30ce1dd88db16c1 0x1b0a613c23b184d)) (q (w 0x30d62098a87950e 0x49c61bc5ad0ac1 0x2f6e4a28bda9873 0x1b5261bc44f186d) (w 0xd3c4e34c3b8b76 0x133c2d54c3d905e 0x19743654c3f8a96 0x11a621c3c51883)))) (q (q (q (w 0x149c0724c45899e 0x16944164c478192 0x7c21d4c499012 0x31363c387a09897) (w 0x313e18a831b0ec1 0x1f02628c6dd1885 0x267400f80150036 0x31560858aac98a7)) (q (w 0x1b6a62bc9e706dd 0x4746014c5987ee 0x9741464c5b8772 0x317e10d842c98bb) (w 0x19943684c61869e 0x3196227856098c7 0x27a437e4c67824e 0x27ba4f4c12f02ea))) (q (q (w 0x2f3436a49ef8ede 0x227c2de89c8979b 0xb2456b8c4098d3 0x31ae00d8c269883) (w 0x1d923e5c7130f95 0x1e82636c5bb0b62 0x2f7a637c5bb0b62 0x17aa5efc9c3003e)) (q (w 0xc3458447838f06 0x86c5bb8b7516aa 0x31c628885f096eb 0xd161a283390591) (w 0x1cd2639c23b06b9 0x310c1f54b2d965a 0x47408f80209887 0x22445ba881e98eb)))))))) (q (q (q (q (q (q (q (w 0x312a63bc8c1131e 0x1eda625c46308d6 0x31e64dd801f0036 0x17b263dcc570efd) (w 0x12822f6c6a30f7a 0x42c63a4c7d811e 0x315e1eb8c5698eb 0x31fe04785390941)) (q (w 0xf5c62b877f0821 0x320e085854a9903 0xa2a4b5c96b06bd 0x321e11f8c8584ba) (w 0x28a62f58a290da1 0xa32644c12f1125 0x1fc614476d8eda 0x121427185ee9853))) (q (q (w 0x4741b144e38a06 0x4bc1ea836e9917 0xf4c130836c991b 0x138426e860e991f) (w 0x39c01980e489c3 0x324e18f84129923 0x1fc264ac5130bcd 0x110c5c84c978f7e)) (q (w 0x81c28a85ee9933 0x39c01980ba9937 0x80c2f5403381ca 0x327e093837a993b) (w 0x2ec0744ca184ae 0x329628e85f69947 0x17c06a4ca78b9e 0x71405d40d589f6)))) (q (q (q (w 0x39c16f803b09ae 0x44c0ca403b81c2 0xedc5af41c5813e 0x255a5afc6e707d6) (w 0x2dec1d887ed068a 0x2b3e22a8ace92af 0x188c5bdc6bf11e5 0x2a7654e85ea9953)) (q (w 0x1b2a655cc970bdd 0x1bac4ab4cad8cc2 0x32be04b819492af 0x64a658c9df139d) (w 0x22c10a8cb38292 0x32de33386d6996b 0x32e61dd865517f1 0x32ee5df83eb0855))) (q (q (w 0x32f6475862311e5 0x32fe0c780590329 0x330632c82510c05 0x2d2a661c62911f1) (w 0x2d743084cc5823e 0x331e28086b096bb 0xdea664c4550aad 0xc4c34f4ccb84ae)) (q (w 0x4dc2a94ccd8cca 0x114427384ea999f 0x592273c9df0cda 0x4645a5405f80be) (w 0x86c1a1842682cb 0x334601e80de89d7 0x122a669c9df0aa9 0x1840ef4cd58f2a))))) (q (q (q (q (w 0x8bc4ad4cd786f6 0xf0e1e18ae092b7 0x155266cc23906d9 0x279c3f34cdb826e) (w 0x2ad604e8ab499bb 0x337e433819d1115 0x337a670c20902e1 0x10ca66fc1f103fa)) (q (w 0xf5c3864ce381e2 0x10dc66d4ce58b6e 0x33a634086da99cf 0x33ae36d830f03bd) (w 0x2a72671c11519c5 0x2a0c4b44a9d83d6 0x18bc314806d11ce 0x10dc24284870c36))) (q (q (w 0x336c4aa4487886a 0x10dc3148b049507 0x336c4204b05886a 0x33b62b2857312aa) (w 0x33b2677c4431299 0x1af44ae4ced886e 0x2df65be86c299e3 0x10dc5034cf399b6)) (q (w 0x33d635b895c940f 0x129c21b86750c2e 0x94c1b1461792e2 0x6ac1d0890319ef) (w 0x3cc67dc43319f3 0x33e60088cf899fb 0xca418f8af70c2d 0xa2a18fc9611166)))) (q (q (q (w 0x1f6c47386170c56 0xd8c3b1838d047e 0x104c1d383ab06be 0x1f142aa8369063e) (w 0x1f9c3c2875713be 0x258445984370fe6 0xc7e1e783d707a6 0x22dc36e8ce91881)) (q (w 0x187467a461792c6 0xc7c361861712d2 0x33e4219819f1206 0xf5c4b88ce3079a) (w 0x25444b685a510ce 0x258c2d0801e863f 0x77c0648cfb15ef 0xf3418f8819042a))) (q (q (w 0x338c4b685a519fa 0x1694433820312a2 0x219a18fc95112da 0x33ee1018cf98b4a) (w 0x25b418f85ad1476 0x77a18fc43712a2 0x3f40db4a3b81a2 0xc8c390872f015e)) (q (w 0x144b088b3189e 0xd7a002c4a50016 0x1447380fd871a 0x169443383a91206) (w 0x103c20883a7059e 0x65c3f987850e7e 0x33d2002cce302d2 0xe3446841b78c4a)))))) (q (q (q (q (q (w 0x240c0db88e7094b 0x1667180050d86 0x1c32390c8030da9 0x1c3621b8adb0b6e) (w 0x25c4002c00512a1 0x254467d831f0e1a 0x25b448e8587126a 0x4ec5f787b2863f)) (q (w 0xf540fb8a070b72 0x24740cb831f1116 0x1c943b5431f926a 0x1a6c14280c1065a) (w 0x1b0c16782f101b2 0x10441b681cd0bde 0x1d0c3dc87e7081e 0x1ecc4ef87850e26))) (q (q (w 0x7dc1ea8009094e 0xe3412582a68d37 0xdb4481861b04ae 0xea443347258d86) (w 0x38c0738759037a 0x206406080a10e46 0x1efc2f7850101b2 0x22cc25387250fe2)) (q (w 0xc4c389800912c2 0xbd405e840f059e 0x10440cb8743039a 0x3060fb83d50f0a) (w 0x3663f887bf0bd5 0xdb414281bd8d86 0x1c4c20880c111ce 0x3060fb83d50f0a)))) (q (q (q (w 0x7dc06087c30bd5 0x25c4002896c8183 0xf540fb80c10b7a 0x1649a89591116) (w 0xea409f87310eb9 0x10441b78c8f059e 0x1fcc3c28713081e 0x11bc4ae86230d86)) (q (w 0x253400f85d70ac2 0x112c22188670866 0x159c5e185a5099e 0x258c4b689511206) (w 0x2c00489611166 0x25540a681c902d2 0x6342b389508013 0x664219810d012e))) (q (q (w 0x80c10588671032 0x25c2005c14d03c6 0x4fe1eb80c18d72 0x2564002800b0012) (w 0x256418f8955126a 0x1222002c587123a 0x5421940099862 0x1b4244400b803e)) (q (w 0x25b42cc8950839b 0x6aa002c00505eb 0x25b218fc3a10772 0x338c1c5835f0776) (w 0x129e28a897288df 0x10d421b862f0911 0x239c3128cf08e4b 0x1cc610b818e8e5f))))) (q (q (q (q (w 0x1cb23b5c0a70321 0x11bc48148b3886e 0xd92002c00512a2 0x1b0a237c24b0712) (w 0x18bc39289619862 0xa1c36147258106 0x1f9c1b8817517df 0x277c09b87130e7a)) (q (w 0x159467689550f66 0x1c944a684430a96 0x16944ac886703fa 0x239c4a8896d05ea) (w 0xeec4a8877908de 0x173c51d4c3192da 0x323e2e886da9477 0x24740028c311081))) (q (q (w 0x338e2ed86da9863 0x277c66d4cf58cfe 0xefc3654cfb8fce 0x30c44814cfd8cc2) (w 0xd8c12583949863 0x3c41e38cff86be 0x310420086169a03 0x33fa681c963116e)) (q (w 0x341607881a90742 0x24d420783a719fd 0x277c35c8a8299ff 0x2af2541c4370fce) (w 0x239c683c94d0496 0x1b0c30d81b70c52 0x176c30b89691506 0xf341eb897115ee)))) (q (q (q (w 0x110c3044617833e 0x2c143648a83929a 0x342632a860295ef 0x92c1b18af712d2) (w 0x1b0c4aa861b0e5e 0x277c3f5879719b6 0x185c67f877f0f02 0xbd44ac8d0512a2)) (q (w 0x10dc680886703f6 0x247400288410b0e 0x3c44b68c31126a 0x9241ca46179206) (w 0x1e5e3bc835f06c6 0x6b40d583a11206 0x185c21989510b0e 0x254467c80051862))) (q (q (w 0x1fc57c400592da 0x17da30bc435086e 0x8b40c74af78a4a 0x30c62d0895095f3) (w 0x62a557c215155d 0x27e267fc2150142 0x27e609b843703fa 0x1aba680c4cf0a95)) (q (w 0x22cc4734d058cfa 0x31ec2074d0b92ba 0x343e0fb85ea9a1b 0x1042688c1f10bd5) (w 0x4dc2ac4d138646 0x2fb61f08bec8ab3 0x158268ac3d713e5 0x34660ae8d1788e2))))))) (q (q (q (q (q (q (w 0x180268dc07f02e9 0x9745604d1d8886 0x1c361eb870c9a3f 0x1b0a690c13702e9) (w 0x18a44b04d238fe2 0x1b744b64961960a 0x2534692c96112d2 0x2c143868c129a4f)) (q (w 0x25c456d87af0f32 0x1e6621b894d1a4e 0x239c13880951449 0x240c333862b12ba) (w 0x1b0c30d86d11826 0x277c38587e71006 0x24d421b85b715b6 0x25c4370896c8f5f))) (q (q (w 0x1e6449a87af144b 0x2c162b98b908f5f 0x18ac1b0824b11cd 0x1f9c67086c301ee) (w 0x336c3d989df0e7a 0x110c5828841026e 0x1b744b489511206 0x1c344b8843712da)) (q (w 0x34a631f8abc9a4f 0x101c1ca8d2b8496 0x110c58289511206 0x1ebc69389511206) (w 0x1e6648e80050f32 0x25443d7c44312c9 0x25c42de888a92cb 0x17ac2d686b91486)))) (q (q (q (w 0x25944aa4d278aca 0x1cf467080f70f32 0x34944b84d2d9082 0x34b44a6836f07ae) (w 0x2572692c91d0e26 0x92c31182a904e2 0xa244b288e7129a 0x104403680f70626)) (q (w 0x1cec3bf817519c2 0x8241b7877313ce 0x1b0c481813f0c36 0x25540028d250fe6) (w 0x4fe420891d0f32 0x161c144c5d70035 0x11ac2b285610b42 0x222c0ae8961129a))) (q (q (w 0x2544370897107c2 0x24d44b1896d1826 0x34b64b08c129a4b 0x16f40e587410e41) (w 0x15944a8472183e2 0x1d0636a85ad1486 0x25c4390888b1172 0x34b44a6896d0dc2)) (q (w 0x65c09f89351a4a 0x24743cc8955000a 0x1874678413f9082 0x1d02390c6c31826) (w 0x222c696894d1a4a 0x1c843f38a01025e 0x13fa390c935144a 0x150c29386010d4a))))) (q (q (q (q (w 0x33c57285610466 0x6ac00d82c108e2 0x258c32a85870b42 0x1bdc67c81ad024e) (w 0x1bd4097888b12a2 0x1c8420385e30d9a 0x1e644aa8841027e 0x3040028017123a)) (q (w 0x1bd2060c79912aa 0x175c2ec801b1862 0x1c8420380c10b12 0x210409f812f1116) (w 0x178c48e800512c6 0x2fca060c79912aa 0x161c0d3801b08e2 0x169448181171a02))) (q (q (w 0x5c4b189510ace 0x101c37a895502a2 0xa240d3413f8bc6 0x11ac2d085610b12) (w 0x25844a64289802e 0x25442b385a50512 0x17660a889631826 0x10960c684250321)) (q (w 0x25b2352ca1d084d 0x4fe4aa813f0bb2 0xa260a885a50511 0x255406086b9027d) (w 0x2d8a060c0050f32 0xa244b6413f8742 0x1b2a144c56712c6 0x25b42d28655027e)))) (q (q (q (w 0xa244a6896112d2 0x3040028951002e 0x176c2d0801a8513 0x17fc5c845d98b12) (w 0x6ac1d083630d96 0x45c2c3896d002e 0x25444b685a51206 0x1b2c1d08d028e43)) (q (w 0x25c44b486550bb2 0x17664b1870d12c2 0x176449a838b1781 0x25344b68903022e) (w 0x1c364a887210ae6 0x10ac390c1e30bd5 0x240c1e683bb0716 0x1ee449a836f12da))) (q (q (w 0x1ecc4ef869b0e26 0x222c09d85b9140e 0x65c14489550e1a 0xa26060891d000a) (w 0x11ba34dc7e70d85 0x1d064b6870d8776 0x145464d8acd090d 0xe841d18428890f)) (q (w 0x121c40c8b75034a 0xe243a0834b023a 0x1c944b088e712d2 0xd7a0d2c963116e) (w 0x31fc243cb090a8e 0x14e4034826b093a 0x258c45b86411552 0x25522a3c0950712)))))) (q (q (q (q (q (w 0x277c3df8a071a4e 0x187436187e70fe2 0x25740f8854712d2 0xd245ba8a971116) (w 0x151e1c48963116e 0x255430d846b1465 0x1fac6738ced0d86 0x1e663dc87bb13be)) (q (w 0x9ac25084870939 0x25a43208aa900d2 0x1e642f785010a32 0x2542a38819040e) (w 0x25344b188b70712 0x2c52243c017034a 0x275c4ef87e717de 0x151e21b813719ce))) (q (q (w 0x23c06f8bfb0859 0x2064061819b0686 0x81c445831f10ce 0x78c0f88cdf03fa) (w 0x275e00b8963116e 0x1cf40368bfd1559 0x25543e187990aca 0x239c4eb85470bd6)) (q (w 0x5c0d2894d090e 0x121e2eb8a42834b 0x69642081a51205 0x86c4a686171031) (w 0x33c2b081df0aca 0x6ac00d83a308e2 0x219c0fe85870b42 0x16940ae801712c6)))) (q (q (q (w 0x1ae44b885bd1116 0x1d022a3c96d0b5a 0x6dc4fc88e701ee 0x240c2d286c310ce) (w 0x277c4b887e712da 0x151c4aa8ce70b6e 0x6964a88841034a 0x6a0dbc5a512a1)) (q (w 0x6dc0d385d71862 0x151e00b89630b12 0x2341a685271085 0x1c944b088e712d2) (w 0x15841198565129a 0xe8c23880cf03be 0x16a400d815d0576 0x161c26a81a70356))) (q (q (w 0x178c00b89630d96 0x151c00b813f1082 0x30414481a512da 0x25b40db8005123a) (w 0x239c2ec8d06827f 0x1b0c143888b0c36 0x254448188ad02ea 0x1c4c39e87e706e2)) (q (w 0x4dc67387b313be 0x8244b6813f12aa 0xa2442081a5126a 0x1648e80050182) (w 0x2544002859912b1 0x3062e58a42800b 0x25b209fc62319e1 0xe2c0924005800a))))) (q (q (q (q (w 0x126a092c193031a 0x103a0d2c5290882 0x1ad20d3c3d503de 0x40c07a41b78696) (w 0x2a2400d4233828e 0x6c0054289941a 0x54468b400b92c6 0x11ac0d282888a8f)) (q (w 0x198a0d2c09302a2 0xf5c206428985d6 0x13bc27886da8bb3 0x198e23284988c2f) (w 0x32323a0c4430931 0xf5c1b7481993ce 0xca428b86a09087 0x27e6082843293af))) (q (q (w 0x184a503c3250d41 0xf5c3694a258f8a 0x2a2651586d69467 0x1aca54bc3c71715) (w 0x1c944a64acd8a3e 0x2d8e31e863b11ce 0x304c5c583bb1205 0x24d649a868f12da)) (q (w 0x2dd648e8ced141d 0x186c5f7c44b0c11 0x1e043f586550d86 0x1ae44b883d7081e) (w 0x5a43cb83a712da 0x239c1248209080e 0x253448e89350e4a 0x25644a889df16ea)))) (q (q (q (w 0x186c361479785ea 0x92432a8bee96eb 0x1b0c30d872f12da 0x1e5e4a887970fce) (w 0x1b0c1d389f50e5d 0x24743bf87e7034e 0x10cc5e4888b1032 0x247400287790f2e)) (q (w 0x17aa0d3c951126a 0x33b452187978b5a 0x254448e8725129a 0xbd44ac89350412) (w 0x206457188e69033 0x25b4445865516c6 0x24743f887bf191a 0x277c4f381a7126a))) (q (q (w 0x92c09f8a82834f 0x1954397813f8c36 0x25440d386c312da 0x1c9468e894c834f) (w 0x25b432a813f11ce 0x69c3f386c30c36 0xcd454c413f92a2 0x1b41438ad711ce)) (q (w 0x2d8c0ba86c31716 0x1cf43f386dd04ae 0x277c4b88b1512da 0x339c09b8ce50f66) (w 0x22dc21b813f12aa 0x24d4104891d12c6 0x4fe48182f512b2 0x110c3cc8af10935))))))))) (q (q (q (q (q (q (q (q (w 0x15142d2886703fa 0x2c481877908ce 0x25444b685a10b22 0x4fc4b48961129a) (w 0x69e17a8959123a 0x239c39d862b1a45 0x69c036809502ee 0x25844a680f70ef2)) (q (w 0x7f4481813f12d2 0x25b44a885a510ce 0x25720d3c2f512b2 0x186c30e849d08ca) (w 0x17c4361806d0a02 0x1cf43dc87e702ea 0x339c09b87b313be 0x7f40d3896512aa))) (q (q (w 0x16942d0800b10ce 0x2544221896d0b22 0x4fc4b48961129a 0x4fe17a8959123a) (w 0x110c0d3cbc31205 0xbd44ac8961129a 0x1d02397c13f1082 0x1d06231851f0c76)) (q (w 0x69e09f81a71081 0x239a3bcc6830d59 0xf841258ad104ba 0x1af4445860312ba) (w 0x5442b085ad0bae 0x22dc4818233096a 0x4fc4208005123a 0x1ae44b889690caa)))) (q (q (q (w 0x1f9c3e288b28f33 0x18c436188e712ba 0x1ece48e861b0c7a 0x11c421982331205) (w 0x69c22587b30f32 0x4fc4208567000a 0x1644005872f12d2 0x19fc35540058b42)) (q (w 0x12144b885010dba 0x1fc44ef879b15b6 0x10d421b86c30fce 0x69e32a82f512b2) (w 0x239c301824b1205 0x1ecc32a81a70c5e 0x27e455641a792d2 0x69c51b894c886b))) (q (q (w 0x103a0d3c9690f66 0x27c21a472f8406 0x110c2b9849f0126 0x27c12a8abc886b) (w 0x13b42518b91014e 0x19842218573086a 0x69c4b0894d1a3a 0x1644005800512aa)) (q (w 0x210417a89590b42 0x18cc685413f827e 0x1f9c3e2861b0c7e 0x253409f861b0d86) (w 0x144aa81a712c2 0x2c48e82f512b2 0x126a002c5a10b22 0x5442b0809309de))))) (q (q (q (q (w 0x16002896c8017 0x1ac209fc5b90bd5 0x144a841a78c2e 0x10d629a84a2800b) (w 0x16dc3ccc6bb12e1 0x1afc4ae47b3800a 0x219e0828aac9033 0x53c445c0930325)) (q (w 0x25445c889029167 0x247635f8004916f 0x10dc5be87b30aa1 0x159c4ac89550c46) (w 0x25423d9c9510ae2 0x22dc3d9894d0ae6 0x128a3d9c91d12ba 0x45c1b048b7814e))) (q (q (w 0x178625885e0923b 0x206600286231031 0x25c456d86c112a9 0x277c17a89590d76) (w 0x1421b86c30fce 0x24d608b8c0685eb 0xbd43d9881919dd 0x40c1b042f592a2)) (q (w 0xdfc1af47b38496 0x257632a86f49033 0x21024b0c37f11a1 0x126a392c2f50e4a) (w 0x7c3d149658136 0x27e64c7801b002a 0x1e8a541c3fb170d 0x294254cc1030226)))) (q (q (q (w 0x1af423a4a518662 0x11412a4b638c32 0x2f2630082e316fb 0x2eaa5f7c3c710c9) (w 0x82455f4bab8a42 0x2fee31486c2957f 0x5400d801f0fe9 0x42c07a4bfd90a2)) (q (w 0x2cfe0778b3e9827 0x6a1d1c3a30355 0x26ca618c51d0a52 0xdba63fc6230c52) (w 0x31e266fc9e7026e 0x76263cc9bb002a 0x15cc0ca4ce78746 0x7d42f74ced814e))) (q (q (w 0x28c2bb4cef8a2a 0x1a2a678c18b031e 0x117a27ec30f09fa 0x16dc2a94d0389ba) (w 0x203405088a29a0f 0x2d3a685c329064a 0x228a68bc70b1006 0x1e32691c62512c2)) (q (w 0x2e9e0a78145174e 0x1ec604184550f61 0x184a692c5bd0bd5 0x1842693c23908aa) (w 0x34be4658d2d8cce 0x18ec3198d3191aa 0x3032699c61b0472 0x34c2606c2370472)))))) (q (q (q (q (q (w 0x303445186350c7a 0x186c11c8d331176 0x1f9c3e287f30eae 0x34d608f894e9a63) (w 0x304269bc565141d 0x16dc2f54d398496 0x1fc446187bf1a77 0x80c2fe86c31786)) (q (w 0x24d448e885b115e 0x236430d88bf14f6 0x237269ec8350702 0x34f669e8d3f8d76) (w 0x1aec46e8d310d85 0x2f1a698c61b1a7a 0x166445f4d3d864e 0x255c11688349a83))) (q (q (w 0x34f414688d500fa 0x256c40682370472 0x350e46782350dda 0x34c44638d4111b1) (w 0x40c089878c9a63 0x92401a82aa9a8b 0x1e3402c8a209a8f 0x34c407783791a8e)) (q (w 0x2b5c46c4a2186fe 0xdfc1ae88cf046a 0xdec18082a69a8f 0xdfc6988d4704d2) (w 0x4c45624a219442 0x25841258a209a8f 0x352660388d89443 0xc8c3328b791019)))) (q (q (q (w 0x1f145e386110626 0x21fc3f987e70eae 0x2e9c41a8d470d86 0x8e41bd8d49115e) (w 0x1aec46e8a211146 0x232c69186c11186 0x17fc24e4ba78d7e 0x235440685390d5e)) (q (w 0xc8c03688bb089e 0xa346068613064a 0x1f9c3ab87c5178e 0x8dc11c86c30fe6) (w 0x35244574d4b9146 0x348c5108d311a96 0x1abc01e8b949a97 0x62c29c822101c6))) (q (q (w 0x1b445d88d5101a 0xa3469383250646 0x1f9c3ab87c5178e 0x352445786c30fe6) (w 0xbfc1bc8d4b106a 0x8dc11c8309060e 0xadc51088a31a62 0x348c36088c306c2)) (q (w 0x103a1bcc6bf1196 0x29e43c2885b03d2 0x21fc36188d90fe6 0xf341f683fd115e) (w 0xe9c6918379174e 0xde635f835f1196 0x5c25cac573141d 0x2de402f4ba79812))))) (q (q (q (q (w 0xc4c332880d0622 0x5cc5e3861100fa 0x1f9c39e87570f8a 0xddc07786c30fe6) (w 0xde407b8239024e 0x228c35f88cb0c4a 0x17e36081691442 0xff44578d4710fd)) (q (w 0x237402f837b07da 0x17e36088c30d76 0x184c036844f00d5 0x352608b88be86ef) (w 0x17e1bc805f106a 0x47c6a5c10b0f19 0xde402f8273117e 0x1f141bb817680bf))) (q (q (w 0x1fcc3f380cd0e7a 0x2e9c361887f024e 0x9cc69f82391a8e 0x42c42d878d03f6) (w 0xdf4457811f023a 0x17c1c0883501ee 0x22fc51088a30c4a 0xde635f88ca86ef)) (q (w 0x1b04461437786ee 0x1f563c387d48f1b 0x2a3a1bbc3770f19 0x30bc6064d3f8dd2) (w 0x353e32a88d89a9b 0x235440685390d5e 0xc4c19283230cca 0x1d5c3e28bc70c22)))) (q (q (q (w 0x354611c87f30fce 0x348c6a686c31176 0xddc51088a31a62 0xdf44578381106a) (w 0x22fa02fc37900be 0x34c41bbc8d9146e 0x18ac46a862f1176 0x39a1bcca211146)) (q (w 0x300a51bc53b0456 0x233c11a8b091a92 0x15d44ae4d2380be 0x14e435986af0942) (w 0x348c4578323101a 0x113c332866711aa 0x349c30986111176 0x1afc46e88c31196))) (q (q (w 0x1f1469886bb0d82 0x1b45e383130fce 0x1b0c3f98757051a 0x228c1bc82370472) (w 0x1ba446c495d9442 0x231c2db86d09a47 0x237433287e71402 0x203429c86af0cf2)) (q (w 0x8dc11c828d00fa 0x2f1c19288d50626 0x354446587f30eae 0x353445d86c3115e) (w 0x228c4ae8379106a 0x1ad46918d311442 0x22bc19288d50a72 0x22ec5e383131a62))))))) (q (q (q (q (q (q (w 0x20d403e880d1a9a 0x1fcc3ab828d12ba 0xde411b82390d86 0x23624aeca211146) (w 0x1c842134d239a86 0x1f9c50086d5079a 0x2f1c18987f10f7e 0xde436187f30eae)) (q (w 0x2c241be8a211146 0x237411a805f119e 0x348c46385b70d76 0x17e1be86bb11ba) (w 0x1b0c3f9875712ba 0x257651088a306f2 0x1b0c3f9875700bd 0x17e51088a306f2))) (q (q (w 0x22bc1928d4f11a9 0x1d5c5e3895d00be 0x228c1bc86c30fe6 0x232a02fc78d1442) (w 0x1f40bb43798c22 0x257635c88dc8f1b 0x28863158325178d 0x228c31286bd1195)) (q (w 0x186c1258d089a47 0x350e559895c9a63 0x1f243084d4f8472 0x35141af4d518ee2) (w 0xaac136827115ae 0x18a469888d49aa7 0x355e4f3869a9aab 0x2af445f4d599566)))) (q (q (q (w 0x357645d8d5b8496 0x353c1b881371185 0x18bc4514d4f8472 0xe2452f4d559aaa) (w 0x235431588a31abf 0x154a6b0c3bb0caa 0xeec52f47118e22 0x35961288b0e9ac7)) (q (w 0x20d26b3c2170855 0x1c4c6a14d4d9a9a 0xe2445786c30fe6 0x8e44618d4d1146) (w 0x228a6a1c05f1156 0x115460688cb0c6a 0xdc43b88b150eaa 0x22ac11c8d43026e))) (q (q (w 0x303630d883500be 0x8e46a1cd5706e1 0x34cc46e4d4d8c36 0x1b0c3f387c50d72) (w 0x22ec6a681371186 0x17c455861b181a 0x317c4064c0d906a 0xa345e3807d0626)) (q (w 0x8e436187f30eae 0xe244518d23046e 0xf341eb88af0776 0x230c41a805f1156) (w 0x2ab45218d4a98bf 0x22fc2d685651a6e 0x1b0c6aa88bb0daa 0x279c38987e7100a))))) (q (q (q (q (w 0x17c4558c5f19b2 0x2ba443f4c5f9186 0x17c455823918be 0x2e2a574cd41118e) (w 0x2ba44ae4c5f8776 0x2bc424e495d9186 0x216c0fe817500da 0x22fc22784430b4a)) (q (w 0x1b0c6aa88bb19b6 0x1cec6068d41118e 0x1f9c3b987bf0e16 0x257409b837113ce) (w 0x8e402f88ab106a 0x35541bb88ba917f 0x2f0a1bbc6c30c36 0xddc46a495d8886))) (q (q (w 0x279c3aa87e71442 0x18ac46a47718ee2 0x21a574c6c306ee 0x19d419187db0e3a) (w 0x184c22d828d178e 0x116e3128d270c22 0x1f1451086b71196 0x2ba43f987e70eae)) (q (w 0x2acc46e86b91186 0xe2c45188af0ee2 0x8e445f8169071a 0xacc11b80070006) (w 0x116a3b8c05f1156 0x8dc00380030472 0x1f143f987570566 0x82c40640038fce)))) (q (q (q (w 0x2a3c28085390bde 0x19942a788bb0c82 0x8e430886131a4e 0x1fc43df87e70f8a) (w 0x4dc00188a31a62 0x350446386b91186 0x1c4c1b888dd0d1e 0x8e402f88ab0fe6)) (q (w 0xe62f88af06ee 0x1e4f387e706ed 0x237400186b71195 0x1c11c8ab28007) (w 0x22ac0018c5f115e 0x356c451400380be 0x355431580079176 0xc46a86c30c36))) (q (q (w 0x29c1258d52846f 0x187445d88a31196 0x8d430d8d550c56 0xc46a8771119e) (w 0x22bc1dd84288567 0x1dc45e38a210626 0xf343ab800311aa 0x8dc3f9871319b2)) (q (w 0x116e159805f1156 0x20341358d4519fd 0xc4c6858329054a 0xf1c42d8203186a) (w 0x233c11a83a715ae 0x23543b88d41118e 0x8e41b881270006 0x116c451824b0566)))))) (q (q (q (q (q (w 0x1c4c66c83d510fe 0x17c45582370fe6 0x8dc6a480fc846f 0x22ba11bc45b1146) (w 0x116c45182371ac6 0x1dc452f42378ee2 0xc4c21442b38776 0x1d5c66c8bc7079a)) (q (w 0x2ba431587f30e26 0x22ac1dd82b31146 0xc46a877100be 0x2ba45e88a208567) (w 0xacc457800311aa 0x4dc35c88c28007 0x186c6aa8d5c88b7 0x353c4f387e70d86))) (q (q (w 0xacc45780031146 0x17c4558237106a 0x8de10585f08007 0x18fc30142b38a32) (w 0xc4c58f47718496 0x22fe69e8bc7101a 0x22fc547ca5f1145 0x33641e683e110fe)) (q (w 0x1b0c3f987130eae 0x22ac1dd86e111ba 0x2a3a45fc00300be 0x1b0c3f987571442) (w 0x1842547c8bf115e 0x1a141bc4ae98f8e 0x17c21bcc2390cca 0x9b446586110d2e)))) (q (q (q (w 0xf3406383790622 0x20344e6840f10fe 0x1e143e287bf1146 0x1fc418983250652) (w 0x1b0c61a87f30fce 0x23721bcc2030472 0x216c10183791556 0x2a3c1d38ad7078e)) (q (w 0x8d411c88bf115e 0x231c02f88ab119e 0x1af469742359a82 0x1b0c46187e70f8a) (w 0x22bc1c58835026e 0x17c455823907ae 0xe3422d883486f3 0x1fcc3ab8a211146))) (q (q (w 0x237437088af0d86 0x355c66c837106f2 0x17c4558239046a 0x356446e42358006) (w 0x235437586dd115e 0x17c4558239046a 0xddc37b42358006 0x279c3f380031a82)) (q (w 0x22ac20382391566 0x1dc202fc8dd00be 0x18a445188bb1ac2 0xc37588d50c56) (w 0x18ac31480068473 0x22bc02f86dd11aa 0xc11a861b0472 0x1e2d686da8007))))) (q (q (q (q (w 0x1dbc369405f8cca 0x113211cc3d7046b 0x16b45ad437789a2 0x116e1c68cfe86f3) (w 0x1a92001c00311b1 0xebc52f44d1842e 0xfac5b446a58712 0x1dc665d8bbf1612)) (q (w 0x62a406c5731559 0x7c409f48358122 0x21fe33f8acc90b7 0x2e2a451c44f1655) (w 0x1c7453748ab8dba 0x3394683471d8112 0xe3c6b348af826e 0x22fe1998b589177))) (q (q (w 0x17ba461c5b715d9 0x49c2a948c78a02 0x233e022844c9197 0x2356115853b0bed) (w 0x2102001c003114d 0x75406a42f585ea 0x75626c828881ab 0x33f2060c5690181)) (q (w 0x45c54c42898dc2 0x219e2b988669083 0x253a434c56f10d1 0xd3c5f148a786fe) (w 0x237636e8a9691b3 0x1eca3a0c5650e81 0x15b40d247b3871a 0x1f3e32387ce834b)))) (q (q (q (w 0x1dc24a7c62f1951 0x1b9462147718dca 0x256e376895a9443 0x2d5a273c5c109cd) (w 0x14142734a8f8426 0x2a3e1e08a8e89cf 0x2a5e00180fb17b1 0x32f254cc01f18d5)) (q (w 0x9741b84aab9712 0x2bb608588d0959b 0x1552467c4cf119d 0x2c7e22a8b098256) (w 0xdb24fdc9fb02e1 0xbdc3084b2b8732 0x2d6622a860e96af 0x5ca565cacb0fcd))) (q (q (w 0x1aec4e44b69826e 0x51c3da4bc79262 0x33741b74bd182a2 0x2f8e22a855497b3) (w 0x4dc2f88cd30f71 0x78410781aa981b 0x4e41b84c4383be 0x32a617c867698d7)) (q (w 0x32ba65dc2cd0481 0x40c0c74caf8226 0x16e44d14cbd828e 0x16dc4504cd98b7a) (w 0x234266cccd91126 0x33f61c58cdd822e 0xc3c341847300d5 0x348e2e185529a17)))))))) (q (q (q (q (q (q (q (w 0x80442c4d278276 0x7d44044d2f9016 0x1ff2697cd2f03d6 0x20a400d8015003e) (w 0x1a8416887ce9a63 0x28ac5ad4d338d3a 0x324e1028c929457 0x34f602c805d0ac1)) (q (w 0x25923eec7dd0dad 0x16fc3684965888a 0x348e0988d229a83 0x526a2c79308bd) (w 0x1bea6a4c5310a4a 0xc37f46fb8006 0x1c2600187088dff 0x1c1a380c0030e01))) (q (q (w 0xc3b047078006 0x1d8e00187628ec3 0x1c123aec0030eb9 0xc3ac47058006) (w 0x50600181408eb3 0x313a531c00314c5 0xc1974c4f8006 0xad600182b4865f)) (q (w 0x3092006c0030019 0xc4fb4c258006 0x27de2c285de8007 0x352e18985010d69) (w 0x3b607580ed0395 0x72e4c185151059 0xb9e17382db0d5d 0x22438bc6fb0e2d)))) (q (q (q (w 0x353e28986a09a9b 0x7c00a801b0fed 0x14ac3554d539352 0x1c242554d558cb6) (w 0x104c1e78c4e9aaf 0x1fac3614d5b881e 0x1a7c6b0c7df1abb 0x358e429864f0626)) (q (w 0x9743f387c50c21 0x10a45208d678d86 0x1b8420386651ac6 0x1aec41e83bb17f2) (w 0x213465c88530c3a 0x2a744184cb98d6e 0x20cc09d88470b4a 0x2ff42e685db1096))) (q (q (w 0x32e436d85ad0b0a 0x1aec35c883d1092 0xeec5fc84d50dc2 0x2a7414483ea953b) (w 0x1ab254ec83710a2 0x8f457d4cb98c7a 0x54469e818c95f7 0x1af423b85609ac7)) (q (w 0x35ae1c581c49ad3 0x35b62e084510aa1 0xd726b7c13113f5 0x16bc3d04d7186fe) (w 0xbdc3394d738b6a 0x44c1c08b4a9aeb 0x2e617580b89697 0xf541b78a4b1399))))) (q (q (q (q (w 0x35de1bf8d3485d7 0x35e64dd834b11ed 0x2e326bdc64b0d95 0x35e220ac415083a) (w 0x34726bec62f0c52 0xd7a6bfc64b0c66 0x35fc4bf4d81822e 0x361608788509b07)) (q (w 0x117a6c3c08312fd 0x1fca6c4c7a10f0e 0x362e36187758eea 0x6526c6c117131d) (w 0x1df26c7c19301de 0xdb26c8c145029e 0x18946bc4d9384ba 0x192c68e4d798c3a))) (q (q (w 0x263a6cbc97f1b2b 0x303c4894d999b2a 0x5d26cdc64b137e 0x1bac4df41ed83da) (w 0x1df26cfcd9b1b3b 0x36866c7819302a2 0x368e3218443131d 0x8fc30186070c16)) (q (w 0x26ec310864b0516 0x36644bf4da591ee 0x36445fe80831b4f 0x12cc6d18603008a) (w 0x182c32584bd0972 0x23dc12e892d06f6 0x277c6914da384ae 0x267444d86c30fce)))) (q (q (q (w 0x1df436089c302b6 0x300c5fe80ef0d76 0x12cc15e82551b22 0xdec31084bd0972) (w 0x95c47b825d125a 0x364412989129b23 0x26ec3258da30c0e 0x8fc5ea89129b23)) (q (w 0x9744968d910522 0x188420a83131b4a 0x108447b8d9f1376 0x26ec3108c2f0846) (w 0x10566cd88f71b3e 0xa3a6c8c1050ef9 0x30cc6bd4d9f84ba 0x1df26d1c2c3137e))) (q (q (w 0x1b846bd4da58292 0x36a616189bf1866 0x366a6cac63f1b29 0x28c26d5c9bf0dc2) (w 0x1bb46a985191ac2 0x34c41898d791b36 0x12cc25e84b90692 0x26ec6d589c30cce)) (q (w 0x10564df84150696 0x263a6bcc4550909 0x4dc56c4d959b2a 0x1fc1a488289b57) (w 0x35f4610848b11ee 0x18e431b83549b5b 0x35163848d448c73 0x26c26d7c6311361)))))) (q (q (q (q (q (w 0x26c26d8c4150c66 0x169443b4db38d7e 0x181c021844c9b6b 0x36de32584b306ca) (w 0xa4411f835d1225 0x23dc6d8897f0106 0x1d5c21184210626 0x186c6cd86c30fe6)) (q (w 0x12cc25c84bd17fa 0x108620a89b10c6a 0x1af44968b211339 0x113c30c86bf04ae) (w 0x34c44dd85171b5a 0x108432683490696 0x1fc43cd87f30e26 0x10544d88d7d0d86))) (q (q (w 0x12cc25c84bd17fa 0x20c5618290882b 0x1fcc3ab841511ee 0x192c1898d7d0d86) (w 0x12cc25c84bd17fa 0x10562108da70842 0x10864bf8d7f131d 0x2b0e3018b7d0c01)) (q (w 0x270a590c1390aa5 0x113c2a84b7d8d6e 0x40c089877c9afb 0x19c0318c429aff) (w 0x1846214da7802e 0x6aa6d6c01700ca 0xd7a6d8c10f0206 0x244c1c581171866)))) (q (q (q (w 0x16a220ac4150586 0x12cc4df8da30dda 0x10544c74db9897a 0x2d960328b64882b) (w 0x36ee0a381050321 0x36f6033806315c9 0x14ec35586e9137d 0xd4c325864d1b7f)) (q (w 0x105416182bd06a2 0x11d424886009b83 0x226a23ac64b0972 0x155a248c41103ee) (w 0x310c44d813b1a2e 0x11b403380630afa 0x177423a85b7002e 0x270c4968405133a))) (q (q (w 0x113c35b86bf0d7a 0xb0c25e84b9058e 0x37044d48415128a 0x4ec0fb8c8088eb) (w 0x78410881aa9887 0x226c68bc1df03c3 0x5c03280611886 0x101413c899d0bba)) (q (w 0x1afc35e89c3125a 0xb1c32686190d6e 0x26a418984bd0972 0xb0c15e83511b82) (w 0x36f26e1c415128a 0x5c033806303c2 0xb0c1638405097a 0x320409b885080cf))))) (q (q (q (q (w 0x251418981e3042a 0x3c421d41e1882a 0x4dc64040f18086 0x33942ab4c818412) (w 0x3c45574ce58b6e 0x128c672812703b6 0x78464088510146 0x226c0338b630a72)) (q (w 0x2b0462185dd04ae 0x12e4469864d0a9a 0x37044d48313097a 0x251415e835106a6) (w 0x270c6e18475089e 0xb0c1638405125a 0x1af44ce4067882a 0x1dfa033c06701e3))) (q (q (w 0x19a0f0c41117e2 0x1b0a033c6b70d7e 0xe9c5c644759772 0x2514189841311a7) (w 0x18c40334ac1882a 0x105416182bd06a6 0x2b8a5b1c63500cf 0x2e364898ae38c96)) (q (w 0x21da033cb6300ce 0xf5c5be4b639b0a 0x310e05d80e096fb 0x26ea640c1151b21) (w 0x3616414834d13e6 0x10544a289a90416 0x26c26c8c0671362 0xf5c500806713e6)))) (q (q (q (w 0x26fa6dec415128a 0x20a40ff88770b3e 0x36446de89bb069a 0x251418983d70822) (w 0x1fcc3c28a01082a 0x19c6c289b09b23 0x9243be4d859402 0x62a6e0c1431b7b)) (q (w 0x370e1c6810f029a 0x37161eb86b91385 0xf2a6cbc6231b2d 0xaf41ae8361021e) (w 0x1c046374dc7858e 0x372e1ed889a9b93 0x1c4c6e6c25d1565 0x36fc4d44dcf8fe6))) (q (q (w 0xd4c1a8864b0c9a 0x10545c682c3057a 0x345e1e68d169b7f 0x97c075802d0281) (w 0xa3c148817502ee 0x189410480831b3e 0x1b046e6892c84bf 0x189436187f30e26)) (q (w 0x2e3403389b111ee 0x273a6e6c415128a 0x37344ce8dd18b6e 0x25fc36187e713be) (w 0x26c43128dbf1b32 0x36fe5c688f700ce 0xc4c1e683ff0921 0x270a248c415128a))))))) (q (q (q (q (q (q (w 0x36fe6df8dcd8d76 0x24b26e9c64b0c05 0x8fc6e94dd595d6 0x1fcc12e87570516) (w 0xc4c6df86c3125a 0x19c4d888f70c4a 0x1c5c0434dbf971a 0x117409e8554810f)) (q (w 0x374e4e7899c8e2f 0x1244496825d1ba9 0x1c4c3c280671362 0x374a248c6c30fe6) (w 0x193436d86b90b5a 0x375610484109ba7 0x1f9c4ef84911ba5 0x186c03389b10d86))) (q (q (w 0x18ec4bf44919b7e 0xa041a984911baf 0x36fc20a82c3057a 0x2d8e1018b628923) (w 0x36fc248863f11ed 0x19c6e989b08923 0x374e36187e713be 0x374c1e688d30819)) (q (w 0x25fc36187f30f0a 0x10544a283130922 0x11d2248cdbf0c36 0x36fc30d89450626) (w 0x2ad43be4475882a 0x33fa469cd8f196a 0x2952080c1010286 0x62c0df81d70db2)))) (q (q (q (w 0x1b66061814901c2 0x73c0e386c70df1 0x2cf4058810d19fe 0x125c08086d90efa) (w 0x214444d887711a6 0x78c10481f70406 0x178c4a284b90966 0x73e2d2898e821b)) (q (w 0x37144ce84551819 0x251442886bb125a 0x43423a80671362 0xd5c1a982a30542) (w 0x144c20a82bd0586 0x124435389bb12fe 0x45c1b244759b7e 0x30d448983a71b6e))) (q (q (w 0xa7430d89450626 0xd4c15182a1021a 0x1a9c15e82c306ae 0x11d420a8dbf0922) (w 0x124435383530c7e 0x36fc20a82c3057a 0x45c2b88cbe821b 0x11d6259844d0efa)) (q (w 0x654248c571131d 0x26a436f89be8db3 0x11d43034ab5821a 0x244c32587b30226) (w 0x21da23ac22b0db2 0xe9c209859f03f6 0x10544a283131af6 0x1e1423a8851137e))))) (q (q (q (q (w 0x18f41ab86c30fe6 0xa8c14e82a10c7e 0x186c20a82c3057a 0x4344d48ab51b7e) (w 0x367c35d892c853b 0x19c4d883130106 0xf5444d42a38eae 0x1b6c35d85d1125a)) (q (w 0x279223ac64d079a 0x1744496889b0276 0x193436d86bb0b5a 0x2a5236cc6b9133a) (w 0xb1c16184030922 0x26c436c86bb082a 0x1fcc361449180ce 0x25fc24888510546))) (q (q (w 0x23dc1a986a90c76 0x105416182bd053a 0x26a455a8dbf0c36 0x5342b0410d821a) (w 0x270c6c887e6853b 0x36fc30d86c3021a 0x36fc30d8d588547 0x10544a2810d1386)) (q (w 0x26c415188f704ba 0x9743ba42a380ce 0x1b6604182908923 0xa8c55ac6c11259) (w 0xe9c6c6835e8547 0x10544a28313081a 0x2cf66df861b150e 0x8fc148863b1b0d)))) (q (q (q (w 0x36141ae88f706a6 0x10442068205074e 0x1fcc3f387850eae 0xf3459e88510d86) (w 0xc4c16182bd06f6 0x10544a28dbf0c36 0x21da606c10d1386 0xe9c20981fb02ca)) (q (w 0x5543c2877d12d6 0x1b0c44d87f302b6 0x186c18988511a8e 0x270c20a89451b7e) (w 0x3034151899d021a 0x2cf40a58dca82cb 0x270c20a894502ca 0x15ea0b2cc0d021a))) (q (q (w 0x1aa435385f70c76 0x226c10e8dbf06a6 0x4344e188511a8e 0xd444a282a3133a) (w 0x1aa616182bd082a 0x16b42a884551bad 0xd4c03389b10d52 0x1f9c4ef82c3057a)) (q (w 0x186c151899d0d86 0x2b02354c4151b7e 0x1b0c3f9878503f6 0x10544a28dbf0c36) (w 0x21dc2cd86a89583 0x36fc1a986a71582 0xb0c15e841510a2 0x1aa446189a88d53)))))) (q (q (q (q (q (w 0x214436187f10f7e 0x186c0b282a10702 0x270c20a89451b7e 0x596151899d021a) (w 0x244a150c3cd193d 0x36143f3416582ca 0xd5c06b83530d86 0x36fc30d82bd0586)) (q (w 0xf5c08689c3082a 0x4344e18165125a 0x36fa151c415128a 0x1b0a151c2a30c7a) (w 0xa8c47b83579b9e 0x36fc30d8165125a 0x10544a280671362 0x9f2086c10d1386))) (q (q (w 0x9ea0b2c05b052a 0xa5c14942958d82 0xa5e51287e68527 0x188c08682570d86) (w 0x192c14942a388aa 0xa8c4bf4293821a 0xa52151c0671362 0xb0c151899d0526)) (q (w 0x126a151c10d00ce 0xd4429c81650886 0x9f403482bd06a6 0x105408682c30546) (w 0x345c0f0416580ce 0x16dc56482091136 0x15cc4d485dd10a2 0xb1c36681650ade)))) (q (q (q (w 0xd4418984bd0972 0x5c20a8945057a 0x267413e806100ca 0xb0c08682a3052a) (w 0x189436187f30f0a 0x373403389b111ee 0xb0c033810d04f6 0x298a032c98f0526)) (q (w 0x8245b140678cd6 0x5963e28b58821b 0x4dc1eb88b90dad 0x1834568427b8b6e) (w 0xf5c13d85b719ca 0x2b8c47b427b826e 0x1df40458da08527 0xa561148cbd195e))) (q (q (w 0x179a151c3b910ed 0x1aa628984158b6e 0x226c43b80a111a5 0x7dc10188511052) (w 0x234e0f182090416 0x104a560c111031d 0x2b1c5ad47838f06 0x2adc1484ac788aa)) (q (w 0x2b8e0318476956f 0x156259ecd9b1289 0x36744a245598b6e 0x309259ecb3d1376) (w 0x18ec3574b59805e 0x26a429d882896c7 0x2d8a606c209040a 0x25fc032864b0c9a))))) (q (q (w 0x1fc43df8af11376 0x26a459e82090d86 0x21444dd89bf0dd2 0x327c30d8d98993f) (w 0xea46da4c9f92fe 0x17c2657c3d1081e 0x313c12f4ce58a16 0x258c32285bd18da)) (q (w 0x37444c78caf0bd6 0x1d5c3c286dd1386 0x1fcc39e87e713be 0x1b0c3f887bf19ca) (w 0x82464f88f70c5e 0x1ba44d48851167a 0x26ec6d789bb137e 0x4bf))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012062339038109700),(2,1491011),(3,1153061708312854623),(4,13909313446075121041416),(5,534855084371945943980223701127),(6,2435096330065307287556),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,515044718053547161499015979150),(29,7674566192526900969608),(47,1153061705090981983),(50,1925297),(51,18777597050402363529304283675741339692),(67,178283313818643190094904737796),(92,1067465272343003277),(96,1013428127148531847),(106,122607224676495),(108,207264452165664),(118,86441664369572614550757395),(120,15772475478),(126,846776247090618516),(128,55616823417928518548480145),(134,8670784948096169680929),(146,35893456234921920675547322936431018116),(159,1585320400987095071),(160,212945636025492529259076435972),(178,15237506058024617959497),(210,8634089654623218638983),(211,633902378027517763353822347440),(219,77380144848956864553558185),(222,57181114974240),(226,65289410679069454651039877),(229,1135017066924613713),(230,12101681162681919782980),(231,16980467869),(234,138554573168781),(240,4685896368825487982624),(246,10330316306611169271816),(281,968373436022988947),(282,170982581846078),(283,1585320400517603345),(284,1400689310483095607),(288,160531650748420),(298,810742502202318980),(303,9482684927903521767536),(306,10847144907794660253702),(307,10847144912193109417990),(316,819750800968704134),(317,38387195238940657437827097),(318,1035923583082487942),(319,1035927981531652230),(324,140204712665261),(329,129208187002920),(330,581897108391357166768429932689),(331,1697914241036107814),(334,8191327264457341788313),(336,828762947890700311),(337,1058452027989205020),(345,1585329197751476241),(346,3910984495092619116572),(368,1153060604975915181),(371,8892402627796626940069),(373,2398346975798534316054),(378,548888),(382,130870278536229392593764366),(399,8043649714781443809426),(407,277330607695589446404865884176),(417,8633945523490613641361),(418,8892384591956164354210),(427,4685941425712683999273),(437,19647332212727234408218646),(443,1067469673342738564),(444,1720497661725778023),(462,1878035133500973082),(465,981889732597473426),(470,887303695062114436),(481,101167217877149),(501,9408893426020367302818),(504,869299739899117598),(522,1585336894333050960),(528,15772475464),(530,77681453772958617790742664),(537,80273342496835),(538,72846340934460285912645768),(540,887298196832829572),(541,896305396087570564),(543,178125984538628),(550,954875284611965060),(557,54710129053215347442876561),(559,12027736546106405347334),(560,12027736550504854511622),(567,869298094323605652),(569,1035945575865450695),(570,9445881512851986194495),(571,1035941177416278150),(572,1035945575865442438),(579,7969961827575354613895),(584,1697913688528707625),(587,72544146368541726703468748),(594,99517144965268),(595,31435650307130816536387592),(597,15053020595190753755202),(599,923326993851793540),(602,932334193106534532),(605,986377388634980484),(607,119860593524899),(613,9445818464106941358256),(616,4746561748935957752424567479197849),(624,1612345848116158543),(625,871608923411475773052359835680),(627,15237582624165011775561),(629,4746561749540568281227065086435473),(638,131957436235919),(675,8191327264457945718919),(684,103367843486942513972305945),(705,230903750811674),(748,11806488200064943972400),(752,9371954918370355814558),(758,279807093712985205292776423456),(779,1153061706366836926),(796,70428452293635046798360720),(809,200118431744044),(817,70126220906302428560302276),(825,13503521126143398363182),(826,13503584177088541343790),(827,13503584176538181550126),(836,1144046262788341934),(837,1080995317645164718),(838,1144045712428351662),(845,3375208),(850,106115422920873),(852,12987079847173117632585),(876,89464347903039054343864345),(893,1751936540138848260),(894,11437553313091718209561),(895,1769950938648330244),(896,1787965337157812228),(897,9445602263833815408807),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,3514711),(902,1139516820744904852),(903,1544791853705510950),(904,423386197419933718),(905,3547447),(906,38386973864500975047852064),(907,1540287703248461831),(909,3252489),(910,1260136399559269751729759626670037723579990020),(912,193524851810398),(914,4899495977),(916,3547409),(917,3252501),(918,13208337187766832390185),(919,11806353092076257116189),(920,65289115531152180200521876),(921,11437260579115603533845),(923,2892057),(925,3514649),(926,3547417),(927,3547421),(928,1085485721992159433),(929,3547423),(932,3252517),(934,3252519),(935,3350823),(937,3449129),(938,3481897),(939,3547433),(940,1769972931565568044),(941,14352044320389790793794),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(946,14942340130748496445506),(949,65289410679062857111486612),(950,11474343210751126437896),(951,3137847),(952,631422266450121243997699850400),(954,207262103035942),(955,3252549),(956,77380144848956864486310063),(957,3350847),(958,129202415255684),(961,3579091724402780667936),(962,3547457),(963,3252551),(965,3318085),(966,10330361346455935025169),(968,80273342496875),(971,193529012559904),(972,12281954371),(973,3514697),(974,756685010740740136),(975,900800198816596040),(976,14610298737421724516418),(977,116558031536260),(978,864771401797632064),(979,138548264091780),(981,1540340482491293783),(982,3449175),(983,118211795820692),(984,31133418915280303409061913),(985,99517144965267),(986,1143994578694602878),(987,1080944183911415920),(990,3023201),(991,3514721),(992,963850593599782998),(994,3383655),(995,3449191),(996,3481959),(997,2941239),(999,4021795574921199894572),(1002,3006791),(1003,819735405523927094),(1006,314470926191642825358326612016),(1008,3481969),(1009,77379554463065167451390111),(1010,1035908187637710950),(1013,3449209),(1014,9335106449725394895010),(1018,684627416702812184),(1019,1008886589873487968),(1020,98965845491844),(1021,38387564200847578690469936),(1022,657604719426961424),(1030,117111478493332),(1031,631425893227580087885223968928),(1036,846777347407683732),(1037,869295344739147911),(1050,55616823422429918951276679),(1056,99516071190662),(1057,1396185707835744278),(1069,1585320400987086873),(1075,117111478493331),(1076,1085491219550249096),(1087,77380661380308926490812592),(1093,65289410679057909309161607),(1094,711649014467035166),(1105,188029844250711),(1107,824258248953725061),(1109,140204713058492),(1110,1396163717603188767),(1111,4685909891719199383577),(1113,65289410679070554162667655),(1114,238048428613654),(1115,70125667467947571225632921),(1116,210560637919254),(1117,77378373754336013704224921),(1119,62870599741582824055120008),(1121,12987079838376353341465),(1123,1585381974309847072),(1125,188026622558295),(1127,116561655931045),(1128,101167217844372),(1129,71032361724554553219096609),(1130,77380144799411771630887057),(1132,9408924951217557463185),(1134,1148557009375109277),(1140,1697892797807820832),(1154,7859069664260307075112),(1166,959367887847719065),(1167,1035937877538299975),(1178,9335011874132817518745),(1179,1080990366486749295),(1191,100616589090889),(1193,5192876272810820787439669213397137),(1195,626470506292979722898237571232),(1197,626468390340754003970409906321),(1198,968391031363379353),(1199,12987016787980630630425),(1200,100617462030484),(1202,65289853509024612403519621),(1203,7047444454062500708488),(1205,103366442524805),(1207,99136086640987943144554504),(1209,31435650338658765123092488),(1253,11806208974138932199455),(1254,11806208974138932191261),(1255,1540287703718486089),(1256,1080990366620786742),(1257,6936804533563372576901),(1258,1720444882952577055),(1259,111225344864159680946511889),(1260,12987016787982039646225),(1261,869298094323474580),(1262,106115020071065),(1263,3383639),(1264,12654934849062871531528),(1265,255044061059611549399232200712),(1266,31133308234815862091358230),(1267,3383607),(1268,38385424085766964454301704),(1269,154485544902678),(1270,2287643980713353723924),(1271,1400689309610598431),(1272,10330568524683647590420),(1273,1720444884228038718),(1274,103366241099924),(1275,1008928926440472734),(1276,119860996194508),(1277,3468379716618840883220),(1278,3468379716618840883208),(1279,1720444883154198590),(1280,3383679),(1281,56826191963905616159858828),(1282,954847243776589854),(1283,111225344864159681416273961),(1284,572008835561537558),(1285,69824827285535),(1286,1013428127551529110),(1287,972894630990749829),(1288,16175177908),(1289,15906275440),(1290,15906537584),(1291,1134995623226376222),(1292,68010047175512486482985096),(1293,101715093749800),(1294,8633945526239057166495),(1295,65289115531152180200521864),(1296,631425893486019157450353451170),(1297,119309092462664),(1298,1860043827621445670),(1299,188572754493472),(1300,572017632325910560),(1301,38387564200849228897583136),(1302,119307280056392),(1303,14429880446),(1304,13577312605488175251504),(1305,1720444884026400823),(1306,139104396050628),(1307,72846082459332233862955144),(1308,977386682523910208),(1309,68009715161149554038136982),(1310,140200617967670),(1311,105561572507702),(1312,833265441161150488),(1313,8191327264457543114887),(1314,977381184965771318),(1315,1720444882952658999),(1316,4685864843627156733983),(1317,2629943),(1318,57429843203460139597349006),(1319,10268876828),(1320,8633945523490613698722),(1321,954869236693827710),(1322,67101249760377172994998414),(1323,92369245610024),(1324,109961431654472),(1325,100065827004470),(1326,139648245604478),(1327,103366442524841),(1328,131951664210032),(1329,262470492037476332793191841836),(1330,959370087072440467),(1331,77380144655278989490192553),(1332,6936804533563641110676),(1333,77380661164109754017243289),(1334,7010591510957722353799),(1335,123314603042287727034376258),(1336,59848580340445931772117127),(1337,10537345173),(1338,101715093667880),(1339,1053947328648847525),(1340,1139511872942481556),(1341,1139527816062607517),(1342,7010591510958125162646),(1343,954851641957023808),(1344,72846340790327503502999688),(1345,1148521271623147677),(1346,1044936279962443912),(1347,2629736),(1348,38387453493361538668937248),(1349,76473450290566917828976800),(1350,8302007728899599098006),(1351,5192923326923987777390854207152273),(1352,7416419872882348327024),(1353,9445872508952140120240),(1354,77380661308242536426627225),(1355,14942159953224739758086),(1356,8634058124478226407589),(1357,227055460081686),(1358,9408978994412616089624),(1359,3579091736498750619670),(1360,7969862734086948462728),(1361,968358042658701342),(1362,689133764974657566),(1363,4685909891720205828118),(1364,72845197092194933510815880),(1365,126457260343401),(1366,118761551634580),(1367,65289410566464070132859025),(1368,118761551200389),(1369,1396185707835744294),(1370,15772344374),(1371,11843278096073809494024),(1372,9371954918370892693659),(1373,5152286701149998147341654684778638),(1374,127557644656804),(1375,711652310518341665),(1376,65289853400915678606860438),(1377,1062977067489263784),(1378,572004985794191382),(1379,4685981958111276752969),(1380,11806488217657465503775),(1381,207264250781766),(1382,1396172513025007638),(1383,2109625643747786017824911181217800),(1384,572008833883758630),(1385,32039854985043497856811012),(1386,9298240005718614311108),(1387,9335106447525834768546),(1388,227052842434582),(1389,1540300898059345990),(1390,139103791849668),(1391,139103791849636),(1392,103366442524845),(1393,1035941177416278159),(1394,5152281742740121736583994464714894),(1395,846777897163399315),(1396,1896075923242672166),(1397,170437120548902),(1398,959367887847760019),(1399,1585329197751541792),(1400,193528073035808),(1401,67102393593621030745907350),(1402,10330361346455935041553),(1403,77379554490087314904318097),(1404,68010047216058627024666772),(1405,8634116660276118233255),(1406,99136086609449551411879944),(1407,99136086609449551411879961),(1408,58337681405931763667304593),(1409,7822234725107067043972),(1410,959377234703327385),(1411,99135754459968184181399577),(1412,1540278906014343187),(1413,8633927506343123763357),(1414,101167217877140),(1415,139103791587492),(1416,58337607600940521033564319),(1417,864776896871931929),(1418,391851654179504150),(1419,257506036793989633953746812936),(1420,1585320401456832537),(1421,7895855029175781105673),(1422,10330424401798990340103),(1423,12618036865012607426579),(1424,1540282755446136851),(1425,1396220891536605206),(1426,6715326459403781218327),(1427,10330505461644010881029),(1428,127557644353669),(1429,1396149423549374502),(1430,1265541734411264025),(1431,62870636653085369849487502),(1432,10330320812410021150725),(1433,9371909852130196578344),(1434,716158662482231443),(1435,959354142341644435),(1436,8855139752659871146012),(1437,176478126473248),(1438,15771500608),(1439,8191075032088595030158),(1440,1396151622304055327),(1441,113260906021007),(1442,11806208974137992675345),(1443,4503234731298638601069813579325582),(1444,76169411045734638519812244),(1445,100617461899397),(1446,8264789916147530276873),(1447,1720444882482896927),(1448,89464347903039054343880729),(1449,89464679944432381115809817),(1450,5192876272810894574414864539975825),(1451,13208337187765423038502),(1452,2545947935142031040518),(1453,1720444884228038750),(1454,1724939137402593318),(1455,42373889006622803336390581270682534036),(1456,869298644079460514),(1457,8892402629995650425008),(1458,7969822193993922060423),(1459,7969822201690503454853),(1460,10330568524683177787400),(1461,140754468438125),(1462,5192893616363044919269152202686623),(1463,77380144799408473029337248),(1464,1049457474728665236),(1465,6936804533563037032601),(1466,3080425),(1467,633896029395852146902847185041),(1468,71937838568131166416920721),(1469,100616589066280),(1470,1058472910387666999),(1471,9445818464106471563440),(1472,207264250781718),(1473,1139534410984628359),(1474,11806425149670160670752),(1475,855787295844065437),(1476,126457259827241),(1477,140754468872380),(1478,15772483753),(1479,1080990368634232943),(1480,972894630655205529),(1481,5213094309532466471032427897823368),(1482,959377233696465029),(1483,99135754491495030840434705),(1484,8855256897381701705751),(1485,846777897163325573),(1486,67102393539577835217404049),(1487,9445818463005819084976),(1488,9298023808193663434908),(1489,111225861386506744800010288),(1490,1080943079768596521),(1491,468391955110477844),(1492,8855121781692070961176),(1493,71939277553794800009076881),(1494,1135039057156775977),(1495,8855473062466562695209),(1496,1080980468465541161),(1497,5192876282482411811793592086970527),(1498,972894627433619589),(1499,7121271975399778410646),(1500,1697892797807722528),(1501,131954817966121),(1502,1135007172259405847),(1503,77380144655275690485457056),(1504,1139516820946329748),(1505,968391031027835033),(1506,1657386792460812336),(1507,16912465974),(1508,8707908141820388114597),(1509,968373436358566035),(1510,572010485298741280),(1511,1396149973036507155),(1512,9371914347487110922366),(1513,1585336894333083680),(1514,869298094457921700),(1515,65289669037080275546341511),(1516,207262103035926),(1517,981897982156210240),(1518,1396146123806261255),(1519,1144034165945630846),(1520,62871559003799854209179781),(1521,1540287703248609302),(1522,435807185773826451725500874887),(1523,1585329197751574560),(1524,1657386792460812368),(1525,10330505466592283009046),(1526,1396185707164459033),(1527,9334917296341484306460),(1528,227057674731582),(1529,7969961827575153287318),(1530,210015244132399),(1531,1720444882952527919),(1532,1148557009039663292),(1533,25233858633),(1534,981897982155882520),(1535,77380661164111953040498845),(1536,1396185707433091110),(1537,869298094457921684),(1538,106115557138460),(1539,1139516820879220884),(1540,2302056),(1541,1697874653382623240),(1542,8892389104343763394585),(1543,1153060608667033781),(1544,1139516820879220900),(1545,959366236768223379),(1546,54504960150234700186573878032471228422),(1547,210015244607582),(1548,1720444882952659003),(1549,1157565308946219072),(1550,141295700803648),(1551,468391955110477832),(1552,99135754491495030974652441),(1553,14094897809208430420000),(1554,2435096331165020241924),(1555,108312969494662),(1556,99135754568056224505602065),(1557,89464347758918367367462917),(1558,9298118379386046660742),(1559,2433128),(1560,8634089656273023344775),(1561,106115557138606),(1562,468410099401359392),(1563,972895727079120967),(1564,972895730300346391),(1565,1720444883154100286),(1566,9371815281487770419216),(1567,76170591758970140203647124),(1568,633901773564589914151189856418),(1569,4219246329085289787507094672441476),(1570,7563903741933061734533),(1571,72845418376549429549342860),(1572,117107652263952),(1573,579421832775745762476176982148),(1574,12064648055249806393410),(1575,14905446628855839596585),(1576,1148557009375109293),(1577,981902380337037398),(1578,972894630990749843),(1579,1860056469454905366),(1580,9445881514501053358239),(1581,959372835784401053),(1582,89464348038150891455676424),(1583,1153060609002578101),(1584,77380144655278989489987729),(1585,210022760964190),(1586,999917878961684551),(1587,999917878961037335),(1588,1144052854421200991),(1589,1396163716931960851),(1590,122408425186410819356295234),(1591,119688342092277903713206338),(1592,1585320400316006417),(1593,103366442524835),(1594,959366236432547868),(1595,77379074744119415330291728),(1596,1080983771162443888),(1597,176475777458198),(1598,70125667467947571359654023),(1599,131956831232073),(1600,1058463020689301638),(1601,972894630655205523),(1602,89464348038150891925479460),(1603,89466598545457872867033129),(1604,7895918079571503816727),(1605,959370086870974621),(1606,1396151622303997977),(1607,9445881514501254660255),(1608,7674638256168252850309),(1609,11806208974138261053457),(1610,1585329197751713865),(1611,3088737),(1612,972894630990749849),(1613,12986944728737324933137),(1614,1585320401457127453),(1615,1157554307051946056),(1616,855785096551391255),(1617,4219246330294658346999938901147780),(1618,77379554490087314904653984),(1619,77379554463060768935116959),(1620,13503584176538181550119),(1621,1697910392141512736),(1622,140754468438189),(1624,1860043277261791305),(1625,65288783381672462371586183),(1626,7969822189595405721735),(1627,14093884491596093440062),(1628,9445818464107209556137),(1629,160531986292740),(1630,65289927187903518518485139),(1631,7969822190145161560199),(1632,132506721886381),(1633,1080956276592681000),(1634,117110337872005),(1635,9445818464107209556049),(1636,12618036868861838041110),(1637,855785096552300583),(1638,13577880095875534782568),(1639,1540282755446136857),(1640,53198824209243672341971077),(1641,227054990180374),(1642,15200585535083281694728),(1643,549702808208366602769535254663),(1644,1144031963700273247),(1645,1540278906014588953),(1646,959367887847760025),(1647,1860034479021023257),(1648,10330613566177009647636),(1649,9445881514500046700703),(1650,1585320400316342304),(1651,4503234731599910820776388678795406),(1652,9445881516150320775343),(1653,633902377326325282232486584470),(1654,64382716314351885700243604),(1655,12986944728737324982289),(1656,4543789653634645879776375574003857),(1657,468422194700410905),(1658,9445881516149314142367),(1659,103366240927877),(1660,139102515650588),(1661,1697904892972556313),(1662,959372835650085017),(1663,55616823417926319323906193),(1664,118761551667348),(1665,12027736547755672788998),(1666,72846488539946319787458735),(1667,1540300898059345942),(1668,139104396050596),(1669,40047841438432966402568670886589694087),(1670,2398355985748178763798),(1671,1585320401457127455),(1672,1585320401456848921),(1673,11806208975237504303121),(1674,14093884491596093202487),(1676,8191327264457945768071),(1677,10330505461644010897425),(1678,129757943079113),(1679,314467903397401868480129982505),(1680,10330568524683647590408),(1681,1540300897387798553),(1682,1585336894332600351),(1683,1540300897387995167),(1684,117111478624420),(1685,117111478722729),(1686,13208440776058102145062),(1687,711654512695975969),(1688,981897982155816976),(1689,7464206541841990579492301730054210),(1690,959367887847760005),(1691,968391031363379333),(1692,1139516820879220905),(1693,1585336894333050912),(1694,999917878961578119),(1695,9335137999664684212432),(1696,1720444884026613847),(1697,57178295943190),(1698,252563344724350999821138575364),(1699,572004985794191385),(1700,8634089656273022886021),(1701,9445818463007428714545),(1702,178283314408939000453610389508),(1703,111225344864159682557190192),(1704,1400679964231917606),(1705,1008926177124515936),(1706,77380587593335931865243849),(1707,262470492037476332790507159556),(1709,1000352269719158943043713048608),(1710,3448936),(1711,106115490029737),(1712,3022952),(1713,67103352950413652806238343),(1714,139103791653037),(1715,495453140528062505),(1716,67103352950438944727810182),(1717,65289410719601851297374341),(1718,1540300897388191817),(1719,3468379716619243560980),(1720,846777347407683748),(1721,119687567288493311217205314),(1722,13503521126143398363185),(1723,959367338091946117),(1724,99135754595085519656919108),(1725,140754468823228),(1726,188029843783767),(1727,1058445428503257222),(1728,959370087072440473),(1729,129208120156232),(1732,2150187984958800258232302042628102),(1733,57178765844518),(1734,129204764221589),(1735,7969822190145161552008),(1737,1396172513494884393),(1738,15772229801),(1739,1058473470075936871),(1741,17181794497),(1743,89464348038150891925479432),(1745,140753260519605),(1746,8670685871107015327876),(1747,549711271242537766876087525511),(1748,140203504705717),(1749,1860034478551121945),(1750,549711270910478348705445650567),(1752,8043618185184260858005),(1753,15772082278),(1754,139103993241628),(1756,1058462473618104476),(1757,65289927318509556509859976),(1758,8670784959095850025094),(1760,581886528593208969446531719302),(1761,532368927021771240452698349704),(1762,1058464114294644791),(1763,76170997470228577168687257),(1764,2576128492272046993798198600974340),(1766,15772082302),(1767,13909417045358889328681),(1770,11806353092076257017881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612643,get4 s2612643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc029802f1b91 0x1abc2808c21091a 0x5dc0758ce504be 0x1cf43cd87bf02ea) (w 0x18bc36187f30fe2 0x26a41048c9f0106 0x193436e86e91386 0x1944b1864b0c8a)) (q (w 0x26fc4288b3d1376 0x16644c7425f91ee 0x17c2657c9bf193f 0x1b0c68bc7f10f7e) (w 0x303465789a91ab3 0x1ab4358861b0a02 0x194325864d04be 0x97e4288b3d1376))) (q (q (w 0x2cf64dd863d1719 0x97a606c61b1719 0xf44369425f967a 0x32be26e8550967b) (w 0x327e4df8c9f1351 0x146a6c2c6ed1b35 0x1dc383451b80fa 0x20c2464d8782ee)) (q (w 0x36663b18a6e9b23 0x1b426cdc1fd1b69 0x366c12f85ef0d22 0x26c2348c851137e) (w 0x36863338d9d8d7a 0x1b0c3f787e10d42 0x21da6d7c25f0c56 0xb5c07b85a50376)))) (q (q (q (w 0x1f3c2b28aad05b2 0x36bc289850f12fe 0x366c3f9873f12c6 0x26742dd85b1137e) (w 0x1fc43df86910b6e 0x214436187e71402 0x6ee4c7825f0c56 0x366c0dd86990be1)) (q (w 0x1b0c3f887bf131e 0x23dc3158851193e 0x1a720ddc9bf04be 0x1b0c3f787e11b42) (w 0x6f216cc25f0c56 0x366c12f86918c56 0x1a6642889bf131e 0x26726d0cba31b39))) (q (q (w 0xf7455a42d985b2 0x143c34b8a630da6 0x368418b831d05b2 0x16c42dd85b7133a) (w 0x258c32281bb0d32 0x1fbc3f087e71402 0x23dc3158c9f0d86 0x333c49641bb84be)) (q (w 0xb6635c86bb133a 0xdc412e86b71361 0x1ae44ce892d026e 0x1c4c0dd89c30d76) (w 0x18ac42886c30fe6 0x1c220ddc25f11ee 0x36ca2d8c12b026a 0x11d234cc25f16b6))))) (q (q (q (q (w 0x36144a244758dbe 0x2ad66e28ab49b0b 0x2e326d0c66f0eb9 0x280434c4b7596ea) (w 0x6ec5ba87e70d33 0x11d44e183d7125a 0x337c34c892c88eb 0x21440dd8b750fce)) (q (w 0x1a6416c89c28d33 0x2dd43f389df08ea 0x26fc6c288510376 0x11d65f887e685b3) (w 0x270c55a81bb16ea 0xb644ce8d850d72 0x1a7216cc9bf1352 0x1b0a34cc6a105a2))) (q (q (w 0x30340dd49a99702 0x2dd65008b5a956b 0x30363618b8d8fce 0x1efc4c78d9b0bd5) (w 0xb6455a86c30fe2 0x1b0a16cc9bf10a2 0x10844d8447588ea 0x3732210c61d0c52)) (q (w 0x1341b84ab58b6e 0x257c044404d826e 0x258c3228d730e36 0x6ec140825f10a2) (w 0xacc026802705b2 0x4dc4a2817102ea 0x2ad44e1892d1b52 0x1cf438982d90b6e)))) (q (q (q (w 0x263c6cd8be70fe6 0x214436187f10f7e 0x1c6e12f89bf193e 0xe9c6bd86b90ded) (w 0x1a3c2038dc5081e 0x21446cd825f0bc6 0x283c10d8ca2956b 0x25fc4148565014a)) (q (w 0x17c457785010a32 0x270c2d285bd1136 0x24b455a89451b52 0xaf438d899d0d82) (w 0xb640dd80650966 0x1fc43df87f30f0a 0x263c6cd825f0d86 0x244c4288c9f137e))) (q (q (w 0x1d820ddc25f0842 0x1a6a12fc3d907a2 0x1b044ce42bd8f8a 0x35fc22d827c85b3) (w 0x77c35f8dad1686 0x12e416382c306f6 0x6ec0a58381097a 0x1086014870084fb)) (q (w 0x116c0c5809101a5 0x6ec1c684b90586 0x12f457281db1b62 0xb0c16384050376) (w 0x1c6e6c681ba81a7 0x125624a84930c11 0xa4e30d862f0525 0x21463f38a01148d)))))) (q (q (q (q (q (w 0x20a41e6821504f9 0x327c0dd89d903c2 0x21dc53c89be84fb 0xe0413e8203021a) (w 0x2b2444d8851125a 0x1fcc3c281bb064a 0x270c36187f10f7e 0x27746dc427d993e)) (q (w 0x21464df81bb126a 0x96c56d8c4d1a05 0x32dc4ff850f0a0e 0x109c1e685e70eea) (w 0x1944b186450776 0xe2c3f887bf0b6e 0x277c693889b042e 0x6ec3f38a01193e))) (q (q (w 0x214449689bf0d52 0x178c2ee827d128a 0x16dc2a684bd0972 0x270c36187f10f7e) (w 0x82c414427d993e 0x327c28085390bde 0x192c326893596c6 0x1fc43df85b700ca)) (q (w 0x2ad64dd8c9f0d86 0x270c2db89cf1b65 0x2ad44bf89df193e 0x9f44e186c30fce) (w 0x6643be4ab591ee 0x21dc41480230186 0x82c37f8ae503b6 0x17ac3e981e30406)))) (q (q (q (w 0x96456d84e50ce6 0x4e444d87750dae 0x349c1eb8127027a 0x24b42028dcf18ae) (w 0xb1c1618407156a 0x12e42f185dd12c6 0x277c2db854d097a 0x1fc43df87e71402)) (q (w 0x9f464f89c30d86 0x1bac6d14ab591ee 0x26ec55a8945137e 0x25fa13ec8f704fa) (w 0x192c32689cf126a 0x1efc3f389df00ca 0x30344dd86c30fe2 0x270c2db86bf1362))) (q (q (w 0x1c840694935993e 0x315c69381271136 0x17742038935125a 0x153425e84b90bc6) (w 0x1efc3f389df0b6e 0x327c4e186c30fe2 0x33f44c740d384fa 0x6ec13e80d3128a)) (q (w 0x73c43b40d39226 0x9f635d80d2839f 0x1adc1b18c871361 0x73e10181ce926b) (w 0xb4c6424ab5993e 0x16bc5be8a631362 0x2f9c2f885070bd6 0xf3c1e98ab5186a))))) (q (q (q (q (w 0x1fcc3ab89630c8a 0x24b436187f10f7e 0x2ad61928c9f04fa 0xc9455a81cf0821) (w 0x327c36187f30f0a 0x21dc10185f0839f 0x1ac46bd8501078e 0x19340e789bb0dba)) (q (w 0x244c06980650c96 0x327c36187f10f7e 0xe9c1058d5a839f 0xa41b18707010e) (w 0x367c635828b047e 0x16b412e8717139e 0x193435b86db1362 0x6ec0b489630c8a))) (q (q (w 0x1d5c389878501a6 0x1b0c3f389df0fe6 0x2ad664f827d125a 0x1fcc3ab893501a5) (w 0xe9c13e892d0d86 0xc9455a83cd081a 0x1e142f189bb0df2 0x251438d86c30fe6)) (q (w 0x73c4df4935993e 0x274c6d24ab591ee 0x21dc22d83c70202 0xe3464f8203021a) (w 0x17ac64f4b438376 0x16d42d78a6296c7 0xbcc19083cf16c6 0x258c3228c35081e)))) (q (q (q (w 0x1efc5f387f30f0a 0x9f449686c30fe2 0x37041b24645993e 0x39c0618d7f08b6) (w 0x19141d385f10a02 0xe3410a80a11686 0x73c15988f71052 0x1efc48981bb00ca)) (q (w 0x1c4c456889b0fe2 0x9f449686c30fe6 0x125c07441cf993e 0x1df412480b1055e) (w 0x404050845b0292 0x82c46988771052 0x12e425981e30406 0xe3464f85e300ca))) (q (q (w 0x36f46e341018376 0x20a422d81430292 0x22b444d8c350652 0x24b436187f30e26) (w 0xe344a2871b04fa 0xe9c07e445b8376 0x1c6c47b810108b6 0x6ec4dd81cf126a)) (q (w 0x1c4c456889b1226 0x24b44a286c30fe6 0x2d0c2f8410184fa 0x1ac432085010a7e) (w 0x12cc32686dd0d5a 0x178c032864b0972 0x40455a89bf193e 0x1c4c3df88ad1136))))))) (q (q (q (q (q (q (w 0x251436187f30fe2 0x244c13e892d01a6 0x34e06989131b52 0x1b0a003c3cd000d) (w 0x34c16c410191d2 0x3c606980f0839f 0x371407884911361 0x24b436180d3133a)) (q (w 0x244a078c945039e 0x21dc41480a11b86 0x7dc101820b1136 0x327c0dd810103c6) (w 0x23dc069899d1b8a 0x25140e7892d01e2 0x159c01c844c81e3 0x6ec259818f0316))) (q (q (w 0x8041518426839f 0xe2c64f806503c6 0x9f664f85eb0376 0x20a41148c33084d) (w 0x1b0c3f887bf04fa 0x6ec1c580650586 0x19607883cd1226 0x3c213ec56d0ed5)) (q (w 0x6a411942a390a2 0x27c10b82230efa 0xb1c0c8818f0126 0x6ec2b6838b097a) (w 0x21dc10085ea85b3 0xa5441482d9021e 0x6ec1c58c9f0ada 0x267412e8d9c852b)))) (q (q (q (w 0x1c840e742d981a6 0x327c0dd8bc3022e 0x1fc43df8295131e 0xe2c069899d0d86) (w 0x3c60dd80f1039f 0x3c43f981271169 0xa8c49680650d86 0x4342f540659226)) (q (w 0xb6447b40f1993e 0x34c4ce86c1125a 0x37143f9871306da 0x34c4ce86c1125a) (w 0x3c407e410d8d86 0x1941d387f10f7e 0x1b0c0dd8913021a 0x73c0dd40f1928a))) (q (q (w 0x2e6c3be410d81e2 0x4340a881471afe 0x34c4ce81bb0716 0x1960788065074e) (w 0x1a8a078c5010935 0x32040dd410d85ae 0xa561118ac0839f 0x344a032c0651225)) (q (w 0x1ae44ce42a38416 0x2ab423b42d981a6 0xb0c2028da7039e 0x1b0425e84b9058e) (w 0x34c4ce85670b5a 0x270c2de889b0376 0x11da161cc9f00ca 0x358c2a5818d0926))))) (q (q (q (q (w 0x1af416182170972 0x270c2de889b0ac2 0x263c0dd85670d72 0x194069899d0b5a) (w 0x18c0ec445b993e 0x44408281cf0356 0x226c161821708b6 0x1ae435e89c30b7a)) (q (w 0xb1c4c785670ac2 0x267464f81bb097a 0x44603285ad01a6 0x226c2de82d91385) (w 0x4440a68065193e 0x196069899d0376 0x365c4d8862f1b05 0x34e032861b131e))) (q (q (w 0x34e0698d9511ed 0x34c4bf82931225 0x11742aa406580ca 0x1b42069c5b10e12) (w 0x1b6a088c55109ca 0xeec5f741bb8dc6 0xa4e03e8290839f 0x24c444f837d176d)) (q (w 0xb1e34e89b88587 0xb661468cbb051d 0x116e369860d06e5 0x2462249c3290d45) (w 0x248224bc8ff0d76 0x24c3d344b38d76 0x12f632a8b9e8973 0x14fe087838114f1)))) (q (q (q (w 0xa2a322c6bb124d 0x1bb4218464b8482 0xc945e2464d8776 0x1c8635d892e8e37) (w 0x20ec42a8a9d10ad 0x1df635d89308ed7 0xa42414c0271855 0x24c2428c027005a)) (q (w 0xb6243bc8550702 0x193244dc7070e96 0x1b5245ac38b045a 0x30c03548d387ba) (w 0xc7418b875c91d3 0x23de1d4840e863b 0xd92489c38b06c9 0x1802496c38b1866))) (q (q (w 0x251632a89358c76 0x258e37486eb127d 0x24fa4bfc6ed135d 0x252a4c7c6e10dbe) (w 0x28f24bfc98f12fe 0x1b4147499d8dc2 0x26ee09c85549363 0x115e22b80730911)) (q (w 0x24324dfc25d0c29 0x26b4493893f1822 0x2ad60a787a69387 0xdba560c6310c01) (w 0xac1464b438272 0x2d8e63587090062 0x24645bec6b7121d 0x2e7e19286a29737)))))) (q (q (q (q (q (w 0x243c5098ac11229 0xfae03283ea976f 0x2872164c0650591 0x1945854a1d80ca) (w 0x2b560328ad49617 0x2db2407c065101d 0x19453b4b6d80ca 0x2dde0328b7694ef)) (q (w 0x1fb25d9c0651765 0x19456b47ed80ca 0x2d560328b5495af 0x254a00ac0650029) (w 0x194547495380ca 0xd0e0328342951f 0x7a00dc0650035 0x194620401f80ca))) (q (q (w 0x2d7e0328b5e97df 0x1dc21a2c0650689 0x194510477180ca 0x255e03289569443) (w 0x692615c0651895 0x19427541a580ca 0x256e032895a89d7 0x30c2528c06514a1)) (q (w 0x1946a44c3180ca 0x134603284d09883 0x2bea54cc0651531 0xe2c41e406580ca) (w 0xc5c3514afb86fa 0x30ca18bc69d0cee 0xfdc36d842b0d0a 0x50c3d346858dce)))) (q (q (q (w 0x3136665828c9897 0x109a640c645135d 0x543fc4c858626 0x327e0ad837a990f) (w 0x328e43186bb10f9 0x32ee493838106bd 0x1e9a665c3d30ec1 0x30c400a8d03803e)) (q (w 0x2f7a6a4c5290a3a 0x18126b1c5290a3a 0x321a6bdc24b0c7a 0xfaa643c01f0036) (w 0x35fe2158431067a 0x109a6c1c23b06c1 0x29426c2ca1d14a2 0x85c5358d7f0762))) (q (q (w 0xe3c37088a9110a 0x28865108a6694d7 0x299e00a801f0f39 0xfac6c6ca51085d) (w 0x1b846bf83bf0762 0x31cc3708a209aff 0x91c1574a218776 0x29426cac38f09a2)) (q (w 0x33a26cbc64d0d4a 0xd7c56b8d9b8802 0x368e20082c89b3b 0x33c673cce703bd) (w 0x2c402340cf8292 0x369e31a86049b4b 0x340e00a801b1a05 0x36a631e86550c11))))) (q (q (q (q (w 0x3f26cec6dd1b39 0x13f40ef4dad878e 0xb2435b83fb0db6 0x33ae2008cea89fb) (w 0x1b6a6d7c4010db5 0x33ac27e4db18cca 0x83c10a880889fb 0x2164110880a99d7)) (q (w 0x92c6b84ceb99d6 0x369e1258da69b67 0xb22536c14f14d9 0xaa41a0c3350682) (w 0x1aec4714db58c82 0xff41fc82c89b6f 0x1dae3b5883e87f3 0x5dc2f7806d01e1))) (q (q (w 0x36e631f849e81e3 0x1b2c35a830315ad 0x196e32d852b1aaa 0x35562ea85db17b5) (w 0x5400f801b0041 0x36fe10589d89b7b 0x28404e87b30ff9 0x2ad44984dc18122)) (q (w 0x299e00d8a66956b 0x36121f3c3e70591 0xd2405b4d858336 0x28740e3842709ae) (w 0x301c4d640b79b0a 0x304446d4d85924e 0x5543d24dc38476 0x9a41fe837b02b6)))) (q (q (q (w 0x22c4453881915ae 0x327e1378c9e9b8b 0xa926e3c3cd03bd 0x29441574dc980da) (w 0x372e12586a50c7e 0x22ec218833d1439 0xf9e1f683e69177 0x24404e87b30f4d)) (q (w 0x365e6398d969b9b 0x32e648a8a131971 0x1fda459c5751165 0x1fd26e8c15502b6) (w 0xfe464f8a7d02aa 0x229c40c8b0d15ae 0x229e419883710aa 0xfe26e9c66f0da5))) (q (q (w 0x35c656b8d710486 0x2bce1fc8af30591 0x375e37786e91291 0x15426ecc66f0d3d) (w 0x1a8a4f0c45513c2 0x2443cf4ddb85aa 0x52c10c818e9bbb 0x18240ea80469bbf)) (q (w 0x1ef63de86a09bc3 0x48a6f1c91f0aa1 0x3796077800f029e 0x2d261af8ad71691) (w 0x2da587c247161d 0x2de1dc89d314d2 0xaba4e9ca830591 0x336a534c641066a)))))))) (q (q (q (q (q (q (q (w 0x1a0c358470f8e1e 0x6ee2e881ba9507 0x3352046c08d17c9 0x180a5f2c4e708a2) (w 0x2dca6f3c6550c7a 0x4ec5624b73878e 0xbfc56b8a5e958b 0x18fc52fc2ab055e)) (q (w 0x1f5a6f4c24b014e 0x2443d34deb8286 0xddc3014ded813a 0x43c58583649bdf) (w 0x37ce034827e9be3 0x297e1258a8514bd 0x1814301804306ed 0x23619f808c8087))) (q (q (w 0xdde33582610c21 0x37d643083c11201 0x379a6fbc3190821 0x2b5c5c54df98496) (w 0xab418286da9bf7 0xed456b83410d02 0xd02182c38d01fa 0x16142d44dfd87f6)) (q (w 0x380604887b69bff 0x312a6ecc3191bb1 0x199430c4c4b8292 0x37ae0a48dea9c07) (w 0x9fa687c5b91a1d 0x32c43dc4e0585fe 0x5540ad87a69c0f 0x140418986a09c13)))) (q (q (q (w 0x11546698cd49c17 0x38362db8ac699ab 0x383e10385190be1 0x3846036844f0939) (w 0x384e11d823d054d 0x1042701c44f1c05 0x39a70ac20b0652 0xd245884e178192)) (q (w 0x332e1e78cca9623 0xefc1d88a1d1b19 0x1ed245dc2171176 0x1ef46df4d8d8292) (w 0x1e923dec5190652 0x210a70cc1430292 0x379c46b4e1b8e26 0xc4c1484e1d8476))) (q (q (w 0x388628a8b969c3f 0x2872711c28907d5 0x1936326842b05c2 0x1e3257ac20715e9) (w 0x974388478d840e 0x10bc1d883429c4b 0x254e1f7821b12a6 0x27ea713c25107cd)) (q (w 0x38a609885c303ca 0x22fa715c67b0c31 0x197450e4e2d814a 0x186232ec6cb0852) (w 0x94c3024e2f85fe 0x1a4c3684605888e 0x1ee440185e70d27 0x1132718c9df0e16))))) (q (q (q (q (w 0x38ce3008253099e 0x10e237824b0085 0x2a4a71ac6650d59 0x2a4a71bc7ed0cfa) (w 0x8ec6844a938c36 0x2eec4754e398c36 0x217c31588789c77 0x23f431589c69c7b)) (q (w 0x22f40538a849c7f 0x245431588e0950b 0x390e07b8c069c83 0x391641b838f1c25) (w 0x2c3c5288065054d 0x2a12032c6a50496 0x38da542c837071e 0x26ca587c34b1c8a))) (q (q (w 0x214a71bc8f30c56 0x3dc1af4e459716 0x392632f86ca9c8f 0x12f26a8cd5106e1) (w 0x2e2c4d544bd8a6a 0x18ac71c88d69c97 0x5400d879e9c73 0x1afc4714e4d803e)) (q (w 0x23e430e8e371c9f 0x2b0c1718b8a9ca3 0x18ac4a386550c06 0x38aa729c61b0502) (w 0x110456e4e2b88ca 0x1ab42478e2e95bb 0x2e2c56b867d0d56 0x189449c89410c02)))) (q (q (q (w 0x195430d88b10c5e 0x20fc5208de8891f 0xb226f4c8e51162 0xbfc3564e2f87f6) (w 0x395e28f8c869cab 0x395272cc6830d55 0xb6c3014e558612 0x95c70142db9586)) (q (w 0x368e1fd8da29c07 0x186268fc4551a3d 0x113c559866504ae 0x277c5008adb0dae) (w 0x396e31886029567 0x2c5a72ec52101c1 0x393258bc07d040a 0x32da72fc5d50bb6))) (q (q (w 0x1f3a3b7cd930ede 0x1bc0ba4e61898a 0x39961e68d929cc7 0x1a82730ce61140d) (w 0x19a40334e678d9e 0xeb601f83ac80cf 0x29b205cc4d90171 0x52c6f544d9870e)) (q (w 0x29b631b8e2a8cd3 0x1c6a6ddc5671b75 0xe24510471b8c56 0x12f637484bc9443) (w 0x367a6f5c61d1745 0xbd40434d9f8c4a 0x351621b8d44810f 0x274a6e5c3891b95)))))) (q (q (q (q (q (w 0xe246cb49d39616 0x22ee1c788ba9b2f 0x371221bc4371b11 0x5c0674d89980e) (w 0x229e1bf88a6819f 0x19205bc389016d 0x192403340658c6a 0x342e33e8d0a80cf)) (q (w 0x1a125abc26116ad 0x360c5a44685843e 0x2f962828be49693 0x32ba247c48f1ca5) (w 0x4741af4caf89be 0x365e1dd8d969b07 0x3622046c2110119 0x12dc0674d8986fe))) (q (q (w 0x2de10980b6819f 0x342a032c38900c9 0x17443424d0b8612 0x37161e6836e8d0b) (w 0x2fba715c08316d1 0x8646534e5387f6 0x39a611e8ad6994f 0x1b6a735c6bf125d)) (q (w 0x37f633f887f1bfa 0x39b633686671a89 0x2bca737c2d70d3d 0x3542579c3f9173a) (w 0x39c612e86670c42 0x396a3eac7d50ce5 0x38ce32a86311c66 0x9741b687cb0c25)))) (q (q (q (w 0x39ce0d183a48f97 0x5c273ac6210515 0x17346524e7783f6 0x80c10488309cf3) (w 0x146459d8e149cf7 0x161436d4b3b8416 0x196c35685a90602 0x1a0446e86550c76)) (q (w 0x196e36e8b8b15ae 0x39723a8ca250ea1 0x115438748dd8192 0xf5c3b74a2584ba) (w 0x397618086da8edf 0x27d2716c5391c59 0x2b5c1af4e7d878e 0x23c431289a49cff))) (q (q (w 0x187431288f89d03 0x23c431589aa9d07 0x23f431289b69d0b 0x2eec6618e3a9d0f) (w 0x330e71c88a49777 0x2b6c3ba8e030dad 0x1f9c50089df0b6e 0x2b5c34086aa9c07)) (q (w 0x1b7432d8b8b0a6a 0xf5c701465b8caa 0x2f265e48e5a9c77 0x1ed2744c46d0875) (w 0x18744874e8b82b6 0x18744bd4e8d922a 0x120c38a4e8f9302 0x27ea241c5b70902))))) (q (q (q (q (w 0x4d42a947158256 0x16442d08a6693f7 0x2e6e2db8b9a9d23 0x79441189531129) (w 0x2de24a9c8c903f2 0x1aec4e34b7998c6 0x3a4e604817698c7 0x23fa74ac0830c5e)) (q (w 0x110c4834e978d7e 0x246274ccbb71212 0x16e46b74e9b8d6e 0x21742d287a29adf) (w 0x3a7600e80130032 0x18bc361862b1d31 0x2e6c2a94e9f8d86 0x1ba436e89ae9d43))) (q (q (w 0x3a9674f88e09d47 0x3a9e2e780c903bd 0x3aa62c6859d13f1 0x39a755c6331579) (w 0x3ab606481df09de 0x37a757c3010591 0x16846de40998132 0x230c43e4dbd8b22)) (q (w 0x97a758c5a510e2 0x9345944eb38642 0x2ca62cf886c849b 0xeac3b04eb58b32) (w 0x3acc2094eb78752 0x16fc2c14eb3881e 0x1664750890c8b07 0x3a8609b87e713be)))) (q (q (q (w 0x32e433d85911531 0x379c22486eb0696 0x182c5fd8bb7122a 0x42608487f8976f) (w 0x27e265cce310aa5 0x4dc54d4e318a4a 0x3ae635b89949537 0x1cd475dc5b71535)) (q (w 0x3afe35f88629d7b 0x2482760c6290d39 0x7c21c4ec38d7e 0x112c22484bf0036) (w 0x3b1e35f89269d8b 0x32aa764c2090201 0x398a765cbfb0a26 0x1ee44634e63826a))) (q (q (w 0x3b3609b8d06918f 0x32767c5991219 0x3b347674ed184b6 0x4dc1b787730e16) (w 0x3a5c48083d71212 0x3b4e2cc89089d9f 0x1b0a76acebb0fcd 0x24345cd8ed51972)) (q (w 0x4dc30589151da6 0x182c5db8e989737 0x3b4c4864bb79212 0x2edc3f38ebb1973) (w 0x3a925cdcb9b0d1e 0x3b3c4848b9b1d42 0x28725cdc60b1d2e 0x2cbe1138419165e))))))) (q (q (q (q (q (q (w 0x35325dbc73502e9 0x3a8600288e3009a 0x257a592c1371649 0x3a6a4afcbfb192e) (w 0x16846434b9b9736 0xe40704e9b8b22 0x10fc2444ea5807e 0x3b562df85529d9f)) (q (w 0x1a8c35086511b41 0x19463d0831d0a1a 0x2aca6d0cb9b1075 0x2ace1eb85b713ce) (w 0x78276bc3dd0ca1 0x3b662e183db03d2 0x282276dc0c301c1 0x2f72504c3e10276))) (q (q (w 0x97456c4bdd827a 0x17a666385e89dbb 0x69c2ef4cc78d92 0x177e36d85910d92) (w 0x13ec2ee4edf8d02 0x2f2227dc1db03ae 0x3b72770c6550c62 0xd1476f4edd8276)) (q (w 0x77a76fc7ed07d6 0x31c75681d71572 0xec44548ede9573 0x15342f183bb077e) (w 0xe242144ead9716 0x317c48c4edf8696 0x389e71384289dc7 0x239431d89e51271)))) (q (q (q (w 0x177c30b83350d56 0x1a04444813b0a9a 0x16842c88bdb0caa 0x277c6648938866b) (w 0x331c35687b90c76 0x178c32a83350602 0x169443281eb0b72 0x2b5c34088890276)) (q (w 0xcd64a388b11202 0xcd42efc6b71281 0x366a19ac9471716 0x22a464382c90baa) (w 0x33d41dd83bf0762 0x331e2d08b8b07ee 0x4dc27e82171539 0x9746a88cc9824e))) (q (q (w 0xb2435288f91d06 0x199434389b30512 0x176c49786db0d6e 0x16442d08c790d76) (w 0xfdc663891511ae 0x3b9609b8af4998f 0xeec1a583890cb9 0x2f6c1fd8cf48cbb)) (q (w 0x279c45643fb97de 0xe2c08b8bc09dcf 0xadc15d84029dd3 0x100e2c88bfc8577) (w 0xec43f683451505 0x276e08b89da9507 0x392e34783bb1c95 0x208a775c5db1b35))))) (q (q (q (q (w 0xc8c3588eed8a4e 0x16846a94eef8626 0x1de43f64ef18b22 0x7e468d47798696) (w 0xeec1c4835c9de7 0x327c3d24ef58476 0x24b608b892c9def 0x199436d85ad1c49)) (q (w 0x276c42581371aa2 0x974742890d0776 0x249c47886b7134a 0x26bc4648e230d76) (w 0xeec6af4ef9927e 0x3bee12e870e9abf 0x482747cc7f1d1d 0xc4c4d8412181de))) (q (q (w 0x3bf62d288709363 0x5ca77fc6bb1245 0x189c5124f0181ee 0x3ab66638eac944b) (w 0x38be67a8eeb1c5d 0x3c0e15b833b0065 0x3c1643981fd1099 0x17ac42d81eb1061)) (q (w 0x3c260fe88629e0f 0x3adc6ad4afb95f6 0x3c2e18a84109ab7 0x23da6adcd5b07a6) (w 0x1a3c75648f787a2 0x35546cd83fa9d5b 0x168434783350b22 0x216219acead1162)))) (q (q (q (w 0xfee783883303fa 0x2172786c0c90065 0x362787c83703fa 0xa1c5db4f118b6e) (w 0x394a143c7111d76 0x3a445dbccf51dd6 0x229447e88e11106 0x2c8e59186da9ca7)) (q (w 0xbe427287d508bd 0x1b5c1b68adb0c1a 0x16dc68383d7027a 0xbe64f389df1402) (w 0x1f9c361828515a1 0x16dc1eb81e105f2 0x2a5c38a8d8688bf 0x1c561ec8f0a89cb))) (q (q (w 0x23823eac3bb11c1 0x3ba44704d8798be 0x361e6c388e49e17 0x3c4e4808ead1231) (w 0x28f675683351479 0x3c4c51e8c5f1295 0x3941748032947b 0x22a45418c8685d3)) (q (w 0x164432a8b8b0776 0x3c0c6fd4a838b42 0x7ac40b88890192 0x24044328bdb0402) (w 0x78c2808a831162 0x16442d085eb0bce 0x1b0c3f887bf0b4a 0x243a51eca3d0b6e)))))) (q (q (q (q (q (w 0x2e2c32a83bb1792 0x28f430d8625091e 0x28e4556448f9b0e 0x1efc2f44a3d9272) (w 0x1b0c61a87f10626 0x238c77387b88bd3 0x23f472986bb1a1e 0xc4c1e681a69507)) (q (w 0x243c3128c350202 0x24646438ee10cfe 0x17a20d3c3a70caa 0x1a0430d8101000e) (w 0x2f7c25f8ad70c02 0x1e1d386551d8a 0x1a0c33f88df15ad 0x1efc57886b08bd3))) (q (q (w 0x1b0c61a87f10626 0x185c30c8e8695e3 0x2b5c18082ff09da 0x186c66186ad0d56) (w 0x69c00385e915e2 0xe9c2d085910caa 0x2edc42c40079506 0x21f44308e9d1b7a)) (q (w 0x69e2d281f70406 0x1e0d380071715 0x1b0c30d8e350da1 0x1eec1898a010fd6) (w 0x16dc2f587830f72 0x149c19d82e8834f 0x21646248ad701a2 0x82c4308e9d1b7a)))) (q (q (q (w 0x69c0f181f70406 0x2e2c2d085a5074e 0x1e32a848f000e 0x69e0038e4b1219) (w 0x2edc44a813b05d5 0x232435d8927074e 0x16947788871121a 0x69c49f86550d96)) (q (w 0xcec16442eb800e 0x1aac28f8978891f 0x3c0a2f4c61b0c5e 0x78c0ff88230a4e) (w 0x1b0c3f987850826 0x3b6444a80d10bd2 0x243456b86831dde 0x16942d08ef110e2))) (q (q (w 0x23c44648655074e 0xbac4d781a7127e 0x2222003cb8b000e 0x16b42dc86db0802) (w 0x17ac0f5888281a3 0x1b6c2d685db034f 0xca175c3f50d0e 0x1b6a2f4c3430196)) (q (w 0xefc3f683eb0d0e 0xec42f487ec8f07 0x35546d743bf877e 0x3442f581eb1112) (w 0xfdc44140d18d0e 0x17a60f181eb085a 0x10b2541c1fd13e1 0x10a2578c3f7042e))))) (q (q (q (q (w 0x20fa578caf10726 0x38c10a806d1a42 0x146440b80c901ca 0x201a5e4c5f10a02) (w 0x201a661c85313b2 0x3122690c8310402 0x361e69081fd040e 0x15cc0518d7d0935)) (q (w 0x37ee22a8aca9afb 0x1aec53183cf11c5 0x23e447e83210a1e 0xbce17988e711ea) (w 0x298c17dc2fb0d3d 0x1f544724e358f9e 0x392e1dd89148fab 0xba2729c007128e))) (q (q (w 0x3542743c3430436 0x1b6c33289bf0a9e 0x1adc4394ed984ba 0x37d60e78df49dc3) (w 0xeec4548783190d 0x2f6c0688ad68f07 0x1e0c777c8b11202 0x1efc2f585ad1bea)) (q (w 0x3c4e31586c30fe2 0x20bc1d880c91d0d 0x252c46f8cd917be 0x17c428085191e26) (w 0x1b0c3f887bf0bd6 0x16442d0862b0a9a 0x3a1e3ea8e530b4a 0x1e0c64385db1109)))) (q (q (q (w 0x37d40f58eef0776 0x18ac36187f10f7e 0x2d1a3c1c5a10b22 0x31c1df83f309de) (w 0x7ac42b882f1142 0xec43f681fd0402 0x252c46f887d17be 0x16942c885a10f06)) (q (w 0x1f547298e8703c6 0x1a7c2ed8db08763 0x17a40f583131106 0xf8c664836e877f) (w 0x220c1bb88e10ef6 0x16b42d785b914de 0xe5c1df85eb0be2 0x1efc3f082eb0592))) (q (q (w 0x1fc43f787130f8a 0x3a0c36187f30fce 0x1aec47186b711e6 0x1b2c42f864f1d22) (w 0x23f471185a50512 0x229447a88f911ca 0xc4c57842eb91ce 0xfdc36d86650d3e)) (q (w 0xefe10a803286ef 0x15cc1f1c0a30935 0x223c1fd84f30886 0x8042a689f71016) (w 0x16b42f3850103d6 0x28c21d849a8bd3 0x7c6988bfd0ae6 0x12fc00d80151d8a))))))))) (q (q (q (q (q (q (q (q (w 0x144c2f485db1cbe 0x7f42d685e70a02 0x333436d45e98402 0xddc4408e23085a) (w 0x193c0f585e90d76 0x16442d286cb0cbe 0x176c42c45e983c6 0x21cc33286db1dba)) (q (w 0x10b418986b70d3e 0x3a7435d8e2310c6 0x1b2c32785e91b7a 0x26ca2f4c1e30b4a) (w 0x1adc49785b91c4a 0x331c35d889d1732 0xec400382eb128e 0x388c76c88968f07))) (q (q (w 0x1f1444388810d6e 0x27de2d686c30fce 0x205412e81371aa1 0xc4c216821b175e) (w 0x19944ed869f153a 0xfdc1bb86db0d6e 0x16e428c86bb13ee 0x1f842f585f10b5a)) (q (w 0x1b0c3f887ef0f7e 0x1e0c31586cb0c9e 0xdde00383b105d6 0x2f2405d811f19ed) (w 0x3442dc83531112 0x1fc439e87bf0bd6 0x1aec48d86c30fe6 0xddc480886517b6)))) (q (q (q (w 0x1694365865f0cc2 0xbac3c1862b0b22 0x203a068c0070762 0x7ac7838e9d0716) (w 0x1daa1bbc1e30b72 0x22040fe880f0716 0x36f24fbc1e310b2 0x19940fe86db0bb6)) (q (w 0xc4c1c5869f153a 0x27dc1fb842d0856 0x1efc3f085e906ee 0x1b0c3f387f10fde) (w 0x18ac2d286cb0c9e 0x1c1d882eb0f06 0x38621bbc0d103c6 0x45c6aa84fd19ee))) (q (q (w 0x2c4c0f5876b1112 0xddc458890110ca 0x197c2d280d103c6 0xec400386cb0cc2) (w 0x3ec07c870081a3 0xdf44998a83163a 0x16bc2878b770f42 0x17ac2f8882f0b6a)) (q (w 0x228477488571c1e 0x1fc439e87bf027e 0x237c4e086c30fe6 0x169443e89c712e2) (w 0x252c71f82eb1232 0x7f4774876a85d7 0x252c48c85a510fa 0x1c1d880d105d6))))) (q (q (q (q (w 0x15cc05184a281a3 0xdde2248d7c85d7 0xe161148385085d 0xeec2db8e410379) (w 0xe1619b83848763 0x17a63f887bf0829 0xddc48347838d86 0x1e0c280851305d2)) (q (w 0x1f9c19b80c713be 0x1b0c41d8813110a 0x7f410081eb0fda 0x37d448a88a91c82) (w 0x78c1dd83c10b6e 0xdde00380d10762 0x6f21d8c4431af9 0x27de31587838b6e))) (q (q (w 0x2a763f887bf0bcd 0x28e4578c8cb155d 0x144c2f44b479272 0x205c4448117168e) (w 0x7f410081eb107e 0x1f9c4ef8df51202 0x27dc31585b70d86 0x1c3ea8377128e)) (q (w 0x390c471437781a2 0x17a62db8a091ade 0x2c844ec80271d41 0x277c3df81751506) (w 0x1f9c3f887130e7a 0x4dc1b385b70fe6 0x200c3498aa68fab 0x1f5436185530e16)))) (q (q (q (w 0x16dc47c8ecb026e 0x20443df89d88d27 0xdf43618b770fe2 0x220c34988e31ca2) (w 0x217c4ed88390bd2 0x229447c88e10b4a 0x276c48a45e98b6e 0x16dc09b82868fab)) (q (w 0x1b0c7418e371cd6 0x17a43ea88531e22 0x1a4400380d106ee 0x3442db80070bd2) (w 0x3ba448a428786ee 0x1a462d288788bd3 0x17a62f4885303fa 0x28c3d5c7ab0935))) (q (q (w 0x238452b8bc09007 0x110c4014b219436 0x3ba44838a231026 0x16dc2f385190a02) (w 0x1fc44ef87bf0d52 0x2c8431586c30fce 0x288e2d2885e9007 0x3c12590c83903fa)) (q (w 0x16dc6d085a516ea 0xcc0368e1e9733 0x119411f8251093a 0x110c0648eab0c66) (w 0x3c1475d884517fa 0x2bec0f185b716ea 0xfec5bb850106fa 0x16442d08d870bce)))))) (q (q (q (q (q (w 0x1aa45cc85a51e1e 0x1f9c3f887570f7e 0x2c8431586c30fe6 0x16dc00385e91006) (w 0xa1e143837701a2 0x2d1a1bbcc731151 0x222405180c90076 0x146449c81eb102e)) (q (w 0x1aa44328bdb0a02 0x16942c885a10bce 0x1efc2f581e313be 0x18ac36187e70fe2) (w 0x169458943fb8b6e 0x17ac1fd85e9907e 0x16dc36187f10f7e 0xa1c47289470c56))) (q (q (w 0x26ca068c00701a2 0x1fac35b86c31d06 0xa1e00385eb0f76 0xfee56b86871b5d) (w 0x16442d08c79122a 0xa1c2d685b9113a 0xa1e00389c711ae 0x38da3ddc2030d21)) (q (w 0x2bee74188038d6e 0x1c06887bb050d 0x2c8612e8d50850f 0x117c5a3c62f0201) (w 0x1afc71b4b7787ae 0x24bc3c18b999d06 0x1eec47c83a716ee 0xa1e0688007050e)))) (q (q (q (w 0x17bc47585010761 0x110c58243b19d96 0x3a42582cecb11d6 0x220c20086db0d0e) (w 0x2b5c58285ad0b72 0x23f4452828711c2 0x155c02a8a96960b 0x1cf44ef8ad91506)) (q (w 0xc8466587f30fce 0x4dc61a81010d86 0x169442f8afb1b6e 0x20e447a88e7074e) (w 0x1b0c1798d1695b3 0x16bc57d8c350202 0x23f45828ad90b6a 0xa1c1d380d1000e))) (q (q (w 0xc943158c3485e7 0x15cc5c888e095b3 0x3b2c582c8eb0886 0x2dde1d38ad90b6e) (w 0x36625d7cad911c1 0x30642f78bd30642 0x1e1450087bf0826 0x2f263f987e70fe2)) (q (w 0x238c5e48b990d85 0x2b5c42f82ef0d26 0x2ddc41c8baf0b4a 0x229447a82f30b6e) (w 0x3440038ad911ce 0x2182179c287074e 0x169443e4b778b4a 0x2ebe1018b769733))))) (q (q (q (q (w 0x21c3ae85131bb5 0xa2c63580290e02 0x21cc12e8d9f0e2e 0x328c17786b7079e) (w 0xed443e885d0592 0x80c5d785a5078a 0x1c4c10482f50416 0x10343f389df0eae)) (q (w 0x2f141d387f30f0a 0xc9436187ef0fc2 0x2dd443943c58c56 0x1f9c2d288630d7e) (w 0x1e141e285d90b6e 0xc9431586c30fe6 0xe9c17982031446 0x20c2143c0d1050e))) (q (q (w 0x3241df42f38b4a 0x26021dfc313174a 0xf4c531850b101a 0x10441d583a914c2) (w 0x26e44b483bf186a 0x1e1426d88790406 0xefe28086c30fe6 0xe5448a8e471505)) (q (w 0x318c49783bf10a6 0x343c2f5889d0b5e 0x1fc439e87bf0be2 0x23e420386c30fe6) (w 0x197c2c88c790cc2 0x169443c82030d96 0x34ec1dfc9c715f6 0x1fc43df8007050e)))) (q (q (q (w 0x3443dd80d10d86 0x117c73543c5800e 0x3a0c3178e370f76 0x1c47c83bf078a) (w 0x39721dfc28701a2 0x3a821a9c3530606 0x2a0c0ba80fb01f2 0xcc10a8839026e)) (q (w 0x140428988e306a6 0x176c06485f10d76 0x343c42f88830406 0x197c2d28e911022) (w 0x23f436582b30cc2 0x1fcc39e8713080e 0xf1636187f10f7e 0x193c34f805f0bd5))) (q (q (w 0x143c71a405f8d96 0x17ac2f885b50b5e 0x25c41cc871b0756 0x10441e6805f15b2) (w 0x1f8419287f30f0a 0x1b0c3f887bf0fde 0x10441e6805f1732 0x1fc43df87f30f0a)) (q (w 0x1b0c3f787e1064a 0x1eee280803280bf 0x193c3308353173e 0x216406486cb0bb6) (w 0x16846de8c4910fa 0x80c10584070b4a 0xf1402f81e303ee 0x1c36187ef0fc2))))))) (q (q (q (q (q (q (w 0x17e1df828701a2 0x1c02f8afb1c7d 0xa1e1018a2280bf 0x2acc72743538f06) (w 0x16dc1e2c5eb0f72 0x80c2d28e3c95f7 0x186c7418e3715f6 0x232c0c6435386a6)) (q (w 0x3242b980a30076 0x20c442c886b0a42 0x16946de8c490d52 0x27dc0f182090406) (w 0x277c3df8ac91b7e 0x1fcc3f387f10f0a 0xd4c192862b0d86 0x3441df805f0b6e))) (q (q (w 0xe9c61a405f800e 0x176c1fd890c81a3 0x3bc443881e9112a 0x3be419280d10b4a) (w 0x3a1447888c9135e 0x346003805f1356 0xd4e02f83bb1219 0x28b21dfc05f1219)) (q (w 0x63c4d285ad158e 0x52c1c086bf03be 0x212c41180c9022e 0x78c0fd81ff112a) (w 0x104c49383cd07b6 0xefc54385d9081a 0xc942d28ef110e2 0xe9c0688353127e)))) (q (q (q (w 0x17c4d58e8511e2 0x338c44a40d1800e 0xd4e20689cd079a 0xa2c3a480290481) (w 0x19ac12e8d9f0eba 0x90435b89a48483 0x249c1a983ab0752 0x1f8434f86650d76)) (q (w 0x1fcc3f787850eae 0x3be43618325134e 0x1c4d58e8511e2 0x21c477886cb0c9e) (w 0x17c06889af0b4a 0x86c5a6817486a7 0x199c59043bf83c6 0xd8c07b8e2a87f7))) (q (q (w 0x186431985fb12f2 0xdc42ab8257089e 0x1b3c66f466b826e 0x193c34f86650cd6) (w 0x277c3f9873d0e26 0x1b0c3f787e10fce 0x19ae09b83fb134a 0x27de774884b0d96)) (q (w 0xa2c1f38ca102e1 0x8fc12880f712a6 0x249c4e18d8506fa 0x1d5c39e88c913ee) (w 0x3ba442586c30fe6 0x10b24a9c93f121a 0x349c44a83bf1b8a 0x1fcc39e8713026e))))) (q (q (q (q (w 0x212c36187e713be 0xdf471349f79dd2 0xc4c4fb89271386 0x23c4464890d12a6) (w 0x34400389ab1d0a 0x3bf402f893f06a6 0x11941f1495380be 0x14344bc8a2d0886)) (q (w 0x6c4411858314c6 0x10441d583a903fe 0x1fcc3f58785081a 0x140426d89a712b2) (w 0x2e7c6f589a50d86 0x212c6b083251bb2 0x193c19283d70cd6 0x27de08b8cba8cd7))) (q (q (w 0x3adc36789fb09c9 0x104438a84130d3e 0x1e1439e89df0fc2 0x1b0c3f987e70fde) (w 0x19ac4fb884b03f6 0xc944d389590c9e 0x3a144868ef10d96 0x26ac4a9835301a2)) (q (w 0x3bf402f88f1000e 0x108c0ca400780be 0x346073803b00bf 0x104c20783211995) (w 0x1b7478888fc86a7 0x940da44e58406 0x1cfc39e80fb02ee 0x961cd81b9015e)))) (q (q (q (w 0x39a057c5b71631 0x6d665a80c30846 0x24620dcce97121d 0x22c0c5439b9dd2) (w 0x307405788528847 0x254e28785e68cd7 0x27024fdc0771661 0x1c6c4dc4ac9982e)) (q (w 0x2c660638f0295f7 0x1e0a598c5b10aa9 0x16c43ed47838406 0x27ec36885530ce6) (w 0x1cf44ef8a010e2a 0x2bc3e187b90f0a 0x1e0c31282090b6e 0x1ffc3d68ada815f))) (q (q (w 0x16dc2f78c2309ba 0x277c50081108f07 0x4462db87830f72 0x1e0e1d5831b0825) (w 0x1a4c4718b7516f5 0x276440883b11072 0x1f9c3f889df0f7e 0x1b8459988fd0d86)) (q (w 0x239437588f90a9a 0x18021d8c5e3000e 0xec430d86938d8a 0x2ccc76588eb0886) (w 0x1bac47c854d0dc2 0x288c2f1800711ca 0x1f0e2db8cb08763 0x1c3478d3b1839)))))) (q (q (q (q (q (w 0x1b0c3f887bf0bc6 0x154c029843693b3 0x1ec21f4b4d8aa2 0x2dee2898afd090a) (w 0xc5c33b82b10f9d 0x1f4c5bd84550cef 0x19243ad875f0f12 0x32423c4c5131a66)) (q (w 0x11e427b811500be 0x28c0da849b0f6a 0x85c221857310ce 0x1b8466c8985105e) (w 0x367c210828a80bf 0x1c5c12e869718d6 0x1aec227891b137e 0x205c22180a30936))) (q (q (w 0x17c37b89391472 0x182c6ac85010a32 0x1d5c38985e30a9a 0x1f9c3e289df0fe6) (w 0x1f842db8c1d0f12 0x1b0c3f8879b0fde 0x6f42da85af0f42 0x34ca210c16905ea)) (q (w 0x110c17546778cee 0x2614417863305d7 0x128a02fc6e100be 0x250422180a30c66) (w 0x17c49c8a39102e 0x108433b85010a32 0x1e242a6875f0fa6 0x16dc2da85af183a)))) (q (q (q (w 0x1f840b482f5037a 0x1b0c3f8879b0fde 0x250c37089c08843 0x6f42db84210cef) (w 0x1e6c39287888843 0x1b0c3f787e10fe2 0x1bc0698d448d2f 0x15540b8817501f2)) (q (w 0x27ec3f389df0b62 0x12ac037c7f30e7a 0x34c3cc800481a7 0x30743b586970cee) (w 0x6f42db85b50b5e 0x29ea069c6c30842 0x108643589070716 0x368409b8c5b1241))) (q (q (w 0x19de435897b108a 0x2e623c4c5a510c9 0x1e242db87998dc2 0x1c4ec80d3037a) (w 0x3072069c3b10bc6 0x34c2f585b717ce 0x1c36187f10f7e 0x110c34940d38bc6)) (q (w 0x2dee30d89d99776 0x1bac32a8d1d1271 0x186c3178b7b174b 0x178c00383b101a6) (w 0xec678588e481a7 0x1bac3ea86eb1c95 0x1fc43df8c948fab 0x181a5e4c6c3178b))))) (q (q (q (q (w 0xa4421e864f047e 0xc9c0408b970d46 0x1c5e487d48d47 0x184c18b47d58bc6) (w 0xc5e17a8b630fb6 0x1b843ea85b70735 0x1b0a1cdc5e3000e 0xda470147d5953a)) (q (w 0x11fc14686bf1236 0x18c472d823f0faa 0x15444e785531282 0x1f9c4ef87f30eae) (w 0x19544a38c1d0d86 0xec42f18007128e 0x273c2ef4a9d8736 0x1c54e868f0dee))) (q (q (w 0x1b0c3f389df0bc6 0x97418b45df8736 0x121448d8073098e 0x5a422a86bb15fa) (w 0x1adc4a543179296 0x16bc34b83171282 0x1fc43cd83b10b6a 0x1c4c3ab87e70f8a)) (q (w 0x1c2db8c1d0fe6 0x177c06985e50bc6 0x1b0c3f787e10736 0x316c667892e862f) (w 0x21e44e789b31b42 0x307433588530b6e 0x1fc43df87e713be 0x1c37583170d86)))) (q (q (q (w 0x1aa442b439b8bc6 0x1b0c3f887bf03fa 0x177e2db8b988763 0x1b841cd83b1178a) (w 0xc5c36180d3000e 0x34c18b85e90bc6 0x239437588f8862f 0x140406480d08737)) (q (w 0x28c2d085e718f2 0x8040f5882b113a 0x1b0c3f887bf03c6 0x16443758c1d0b6e) (w 0x1bac4c086910ae6 0xec6221894481a3 0x1c0688939128e 0x34618b80d30bc6))) (q (q (w 0x17a6296852114cd 0x19ae296852117bd 0x155c08a81270849 0x126c0da844f0876) (w 0x219c05185910cd6 0x20bc45084430ae6 0x6d6370898511be 0x160c1e6819709f5)) (q (w 0x141c5a6858113fe 0x2b242f1854d0bce 0x2dd40cbc553024e 0x277c3f581e3111e) (w 0x1f9c50086e103d6 0x1b0c3f887bf12a6 0x14041f1880a884b 0x113c5ba85e7032e)))))))) (q (q (q (q (q (q (w 0x109422185730aa2 0x1fac0f18953036a 0x3443f887bf1402 0x1b0c3f389df062e) (w 0x8042f180070dc2 0x19aa0cbc0d303d6 0x17c4c2882f0b22 0x153410081970b6e)) (q (w 0x1c370831701a6 0x14843d5405f8bc6 0x16946248dbd0146 0x65e2b9844313be) (w 0x65c0dac5190bcd 0x3443f887bf0842 0x17c5cc86c30fce 0xc5c2f180070dc2))) (q (q (w 0x1b8402f8b990b6e 0x28f202fc5e3000e 0x2f6c29080c90076 0x205c44480a30b42) (w 0x16440f1820103d6 0x34c02f87891272 0x16dc5ba405f862e 0x2134319869281a3)) (q (w 0x211442b844301a2 0x1bac37081fd10a6 0x34433b8552832f 0x277c4c289810b6e) (w 0x178c00386eb0dc2 0x1c375869087c7 0x1e6400344218bc6 0x18cc30044258bc6)))) (q (q (q (w 0x169436280d11e0a 0xf8c2108443084a 0x178c0038317032e 0x34c36187e700be) (w 0x26744a286f681a3 0x29ec48041978886 0x2c4c0cb8367072a 0x17c0688939107e)) (q (w 0x34c2f18007062e 0x1c37589d880bf 0x251a068c61b0bc6 0x2394315862f174a) (w 0x1c02f861b01a2 0x8fc72d405f8bc6 0x34e6ad872081a3 0x1b7447c89b90eca))) (q (q (w 0x3ada0cbc16905ea 0xf340808411062a 0x356c499814b03be 0x20bc3b280c9042a) (w 0x2ccc66c89c117be 0x16b42db85af032e 0x17ac28985150a06 0x33942c885a10be2)) (q (w 0x17c2f180070a9a 0x1fc43df87f30f0a 0xc5e0b482f50d86 0xbea1f1c5af0bd5) (w 0x356c25942fb8f9e 0x1b744c08be70eca 0x6f42db85b5130a 0x1c18b88eb12fa))))) (q (q (q (q (w 0xbd43f987850bc6 0x1fc43df83e302d2 0x2aba18bc05f0d86 0x32401d849b1146) (w 0x144441580a3042a 0x17c463c8501032e 0x1c36e889d0b42 0x277c3f987850bc6)) (q (w 0x1fc43df83e30fce 0x16d422185730b22 0x1b0c18b80d90b72 0x2974556419780be) (w 0x98417e44218ae6 0x3adc66580670632 0xd4c05f83ab0752 0x1aec47988e30e2e))) (q (q (w 0x17a439184a30c66 0x20443b2875f0146 0x5a417a878511ea 0xeac17d8eb6817f) (w 0x2b643b2841104c3 0xacc05f8afb064a 0x108436e819717ce 0x3642db85b50b72)) (q (w 0xc5c22185730b22 0x17c2f1800707c6 0x1f9c4ef87f30f0a 0x1fbc3f087f10f7e) (w 0x2fe0b482f50d86 0x1a420cbc6b71365 0x2fc2f180070dba 0xbec2ef81bc85f7)))) (q (q (q (w 0x169443542fb817e 0x1efc17d8aef05fb 0xbee05f86c30fe2 0x324051803b0a95) (w 0x36f462488590a42 0x1a441598ceb0b4a 0x16dc2dc8b990dba 0xbec221857301b2)) (q (w 0x17c2f18007017e 0x2fe36187f10f7e 0x27ec25585b102e9 0x270417dcce50106) (w 0x13944c2897110ae 0xf8c3f9873d0dba 0x16d42db87f10f7e 0x26e417d8852862f))) (q (q (w 0xc5c4c0896911f2 0x1efc1f187f30e7a 0x251417dc5b50fe2 0x2a5c06943178d86) (w 0x1e142a7845d1cee 0x17c20386f70e7a 0x214c4dc88f912d2 0x1c82069c5e3000e)) (q (w 0x1bdc3f980d31df6 0xc5c47c8853080e 0x6f436182fb0886 0x178c003805f017e) (w 0x110c18b86f7032e 0x178c00381bd05f6 0x17c36180bf080e 0x298c0128ec881a7)))))) (q (q (q (q (q (w 0x1cfc18c83211d6e 0x1d6c38f87650fe6 0x1b0c3f887bf17ce 0x30d41308dd4804b) (w 0x23d441c8765004a 0x2f9c3f9878511ce 0x1f843f887bf0566 0x12012c6c30fde)) (q (w 0xeac1d48e350d76 0x2bec1928ad90822 0x1bdc0de85b5004a 0xf8c069868f17ce) (w 0x17c20385e3000e 0x1fc43df87f30f0a 0x2fc36187ef0fc2 0x2fe2218934804b))) (q (q (w 0x2e62069c0251445 0x1a440cbc5b70dba 0x1a7c12e8ca884c3 0x1dec3ec83e50516) (w 0x1d9415882d305ae 0x143c1cc8e3514de 0x2b6420885f119f2 0x34c13083250e36)) (q (w 0x16dc2da85af0b72 0x178c0038025037a 0x1fcc3ab878500be 0x1fbc3f087f10f7e) (w 0x17c14380258d86 0x18c471d8ebe81a7 0x98622a887d10e6 0x11fc43980d10521)))) (q (q (q (w 0x3064627855108aa 0x277c3f9875710fa 0x1b0c3f38a011592 0x1544101826081a3) (w 0x98636187e713be 0x396c494853f123d 0x1d3c133828b047e 0xf6420586730fb6)) (q (w 0x98436a86d1148e 0x195450087f30eae 0x154c02989cf0952 0x1b0c3f389df0aa2) (w 0x9843b280d084c3 0x179c43e84db0a16 0x1fc43df85a51b7a 0x9410482f50406))) (q (q (w 0x2b2432a80d300be 0x28042f180070dba 0x80c17e86c30fce 0x195405f805f004a) (w 0x17c01282030d22 0x15cc01d8aac817f 0x21ac06485210146 0x16946de8c4910b2)) (q (w 0x1fc43df80bf192a 0x80c0fb81e30d86 0xbcc02f80250416 0x17c01282030412) (w 0x121422a8ee0817f 0x21e45cf8697098e 0x1f843f8879b10be 0x16d42db86c30fde))))) (q (q (q (w 0x65c37b85a50b5e 0x9410180bf0bca 0x178c003805f080e 0x974635808681a3) (w 0x8c43987171b3e 0x33c25a846510c6 0x19946de8bab0d76 0x20241928a0710ce)) (q (w 0x217442c887910d6 0x1fcc3ab871310be 0x1fbc3f087e713be 0x1bdc06885a50d86) (w 0x101c2f18007032e 0x80c0fb820903c6 0x17942d6805f0416 0x80c1798025017e))) (q (q (w 0x8e02f80250412 0x186c23d83c51555 0x1c36e88fd0046 0x17c42f82030bc6) (w 0x117c7614025960a 0x2fe3178aab130a 0x15cc06c8c991d3d 0x17c05f80230c4a)) (q (w 0x178c00386dd0d1e 0x21aa05fc023004a 0x18bc05f82031a3a 0x8c30d805f004a) (w 0x1c5bd85a50caa 0x393a012c0230bc6 0x120c55589fd026e 0x5fc20908f6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012062339038109700),(2,1491011),(3,9445872499604613038167),(4,13909313446075121041416),(5,534855084371945943980223701127),(6,2435096330065307287556),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,9335011860383619883095),(18,76472417160289552117252183),(25,515044718053547161499015979150),(29,7674566192526900969608),(33,70125519857961785946972329),(38,11437373169105750794247),(47,9335011860383150039104),(50,9335092938925975871650),(51,279808000370424893023302664236),(55,67964427968349544227724023903639805977),(67,21761550277852453192908804),(70,6383334645262242160775),(76,53198971783196262018416773),(87,21103766303147813105365159500050571289),(91,58337349278957948676317332),(92,130302598054029),(95,27916364037499625262559041214617026585),(96,1013428127148531847),(103,67103020661321796974485639),(106,122607224676495),(108,207264452165664),(118,86441664369572614550757395),(120,479164099986032014745596246456036520828948),(126,846776247090618516),(128,468410099535675424),(132,7859123709654858776708),(134,111225344837124888237309997),(136,572010484829118496),(144,6641530511650326749316),(146,35893456234921920675547322936431018116),(159,1585320400987095071),(160,212945636025492529259076435972),(178,15237506058024617959497),(210,1013428127148482695),(211,106391670943718207530532893),(218,1585329197751713809),(219,77380144848956864553558185),(220,12080431158),(221,9408924975959052370079),(222,57181114974240),(226,65289410679069454651039877),(229,1135017066924613713),(230,12101681162681919782980),(231,1139514621720789020),(234,138554573168781),(240,4685896368825487982624),(246,10330316306611169271816),(281,968373436022988947),(282,170982581846078),(283,1585320400517603345),(284,1400689310483095607),(288,402913100031441543406875819648924418146345),(294,127557644394629),(298,810742502202318980),(303,14905541226988472623148),(306,10847144907794660253702),(316,819750800968704134),(317,38387195238940657437827097),(318,64987179224159199817810068),(319,1035927981531652230),(324,140204712665261),(329,89464347790445215033270289),(330,65289853441461269392728214),(331,1697914241036107814),(334,8191327264457341788313),(336,828762947890700311),(337,11806353092076256960529),(345,1585329197751476241),(346,3910984495092619116572),(349,864796144030818462),(350,2941032),(353,76169447894176891979350046),(355,111230030337156604477898832),(356,102266259734690),(364,89471284018418509091504132),(365,1062977067489304744),(368,1153060604975915181),(371,8892402627796626940069),(372,515044718533180521813973803150),(373,8560248631284561289361),(378,548888),(380,1022576859977004441051356209207),(386,2854842515467903121233029404041251808250855560),(398,14610330271413866733609),(399,8043649714781443809426),(407,277330607695589446404865884176),(410,42540468506036744627042313249757855799),(416,1085469776657326242),(417,869296994543485073),(418,1085473625552068770),(425,1000352269977598010409483690016),(427,4685941425712683999273),(437,19647332212727234408218646),(443,12617973923),(444,1720497661725778023),(450,77378373754333265327759505),(461,9482765956958927716392),(462,1878035133500973082),(465,981889732597473426),(470,108313439338637),(472,139104395894985),(479,5679629344496678933191097384640534),(481,101167217877149),(497,1585320401255981088),(499,869299743725289634),(501,1148524020670759074),(504,869299739899117598),(508,860288145685758111),(509,38387564205356124442271766),(513,9335011881281052147736),(522,1585336894333050960),(529,55616491349509745386070151),(537,80273342496835),(538,72846340934460285912645768),(539,262474119257666047147497807878),(540,887298196832829572),(541,896305396087570564),(543,178125984538628),(550,954875284611965060),(555,99135754523020228232028167),(557,945879886450987568304639893526),(560,12027736550504854511622),(567,869298094323605652),(569,1035945575865450695),(570,69825968455742),(571,1035941177416278150),(572,1035945575865442438),(579,7969961827575354613895),(583,8892168410377017901201),(584,1697913688528707625),(585,111225344855152482161532945),(586,1062960026334036105),(587,12080627766),(594,99517144965268),(595,31435650307130816536387592),(599,923326993851793540),(601,140201154904118),(602,932334193106534532),(604,9298064320797154025604),(605,986377388634980484),(606,1139543211977023664),(607,119860593524899),(613,9445818464106941358256),(616,477901681466873220910678270105),(620,855784545856987271),(624,1612345848116158543),(625,871608923411475773052359835680),(627,15237582624165011775561),(629,477902286077402023408285507729),(638,5192928280498603478425379494158486),(653,6815127335798129937043953392230409),(671,1139511323186667673),(675,8191327264457945718919),(684,103367843486942513972305945),(705,1891581668591591450),(728,15089828501747556081668),(748,11806488200064943972400),(751,76776124557350302946877468),(752,9371954918370355814558),(758,279807093712985205292776423456),(770,127556839186565),(779,1153061706366836926),(796,70428452293635046798360720),(802,140202765713462),(805,732948758678915954975743197188),(806,42540427871878387091561147708734701727),(808,4416048466056957611287766147088211074752135209),(809,200118431744044),(813,631425893486010160697130262690),(814,633901773564405263816883191967),(817,70126220906302428560302276),(820,716156463525953590),(826,13503584177088541343790),(834,77077544409610695080321183),(836,1144046262788341934),(837,1080995317645164718),(838,1144045712428351662),(844,13577312605488242360365),(845,3375208),(849,7464738912274266009534486196592657),(850,106115422920873),(852,12987079847173117632585),(876,89464347903039054343864345),(893,1751936540138848260),(894,11437553313091718209561),(895,1769950938648330244),(896,1787965337157812228),(897,9445602263833815408807),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,3514711),(902,1139516820744904852),(903,31435871731111196889497625),(904,423386197419933718),(905,3547447),(906,11806488200064071442464),(907,1540287703248461831),(910,1260136399559269751729759626670037723579990020),(914,4899495977),(916,3547409),(917,3252501),(918,13208337187766832390185),(919,11806353092076257116189),(920,65289115531152180200521876),(921,11437260579115603533845),(923,2892057),(925,3514649),(926,3547417),(928,1085485721992159433),(929,3547423),(932,3252517),(934,3252519),(935,3350823),(936,1337626270846468134),(937,3449129),(938,3481897),(939,3547433),(940,1769972931565568044),(942,1783483730447679532),(943,14499618272979467206722),(944,1819512527466643500),(945,1842030525603495980),(946,14942340130748496445506),(949,83571339952152),(950,11474343210751126437896),(951,38387564200847577683779625),(952,77077913200372033191690400),(954,207262103035942),(955,3252549),(956,42540427911505465924671241645886611618),(958,17114824758),(961,11806208965891655467037),(962,3547457),(963,3252551),(964,1139527816598519836),(965,3318085),(966,10330613552982870097937),(968,80273342496875),(971,193529012559904),(973,3514697),(974,756685010740740136),(975,900800198816596040),(976,14610298737421724516418),(977,116558031536260),(978,864771401797632064),(979,138548264091780),(982,3449175),(983,118211795820692),(984,31133418915280303409061913),(985,99517144965267),(986,1143994578694602878),(987,1080944183911415920),(989,505132735110898818910633705553),(990,34156213156237184156049425),(991,3514721),(992,963850593599782998),(993,15237582618668124790857),(994,3383655),(995,3449191),(996,3481959),(997,3837386676580274069545),(999,4021795574921199894572),(1002,57181114974288),(1003,819735405523927094),(1006,314470926191642825358326612016),(1008,3481969),(1009,77379554463065167451390111),(1010,1035908187637710950),(1013,3449209),(1014,1139516821281816738),(1018,684627416702812184),(1019,1008886589873487968),(1020,98965845491844),(1021,38387564200847578690469936),(1022,657604719426961424),(1025,1148549857649959014),(1030,117111478493332),(1031,77078355922229802220929184),(1036,846777347407683732),(1037,869295344739147911),(1044,10920940888539839766533),(1050,55616823422429918951276679),(1056,99516071190662),(1057,1396185707835744278),(1064,10920940892388331790341),(1069,1585320400987086873),(1075,117111478493331),(1076,1085491219550249096),(1083,1135008823070081048),(1087,77380661380308926490812592),(1093,65289410679057909309161607),(1094,711649014467035166),(1101,6003850754157854632387672946032644),(1107,55315034729915877442175000),(1109,140204713058492),(1110,1396163717603188767),(1111,4685909891719199383577),(1113,68009493773203469805756551),(1114,9335065917328211706009),(1115,70125667467947571225632921),(1116,210560637919254),(1117,77380587377125211902304409),(1119,62870599741582824055120008),(1121,12987079838376353341465),(1123,1855597951952076832),(1125,188026622558295),(1127,116561655931045),(1128,101167217844372),(1129,1720444882952609847),(1130,77380144799411771630887057),(1132,9408924951217557463185),(1134,62569327476838052316414088),(1140,59847953106111429574983815),(1147,11806488200064876675101),(1154,7859069664260307075112),(1161,7121289988698641997972),(1166,959367887847719065),(1174,7859182269645832093849),(1179,1080990366486749295),(1186,139104395796676),(1191,100616589090889),(1195,76473450290564718738555040),(1197,76472859994754360032903313),(1198,968391031363379353),(1199,508960089106292761),(1200,100617462030484),(1201,1157564208629153856),(1202,65289853509024612403519621),(1203,7047444454062500708488),(1205,103366442524805),(1207,99136086640987943144554504),(1209,31435650338658765123092488),(1215,1157564200911634496),(1223,1157565308946088000),(1236,57180913590294),(1240,10921269704093625294886),(1245,1540278906014588947),(1247,108202919607636518030991401),(1249,1008896482927444022),(1253,11806208974138932199455),(1254,11806208974138932191261),(1255,1540287703718486089),(1256,1080990366620786742),(1257,77075699505508196780597405),(1258,1720444882952577055),(1259,111225344864159680946511889),(1261,959372836119945369),(1262,106115020071065),(1263,3383639),(1264,31435871762645741338132488),(1265,255044061059611549399232200712),(1266,31133308234815862091358230),(1267,3383607),(1268,38385424085766964454301704),(1269,154485544902678),(1270,2287643980713353723924),(1271,1400689309610598431),(1272,10330568524683647590420),(1273,1720444884228038718),(1274,103366241099924),(1275,67707705058170880068943926),(1276,119860996194508),(1277,10330361346456203501573),(1279,1720444883154198590),(1280,3383679),(1281,56826191963905616159858828),(1282,954847243776589854),(1283,111225344864159681416273961),(1284,572008835561480223),(1285,69824827285535),(1286,1013428127551529110),(1287,972894630990749829),(1288,16175177908),(1289,15906275440),(1290,15906537584),(1291,1134995623226376222),(1292,68010047175512486482985096),(1293,101715093749800),(1294,869299742987010207),(1295,65289115531152180200521864),(1296,9408979020801700700329),(1298,3800421132487614603289),(1299,188572754493472),(1300,572017632325910560),(1301,38387564200849228897583136),(1302,119307280056392),(1303,14429880446),(1304,13577312605488175251504),(1305,1720444884026400823),(1306,139104396050628),(1307,72846082459332233862955144),(1308,977386682523910208),(1309,68009715161149554038136982),(1311,105561572507702),(1312,833265441161150488),(1313,8191327264457543114887),(1314,977381184965771318),(1315,1720444882952658999),(1316,4685864843627156733983),(1317,2629943),(1318,57429843203460139597349006),(1319,10268876828),(1320,869296994543542434),(1321,954869236693827710),(1322,67101249760377172994998414),(1323,92369245610024),(1324,109961431654472),(1325,100065827004470),(1326,139648245604478),(1327,9335097437577800917128),(1328,131951664210032),(1329,262470492037476332793191841836),(1330,959370087072440467),(1332,72845197051657589062140040),(1333,77078355922227602392293406),(1334,1085494517682479270),(1335,123314603042287727034376258),(1336,59848580340445931772117127),(1337,10537345173),(1338,101715093667880),(1339,105015844151461),(1340,1139511872942481556),(1341,1139527816062607517),(1342,7010591510958125162646),(1343,954851641957023808),(1344,72846340790327503502999688),(1345,84628386433217747979804692),(1346,8560158537848986337304),(1347,2629736),(1348,38387453493361538668937248),(1349,76473450290566917828976800),(1350,8302007728899599098006),(1351,633901771793504311495852531857),(1352,7416419872882348327024),(1353,9445872508952139661417),(1354,77380661308242536426627225),(1355,14942159953224739758086),(1356,981897982156251301),(1357,1860038328989442073),(1359,3579091736498750619670),(1360,7969862734086948462728),(1361,968358042658701342),(1362,689133764974657566),(1363,4685909891720205828118),(1364,72845197092194933510815880),(1365,126457260343401),(1366,118761551634580),(1367,65289410566464070132859025),(1368,118761551200389),(1369,1022608598670229528097451417655),(1370,9297848146915528572982),(1371,11843278096073809494024),(1372,345764107516461582118808967110381446242440),(1373,5152286701149998147341654684778638),(1374,127557644656804),(1375,711652310518341665),(1376,132506990731460),(1377,1062977067489263784),(1378,572004985794387999),(1379,4685981958111276752969),(1381,207264250781766),(1382,1396172513025007638),(1383,2109625643747786017824911181217800),(1384,572008833883758630),(1385,32039854985043497856811012),(1386,1135039063063625924),(1387,1139514621721690274),(1388,508942496047636512),(1389,1540300898059345990),(1390,139103791849673),(1391,139103791849636),(1392,103366442524845),(1393,1035941177416278159),(1394,5152281742740121736583994464714894),(1395,846777897163399315),(1396,1896075923242672166),(1397,170437120548902),(1398,959367887847760019),(1399,1585329197751541792),(1400,6937118935300231758651388607578199),(1401,4503148070054836992469201363058833),(1402,10330613552982870114321),(1403,77379554490087314904318097),(1404,68010047216058627024666772),(1407,99136086609449551411879961),(1408,58337681405931763667304593),(1409,7822234725107067043972),(1411,99135754459968184181399577),(1412,1540278906014343187),(1413,851279847053607069),(1414,101167217877140),(1415,5192923329041046992418833773699096),(1416,477901681466904744458668204177),(1417,864776896871931929),(1418,391851654179504150),(1419,257511174986999933356833144849),(1420,596749970605233053198351302801),(1421,7895855029175781105673),(1422,10330424401798990340103),(1423,12618036865012607426579),(1424,4058752127205888040982),(1425,767600205018302563057305698326),(1426,819741999438700567),(1427,10330505461644010881029),(1428,139103322144796),(1429,1396149423549374502),(1430,1265541734411264025),(1431,4219219100147745516543516301467790),(1432,123625283020393905364606980),(1433,9371909852130196578344),(1434,716158662482231443),(1435,959354142341644435),(1436,8855139752659871146012),(1437,508960088569397265),(1438,1720444884026400827),(1439,8191075032088595030158),(1440,1396151622304055327),(1441,1396163717401862163),(1442,11806208974137992675345),(1443,2693517402826260946976),(1444,58035486826500206351319188),(1445,100617461899397),(1447,1720444882482896927),(1448,89464347903039054343880729),(1449,89464679944432381115809817),(1450,633883637795502616463772221585),(1451,13208337187765825708079),(1452,2545947935142031040518),(1453,1720444884228038750),(1454,1724939137402593318),(1455,5172571580286572660634116523557012),(1456,869298644079460514),(1458,7969822193993922060423),(1459,7969822201690503454853),(1460,10330568524683177787400),(1461,140754468438125),(1462,633898145016036472503902929055),(1463,77380144799408473029337248),(1464,1049457474728665236),(1465,9334881263145278742681),(1466,1860056472676524126),(1467,139102516576284),(1468,7748333607848509722282904150597726),(1470,17114234982),(1471,9445818464106471563440),(1472,207264250781718),(1473,1139534410984628359),(1474,11806425149670160670752),(1475,855787295844065437),(1476,126457259827241),(1477,140754468872380),(1478,1697926886091186270),(1479,1080990368634232943),(1480,972894630655205529),(1481,5213094309532466471032427897823368),(1482,959377233696465029),(1484,1144053407868239900),(1485,1139537711398051865),(1486,67102393539577835217404049),(1487,111225344855152482161532969),(1488,9298023808193663434908),(1489,111225861386506744800010288),(1491,468391955110477844),(1492,8855121781692070961176),(1493,71939277553794800009076881),(1494,1135039057156775977),(1495,9335011866980219625505),(1496,1080980468465541161),(1497,633893309312739995191319216287),(1498,972894627433619589),(1499,633902378470253115977070035103),(1500,1697892797807722528),(1501,131954818482281),(1502,1135007172259405847),(1503,77380144655275690485457056),(1504,1139516820946329748),(1505,968391031027835033),(1507,16912465974),(1509,968373436358566035),(1510,572010485298741280),(1511,1396149973036507155),(1512,9371914347487110922366),(1513,1585336894333083680),(1514,869298094457921700),(1515,65289669037080275546341511),(1516,207262103035926),(1518,1396163716931985415),(1519,1144034165945630846),(1520,62871559003799854209179781),(1521,1540287703248609302),(1522,38387564205347329960124424),(1523,1585329197751574560),(1524,1657386792460812368),(1525,10330505466592283009046),(1526,1396185707164459033),(1527,77380587593307341140115618),(1528,227057674731582),(1529,7969961827575153287318),(1530,210015244132399),(1531,1720444882952527919),(1532,1148557009039663292),(1533,25233858633),(1534,981897982155882520),(1535,77380661164111953040498845),(1536,1396185707433091110),(1537,869298094457921684),(1538,106115557138460),(1539,1139516820879220884),(1540,2302056),(1541,1697874653382623240),(1542,572019282063188062),(1543,1153060608667033781),(1544,1139516820879220900),(1545,959366236768223379),(1546,54504960150234700186573878032471228422),(1549,1157565308946219072),(1550,141295700803648),(1551,468391955110477832),(1552,99135754491495030974652441),(1554,2435096331165020241924),(1555,108312969494662),(1556,99135754568056224505602065),(1557,65894390187793823386845316),(1558,9298118379386046660742),(1559,2433128),(1560,1013429776953188487),(1561,106115557138606),(1562,468410099401359392),(1563,972895727079120967),(1564,972895730300346391),(1565,1720444883154100286),(1566,9371815281487770419216),(1567,76170591758970140203647124),(1568,1013429776952729733),(1569,4219246329085289787507094672441476),(1570,7563903741933061734533),(1571,72845418376549429549342860),(1572,117107652263952),(1573,1134994527540666500),(1574,6004063715513162776193889242218504),(1576,1148557009375109293),(1577,981902380337037398),(1578,972894630990749843),(1579,1860056469454905366),(1580,9445881514501053358239),(1581,959372835784401053),(1582,89464348038150891455676424),(1583,1153060609002578101),(1584,77380144655278989489987729),(1586,999917878961684551),(1587,999917878961037335),(1588,1144052854421200991),(1589,1396163716931960851),(1590,122408425186410819356295234),(1591,119688342092277903713206338),(1592,1585320400316006417),(1594,959366236432547868),(1595,77379074744119415330291728),(1596,1080983771162443888),(1597,176475777458198),(1598,70125667467947571359654023),(1599,131956831232073),(1600,123153758814262),(1601,972894630655205523),(1602,7121298999747529670705),(1603,119860593524916),(1604,7895918079571503816727),(1605,959370086870974621),(1606,1396151622303997977),(1607,9445881514501254660255),(1609,11806208974138261053457),(1610,1585329197751713865),(1611,3088737),(1613,12986944728737324933137),(1614,1585320401457127453),(1615,7010591510957722427527),(1618,77379554490087314904653984),(1619,77379554463060768935108761),(1621,1697910392141512736),(1622,140754468438189),(1623,188022327484495),(1624,1860043277261791305),(1625,65288783381672462371586183),(1627,14093884491596093440062),(1628,16980017248),(1630,65289927187903518518485139),(1631,7969822190145161560199),(1632,132506721886381),(1633,871582328814543361366133309464),(1634,117110337872005),(1640,53198824209243672341971077),(1641,227054990180374),(1642,31435871731116695655464968),(1643,549702808208366602769535254663),(1644,1144031963700273247),(1645,1540278906014588953),(1646,959367887847760025),(1647,1860034479021023257),(1648,10330613566177009647636),(1650,1585320400316342304),(1651,549711269803552101045015560334),(1652,9445881516150320775343),(1653,725163654659670032),(1654,64382716314351885700243604),(1655,12986944728737324982289),(1656,4543789653634645879776375574003857),(1657,468422194700410905),(1658,9445881516149314142367),(1661,1697904892972556313),(1662,959372835650085017),(1663,55616823417926319323906193),(1664,118761551667348),(1665,138553096519884),(1666,72846488539946319787458735),(1667,1540300898059345942),(1668,139104396050596),(1669,596759340149382546285063635079),(1670,2398355985748178763798),(1672,1585320401456848921),(1673,11806208975237504303121),(1674,14093884491596093202487),(1675,207264452050976),(1676,8191327264457945768071),(1677,10330505461644010897425),(1678,129757943079113),(1679,314467903397401870129397424169),(1680,5756068777312087449624),(1681,1540300897387798553),(1682,1585336894332600351),(1683,1540300897387995167),(1684,117111478624420),(1685,117111478722729),(1686,13208440776058102145062),(1687,711654512695975969),(1690,959367887847760005),(1691,968391031363379333),(1692,1139516820879220905),(1693,1585336894333050912),(1694,999917878961578119),(1695,9335137999664684212432),(1696,1720444884026613847),(1697,57178295943190),(1699,572004985794191385),(1700,1135030815786934473),(1701,9445818463007428714545),(1702,178283314408939000453610389508),(1703,111225344864159682557190192),(1704,4058752127205888016406),(1705,1008926177124515936),(1707,262470492037476332790507159556),(1708,57181114859552),(1709,1000352269719158940293994381341),(1710,3448936),(1711,139101174407337),(1713,9371959419221405409406),(1714,139103791653037),(1715,495453140528062505),(1716,67103352950438944727810182),(1717,65289410719601851297374341),(1718,1540300897388191817),(1720,626455392838612595821153370271),(1721,119687567288493311217205314),(1722,13503521126143398363185),(1723,959367338091946117),(1724,99135754595085519656919108),(1725,132504305967273),(1727,77078355922229801415622816),(1728,959370087072440473),(1729,959370087072440477),(1730,8265010639265696841782),(1732,76471310414200724954185792),(1733,57178765844518),(1734,76772656299278158145814654),(1735,7969822190145161552008),(1736,99135754491495030840434713),(1737,1396172513494884393),(1738,4705996929728359232140798472691848),(1739,9335065917328211648672),(1741,9445881516150320652447),(1742,5172640919437026175437630963179668),(1743,10920936392637465042952),(1744,1139537711398584407),(1745,1148522919883980959),(1746,59243416400319521383055493),(1747,127006747828393),(1748,1139543210030604452),(1749,1860034478551121945),(1750,9334867745748857069716),(1752,1153061707239112815),(1753,103366375415977),(1754,596747854320938922644857962632),(1756,7969898772232433639560),(1757,7933059319581075726472),(1758,1139527817538797596),(1760,815244451555385360),(1761,106115154485411),(1763,8191075032088662097983),(1764,6789194545579406163977),(1765,7416460411876467294344),(1766,1135006623242330249),(1767,13909417045358889328681),(1768,8264965591174996852832),(1769,1720444884227702831),(1770,11806353092076257017881),(1771,141303419248704),(1774,60452526669359389095264328),(1775,68010047175525681025196180),(1776,623994323909180582197724250245),(1777,12618608884294871662679),(1778,7822243731756700311687),(1779,139104395534500),(1780,76471974546533565092659224),(1781,13577375657532561612848),(1782,1135000025098764425),(1783,8560244123286619062404),(1784,55617266207344130883035289),(1785,1035937327917416615),(1786,139100905013276),(1787,11806425149670294937632),(1788,139104395632809),(1789,1697913690676453449),(1790,42540468476323463933257597833727721631),(1791,1008928926306238620),(1792,72541784865505680842326128),(1793,933476915841682148304714448951),(1794,1035927981732978822),(1795,1589827299619561545),(1796,1135007722082852996),(1797,13577744987886713684072),(1798,4685981958111478079561),(1799,1585329197751148561),(1800,8560226109437797523465),(1801,1044936280432255139),(1802,11806425167262682431505),(1803,62871780364728738858016904),(1804,7084265880767993774144),(1805,1950128462002315286),(1806,139099563647088),(1808,99135754568056224505733137),(1809,1148557006153965730),(1812,4685864824934183936020),(1813,84628017435285879810891796),(1814,72845197011121893276901521),(1815,77380661380295180246335647),(1816,8302016734450324963473),(1817,9335137995815051133109),(1819,1080990365681262694),(1820,139099160518697),(1821,933476915841682148304714473527),(1823,1144046258022760553),(1826,9445872479809309638680),(1828,140754468577468),(1830,981897982156275784),(1834,9445818463007429484711),(1835,8892312543159427604660),(1836,77380144848956864553672879),(1837,132506990731428),(1840,500914421684396838920432223179100360376361),(1841,10330568516987066195975),(1842,1396220894757969961),(1843,911162256478245234053829091376),(1844,1139514621721690279),(1846,314470926228392185669124931588),(1847,111225344864159680141066285),(1848,4685981958108659130390),(1849,986392784616775839),(1850,89464680079540369936924708),(1851,10330469431197724491796),(1852,77380661308242536359862432),(1853,702645111263600673),(1854,1139510222869733524),(1855,9334881263145949872276),(1856,1035951070872674400),(1857,131952670482535),(1860,8523301094991194112132),(1861,76773541770015293968515198),(1862,131956831846505),(1863,131956832010345),(1864,1139527817538895912),(1865,468391955110461448),(1866,328785314934104084),(1868,98963563528264),(1869,139102516789428),(1870,16979877916),(1873,1157564208629399648),(1874,7674732831760427630725),(1875,68009715161141307633746065),(1876,139103322144974),(1877,127007888842916),(1878,633902378470253119276409692247),(1879,860289795288826018),(1880,7140037130498168153693952135102489),(1881,1000352270494138392211066683424),(1882,16980385820),(1883,14905446628856040898589),(1884,15503884414),(1885,15237582615368918556697),(1886,10367642179909596930073),(1888,13577312605488510795849),(1890,119861063303365),(1891,127008626180150),(1892,3837359652233730818073),(1893,508960090515644448),(1894,12618144956902162227225),(1895,812186592599863326337115684868),(1896,163424709428498567262059511812),(1897,16980385972),(1898,1540300897656692758),(1899,36176269033938596751669380276946625124369827291177),(1901,62870046294216368882516103),(1903,77380144655278989490167977),(1905,9445877019149038264446),(1906,84628386433217748785111057),(1907,1860034479222349855),(1909,9445881516149314019487),(1910,8892339564757392293904),(1912,1139533865322922080),(1913,10330505459994743455761),(1914,1139516820744904867),(1915,3894693116733389137702011645493312),(1917,31435871731111196889522201),(1918,1139533865322020892),(1919,17114497078),(1920,1261089810957910024),(1921,596749970605233053198149886094),(1922,8486204919017993150497),(1924,6715317457702084681753),(1926,4219253766397522424581977686638737),(1927,734172511369699361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f405f8d1d11d5 0x8c30d805f1072 0x178c00386dd004a 0x44405740bf8caa) (w 0x2534422886b130a 0x39ec317861b1a3a 0x94011805f017e 0x178c00386dd0d1e)) (q (w 0x1bda012c5a50caa 0x94057ce831006 0x17c20385e3000e 0x34744c240258046) (w 0x1b7432a8b330c5e 0x942db80af0c36 0x153402f84070046 0x3b8a011c5e3000e))) (q (q (w 0xa92012c6eb1d5a 0x146405387fd0692 0x8ec11e88d7117a 0xe3c00e80130032) (w 0x2be08a8d8c80bf 0x350205fc8bb1109 0x85445f40d18cce 0x4461c68e7e81a7)) (q (w 0x205c70c811719fd 0xa044448a1b1202 0x24545308110832f 0xf4c6fb423d91ae) (w 0x9863b283531d6e 0x202442c814b19fd 0x2bc449c426790c6 0xa1c08b8900850f)))) (q (q (q (w 0x80451c8889102e 0x1f9c4ef820303d6 0x1bac0db42878d86 0x37e437580be836f) (w 0x2404011868f1c3a 0x80c05fc0231bf2 0x1fb2158c1bd03d6 0xab66ca82ad04da)) (q (w 0x2464563890f0c6a 0x204c53583490142 0xe3c48a88851152 0x8040f5802319fa) (w 0x65a169c2b1037a 0xb4c50d89011a6a 0x6f410181eb0402 0x1e220cbc0230502))) (q (q (w 0x2fc0fb8a09004a 0x1aca012c197037a 0x149c33f834d0dba 0x16946de8c4910fa) (w 0x380c6f140bf8c7a 0x9410580bf07ae 0x277c011863d1bf2 0x65c23d86c30fce)) (q (w 0x11544d94025837a 0x36b448a40bf9596 0x18d452f42d390f2 0x218443980a1071a) (w 0x325416942f39012 0x8c0cb8025149e 0x9636187f10f7e 0x1f9c4ef89cf0371))))) (q (q (q (q (w 0x940118df90d86 0x24bc35f80be832f 0x32540cb80250d86 0x9636187f10f7e) (w 0x24e451c8443116d 0x2fe31e8655036e 0x15cc053863f0945 0xf345f841978886)) (q (w 0x22fc3f681b9884e 0x20744c280a10692 0x17c0cb8d7f111e 0xa1c1c785e70a02) (w 0x78c0f582010562 0x1efc3f38023037a 0x17e01286c30fe2 0x179c4358501032d))) (q (q (w 0x1efc011805f0b4a 0x9601286c30fe2 0x22a448a86eb1175 0x37e44808cfd110a) (w 0xd24156405f8d1e 0x24e2143c6350142 0x2462156c90719fa 0xb1a158ccfd14d6)) (q (w 0x442163c6470c92 0x4464428881022e 0x1d94169ceb706a5 0xbbc42c8ce505f7) (w 0x2274088838d14f6 0x5a417a88851132 0xc5e6a58c3485fb 0x1b745c583a70be2)))) (q (q (q (w 0x1b8462c43538caa 0xf9664b86c2878b 0x17c48c835386a6 0x240202fc63d1bf2) (w 0x10861408a1b19ba 0x34a212c38d06c1 0x245411e882b1b82 0x356428085130a2a)) (q (w 0x1fc43c287bf05fa 0x17c21086c30fe6 0x16d42db80230562 0x17e01285b90b5e) (w 0xd4a069c6bb110d 0x296c468423d8c7a 0x1aec1408a7511fe 0x258217ec05f0046))) (q (q (w 0xbf4499891914ba 0x942db802300be 0xbf61c68a7a80bf 0x21438c89bb0dfd) (w 0x1c5c242848b0056 0xbca015c2f508aa 0x277c3cd802b0b4a 0x82c36187e70fe2)) (q (w 0xa0415884210406 0x16e42db81690046 0x216012805f0bca 0x82c52785a504cd) (w 0x29d41588a3f0406 0x8c140805f010a 0x17e01285b90b6e 0xab41588de91201)))))) (q (q (q (q (q (w 0x16dc0b480230502 0x21602f80250b72 0x29c32081170609 0x1b744478881110a) (w 0x29641c68d9c8563 0x321a179c8bd120e 0x29c36e83051bfa 0xe3454843058c82)) (q (w 0x128c2a483051152 0x19042c885f10a02 0xac41798573014e 0xbea158c68f0b42) (w 0xbbc42c82f397ce 0x44444e838d14f6 0x5a417a8899110a 0x21ac17782f28223))) (q (q (w 0x29641c68a7b1cfe 0x25f445e8981120e 0x1eda177c16905ea 0x6440a181491a6a) (w 0xbce48a8a61071a 0x45c1c6821519d9 0x98217dc911104e 0xe345bb430597ce)) (q (w 0x293c675835399da 0xbcc15982fb060a 0x4441778573014e 0x5a417a80230562) (w 0x16e42d785b50b5a 0x1fcc3c2805f004a 0x21436187f10f7e 0x241c17e886a8223)))) (q (q (q (w 0x78c1018a4f06a6 0x17c01180850222 0x363c0578cec810b 0x15cc1c78217143e) (w 0x92453440af814e 0x52418287b5138e 0x6443c287bf0286 0xe343f987f11cfe)) (q (w 0x80c48c8a5d0d86 0x2bc4a585a510fa 0x261446f8573014e 0x15340428cd91382) (w 0x16dc0b482f50046 0x17c01285af0b6a 0x1fe41ff84d8810b 0x45c08a810514b6))) (q (q (w 0x11145c888fe8223 0x4440c886690296 0x34c2598573014e 0x16e4011828114ea) (w 0x446042805f004a 0xe1c0a58a5d0321 0x26144998573014e 0x17c042811119b2)) (q (w 0x8c2a680250b6e 0x17e2d28858804b 0x33ea042c83303fa 0x11fc2ab411188aa) (w 0x1c3448842b18bde 0x35cc15842ef9286 0x31c46b942b199ca 0x1c6415880890bd6))))) (q (q (q (q (w 0x9c07c87010dfe 0xbce3868b768113 0x37d417989f51201 0x3dc02682ef0112) (w 0x14140817102ea 0x2022177c13706ce 0x1b842d2842d0692 0x4744fa42f387ee)) (q (w 0x21417988651202 0x7f40f882071bea 0x277c3df82ef03c6 0x1f9c3f887130e7a) (w 0x8c3b586c30fe6 0x1b0a042c6cd004a 0x148470b42ef9bf6 0x141f1830485e7))) (q (q (w 0x47473e42fb86ce 0xbee17d82fd9062 0x1b742d08bb70805 0xbec4294353906e) (w 0x20ec0de85b506a6 0x1e14011884f1066 0x1efc3f38ee70fe6 0x9404286c30fe2)) (q (w 0x22411e89b885f7 0x1f9c4ef80230502 0x1cf40ba87f10f7e 0x36f21a9c6c30fe6) (w 0x108636e8cf50b4a 0x108448a8e7d10f1 0x345e783cd00be 0x3dc773800506a6)))) (q (q (q (w 0x1f9c389804d004e 0x1fcc39e8ce102ea 0xd9c17d81370d86 0x2fa202fc023010a) (w 0x3e40448d4d0a26 0x1fc43df87e713be 0xd4e01387ef0fc2 0x21d468b85130e39)) (q (w 0xacc1a98b771cfa 0x9c0de85af00be 0x33840ba80f7009a 0x8c14082fb026e) (w 0x1fcc39e8713000a 0x21436187f10f7e 0xbf441d405f86ce 0x21402f82090406))) (q (q (w 0x197202fc0250046 0xd240dc40858dd6 0x214661821b0373 0x1efc41d83bb1482) (w 0x28243f387f11066 0x20fc01182810d86 0x17c42b85b7106e 0x2dc48c42fb804a)) (q (w 0x237c4a5808910fa 0x154c2db8cd91382 0x5c40ba80f7009a 0x1c4c39e89df0f7e) (w 0x1b0c3f987e70fe2 0xa042a682fb026e 0x17c1b380050046 0x29ec0dc8d20816f))))))) (q (q (q (q (q (q (w 0x1f9c41d83bb1482 0x78c01182810d86 0x215c2db883f016e 0x1f9a0dcc02500be) (w 0x6e417dc6c31536 0x2dc0dc81fd0bbe 0x18d471d40b780be 0x1b5c2a8860d109a)) (q (w 0x215c2db83d70eea 0x28044ef805f0046 0x9405b86c30fce 0x21f473e89188373) (w 0x3dc4e0804d0112 0x4dc6708ecd02ea 0x277c3df81b90412 0x1f9c3f887130e7a))) (q (q (w 0x17c05b86c30fe6 0x8c1408367000a 0x20fc69c883a80bf 0x9402f883d0046) (w 0x2de31f8a5e8113 0x17c01286bb1079 0xbf608587f48373 0x110c03689e11089)) (q (w 0x18f46d48a5f087a 0x8c41d837f0496 0x94429805f107a 0x108635f884c86a7) (w 0x9402f883d06a6 0x201c05280b686a7 0x2b1c33388450f7a 0x215c1a9842106fe)))) (q (q (q (w 0x20f4011883b0372 0x226044805f004a 0xbf20dcc0251075 0xdfc6bb88a7193e) (w 0x215c41983ff0372 0x8c04485b70b72 0x22602f8025107a 0x125a0dcc37f14f5)) (q (w 0xbf60de85b700be 0xd4e48d8a21125d 0xf3453e8e6906f5 0x36cc1bf83a71d92) (w 0xffc0858ef68843 0x246c1bf8d771b12 0x1ed2069c0d31abe 0x35dc6c4881b0216))) (q (q (w 0x34c66c89331296 0xbf42db823d01a7 0x17c2dc854d0046 0x257c6948920847b) (w 0x34c11e892f0496 0xbf40de85b70b72 0x2242a6802300be 0x554745423d8d76)) (q (w 0x33644998d770842 0x16dc2dc80d3047a 0x17c011854d037a 0x218a069c2fd0112) (w 0x34c0fe805f0b4a 0x8f635d81558112 0x78c787895710f1 0x2274588882a85fb))))) (q (q (q (q (w 0xbf41e08a8b0706 0x8c3c481e30706 0x7c40fe8209004a 0x55404480d3040e) (w 0x20bc1f88b0085fb 0x2214588881287ff 0x252a210c3831bea 0x8f417e8421181a)) (q (w 0x7f410481e30046 0x224069820703e2 0xe0c1ff423d82aa 0x1aec43e894b0782) (w 0x2c4217ec1e30b6e 0x209444b83c10706 0xbf411e8f051282 0x17c01280231b42))) (q (q (w 0x7c40fe820903c6 0x55404480d3040e 0x216440d8c74804b 0x73c0dc88191626) (w 0x7f40f88155004a 0x8c04480d30412 0x306c7568914804b 0x2fa02fc0250c3a)) (q (w 0x8c09d8aa70a02 0x37ca044c0250c46 0x29c554849f0612 0x24845228a930886) (w 0x1bac311860b0c36 0x2aa2069c38f0696 0x19543f680a71caa 0x34c0448b8b111e)))) (q (q (q (w 0x186c011838f1176 0x22637580250c46 0x6dc3bc852b0805 0x2244228e450caa) (w 0x186c542861d0dd6 0x246401180250c46 0x187448a405f80be 0x1e942c8801a8113)) (q (w 0x219c08a851f0a56 0x28e449c8aad017e 0x8c044805f107e 0x3ab202fc0250c46) (w 0x185c2a040bf8dc2 0x3a3c0cb8e230992 0xe3c6bf82290dc2 0x9401185e30d6e))) (q (q (w 0x36844264155817e 0x5543148a848373 0x9430d8023122a 0x2fe05f805f0372) (w 0x24a444b8a09136d 0x186c5878b8a82ab 0x22ec66c81550dd6 0x15341a586eb1c26)) (q (w 0x6e41c780250c36 0x2fc48a81cf8046 0x52423c423d80be 0x65c24f8a1f09da) (w 0x5542218573014e 0xe3c30d854d1d1e 0x110c744849e82ab 0x9342b980a710ce)))))) (q (q (q (q (q (w 0x8c30d82ad05fb 0x2a140aa80250c52 0x186c011823d0c52 0x2fc0e781b9004a) (w 0x18a44c2415580be 0x16dc66c89c7015e 0x153405f81cf02aa 0x17c0dc80250046)) (q (w 0x18a417e893880bf 0x2402057c8b10c36 0x1644643405f80be 0x2e2c0db87790a56) (w 0x186c4548a13120e 0x8c37586230c3a 0x2e6c0128e8d004a 0x17c5cd890f00be))) (q (q (w 0x352c209405f9202 0x19545c583a70be2 0x1efc3f987850dba 0x395c0cb40bf8fe2) (w 0x188c01189070b22 0x22441d85a1004a 0x18a44904089804a 0x8ec17e4155925e)) (q (w 0x18a448341cf9d56 0x243c454891505fa 0x2260448b7c847b 0x16dc17c88c7032d) (w 0x8c47f8919120e 0x94311861d00be 0x2b6a156c0891076 0x1ffc2f787ad08fa)))) (q (q (q (w 0x3a645598a470f72 0x23fc48c890f0b6e 0x17c012861b0d1e 0x6e411e82ad0112) (w 0x9430d8023055a 0x284c68e890680bf 0x94311868f0c36 0x2e6c487861d122a)) (q (w 0xcd202fc02500be 0x1a3c01183530dba 0x6e66fc80228113 0xeec11ec6eb1715) (w 0x36a42218939055b 0x9431180230496 0x6e60dc805e85f3 0x2142db8a09112d))) (q (q (w 0xbf64a088cd136e 0x3a3a184cee70fcd 0x2bc4a343359a56 0x251c46b8064815f) (w 0x24e445e806486a7 0x92c75583530c52 0x940118353866a 0x214a1e0c1b900be)) (q (w 0x3a3a1ffc84d0c3a 0x8c12580251a52 0x1ecc7008a5e8807 0x297a210c853071a) (w 0x21141c687b31bba 0x108630d84210c52 0x261222fc6b7138d 0x22bc22f86290d6e))))) (q (q (q (q (w 0x100c1268eab0842 0x9430d80230496 0x18a422189208807 0x100c4e8892f1b4e) (w 0x8c02f81b90782 0x188c483405f804a 0x243c68e80250373 0xf0632a80250c36)) (q (w 0xf0404482f905f9 0x169478440898046 0x246c49480d3107a 0x17c01280230112) (w 0xe3c58784308113 0x186c480834b0dd6 0x17c6fc8da103c6 0x34e0448023004a))) (q (q (w 0x2240698df91735 0x37e402f8baf0046 0x168400d40898046 0x164424f84ed08f2) (w 0x110c2b980a7032e 0x8c19a8e8c81a7 0xbe60448197804a 0x235c41582871139)) (q (w 0xa1c44742fd871e 0xbf431488bd103a 0xa1e1c781eb0402 0x1694435862910f1) (w 0x73c057828705fb 0x8c17c83531b42 0x22402f80250c36 0x3a3c06983fe815f)))) (q (q (q (w 0x73c17e40d38c36 0x82406982030c36 0x94044805f015e 0x1082143c54d0046) (w 0x3684125824d1d56 0x2bc10480d3050e 0x8c2a6805f0112 0x180202fc0250c36)) (q (w 0x164427880899d8a 0xd2c37581b70d5a 0x188c4c240af8caa 0x6e448740d3936e) (w 0xd0413482a6836f 0x92c6d983b515ae 0x8c70e83c106fe 0x1a3c02f80250c36))) (q (q (w 0x34a2011c05f0d7e 0x8c0cb40258476 0x73c1258da08047 0x1afc01141979d56) (w 0xd5c751402380be 0x23c4740892712c6 0x17e01189a5000e 0x17a0dcc455160d)) (q (w 0x8c486405f8b32 0x45c363835e839f 0x355a143c0070702 0x7ec2df813513f6) (w 0x3ac46b689cf17c6 0x2c7c61084890986 0x1efc143884b0106 0x1fc439e89df0f36)))))))) (q (q (q (q (q (q (q (w 0x1b0c22a87f30fce 0x23c44d3895912f2 0x1c4b18ea30dba 0x3ada09ac1cf0046) (w 0xec409a42878e0e 0x17c01189a51d02 0xaf44df405f8b32 0x1fdc0f18cd6826b)) (q (w 0x42c4258e951ba2 0xfbc1be80f7023e 0x4d44938d8513ee 0x170c44a81cf0776) (w 0x24fc56386670b5a 0x1154478800712fe 0x1cb208fc02312f2 0x1f140118c8108aa))) (q (q (w 0x1bdc36686c30fce 0x26ac4bc811f080e 0x8c4d2800711e2 0x59208fc05f1776) (w 0x16c43c741358cce 0xbe654b8eb682cb 0x23c208fc599023d 0x243217ec0230b32)) (q (w 0x212c2b984431722 0xa4219ac023023e 0x1d7c16a87a90a36 0x1a842628caf0f9e) (w 0x277c3f987571bd6 0x199c6a087ef0fc2 0xb5636187e71402 0x2eaa120c2410c89)))) (q (q (q (w 0xb9424a868906f2 0xcc07380e5056e 0x208c10d80c90a42 0xb5444a8313064e) (w 0x24fc4bf898f1a46 0x26ac4d3895908f6 0x1b0c3f38a0113be 0x194c03787d08067)) (q (w 0x1f84503869f098a 0x7ec20983ab0fde 0x9043f98785064a 0x1bdc20983a90756) (w 0xcc203832503f6 0x3bc4362887109b6 0x1e143ab85a50b42 0x26ac19a86c30fe6))) (q (q (w 0x8c4ac89a7000e 0x17c741811f08f6 0x17424c403385fa 0x297442b405f8946) (w 0xce2cc803280df 0xcc08fc5991349 0x3bd445440338046 0xb5609d8c568483)) (q (w 0x4dc1eb845b19f5 0x1f9c50087f30e26 0x29f40858e7e85fb 0x35dc64f8dd10fee) (w 0x35c219ac8c906fe 0xcd6464833507fa 0x7ec73b8a9705a5 0x334c1b4861485a7))))) (q (q (q (q (w 0x45c21243538f8a 0x212c486824b06f3 0xf062cc80230066 0x1c3c5b482571b91) (w 0x25e43f984550e7a 0x11bc07b8d290d86 0xeec1c489c314a2 0x24fc486824b0d4a)) (q (w 0x33ca1f7c0231192 0x34a44bc43ff88aa 0x92c35d892707fe 0x249a201c023121a) (w 0xbf419ac895066a 0x243420189af1a8e 0xbf601183ef0d86 0x110c6d4824b1219))) (q (q (w 0x187431189ab12f2 0xf042cc802305fa 0x8c08f80338066 0x4c40f28174823f) (w 0xa4e193829285fb 0x1c1a1e0c3d719bd 0x1cca1f7ca97164e 0x2d4c12d87011dae)) (q (w 0x9443dd8d9084b7 0x3242a58363087a 0xc4c2c1825a8807 0x100c07d80f9035e) (w 0x25640d68ef31046 0x5d41df89ab134e 0x212c71581370106 0x15f477e897913b6)))) (q (q (q (w 0x22542d08ef113b6 0x139c3cd87e11a4e 0x1c4c39e875713be 0x1f9c3f887ef0fd6) (w 0x15346c28bfb0fe6 0xeec4bf88f10c5e 0x26ac4bc81cf127e 0x96e011800712c6)) (q (w 0x1fcc39e8e2b1d8d 0x3dc08b884b17f6 0x47c4b189ab04b6 0x25e40e788f1000e) (w 0x1ec143425b8046 0x1adc37b428784b2 0xa2c1438290877f 0x1aba143c62f0bb2))) (q (q (w 0xa1c18983231dda 0x8fc5a1843d08ae 0x19ec72d83d70c02 0x269c4ac8ea30c62) (w 0x1fcc3ab87130f0a 0x18bc36187f10f36 0x3bc43628871077e 0x1c08f8ec70b4a)) (q (w 0x25e4478825b080e 0x194486425b8046 0x8c464811f127e 0x297c04887f6850f) (w 0xcd2145c38d0f66 0x1adc4d78d470782 0xa2c42586c30fce 0x73c6fc89ab0c52)))))) (q (q (q (q (q (w 0x96c31a824d050e 0x8e08f802312f2 0x73e129844b0c0d 0x1b0c19283d71771) (w 0x8e2cc8022849b 0x18042cc86c5000d 0x47c31981970886 0x1c143b340078046)) (q (w 0x47e1e88a628047 0x65e101820b1011 0x96e47e83d711c5 0xa1e4dc8513058d) (w 0xa2e49586c11335 0x260a163c3231869 0xcd64d6899310d2 0xd121dfc20b0bdd))) (q (q (w 0x2efc5b68bb3075e 0x24ec003893c87a3 0x10861c18a7c8807 0x1dfa212c0071211) (w 0x1aec4d144578782 0x248a22dc3db124a 0x1adc4c5445f8d82 0x11f60f4810088f3)) (q (w 0x24ca186c30d0809 0x11fe4a588a11396 0x120e40f807f12e9 0x231424ac0070f45) (w 0x125e00e80130032 0xeec12883e70855 0x1094254cc1106fa 0x1c46044ab8dda)))) (q (q (q (w 0x1ffc12b8ae88967 0x139669c842489b3 0x262c31087550525 0x5bc35f89910e72) (w 0xeec07b823f1716 0x1f42128c071822 0x207c09884e511da 0x8bc2cc88471122)) (q (w 0x12cc25581e3043e 0x2e0c3e041318dda 0x1c0c1bd86c101de 0xf9c2148b8b06aa) (w 0x1041dd86ed04a2 0xdf44ad8c071822 0x242a0b7c1311b86 0x5be098816f0d82))) (q (q (w 0x4c43608d391215 0xb94561413182de 0x1724652416f8c06 0x1f40f644ab8ad2) (w 0x3b4c6e184a883db 0x4c6098822d0dda 0x11da254c62b1321 0x1aa23bc4ed0036)) (q (w 0x2d9404580c508e2 0x15ac75487a302a2 0x12ce2e48af680d7 0xc04089806b06a9) (w 0xb845c5842b1782 0x22d41c583bb197a 0x15ac1168ed30b32 0x365c484406b8dda))))) (q (q (q (q (w 0x1ac272c59906ab 0x16644fc406b845a 0x13ee2c6859d09e3 0x13c62c684b509e1) (w 0x17e436583bb1da5 0x172469e849b0942 0x30ac2788c310036 0x13c637685690b1a)) (q (w 0x12ac506821f02c5 0x4c42788019097e 0x1674376858d00d6 0x146e00f801509e3) (w 0x1b5a007c00f02c5 0x35e22a4c5bb0cda 0x56421c454f8c3e 0x9c0b8415982c2))) (q (q (w 0x1174387416182ea 0x166c1d1445d84c6 0xbc41b643a38b0e 0x154635c87b486db) (w 0x175c0ed455787ae 0x164420281ab097e 0xae41e587a30d72 0x133c21c82c5057e)) (q (w 0xf1c3d345b1829a 0x38e436145b18b62 0x103c3c087eb0f4e 0x1e7421c83d503ee) (w 0x1ff471c82c68bbf 0x78c0e182150796 0xb1415c83a70b62 0x177c44687a50872)))) (q (q (q (w 0x1e943ce87c1074e 0x145c35142c78fae 0x1d8c3e886528b63 0x179600389888bbf) (w 0x17a61c48b6106bd 0x307a212c4251215 0x24b445446458106 0x396a334c2bf0476)) (q (w 0x125446d466b8caa 0x6400988c50ce7 0x7dc0804677803a 0x7400c86728d13) (w 0x8ec30146738026 0xde611d83788d23 0x23242cc859b0795 0xde41b18381058e))) (q (q (w 0x22a4420891d1722 0x8ec15c87a30ace 0x4c00e87c1058a 0x195430342b98032) (w 0x19cc15c42c58476 0x116430a42b9906e 0x175c25f426384c6 0x18ec55e42c78ba6)) (q (w 0xeec1bb43798476 0x247446043779152 0x20dc11d88a90716 0x1ae43e046738572) (w 0x101c4af82b88d27 0x1a8e35e87c08d2f 0x1e8c34b86691161 0x1ab600c801d0026))))))) (q (q (q (q (q (q (w 0x3c3c45483b91915 0x8ec3d186ad1d96 0x7400986971162 0x8c19546ad8032) (w 0x237c2db86a28047 0x6400e80130d5a 0x1a4412086428d5b 0x1fbc3f08ec10c9e)) (q (w 0x144c23d868f0d86 0x187c46d86971162 0x7435687e50cce 0x90646f80190026) (w 0x1a4635c80071189 0x90234bc3dd0da5 0x90646088db0d22 0xb1c44681f11451))) (q (q (w 0x1f9433386730b5a 0x64009801d0d7a 0xfec01288a4858f 0x158436081270fae) (w 0x1af43f2861d058e 0x22f42b285a108c6 0x1f0435c88df0482 0x6400e8013092a)) (q (w 0x942c884be804b 0xe2c1bb40258b42 0x9446042419152 0x87c3f1402591b6) (w 0xd8c2cc8122858f 0x8ec61a83a706ef 0x7ec0b480251192 0x187401084070572)))) (q (q (q (w 0x1a4600c801d0026 0x8ec009801d06ed 0xdfc2ab87d68d5b 0x166409183610202) (w 0xc9445286ad074e 0x232411d861d0d22 0x5a424a87c1004a 0x8420382b903f6)) (q (w 0x48e009801d0032 0x7400984950d45 0x1af446645578032 0x4c24a87c10246) (w 0xdda091c019003a 0x48c4588c330482 0x9446482bf0476 0x48e46d801d0026))) (q (q (w 0x94464859b1181 0x4c00c87f90246 0x57c5794025803a 0x15ac0a68a8c8247) (w 0xdde35e87e4857f 0x159c3d1469193e6 0x1ab65ba87e48d47 0x1af43f2861d0d85)) (q (w 0x1f9c50086908d8b 0x1ae43da83d70d8a 0x354c2b187a28d8b 0x1bde36087d68daf) (w 0x16643d346c58d8a 0x22e465b47038f46 0x2a941f087d68e1b 0x30320a9c54d02a6))))) (q (q (q (q (w 0x16b435e87e50c3a 0x1c3c35185608e1f 0x54e012843b02a6 0x1da41408e0f0655) (w 0xb4430087590c86 0x144c6a7869d0c9e 0x10e43c8868f0f3e 0x1fc43df8667004a)) (q (w 0x187436187ef0fc2 0x15943d146438fca 0x1f5c1ee83df0c86 0x54c3fa86bd0d82) (w 0x12ec25a86d70d8a 0x354a351c025095e 0x1b1423d86430e06 0xf7425784bb096a))) (q (q (w 0x1af40a987f507be 0x190e01286c10fae 0x9421d84391b71 0x3dc2a587a28d8b) (w 0x1cf4362806d02e6 0x1b0c1fd87f30f3a 0x49c30e80250872 0x16b4012843b0ac2)) (q (w 0x12d435186431c9a 0x1f5c01284af0976 0x1f940a987f50d82 0x1af435641538d7a) (w 0x187436187e702a6 0x152a0a9c6bd0fca 0x54c34846438ac6 0xdde30e837682a7)))) (q (q (q (w 0x1b0c3f38a0102a5 0x71a0a9c55106ee 0x12543d343778166 0x12bc0a98c53092b) (w 0x54e01284bb096a 0x15462e78219019d 0x1a460ba8b5902ed 0xe7c15b83f50795)) (q (w 0xdfc13782a48797 0x1ab60978af48d47 0x1f02362c1150a95 0x3b6a36bc091013a) (w 0x82c5a24703811e 0xc8c0f984128e1f 0xdc63b683708e33 0x2c5238dc3251ce9))) (q (q (w 0x1ed238ec25d08aa 0x58a38fc15702ba 0x1c7c07786c100b2 0x2f7c6b18a0d0936) (w 0x237c2cb858b1856 0x1af406947218aca 0x1cb62cc89c88e47 0x1cce47e824b1231)) (q (w 0x38fa39cc9850c5e 0x16841258bdf0e82 0x1ce44e489190b22 0x5c239cc9950d86) (w 0x3c60fe80f11872 0x1be4ca806f0f5d 0x21f43da846b01e1 0x26bc48c811d0216)))))) (q (q (q (q (q (w 0x1efc03781690e42 0x1ce43f987f10e7a 0x10407b84430aca 0x3212037c9950f5e) (w 0x22844a58291143a 0x78c0f281fb0eae 0x237c39c8e950fe6 0x1bc4c28083047e)) (q (w 0xd6c47e887d0e46 0x92c128811d06b2 0x246403780f7132a 0x165c23b435990ae) (w 0xd621adc5f70b16 0x1cb44ca435994ba 0x1cfe1c589188e43 0x1c8c4b94755831e))) (q (q (w 0x20bc28a806d130a 0x1cfc0c8475b930a 0x1d540f182290eb6 0x152c0228bd1087a) (w 0x2d5c531473f8ace 0xea41d585b30822 0x34c450887d07aa 0x884499847f136e)) (q (w 0x20bc36086bd042a 0x17ac26f85150a16 0x1e143e287bf0be2 0x1ce43f987e70fe2) (w 0x25c44e0818d03c6 0x159c2a5804517a2 0xd6439f894b130a 0x1c844d7899500de)))) (q (q (q (w 0x13e42c28a9881a7 0x140422786af0ac2 0x12342448313138e 0x1d5c3cd829112de) (w 0x23f439c87f30fe2 0x10f45b88d01047e 0x152c0228bd10bfe 0x1bc1ac89850ace)) (q (w 0x1b439089af132a 0x78c253422181a6 0xa7c050818f105e 0x1145e8843d0442) (w 0xd644c285670a96 0x1c844d7899500de 0x1bc39180d300da 0x5d4041873281a7))) (q (q (w 0x261439c87f30e7a 0x22840f8812700de 0xd642a580450e3e 0x26bc0698857132a) (w 0x23f2110c9950e5a 0x12243578083069a 0x271c2b0844f09ea 0x17ac57785010b5a)) (q (w 0x3b1443e81fd0be2 0x30a441785910b4a 0x30f437a429f887a 0x11fe34786af0d56) (w 0x129e27a84f90ac1 0x137e2428c370bcd 0x35a405d8d3d01c5 0x161415b833b061e))))) (q (q (q (q (w 0x129c54c868d0b26 0x140428989c708fe 0x30a4417829f09be 0x1ce43f8879b0f7e) (w 0x34c42b89850bc6 0x1c8c2ff843d1a02 0x88435e806f16e2 0x26541ac854b008a)) (q (w 0x11439689ae808b 0x20c62e4045932a 0x26542a180448443 0xc3e3f88738853f) (w 0x5d21acc6551391 0x1802028c07100a2 0x2b521acc29f06b2 0x7f443e85a50b46))) (q (q (w 0x144c3f887bf0be2 0xa7c1ac89c717f6 0x34c42b806f130a 0x26540228563135e) (w 0x1af46c989b6853f 0xfc4389824711fa 0x77c3f983cd143a 0x2f7c2eb80c90e72)) (q (w 0x20bc4a585a30b26 0x81c104887d1142 0x237c0f181fd03e2 0x158c4d780d310ae) (w 0x271a123c995008a 0x88447e863d15de 0x1fcc3f887570f7e 0x26dc49987390c36)))) (q (q (q (w 0x261411f86bd0d82 0x26bc069885700de 0x265414f80450ac6 0x94c48c4247848e) (w 0x1cec187429f8e3e 0x7c4093808302ea 0x2614123829f1142 0x1142b189af00de)) (q (w 0x1ccc0698857132a 0x11b4047849c808b 0x18bc36c406f8a72 0x268c00389c881a7) (w 0x10fa022c995008a 0x174c76242478986 0xc3e2258da4853f 0x2aec55c82ff11d1))) (q (q (w 0x172c6b443598186 0x11fe0f98d1287e3 0x130e25684b70b55 0x5226fc4ef0a81) (w 0x3a3227acc2b08c6 0x132464344f98d7a 0x1eba2d9c58509de 0x149464345f181de)) (q (w 0x51c3fc468d8a62 0x132425146ab82a2 0x1bd610b89008db3 0x27ca38fc14d1109) (w 0x1b0447f47219402 0x221403e89e88e47 0x78c117821f1026 0x20ec09888ff11c2))))))))) (q (q (q (q (q (q (q (q (w 0x185c2fb472d80d6 0x1ab639b86ac8e67 0x1b4a14fc5d7053d 0x674643473996ba) (w 0x1d5621289168e7f 0x1d6e19c87ed1715 0x2b020dbc6bd036d 0x3a6c48b475f8cae)) (q (w 0x1af474687410ec7 0x16f4765476b836e 0x8a41ab89008edb 0xa34040881301be) (w 0xb6c12e823f0ea2 0x18c47f816f0c06 0x15843608d3d089e 0x1af4487876b1ad2))) (q (q (w 0x1ae448c8a1111c2 0x241c2b3844b0d56 0x5be76285850886 0x5cc12e882905b1) (w 0x1d24360812711fe 0x142c22787a10ac2 0x1e6c6c8848909ba 0x1fcc3f8873d0eae)) (q (w 0x1dac48889030d86 0x20c21e86bd121e 0x243216dc443120e 0x23842c282db0b16) (w 0x5bc41d8ec50b02 0x2b3447f416f8a86 0x566454812702b2 0x88411f8a130c05)))) (q (q (q (w 0x243c3b586c111fe 0x1b0c3f987570d7a 0x1a3c3b585671076 0xb6e4708443120e) (w 0x137644281f10379 0x16b42e485d7121a 0x5642b045818ed6 0x1c4c3cd8489089e)) (q (w 0x1dac36187f30fe2 0x16040acc083087a 0x241c22586bd121e 0xb6c0b788e10886) (w 0x13bc23b85608b03 0x129c3018ac305ce 0x160441d86ab1422 0x1af40b784b705b6))) (q (q (w 0x5be22184490896 0x1abc14d82991b75 0x13b43fc8a130c06 0x5bc34784a70a8e) (w 0x112c35585670ac2 0xc4c10181e08533 0x2bc35788611202 0xf8448b8a130b4a)) (q (w 0x13bc47f890d110a 0x1b042d685c90bae 0x24643b184a70532 0x1a3c2b386ab0d72) (w 0x23fa0b7c16f0896 0x199436082999466 0x204c1a685270d5e 0x28043cd89191852))))) (q (q (q (q (w 0x1b0c3f387f1017e 0x10f42cc890d0412 0x5bc22189071076 0x1c0205fc76b0c7a) (w 0xa7214dc07900e2 0x7d441d88850ada 0x13e44098d59040e 0x147428f8521121a)) (q (w 0x13b421285b30a02 0x242422586c483eb 0x10942d985610d56 0x7f46ac429d89da) (w 0x20ec2b3829c85b7 0x1664430890d05b6 0x7d40db89090b4a 0x24220dbc4250a02))) (q (q (w 0x6de0db81f59d36 0xa7648082091ab1 0x2b020dbc1b7122d 0x1c7c2b042e78cb2) (w 0x321a23bc5ad0b7a 0x1fe227cc5d30bae 0x1dac484458182ae 0x1bac3ad45b3884a)) (q (w 0x10943a08e9a8d8b 0x1af449b471f9212 0x86c06382e88e93 0x164448442e9866e) (w 0x110c27a84988eb7 0x1d6c48485650b42 0x1d6e0db84251152 0x12ac35c872d1231)))) (q (q (q (w 0x23fc2c68c8704ba 0x109409886ed0b3a 0x2384319890f1202 0x2212255c75b0c7e) (w 0x16b42de856102be 0x11dc09085608e5b 0x97439141218b5a 0x1b443ff87c70c22)) (q (w 0x169424d80350242 0x1d2448487af0886 0x243c31f88e10b66 0x12ac486875b0c66) (w 0x6dc21284630e3e 0x4860fa8425145e 0x11de2de81f10bdd 0x484255c5651211))) (q (q (w 0x12ac2124121884a 0x1d6e35c84248957 0x1c7c21287491232 0x109423181f48e3f) (w 0x1094396829883eb 0x1b0c3f38a010da2 0x4842d9890d03ea 0x1d6c48c871f0956)) (q (w 0x12b42f041219da6 0x77c0cd8a7683eb 0x118214cc20f14aa 0x1096242848d009e) (w 0x2a22091c2110245 0x2bc480446187c2 0x2454509863d017e 0x2fe2de8d10815f)))))) (q (q (q (q (q (w 0x2ed2255c599122d 0x159c55845b3822a 0x1aae35585e1822a 0x24dc470863d02dd) (w 0x1dac309860f04ba 0x28aa0b7c6bd121e 0x2434442851303d6 0x1b462d685c90bae)) (q (w 0x22140ef8d150de9 0x200436983cd07c2 0x113c27b860f0f92 0x245449b86d10ac2) (w 0x18f447046d1921e 0x184c0b7825d0c02 0x195435e890f0ed6 0x158422782bd122e))) (q (q (w 0x1d8c36088ff0da2 0x48448385a510c2 0x1ae448c86bd122e 0x4862b386ab0ed6) (w 0x175c44283e108e9 0x1b0447f81210b5a 0x1ae448c876b0ec6 0x5be28a8d588243)) (q (w 0x1372084c11b0211 0x48441d8d0109f2 0x321a15ec5ad0ed6 0xaf448685c90b2e) (w 0x5742c042bd8b0a 0xb6c28980ae89bb 0x245c2d28e9b10c2 0x241c090883b0ed6)))) (q (q (q (w 0x241c0ac88e10886 0x1af4221844b121e 0xaf448681211076 0x245a057c4ab0a96) (w 0x164c64341598b42 0x5742b08471057b 0x42405f888509f2 0x1fc43df8159015e)) (q (w 0x1dac090883b0d86 0x12ae00187a088e3 0x136c4838ce500f2 0x24444818c8709ea) (w 0x1d8a2c0c1fd1152 0x1b0447f8581096e 0x1cf40bb81270ac2 0x2bc07b8ba70fe6))) (q (q (w 0x11c443081fd17a6 0x1dac36187f10f7e 0x1e5c090883b02b2 0x1efc238886103fa) (w 0x48441d86c30fe2 0x172464344718ed6 0x4bc39145818b8a 0x2e9c090883b0d57)) (q (w 0x3dc3b5883b03ca 0x32401d46d18242 0x7e403688130d1a 0x20ec5d3817303c6) (w 0x1fcc39e80f70242 0xea346c76b0d86 0x1b403f8813043a 0x339a276c4f709da))))) (q (q (q (q (w 0x13b40bb81e3167e 0x158450684f7120e 0x1fcc39e868d024e 0x20ec36888850d86) (w 0x6b407b876b0242 0x24342c080af190e 0x24342c5815908e2 0x166c43040af88e2)) (q (w 0x2be238890d015e 0x385a0acc3d71d91 0x164c14e8c870692 0x11dc4428211036e) (w 0x1b461488130f7e 0x1e6c6c888e1091a 0x158c48686c30fe2 0x241c090883b0ed6))) (q (q (w 0x12aa14ec0af0aca 0x2f4c5d38ce509c6 0x23fc14e886103fa 0x240c24680790d82) (w 0x1e6c2b289071222 0x1dac36187f10f7e 0x158c48681211076 0x1ddc21f429d815e)) (q (w 0x5dc2f78c6f00f2 0x244448181fd19ca 0x1fcc39e8565120e 0x1dac36187f10f7e) (w 0x158c48681211076 0x11a14ec29d015e 0x2cc08487f9048a 0x48c0af8b37011a)))) (q (q (q (w 0x6dc07041099152 0x1b42c98c870192 0x241c03f88130422 0x1efc23b88850aca) (w 0x20ec3b586c30fe2 0x2bc2b1890d0242 0x762122c29d10c2 0x84406481c18382)) (q (w 0x1fc40980b109ba 0x20ec0578565120e 0x221412282bd0242 0x1b0c3f887bf08ee) (w 0x2434090883b0ed6 0xa7443080af0ac6 0x2cc04c87f880ff 0x77c0cc8a1d011a))) (q (q (w 0x164c64380c903b2 0x49c48088130692 0x5cc0f18209040e 0x1cf4454807f02ee) (w 0x1efc23b88850fe6 0x20ec3b586c30fe2 0x2bc2b1890d0242 0x77a03fc29d10c2)) (q (w 0x321c12e80c915d6 0x23fc35e8593121e 0x204c0f181270d82 0x20c3c68e9502e6) (w 0xa74430807f11c2 0x48441d8477110a 0x1cf43898565120e 0x1b0c3f887bf0fe6))))))) (q (q (q (q (q (q (w 0x2bc3b58563121a 0x28740598c4680ff 0x13fc0cd830d068a 0x157c2ae81d903be) (w 0x23606482110d82 0xaf405786cd1152 0x204c28989150a02 0x158c486807f0a2a)) (q (w 0x2660578565120e 0x1e8403c80030e45 0x7f45e98ba702ee 0x2444481809910c2) (w 0x1fcc39e81211076 0x1dac36187f10f7e 0x243403f85030a16 0x2bc2b289070ac6))) (q (q (w 0x7c43558ba680ff 0x48441d807f110a 0x2bc2b1890d0ed6 0x2662af80ae80ff) (w 0x9163618e1b0fe5 0x3b4214ec2071a35 0x1cfa186c373179e 0xd160ef81db0192)) (q (w 0x71c0e881b701c9 0x28741a180b3077a 0x2214430834507d2 0x8240f881fd1202) (w 0x4220dbc8a903c6 0xf345e788ff0a86 0x2fac4708713068a 0x240c006886100da)))) (q (q (q (w 0x6dc0b0817500e2 0x1594483829d1026 0x1fcc39e80f70132 0x1dac2b1890d0d86) (w 0x1fc090883b015e 0x42405f88848213 0x243436187f10f7e 0x20ec057876b0ac6)) (q (w 0xf6c07641098242 0x89c44289010b7a 0x218400681090422 0x1c40b087431206) (w 0xa7440981b702ea 0x1fcc39e80f70132 0x158c486807f0d86 0x2bc2b289070ed6))) (q (q (w 0x17aa076c1211076 0x3394380810998de 0x5d403880ed01f2 0xa7440981b702c2) (w 0x48441d89111206 0x1cf407b8565120e 0x1b0c3f887bf0fe6 0x1dac2b1890d00fe)) (q (w 0x1222076c099015e 0x14c0dbc48b048e 0x240c63787770e02 0x5b467280eb1222) (w 0x48441d80ed02d6 0x1b0c3f8879b0f7e 0x1dac2b1890d00fe 0x91e0578565120e))))) (q (q (q (q (w 0x2bc2b185eb1219 0x3b40b580fb048e 0x1fc43df81211076 0x91e3b5807f0d86) (w 0x30a424580530d21 0x27fc3d0429d8a2a 0x8441a28503079a 0x3fc442848b0e56)) (q (w 0x240c000812d00a6 0x2184075816d1222 0x221404682bc8003 0x245436088ff025e) (w 0x1a44246896f0a02 0x218414e88130002 0x5b40b58ce5048e 0x1e6c3df809901da))) (q (q (w 0x1f9c3f8873d1402 0x240c03f86c30fe6 0x1b34090883b1152 0x24343b58565120e) (w 0x2182000c0af0ac6 0x236000807f8b46 0x1c40ba80531d9d 0x3ec08487770e02)) (q (w 0x1efc04681fd01f2 0x1fcc3f8873d0f36 0x20ec48889030d86 0x1dac2b289070242) (w 0x13040578563121a 0x3a4c41d40538002 0x31bc14d876b0242 0x48441d89111206)))) (q (q (q (w 0x158c4868565120e 0x1c600084c1015e 0x17ac046c76b07c9 0x158c48681fd00e2) (w 0x14c090883b015e 0x2e9c094872280e3 0x48441d81fd00e2 0x2bc2b1890d0ed6)) (q (w 0x6000807f00a6 0x243404680bf1075 0x14e09080af0ac6 0x7f448b85a710c1) (w 0x2434090883b0bd6 0x2342d680af0ac6 0x4029888509f2 0x2f643614001945e))) (q (q (w 0x1c61eb82a280a7 0x113203fc3d70821 0x1e8a01fc03f09a6 0x236077803500b2) (w 0x2660a781450f45 0x2be1cf82dd1d5d 0x2712076c62f0d85 0xf545e340ef866a)) (q (w 0x2d3c5e340ff87b6 0x1dfc4f38a01115a 0x48407f84108243 0x1c4e288fb064a) (w 0x5ae2ab88da825b 0x3b2123c1530f6d 0x26041862f0012 0x2f5214ec02511ad)))))) (q (q (q (q (q (w 0xaf61f38b6104a2 0x181a16ec1ef10b1 0x14940714345807e 0x45425a40e38192) (w 0x110c1734105820a 0xc4c25e8e32822b 0x115c75a81fb00fe 0xb9e0b48da1000e)) (q (w 0x5a46d086e918bd 0x24ec1738eb88693 0x12ca173c0070692 0x1bb43264349845e) (w 0x17721cfc21f0776 0x19aa1dec4ad0962 0xf9632a8ac1119e 0x235a0a4c1490845))) (q (q (w 0x19da1bcc02506f2 0x180a1f3c3eb0d72 0x235c11d86550c76 0x9441b14025804a) (w 0x18418382788477 0x9e630c84ff0d7e 0x38da162c2c50539 0x182c01944239d06)) (q (w 0x10861f684208067 0x329a032c55700c9 0x874753443f8aea 0xe161f68384843b) (w 0xaf2037c63700dd 0x191c2ef42bd87da 0x46e08d830e889b 0x13f20dcc6270371)))) (q (q (q (w 0x18ec32d430f853a 0x4d630f813488af 0x8821e8c6ef07a1 0x187c66a42218c4e) (w 0x11de1918b1688e3 0x19421b6c3df06d9 0x80c18244898c5a 0x260c31189b4860b)) (q (w 0x23ec31589c48957 0x12ce0538dca8963 0x13064e2861d1369 0x1d7a269c3c11391) (w 0x5412344dd8882 0x369c1258dee89db 0x260c31788fa89f3 0x262c31288ec89fb))) (q (q (w 0xade15b8ba089ff 0x11822abc6e31529 0x5c05644618b7a 0xc7c1b140ad8022) (w 0xe641b7431f8b16 0x16060ff8d128abb 0xfc22efc4c90fc5 0x15ac10c819300ba)) (q (w 0x262a15fc14d057e 0x113434e43f1800e 0x187e2cd898a8c07 0xce436803310f5) (w 0x189e47d800711d9 0x33d42cb85871a05 0x174410c86e303b6 0x18b62b8899283b7))))) (q (q (q (q (w 0x268231bcd3d1ad1 0x2ab44c946478d7a 0x19463108ba28c9b 0x264c321c44b0c85) (w 0x19de3d789928cb7 0x110c6418a0f0f4d 0x18fc77d88fa8d1b 0x182c43484a30982)) (q (w 0x162c6a484430ade 0x1a3448b46919326 0x264c2b7869100ba 0x350a02ec44f1342) (w 0x186c31f88fb04ba 0x110c2c58d490932 0x4dc4c9856f00ba 0x2944153405d9342))) (q (q (w 0x97469588fa8d1b 0x1a464c989171a86 0xe2412586a50d19 0x1aae12589168d1b) (w 0x1a7c1258db51389 0x974306898311f6 0x1fbc3f088db163e 0x4dc3f389df0aaa)) (q (w 0x1fcc3898c6b04ae 0x1adc4da45558d86 0x274c16085550da3 0xb5c48b887b001a) (w 0x236c4b682cb0756 0x2a5c15a42c19292 0x26f420482c10ec2 0x227c1e783d312da)))) (q (q (q (w 0x260a160c94907aa 0xa0c1328b1f0d22 0x1d74383874d18d6 0x104c1e783d30ec2) (w 0x277c389804d0582 0x5840ba806d0fce 0x2e9c12289c90e7a 0x26f44b6813700a6)) (q (w 0x82436187f30f0a 0x2c7c4c142839292 0x274c10889b51c5a 0x3e443d89170d6e) (w 0xac46a6440991b6 0x20b44e284090e02 0xc6c649832111f6 0xb0420982830596))) (q (q (w 0x5d40b0806d009a 0x1cf44ef87bf113e 0x1fc41ea87850e26 0x2e9c4e487f30fce) (w 0x82412286c300a6 0x4dc4b689bd1292 0xfc40038eb8809b 0xa0c36889c88507)) (q (w 0x652141c13717c6 0x245a158c62d0432 0x24744c942c184a6 0x50c07a42c18582) (w 0x30c16487a70336 0x2cc08788db018e 0xa640578362821f 0x236c68184ef03be)))))))) (q (q (q (q (q (w 0x2bc5264299842a 0x132414c819d038e 0x101c46d818b0722 0x85407080df06ce) (w 0x311214cca73113e 0x6741648d03049e 0x280c0e387a70336 0x85448b88db1616)) (q (w 0x227c06180c9018e 0x71c5858916833b 0x67404b87a70332 0x30c063821511b6) (w 0x19641f3419d913e 0x27e04f84b8849f 0xb22190c1451569 0x299458683a1056e))) (q (q (w 0x18b457c42b781ea 0x26d433e89c48723 0x24c45de89e51d96 0x15c1bd89830622) (w 0x227c2dc805b0126 0x1e9c43380aa8813 0x30cc20f84170812 0x23ec4c9835f198a)) (q (w 0x78c0c88391135a 0x10260c782170452 0x9d430c80630621 0x3b2c4e28d0b0c62) (w 0x107c20b8acf136a 0x15343d3835f1866 0x72c0c281e309fa 0x23ec114882d0102)))) (q (q (q (w 0x264c20485731306 0x26b410b889f0b72 0x2e430342758722 0x6142258253008e) (w 0x264c25284090452 0x2e62c381a8808f 0x9d407a8a650742 0x12944c98217008e)) (q (w 0x6a665586c2808f 0x2fec06d87290fe5 0x77c4e28bad017a 0x227c4e483f70ee2) (w 0x6a42d685b90b6e 0x72c100882d11b6 0x13f44c188fb105a 0x135c07241a980da))) (q (q (w 0x122c2808f0304eb 0x11541838cb10f2a 0x16dc37889b506f6 0xe1435d86bf057a) (w 0x260c46d8931178e 0x30cc19b806d09fa 0x22c04b87a714ca 0x15cc023818b0352)) (q (w 0xe444d689930812 0x77a1c2c87b094a 0xba450e80c7077a 0x1dc44e48a0b113e) (w 0x236c2808513138a 0x107e61989ad0a9a 0x16e444f8a1d1739 0xe1420f87d50b5a))))) (q (q (q (q (w 0x1e9c5328b0d1866 0x62c0d480970116 0x15cc4c184fd008e 0x236c1c889ad0812) (w 0x11e252887b1326 0x5f6023817d0c99 0x16e40be81cb153d 0x8a410b89ad113e)) (q (w 0x11c09381e3045a 0x140468289c482fb 0xcdc0f587d51d96 0x149406580e48353) (w 0x26d2065c58b1d8a 0x26b42dc81a913c6 0x10f41d685ff0196 0x2ac641833716e2))) (q (q (w 0x21ec1b08b670f4e 0x13f4023812711f6 0x30cc65f8983094a 0x1b44c989db076e) (w 0x312a065c17d032a 0x32c44f81a98b66 0x5f40238993032a 0xe1666289928197)) (q (w 0x2722190c3211261 0x27143b883919416 0x16e40f583211d96 0x26b41c28c4b113e) (w 0x236c4c180cb0c5a 0x32e0be804710f6 0x31540e28cbf0f4d 0x5f406583858ae6)))) (q (q (q (w 0xf5423e40cb9326 0x312c19083a7113e 0x21ec4c9818f1b02 0x35620bec4a509fa) (w 0x13f43d3808b0396 0x21ec25282b70406 0x35621d6c94911b6 0x13f441681cb0416)) (q (w 0x227c07f86888813 0x2b9c07a83a70332 0x13f4204808b0f4e 0x3fe6e683ad1292) (w 0xeb604b808b0f4d 0x164c12b8a6d1a05 0x5d40fe887b0e22 0x27242db8ebb0e6a))) (q (w 0x26844d686b7026e 0x1afc3d7856f1262 0x1e9c12a810b155a 0x454755806d0136) (w 0x13f4221806f09ba 0x23ec31289b50962 0xdf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14430150836),(1,14647012062339038109700),(2,1491011),(3,16980287575),(4,328801260268757017),(5,534855084371945943980223701127),(6,2435096330065307287556),(7,6715326495144419672197),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,262462633281657466569179332624),(18,16980189347),(21,465560778405296640293640415946263891214352),(25,85768819892252),(29,7674566192526900969608),(31,116561655931021),(33,70125519857961785946972329),(34,17047003262),(35,5111645120592651229894107857059927),(38,76169410653873635873710105),(40,10330505465492771381255),(41,57178765844502),(46,76170628634435635393257497),(47,8560262142083443753095),(50,1139537712271237289),(51,279808000370424893023302664236),(53,1139534415212847257),(55,76170185705381499461509145),(56,96718751479049957876768785),(63,11806488200064608370720),(66,76473450290563068531589279),(67,21761550277852453192908804),(68,1062977070039736526),(70,116558367203465),(76,954863736585379972),(79,1135017617284808841),(86,900812294652584073),(87,105016045478050),(91,9334957825989352431752),(92,102265185861787),(95,1585336894332592153),(96,1013428127148531847),(101,623980117259845120836683071575),(103,67103020661321796974485639),(104,14093884491596093415511),(105,10920801280799883427865),(106,122607224676495),(108,207264452165664),(113,68009715098090362155139208),(118,25233530921),(119,1134981880405033032),(120,479164099986066677973464834649012591337492),(126,846776247090618516),(127,2810183848826069728287813236572610800842211425),(128,468410099535675424),(130,7859245309593845407878),(132,980554901272097694701622673440),(134,111225344837124888237309997),(135,5111615402475036550945342479245444),(136,13909308950172276285465),(141,7859051652060552429701),(143,21103644591356310488466182758950354988),(144,1445794024690032671),(145,549710363957796167558068674705),(146,35893456234921920675547322936431018116),(150,72543408246505721267748895),(152,139103321989303),(154,15237582624166085582921),(159,1585320400987095071),(160,212945636025492529259076435972),(164,55616491376532992417734791),(169,80273342496881),(170,1080973873946370102),(172,38387232132416709893480473),(176,1261025489527685125),(178,11990775497364351410180),(181,1892515),(183,468427692459687953),(190,343040519069129701274238110123684715855937),(203,702640713217089569),(206,623969235783621831768430182430),(210,1013428127148482695),(211,106391670943718207530532893),(212,76170296588515622606004361),(218,1585329197751713809),(219,99143871166973854233985028),(220,99135717629532080812924953),(221,9408924975959052370079),(222,57181114974240),(224,67101286662874168734892173),(226,65289410679069454651039877),(229,1135017066924613713),(230,12101681162681919782980),(231,129756667748485),(234,138554573168781),(237,5172638443557058415750860216934550),(240,4685896368825487982624),(246,10330361345906179227665),(250,1144037465621373086),(270,8301967182756440096913),(272,89464311009554755215458329),(281,968373436022988947),(282,170982581846078),(283,1585320400517603345),(284,1400689310483095607),(285,103366241132692),(286,139104395731132),(288,139101174259865),(290,572014331643224086),(291,131951194325124),(294,38387564205335233721344032),(295,1148550412037005503),(301,9371765736939972976680),(303,14905541226988472623148),(304,435580207154399965940830382033066233430045),(305,108202919607636518232317959),(306,10847144907794660253702),(307,3732381837958938151758736755228688),(314,7674768869354546274446),(316,589329584920774334878307631272),(317,38387195238940657437827097),(318,64987179224159199817810068),(319,1035927981531652230),(321,12618140447804037193753),(323,13577884560991651110985),(324,140204712665261),(325,7181353014),(329,89464680084040120937947153),(330,65289853441461269392728214),(331,1697914241036107814),(332,2810122590854632383855121187482973615258263582),(333,14647043593583743614985),(334,1966243),(335,1004420928699408543),(336,828762947890700311),(337,11806353092076256960529),(342,139104395731125),(344,76170628499304560184164488),(345,1585329197751476241),(346,3910984495092619116572),(347,41875002495895020154009545261121175699),(348,12886237208),(349,864796144030818462),(350,869299743725363362),(351,68010010381126072934850713),(352,1135008273315078277),(353,76169447894176891979350046),(354,16980148387),(355,77379554463065167451660447),(356,102266259734690),(361,3568500366793346693032449944603238202729480198),(362,15237582609869884022815),(364,89471284018418509091504132),(365,468427692929425433),(366,5829873724570430832665),(368,1153060604975915181),(371,76473450461724038123675673),(372,515044718680813029445344657553),(373,8560248631284561289361),(375,468430992404308041),(377,62569327548896197049720968),(378,548888),(380,2150098845719558013830939430526982),(381,468426044131958809),(382,10330568511489306730504),(386,479170744036687511012086748975743252226077),(388,1697904892637011999),(390,51508923629220520199436487922213363716),(391,633902377990552182424838856854),(395,5192893616968946296755216076734496),(398,14610330271413866733609),(399,557137400099574056862956552338),(400,1134991228871409718),(407,277330607695589446404865884176),(410,1135039606376104008),(416,1085469776657326242),(417,869296994543485073),(418,1062966073715097741),(420,77379554463065167384551569),(425,1022571721747150195295640870967),(426,9335065927774377418912),(427,4685941425712683999273),(428,345764107516461581816024105375965100703879),(429,5192866378963167584043198968291488),(437,19647332212727234408218646),(438,1396185707164606511),(440,31434100636496944452255752),(443,56825896815999337094086801),(444,14295834787),(450,623986162516146017031928619156),(456,1144052849656127519),(461,9482765956958927716392),(462,1878035133500973082),(463,76472859994754359898685599),(465,1013427026965782674),(470,1134991228535971977),(472,139104395894985),(478,1144037465621446861),(479,12986944728737795022865),(480,15237582609869884022809),(481,101167217877149),(482,9408979019154379514015),(485,9408974489714014150812),(488,596755108134178589692453453983),(497,1585320401255981088),(498,1139543212379766984),(499,140200686117036),(501,1148524020670759074),(503,8215069157966257656968425051930630),(504,139103656788055),(508,860288145685758111),(509,38387564205356124442271766),(511,3837386685926861103129),(513,139102583783488),(516,9298059825443729317953),(522,1585336894333050960),(528,869295345141883030),(529,131956831748201),(530,6653437518339196800118881595760708),(537,80273342496835),(538,72846340934460285912645768),(539,262474119257666047147497807878),(540,887298196832829572),(541,896305396087570564),(543,9445746389468392448153),(550,490934144717930540),(555,77078356138417978839834786),(557,7895593808853998157855),(558,3837386685925652897799),(559,14430142518),(560,38387453493353840409575455),(567,869298094323605652),(568,34155954825249611298553864),(569,1035945575865450695),(570,69825968455742),(571,31434469571377318393446417),(572,17114497126),(575,11806208975237504294929),(577,954873081829203977),(579,7969961827575354613895),(580,539068416266718458408634578121970246172713),(583,8892168410377017901201),(584,1697913688528707625),(585,111225344855152482161532945),(586,80273342496855),(587,16980295843),(594,99517144965268),(595,1076479072627450006),(596,131955623272489),(597,138553901777001),(599,923326993851793540),(600,138554572603497),(601,7416460411876467294361),(602,932334193106534532),(605,986377388634980484),(606,1139543211977023664),(607,119860593524899),(608,138554573111401),(609,138553499181212),(613,9445818464106941358256),(616,477901681466873220910678270105),(617,124830962956154845956333593),(620,1724970473886646375),(622,132506654974153),(623,8855446084306689687696),(624,1612345848116158543),(625,871608923411475773052359835680),(626,1139534413736255648),(627,15237582624165011775561),(629,477902286077402023408285507729),(630,8855419053362740609158),(632,76472860093842898354847876),(634,8043748802220925706402),(636,70126220888283630259216516),(637,16980385998),(638,138551888248937),(639,126458065649769),(653,626465669999504545310672756929),(671,1139511323186667673),(675,8191327264457945718919),(676,14093884491595690663998),(679,99136086636478846428848196),(680,8301967165713808564359),(683,77077913344504815265505433),(684,103367843486942513972305945),(686,1396149423549374486),(704,11806208975237504278545),(705,1891581668591591450),(728,911223011752229737491532685329),(729,972894627769163909),(748,11806488200064943972400),(751,77379554463065167250063519),(752,118211795427461),(754,139103254085719),(756,7121258459653295325332),(758,279807093712985205292776423456),(760,968391031363133587),(769,7464206541841990534454105090670636),(770,127556839186565),(779,1153061706366836926),(783,126458937974886),(787,11275001896),(790,138553566371993),(795,67103352950438944727810185),(796,70428452293635046798360720),(801,1013428127953748101),(802,3837251552646520840214),(803,16913326166),(805,732948758678915954975743197188),(808,111225861386506744732450857),(809,200118431744044),(813,1135030815585108101),(814,633901773564405263816883191967),(817,70126220906302428560302276),(820,117110941704345),(821,139104396042404),(825,1335320),(826,13503584177088541343790),(827,138552895152276),(834,77077544409610695080321183),(836,3837359652233730818079),(837,1080995317645164718),(838,8560158544446459527330),(840,9298064293856232792086),(841,1148498178321973334),(843,1720444884026351671),(844,13577312605488242360365),(845,3375208),(849,55315034761450421757214855),(850,106115422920873),(852,12987079847173117632585),(853,16912818341),(854,106691282497061845895159825),(866,1139543209829343394),(872,17114824806),(875,7895967656007152246870),(876,8560262140434176311432),(891,968354193227153462),(893,1751936540138848260),(894,11437553313091718209561),(895,1769950938648330244),(896,1787965337157812228),(897,62871558931741709610090631),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,3514711),(902,38387564200847577482453014),(903,11806353092076122742801),(905,3547447),(906,11806488200064071442464),(907,1540287703248461831),(908,11806208974137992667153),(909,89464680079549715785760804),(910,3800421132487614603286),(912,1860056472676524094),(914,4899495977),(919,11806353092076257116189),(920,65289115531152180200521876),(921,633902377437149884405962490016),(923,2892057),(924,4685968447862754230310),(925,3514649),(926,3547417),(928,1085485721992159433),(935,3350823),(936,1337626270846468134),(937,3449129),(938,1753268),(939,3547433),(940,1769972931565568044),(942,1783483730447679532),(944,1819512527466643500),(946,14942340130748496445506),(950,4685981954811332132895),(951,38387564200847577683779625),(952,77077913200372033191690400),(954,207262103035942),(958,17114824758),(961,11806208965891655467037),(962,3547457),(963,3252551),(965,3318085),(966,10330613552982870097937),(968,80273342496875),(971,193529012559904),(973,3514697),(974,756685010740740136),(975,900800198816596040),(977,116558031536260),(978,864771401797632064),(979,138548264091780),(983,118211795820692),(984,31133418915280303409061913),(985,99517144965267),(986,1143994578694602878),(991,3514721),(992,963850593599782998),(993,15237582618668124790857),(994,3383655),(995,3449191),(997,3837386676580274069545),(1003,819735405523927094),(1006,314470926191642825358326612016),(1008,3481969),(1010,1035908187637710950),(1013,3449209),(1018,684627416702812184),(1019,1008886589873487968),(1021,38387564200847578690469936),(1030,117111478493332),(1031,77078355922229802220929184),(1044,10920940888539839766533),(1050,55616823422429918951276679),(1056,99516071190662),(1057,1396185707835744278),(1064,10920940892388331790341),(1069,1585320400987086873),(1075,117111478493331),(1076,1085491219550249096),(1083,1135008823070081048),(1087,77380661380308926490812592),(1093,65289410679057909309161607),(1094,711649014467035166),(1101,6003850754157854632387672946032644),(1109,140204713058492),(1110,1396163717603188767),(1111,4685909891719199383577),(1113,68009493773203469805756551),(1114,9335065917328211706009),(1121,12987079838376353341465),(1125,188026622558295),(1128,101167217844372),(1129,1720444882952609847),(1130,77380144799411771630887057),(1132,9408924951217557463185),(1134,62569327476838052316414088),(1140,59847953106111429574983815),(1147,11806488200064876675101),(1154,7859069664260307075112),(1161,7121289988698641997972),(1166,959367887847719065),(1186,139104395796676),(1191,100616589090889),(1198,968391031363379353),(1199,508960089106292761),(1200,100617462030484),(1201,1157564208629153856),(1202,65289853509024612403519621),(1203,7047444454062500708488),(1205,103366442524805),(1207,99136086640987943144554504),(1236,57180913590294),(1240,10921269704093625294886),(1247,108202919607636518030991401),(1254,11806208974138932191261),(1257,77075699505508196780597405),(1258,1720444882952577055),(1259,111225344864159680946511889),(1261,959372836119945369),(1262,106115020071065),(1263,3383639),(1268,38385424085766964454301704),(1269,154485544902678),(1270,2287643980713353723924),(1271,1400689309610598431),(1272,10330568524683647590420),(1273,1720444884228038718),(1276,119860996194508),(1277,10330361346456203501573),(1279,1720444883154198590),(1280,3383679),(1282,954847243776589854),(1283,111225344864159681416273961),(1285,69824827285535),(1286,1013428127551529110),(1287,972894630990749829),(1290,15906537584),(1291,1134995623226376222),(1292,68010047175512486482985096),(1294,869299742987010207),(1295,65289115531152180200521864),(1296,9408979020801700700329),(1298,3800421132487614603289),(1299,188572754493472),(1302,119307280056392),(1304,13577312605488175251504),(1305,1720444884026400823),(1306,139104396050628),(1307,72846082459332233862955144),(1309,68009715161149554038136982),(1313,8191327264457543114887),(1316,4685864843627156733983),(1317,2629943),(1318,57429843203460139597349006),(1319,10268876828),(1320,869296994543542434),(1321,954869236693827710),(1323,92369245610024),(1324,109961431654472),(1325,100065827004470),(1327,9335097437577800917128),(1328,131951664210032),(1329,262470492037476332793191841836),(1330,959370087072440467),(1334,1085494517682479270),(1335,123314603042287727034376258),(1336,59848580340445931772117127),(1337,10537345173),(1340,1139511872942481556),(1341,1139527816062607517),(1343,954851641957023808),(1344,72846340790327503502999688),(1345,84628386433217747979804692),(1347,2629736),(1351,633901771793504311495852531857),(1354,77380661308242536426627225),(1355,14942159953224739758086),(1357,1860038328989442073),(1360,7969862734086948462728),(1361,968358042658701342),(1362,689133764974657566),(1365,126457260343401),(1366,118761551634580),(1367,65289410566464070132859025),(1368,118761551200389),(1371,11843278096073809494024),(1372,345764107516461582118808967110381446242440),(1374,127557644656804),(1375,711652310518341665),(1376,132506990731460),(1378,572004985794387999),(1383,2109625643747786017824911181217800),(1384,572008833883758630),(1385,32039854985043497856811012),(1386,1135039063063625924),(1387,1139514621721690274),(1388,508942496047636512),(1390,139103791849673),(1391,139103791849636),(1392,103366442524845),(1393,1035941177416278159),(1394,5152281742740121736583994464714894),(1398,959367887847760019),(1399,1585329197751541792),(1402,10330613552982870114321),(1407,99136086609449551411879961),(1409,7822234725107067043972),(1412,1540278906014343187),(1413,851279847053607069),(1414,101167217877140),(1417,864776896871931929),(1418,391851654179504150),(1420,596749970605233053198351302801),(1421,7895855029175781105673),(1422,10330424401798990340103),(1424,4058752127205888040982),(1425,767600205018302563057305698326),(1426,819741999438700567),(1428,139103322144796),(1429,1396149423549374502),(1430,1265541734411264025),(1431,4219219100147745516543516301467790),(1432,123625283020393905364606980),(1434,716158662482231443),(1436,8855139752659871146012),(1437,508960088569397265),(1438,1720444884026400827),(1439,8191075032088595030158),(1440,1396151622304055327),(1441,1396163717401862163),(1443,2693517402826260946976),(1444,58035486826500206351319188),(1445,100617461899397),(1448,89464347903039054343880729),(1449,89464679944432381115809817),(1450,633883637795502616463772221585),(1451,13208337187765825708079),(1453,1720444884228038750),(1455,5172571580286572660634116523557012),(1456,869298644079460514),(1460,10330568524683177787400),(1461,140754468438125),(1463,77380144799408473029337248),(1465,9334881263145278742681),(1466,1860056472676524126),(1468,7748333607848509722282904150597726),(1471,9445818464106471563440),(1472,207264250781718),(1474,11806425149670160670752),(1475,855787295844065437),(1476,126457259827241),(1477,140754468872380),(1478,1697926886091186270),(1479,1080990368634232943),(1480,972894630655205529),(1481,5213094309532466471032427897823368),(1482,959377233696465029),(1484,1144053407868239900),(1487,111225344855152482161532969),(1491,468391955110477844),(1492,8855121781692070961176),(1493,71939277553794800009076881),(1496,1080980468465541161),(1501,131954818482281),(1504,1139516820946329748),(1505,968391031027835033),(1507,16912465974),(1509,968373436358566035),(1510,572010485298741280),(1511,1396149973036507155),(1512,9371914347487110922366),(1513,1585336894333083680),(1514,869298094457921700),(1515,65289669037080275546341511),(1518,1396163716931985415),(1520,62871559003799854209179781),(1521,1540287703248609302),(1522,38387564205347329960124424),(1523,1585329197751574560),(1525,10330505466592283009046),(1526,1396185707164459033),(1527,77380587593307341140115618),(1529,7969961827575153287318),(1530,210015244132399),(1531,1720444882952527919),(1532,1148557009039663292),(1533,25233858633),(1534,981897982155882520),(1535,77380661164111953040498845),(1536,1396185707433091110),(1537,869298094457921684),(1538,106115557138460),(1539,1139516820879220884),(1540,2302056),(1541,1697874653382623240),(1543,1153060608667033781),(1544,1139516820879220900),(1545,959366236768223379),(1546,54504960150234700186573878032471228422),(1550,141295700803648),(1551,468391955110477832),(1552,99135754491495030974652441),(1554,2435096331165020241924),(1555,108312969494662),(1558,9298118379386046660742),(1559,2433128),(1560,1013429776953188487),(1561,106115557138606),(1562,468410099401359392),(1565,1720444883154100286),(1567,76170591758970140203647124),(1568,1013429776952729733),(1569,4219246329085289787507094672441476),(1571,72845418376549429549342860),(1573,1134994527540666500),(1574,6004063715513162776193889242218504),(1576,1148557009375109293),(1577,981902380337037398),(1578,972894630990749843),(1581,959372835784401053),(1584,77380144655278989489987729),(1586,999917878961684551),(1587,999917878961037335),(1588,1144052854421200991),(1589,1396163716931960851),(1590,122408425186410819356295234),(1591,119688342092277903713206338),(1594,959366236432547868),(1595,77379074744119415330291728),(1596,1080983771162443888),(1597,176475777458198),(1598,70125667467947571359654023),(1599,131956831232073),(1601,972894630655205523),(1604,7895918079571503816727),(1606,1396151622303997977),(1607,9445881514501254660255),(1610,1585329197751713865),(1611,3088737),(1613,12986944728737324933137),(1614,1585320401457127453),(1622,140754468438189),(1624,1860043277261791305),(1625,65288783381672462371586183),(1628,16980017248),(1630,65289927187903518518485139),(1631,7969822190145161560199),(1632,132506721886381),(1634,117110337872005),(1640,53198824209243672341971077),(1641,227054990180374),(1644,1144031963700273247),(1645,1540278906014588953),(1647,1860034479021023257),(1648,10330613566177009647636),(1650,1585320400316342304),(1652,9445881516150320775343),(1654,64382716314351885700243604),(1655,12986944728737324982289),(1656,4543789653634645879776375574003857),(1657,468422194700410905),(1661,1697904892972556313),(1662,959372835650085017),(1663,55616823417926319323906193),(1664,118761551667348),(1665,138553096519884),(1667,1540300898059345942),(1668,139104396050596),(1670,2398355985748178763798),(1672,1585320401456848921),(1674,14093884491596093202487),(1676,8191327264457945768071),(1679,314467903397401870129397424169),(1680,5756068777312087449624),(1682,1585336894332600351),(1683,1540300897387995167),(1686,13208440776058102145062),(1687,711654512695975969),(1691,968391031363379333),(1693,1585336894333050912),(1694,999917878961578119),(1695,9335137999664684212432),(1699,572004985794191385),(1700,1135030815786934473),(1704,4058752127205888016406),(1705,1008926177124515936),(1708,57181114859552),(1709,1000352269719158940293994381341),(1710,3448936),(1711,139101174407337),(1714,139103791653037),(1715,495453140528062505),(1717,65289410719601851297374341),(1721,119687567288493311217205314),(1722,13503521126143398363185),(1723,959367338091946117),(1725,132504305967273),(1728,959370087072440473),(1729,959370087072440477),(1733,57178765844518),(1736,99135754491495030840434713),(1741,9445881516150320652447),(1743,10920936392637465042952),(1744,1139537711398584407),(1745,1148522919883980959),(1747,127006747828393),(1749,1860034478551121945),(1752,1153061707239112815),(1753,103366375415977),(1760,815244451555385360),(1763,8191075032088662097983),(1767,13909417045358889328681),(1769,1720444884227702831),(1770,11806353092076257017881),(1771,141303419248704),(1775,68010047175525681025196180),(1776,623994323909180582197724250245),(1778,7822243731756700311687),(1779,139104395534500),(1781,13577375657532561612848),(1782,1135000025098764425),(1784,55617266207344130883035289),(1786,139100905013276),(1788,139104395632809),(1791,1008928926306238620),(1793,933476915841682148304714448951),(1794,1035927981732978822),(1795,1589827299619561545),(1796,1135007722082852996),(1797,13577744987886713684072),(1798,4685981958111478079561),(1799,1585329197751148561),(1800,8560226109437797523465),(1802,11806425167262682431505),(1808,99135754568056224505733137),(1809,1148557006153965730),(1812,4685864824934183936020),(1813,84628017435285879810891796),(1815,77380661380295180246335647),(1816,8302016734450324963473),(1828,140754468577468),(1836,77380144848956864553672879),(1840,500914421684396838920432223179100360376361),(1841,10330568516987066195975),(1842,1396220894757969961),(1843,911162256478245234053829091376),(1846,314470926228392185669124931588),(1847,111225344864159680141066285),(1848,4685981958108659130390),(1849,986392784616775839),(1852,77380661308242536359862432),(1856,1035951070872674400),(1863,131956832010345),(1864,1139527817538895912),(1865,468391955110461448),(1866,328785314934104084),(1870,16979877916),(1874,7674732831760427630725),(1877,127007888842916),(1881,1000352270494138392211066683424),(1882,16980385820),(1883,14905446628856040898589),(1884,15503884414),(1885,15237582615368918556697),(1886,10367642179909596930073),(1888,13577312605488510795849),(1890,119861063303365),(1892,3837359652233730818073),(1893,508960090515644448),(1894,12618144956902162227225),(1898,1540300897656692758),(1901,62870046294216368882516103),(1903,77380144655278989490167977),(1906,84628386433217748785111057),(1907,1860034479222349855),(1909,9445881516149314019487),(1913,10330505459994743455761),(1918,1139533865322020892),(1919,17114497078),(1920,1261089810957910024),(1926,4219253766397522424581977686638737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27242db8a270ab1 0x164c43d81fd0d6e 0x26e22786bf1262 0x340a08ac6b71391) (w 0x159423289a10136 0x1bc2518335093a 0x18bc30d844309ba 0x13f429c8625136a)) (q (w 0x21544c988fb0962 0x1bc175899280df 0x13f4258861b0a72 0x1e9c0208aac80df) (w 0x219c04f849f08da 0x1062218eab0ae6 0x3b9439a8ebb0229 0x14d44d686bf1262))) (q (q (w 0x10442a806f105a 0x23ec31289b51326 0x95630d84b109fa 0xbae47d86250da1) (w 0xbac4e48ebd1dc9 0x10442a806f105a 0x26d44c986bf1262 0x186c27e88fb0c4a)) (q (w 0x15bc3318d0280df 0x95403789ad0b16 0x186c4c9844309ba 0x18944da84fd0962) (w 0x18944da864711f6 0x1b41b8406f91f6 0x29b428f8257093a 0x26b475d869a84ab)))) (q (q (q (w 0x4dc12a8d030b16 0x10426e823f10aa 0x26844c98eab0886 0x272435f89310d7a) (w 0x95603788fb0d6e 0x340c2c5809b1359 0x264c02084dd10aa 0x95423484651342)) (q (w 0x180426a8ad48083 0x1044c984430137 0x9560f88ba68083 0x17aa175cc3317a9) (w 0x1e9a19ac7011ae6 0x1b0a0a3c151028e 0xe9c1af437180de 0x1bc18486c2883f))) (q (q (w 0x1294625889f0613 0x11a619081471342 0x17f44e4867f0d5d 0xd8c2ff8a0b1a06) (w 0xeb464185970b16 0xc4c115853b031a 0x160420883a7105a 0x7a4090812d139a)) (q (w 0x21dc47d899307aa 0x11f61c5894902d2 0x67c58c84050439 0x162c07a85971a06) (w 0xe0429d83ad0aae 0x67e10c818d0716 0xf341eb81db1391 0x260c433809e83b7))))) (q (q (q (q (w 0x77c05e80db0a2e 0xf341eb89c90ba2 0x1c9c3c081ff0b02 0x25244e283251aba) (w 0x8640c6806d0716 0x23ec03781170c5a 0x2f60b48877071a 0x2f406dc59b10f5)) (q (w 0x368c1d3823a817b 0x17dc1e686f3081a 0x3b1429285cf043a 0xeb464180f50342) (w 0x35743c080bd105a 0x252446d89c5064a 0xe3403788fb0716 0x45c3168219031a))) (q (q (w 0x18b42cd819e817b 0x160406d419f822e 0x67c4168d5d0f02 0x25240b4887703b6) (w 0xe3403788fb0716 0x272433c81ba81b7 0x21ec2c083cd07ae 0xc8c6cf89b50b36)) (q (w 0x25240b488770102 0x1d5c3c288fb0716 0x1bc4c186c30fe6 0x210c4e441bb871a) (w 0x6ec416853b0aae 0x49c36187f30e26 0x21dc1c5894901b6 0x18b41c6806f02d2)))) (q (q (q (w 0x10fc3538a3681b7 0x2594681843509ee 0x5fc06d8597088a 0x14ec0cf858b1896) (w 0x2a1c2c0417f8c5a 0x272443d83d7033f 0x18b429a85570b36 0x21dc0bf882d01b6)) (q (w 0x23ec1c5894902d2 0x16c206dc38d00de 0x1fcc3f887570f36 0x27146ae86c30fbe) (w 0x312c3168a0e82ff 0x152a0ddc0db017a 0x340c62080c91d4a 0x5fc41685970b16))) (q (q (w 0x2f462581bb1306 0x1bc47d821901b6 0x2f63168117071a 0xd4206dc46908f9) (w 0x15c4558417f8602 0x1ac42fc86b28377 0x1b6c15d854b02fe 0x1b8c2e6867f11aa)) (q (w 0x36a0bfc5230ae2 0xe342b881170376 0xe2c4a480bd113e 0x36e4d6859b10f6) (w 0x113c2b0865b028d 0x17240ddc9b50f96 0xf5406d89a10d7a 0x252447d806f113e)))))) (q (q (q (q (q (w 0x21dc1c5838d017a 0x340c2b8811702d2 0x2f64d6858b0b2e 0x4b406dc6b91341) (w 0x340c08b836702fe 0x7244a4858b0b2e 0x252443d81e90efa 0x63a096c9ad0b36)) (q (w 0x45c10c82b10352 0x5fe05e89ad0ae2 0x8b43738b5f0e65 0x45c46d85cd025a) (w 0x162c2cb8d030ae2 0x5fc44f80bd135a 0x32c0be8948825b 0xe142d981471342))) (q (q (w 0x15c408b818f032a 0x5f605e89ad0b36 0x1b0435e81bb1261 0xf6c23f81211342) (w 0x8ac2f98949105a 0x4b44e4817d045a 0x15c408b88fb00de 0x4860bf889f135a)) (q (w 0x482096c6b91391 0x2f608b80bd11a2 0xe340ca8aed1bd9 0xf543444121822e) (w 0x25244ee80ca82fb 0x227c037817d02ff 0x51c1908c4b1342 0x6546c085b3074e)))) (q (q (q (w 0x48405e8117031e 0x17ac35c8c688353 0x7dc18489a10377 0x1efc0b488770392) (w 0x48447d80ed0fe2 0x6a405e838b1292 0x152c2258c4a83b7 0x260c0ed889f022e)) (q (w 0x6840cc8c3e8477 0x72c11b42b181ea 0x63415883ad105a 0x1efc0ed889f0476) (w 0x45c4c180ed0fe2 0xe2c4a488fb0bc6 0x76e09081a9017a 0x45c0c682b1013d))) (q (q (w 0x8de0ed80bd0bc6 0x76c11b8b951895 0xc2433b89a0846f 0x25240ed8237113e) (w 0x4840d488770716 0x27a090c11702d2 0x27e08b819118aa 0x2524184895d1341)) (q (w 0x27c43b838d0716 0x1efc0dd41a982d2 0xc2407689a10fe2 0x78c05e838b1292) (w 0x227c0d489830242 0xa8c41641bb91f6 0x1fcc5328785075a 0x13f40be86c3074e))))) (q (q (q (q (w 0x76e1ea88fb017a 0x70e53281c3056d 0x64444f81a903b5 0x34f20edc1170376) (w 0xe461f80ab0b0a 0x88c02389a11786 0x48405e85e30452 0x2522023c1170322)) (q (w 0x6a40dd804703b6 0x37b40c840ab913e 0x6ee08b838d15da 0x72c4d0894f159d) (w 0xeb43608c69136a 0x1b40e186bb0d7e 0x24c443b8191008e 0x6a44c181bb0156))) (q (q (w 0x2f408b816911b6 0x11e44f812103c6 0x11c4988b4b0641 0x31ec20f840e8157) (w 0x25241ea8127022e 0x11c0bd889f03c6 0x51a055c0ab0242 0x32c4d08bc30896)) (q (w 0x5ec08b80ab1542 0x11e090804702f2 0x11c0bd82c11895 0xf8c53140ab8242) (w 0x356428885090197 0x1e143df82a307a6 0xeac1d487f30fe2 0x26f40378c350d86)))) (q (q (q (w 0x21ec0f180bd12da 0x45c25288fb0646 0x20b410b8949041e 0x51e0908047042a) (w 0x64404f85b301fd 0x45c0b4814710ee 0x4840238217017a 0x27c31b41478156)) (q (w 0x161426180ab0322 0x45c05e85e3187e 0x26840908047041e 0x1bc3e5409f828e) (w 0xf5c04f838d11f6 0x1af4498844f136a 0x27242c286c10ac2 0x51c4d086b9187e))) (q (q (w 0x83c10b89490156 0x178c08b8121008e 0x140c0654047817a 0x10441d48d59062a) (w 0x80c397878319ca 0x1fc43df87f30f0a 0x67414c409f81da 0x2c408781c08157)) (q (w 0x20b404f887b0156 0x45c4b689bd0546 0x1bc0c381890302 0x21dc4a48309113e) (w 0x1e142b389a102d2 0x2f41c580ed0fe6 0xe3447d85731306 0xc6c6cf40cb808e))))))) (q (q (q (q (q (q (w 0x1f4c37f875900f6 0x1b6c37c868f0cea 0x32c4635866509d2 0x115412e871706a6) (w 0xf3c4e486b7136a 0x32c1e683d707a6 0x26842f1896d137a 0x25240b488770ace)) (q (w 0x1fcc3ab871300de 0xe2c07687e713be 0x23ec2b98983017a 0x23a2065c047071a) (w 0x1dd4681825709e6 0x74c60987a70b26 0xb242ed83588243 0x6640cd8d030f4e))) (q (q (w 0x43c0908a4d0b12 0x2ac05a80b10166 0xa8c04f882d10f6 0x45c46d896d137a) (w 0x61c0c481810bc6 0x2524184889f00de 0x159c4d0816910ee 0xe2c07687f30f0a)) (q (w 0x23ec2b98983017a 0x27e0658047071a 0x21ec20480b50155 0x176c2ea8d03193a) (w 0x16b404f83d71392 0x1fc444f87bf0196 0x252447d80ed0612 0xe2c1c681810312)))) (q (q (q (w 0x2f408b816910ee 0x159c4d085731306 0x3fc0c5409f808e 0x227c160820f1896) (w 0x26842b981170612 0x2f4203809f0ace 0x8540e540ab808e 0x312c07f818b1ab2)) (q (w 0x1bc184889f0582 0x45c43d84a50406 0x27c2b389a10ae6 0x2c602380bd080e) (w 0x2c405586ab06c1 0x45c0bf809f022e 0x27c02385671342 0x12ac3e1869a813f))) (q (q (w 0x260c4e486bf136a 0x24c42b389a10ae6 0x1df402380bd013e 0x222a023c993013e) (w 0x1a8a04fc1510ada 0x2ae21087a700b2 0x272444f8c6913a9 0x4bc5968bea8163)) (q (w 0x2a5c0948ba6817b 0x1e146ad87070197 0x1b0c3f9873d13f6 0x152418240ff83f6) (w 0x1d9c7498075065a 0x3adc3828707152e 0x1efc03f89ff06da 0x4a43c287131402))))) (q (q (q (q (w 0x1fc41d483ab0266 0x56412287f30fce 0x43e1eb82090d86 0x4863558abd1325) (w 0x43a0a3c6bd1369 0x14122813301fe 0x29bc6ac40ff86ce 0x9943a787db1aea)) (q (w 0xad45958b3d1876 0xb3c3f38a0113fe 0xd9c00282450266 0x1c4c3c2807f06da) (w 0x56436187f307ae 0x1282087c0ff0412 0x3dc3d7415988ce 0x11b463e417b82e2))) (q (q (w 0x60612e873882ff 0x30820c3c347091d 0x140c2f741898c5e 0x242400087548337) (w 0xbc417b86148003 0x1a841688022833b 0x36ac3f340238d3a 0x6ee27b8ae28353)) (q (w 0x13aa0e0cb9316c1 0x13bc06741c39ce6 0x39c06f84cd0a7a 0x2ea067c0c30116) (w 0xc2c4b380e7099a 0x2be5b083b7015e 0x12f206cc1f701b1 0x39e44fc40df8d8a)))) (q (q (q (w 0x367a0e5c59d0b1a 0x74e189834f1636 0x20edcb610001 0xeec000420f8d4a) (w 0x171c2e68c52846f 0x6061eb81808477 0x2aa122ce0b0941 0x25846bb82eb0216)) (q (w 0x2ae46d86a514a2 0x2d842f48a651859 0x1a32132c38911b6 0xa6600388db0c7e) (w 0x1aac0558cf31261 0x1154255804710aa 0x1c4da82991306 0x2ac31a868c8157))) (q (q (w 0x99214cc00711b6 0x26d4138c27104da 0xa6412b8b1508aa 0x1c0238855026e) (w 0x1c13882988547 0x260c31f812084e3 0x992090c0070546 0x484498826904de)) (q (w 0x2ae00382710156 0x20c22a87510519 0x162c6a4849a8243 0x7f40de42658ade) (w 0x110c13289ad0b6e 0x316c43d81211306 0x11c42a88fb00de 0x1aec4e482eb047e)))))) (q (q (q (q (q (w 0x26d402d806904ae 0x29944b587a704ee 0x4861be88db16c2 0x24c444f8e090585) (w 0x27240908e29037b 0x300c4b580f70d76 0x21ec1be88db16c2 0x11c42a893118b6)) (q (w 0x6f42e189a88243 0xdec4e48127198a 0x6f6498837d0d76 0x1844036866701dd) (w 0x1f141468d0717c6 0x1fcc3f3875713be 0x30bc14640ef8d86 0x8fc077816d04cb))) (q (q (w 0x21540de8257178e 0xdf407b8361008e 0x86c66840ef9262 0x1afc07789b484e3) (w 0x23ec037893107da 0x15bc55c40ef8242 0x260c4168c550436 0x215447d808300fa)) (q (w 0x95c1324277808e 0x1e9c704827684cb 0x20b213bc06d07da 0x1b403e827704e2) (w 0x215447d823f04ca 0xc1c139806f008e 0x42c616426585fe 0xd8435d826484e3)))) (q (q (q (w 0x9961be827304e2 0x99444f8e29178d 0x4841f681bd01de 0x21ec023885500de) (w 0x3be2a6893118b6 0x24c407786c11341 0x26b4060889e81df 0x20c0fe81e51306)) (q (w 0x2b82090c17302e2 0x236c1f98a1d16c2 0x4bc0f289ec837b 0x21541e681bd113e) (w 0x3dc08e887b008e 0x259c01e80ae837b 0x7b40ba882d00da 0xee41e688db13d6))) (q (q (w 0x79409784171866 0x227c0238855180a 0xd7c1b08b0d143a 0x6f407788fb11b6) (w 0x18cc020403d81de 0x10434889b48083 0x21543d789a1026e 0x882057c06f008e)) (q (w 0x144c6ac41bd985e 0x2d542fa81c084cb 0x7944d6882d113e 0x236c0f181fd03f2) (w 0x307c602804710aa 0x26d435e89a1026e 0x260c0568083037a 0x215466287a7015e))))) (q (q (q (q (w 0xd7c1b0823f008e 0x23ec077806f007a 0x1b443440ad84e2 0x79473889e9138a) (w 0x2154060889f025e 0x27242cd887b008e 0x1af44da825d0d72 0x302409040af91f6)) (q (w 0x3342e581de8183 0x49c097889f142e 0xd8461980f70182 0x260c0de823f06ba) (w 0x101c35e89b5015e 0x3bc023885511f6 0x21ec2f1803d00de 0x3c201ec0ad0b36))) (q (q (w 0x1594221873d0f7e 0x260c3f987f108d6 0x21ec0fe8e950d86 0x21544d680f7023a) (w 0x3a5442a40af808e 0x339408440c1808e 0x33636187f10f7e 0x30407d8003025a)) (q (w 0x260c4b689bd03fa 0x21544d680af0f5e 0x30141af40f1808e 0x1912078c0af01e2) (w 0x3c41af8c0503fa 0x26b405787af1306 0x11c42a88fb007a 0xf605680ef00de)))) (q (q (q (w 0x1a42078c1370c89 0x7f40788983026e 0x1044da4121935a 0x3c44c181210383) (w 0x1bc47d89ad03fa 0x702139c04710aa 0x9cc023885500ba 0x706077803d1342)) (q (w 0x16fc13bc7010911 0x154c1ee80f901f6 0x277c3f0836f1c56 0x1f9c3f787130e7a) (w 0x27143618be50fe6 0x285c34283d11392 0x25b44de8407113e 0x20c2f1813711b6))) (q (q (w 0x11c42a8a25136a 0xa6460482fc8533 0x9cc0e089830106 0x2b4024806f11f6) (w 0x2154077803d1342 0x360c43d403d808e 0x7b201ec03d180a 0x227c416812f1812)) (q (w 0x2bd2056c213044e 0x6f40a341c19812 0x260c0608c25005a 0x4dc09989a10f5e) (w 0x81c43d811d12da 0x7044d6804710aa 0x20b44d6804710aa 0x1ebc4b78982805b)))))))) (q (q (q (q (q (q (q (w 0x4dc61289a1005e 0x27144b681751d26 0x1fc43cd87f30e7a 0x31ac00640c18d86) (w 0x26844da89f104ba 0x1dc4c187af0082 0x25b458e80c10106 0x1b0c3f9873d0e26)) (q (w 0x36aa060c8fb00de 0x26844da81c184ba 0x20c4c187af0082 0x320f6c7e711f6) (w 0x97422e8c6b1052 0x152a113c7570e26 0x260c2be896f087a 0x2da411389b50082))) (q (q (w 0x1cf44e2896d0a9a 0x7b43f8879b0fe6 0x26b447d806f0d86 0x2154077887b023a) (w 0x157c0ef4227808e 0x179c68185ad0192 0x10f42a585a30b26 0x1ebc4c1851312de)) (q (w 0x227c0f682271342 0x2b408e80c103e2 0x1e6c4e2802d10f6 0x1bc36187f10f7e) (w 0x215447d80ef135a 0x2fdc19741ed808e 0x26f40de8d9f059a 0x260c0a3808311a6)))) (q (q (q (w 0x47454d89a10f5e 0x1d5c3478c1d01ae 0x1b0c3f38a010fe6 0x11c42a88fb00de) (w 0x2d5c600832e844f 0x9740de8d9f059a 0x260c04186bd136a 0x89c2db89a10f5e)) (q (w 0x1f9c38987570f8a 0x10b460e86c30fe6 0x35c0f6868f069e 0x30144de8407005a) (w 0x21ec4d680ad023a 0x11c42a80ef00de 0x2874058402d91f6 0x3302058c8db07d6))) (q (q (w 0x26d405881bd8c62 0x1f9c3898a011cca 0x7b64e286c30fe6 0x7c412a81610619) (w 0x4740604227825e 0x306023885510f6 0x2cbc28084150c8d 0x20b405981c703a2)) (q (w 0xfdc4e480c1040e 0x2c44da8227113e 0x1cf450087bf1cca 0x1fcc3f387f10e26) (w 0xf340f6868f0d86 0x25b44d680ad005a 0x215447d80ef11b6 0x301401e806f008e))))) (q (q (q (q (w 0x21ec2cd887b023a 0x271473889b4805b 0x165c6818b6f0d7a 0x2682056c5630b16) (w 0x2fac4c187af027e 0x1fc407b873d0f7e 0x4bc3618ba70fe6 0x2c6023885503ca)) (q (w 0x26840a3812f07f5 0x1bbc4e48391138a 0x227c05889ad0dce 0x260a058c04710aa) (w 0x79409780410c8a 0xb40238855113e 0x30647d80ef00de 0x3c4020c0411305))) (q (q (w 0x71e03788fb027f 0x28944c1805d0241 0x2b4096405d9342 0x11c42a889f025e) (w 0x1ebc0578270815b 0x2f4090c983015f 0x26d412e805d015a 0x215444f81e50182)) (q (w 0x1bc01680b1008e 0x26d2056c8fb01de 0x2c64d0805d038e 0x2154077806f005a) (w 0x2fea05ec8fb008e 0x30609b89c51702 0x310a0e3c5971a05 0x59c128825300b2)))) (q (q (q (w 0x8740ee80f3063e 0x32429285cf095a 0x6f40ea860681e7 0x106450e80e504a2) (w 0x17dc2a2854301e6 0x236c2e785250192 0x2b40d6803d06ce 0x3bc037805d136a)) (q (w 0x2f40fc882d11f6 0x3ce0238855005a 0x3ce079858b038d 0x1c020b3c3dd0739) (w 0x6cc0b3848917ba 0x38ac07c80fb035e 0x16fc389873d0fc2 0x1fcc3f487ef0b82))) (q (q (w 0x3b44e480c1138a 0x26f407986e70dde 0xb447d80ef12da 0x2f402388551342) (w 0xb402e89b50082 0x11c42a80ef00de 0x7f409f404191f6 0x1744da8041135a)) (q (w 0x11c42a88fb1342 0x10601680ef00de 0x3ec39e800317d5 0x3340768e950fe6) (w 0x260c096805d83fa 0x26f44d680af815e 0x2f6023885512da 0x18c0dd82710f5d)))))) (q (q (q (q (q (w 0xe8c62a835a80c7 0x18c0ef81d90836 0x172c2b185610d7a 0x1e9c138864280c7) (w 0x2f4031815702ba 0x1bc47d80ad0082 0x106016803d01de 0x215403e8c0b06e1)) (q (w 0x23ec02081e3008e 0x8bc322812080c7 0x11c42a8063105a 0x23ec037804103c6) (w 0x285c10f80ae80c7 0x101c031812f113e 0x11c42a896d137a 0x3bc037802d0082))) (q (q (w 0x1040f180b111f6 0x23ec077806f005a 0x1db2016c04710aa 0xe0448e404183e2) (w 0x2b60498cb280c7 0x2be0568143048d 0x2c61dd86c50861 0x2fb205ec00318dd)) (q (w 0x282c44840c193de 0x3ce03e8e9281df 0x91a090c0071321 0x27e0e28cbd013e) (w 0x4b64cf81211389 0x271209fc4670931 0x27a0a1c9910b32 0x71e1c5856d042e)))) (q (q (q (w 0x175c63c85a11389 0x31541238a430b0a 0x4b44c880011a6e 0x15944c841d19302) (w 0x746096898103a2 0x7561c5856d013d 0x26420f6c7af1321 0x1ae44e3417b82f6)) (q (w 0x4bc4f583e1044f 0x7c4097817a84a3 0x260409681d510a6 0x50c4d581d1113a) (w 0x75442982510002 0x74444e8981025a 0x9440bd41438002 0x7b20bdc1e3025e))) (q (q (w 0x50c0bd885314c2 0x260409681d1113a 0x24bc360812c8287 0xdf4000412d8286) (w 0x16c02c837a8287 0x5ee62d800080b3 0xf20e8cbef0001 0xf64d089930156)) (q (w 0x2ae000837d0d82 0x2aa0f6c04710a9 0x2ae0968001055a 0x266201ac0350969) (w 0x17944cb425187e2 0x16542d389f884ab 0x21b408c8b0284e7 0xa662d785528233))))) (q (q (q (q (w 0xa8e52f87b30dad 0x77a158ca011465 0x54412342b78436 0xb061af80008577) (w 0x207a161c14d17e5 0x10040ee42cd80e2 0x2c2c1bb41dd818e 0x41c0cc81dd13a6)) (q (w 0x66609b8c88820f 0x127c264808f0a81 0xb7c05d41dd8932 0x13b2070c0e701c2) (w 0x13ea168c01f0036 0x4cc1f742df8cf6 0x169c16842eb9d6e 0xd2427d42f18b2a))) (q (q (w 0xbf6241817485ef 0xb4217fcc6f11a5 0x1cdc70743058a52 0x30c40ac43078f1a) (w 0x97438d415985a2 0xc2e1dc80008613 0xc361dc83e9170d 0x23ba18acd810001)) (q (w 0xc7e003831b8d72 0x23ea190c9050f5d 0x1cc218fc8fd063e 0xc7c476432d829a) (w 0xcbe31388ee863f 0x10b421783b90725 0xd462cc88fa869f 0x55e2b081570f39)))) (q (q (q (w 0xd6600082ad11f5 0x20e21adce9111f5 0x121c44143218642 0x55a1afc8390182) (w 0x17ac4b288830b5a 0x14643df8811017e 0x1b0c6ac87f10a02 0xc7c1ac88f903fa)) (q (w 0x118c1a888f10aca 0x217c31388ef1d22 0x23bc19088fb0b4a 0x118c00540bf8c4e) (w 0x1b04471844306be 0x23ec18f8e91017e 0x23c431388ef0aca 0x1af4211400b86a2))) (q (q (w 0xd6431388ef0016 0x2fe36088e28017 0x144c3478bbb05b5 0x2aaa0abc00b11d6) (w 0x67475b42db8d7a 0x3620cec72f0822 0x1ae447e43218b7a 0x217c07f883886b3)) (q (w 0x16642d28a5711e2 0x238c21188fb0f5e 0x23d447e86c10d7a 0x1ae400588e50d1e) (w 0xac615887e686bf 0xd6c3a0835f11f1 0x474000432f865e 0x19bc5fa86a0823b))))))) (q (q (q (q (q (q (w 0x1e14733841086b7 0xd7e3f787e10fe6 0xdc64de80071319 0x95465c838b073d) (w 0x26c421343778a9a 0x49c1b483cd143e 0x16dc68385770daa 0x85c1c58377073e)) (q (w 0x24241dd88c10a9a 0xdde0038d271122 0x17dc2168e0b1321 0x9540f186ed05ce) (w 0x5d42d683cd0d9e 0x4dc2a9836f1a0e 0xddc423857b0106 0x1cf4389854d08f6))) (q (q (w 0x28044ef87f30eae 0x1b0c3f787e10fce 0x3ae400389090776 0xe241cf4377800e) (w 0x23046938cb91122 0x1c2a682551d72 0xe16032800086fb 0x248a1bbc3770c4e)) (q (w 0xe4600383770d7e 0x8f400383bb1211 0x9740d486c28727 0xab61568000873b) (w 0x288432e80ef1329 0x3be46086eb0002 0xe8e22a862319e5 0x3aec12a88c101bd)))) (q (q (q (w 0x37e2a686c30fce 0x264473883550c4d 0x224409b821f01be 0x1f9c75d82551416) (w 0x37e2a6898b0d86 0x24ec519860d0351 0x33cc3f38a0101be 0x206fc98b0d86)) (q (w 0xd040d4cb8b076a 0x9ec12a86e9097a 0x3bc49d43418a9a 0x187427f89910682) (w 0x37e460898b01be 0x19411e84a911d9 0x5a406f8da10776 0xdac0fd8eb480cb))) (q (q (w 0x18644c882570d2a 0x954227866505ce 0x20147668cdb1466 0xdbc3b987130e16) (w 0x186c032893b07ae 0x19606f81370a9a 0x3be36183c10fcd 0x9e43328b6b0d3d)) (q (w 0xc4c28e85cf08ca 0x87c2c6842d13f2 0x2b741e682550dda 0x22443198cdf1d76) (w 0x1fbc3f087e71416 0x3bc20183bb0d86 0x37c6d0854d00ca 0x3aec1be427982d2))))) (q (q (q (q (w 0xe4c4c842e793be 0x3bc20182e704f2 0x37c03286c30fce 0xe2c00040658a9a) (w 0x3be2988e3081bf 0x213cc1ad1d69 0xd7400042438486 0xd061b0800085cf)) (q (w 0x21aac3af0001 0xd8c0004117822e 0xd861b2800086bb 0x2081c1030001) (w 0x44c000410b8216 0xd8e1c480008227 0x21b2c38d0001 0xdfc00042498492))) (q (q (w 0xdfe1c0800086fb 0x21c0c3b30001 0x94c000424b8496 0xe261e3800084a7) (w 0x21c5ca790001 0x203c000438d9616 0xeb65c880008727 0x21d7cbc30001)) (q (w 0x2c3400042e185c2 0xed656b80008767 0x21dbcbcb0001 0x234400043b99782) (w 0xf1e60380008777 0x21edcc110001 0x301400043dd98a2 0xfb663a800087d7)))) (q (q (q (w 0x21f9cc770001 0x1dc400041c5838a 0xf0e1e1800087f7 0x2200c46f0001) (w 0x8cc00040fd81fa 0x101642080008467 0x2204cd370001 0x1ecc000441592c2)) (q (w 0x106e67e8000882f 0x220fcd6b0001 0x22d400044219696 0x10c629f8000885f) (w 0x221acda70001 0x274c00044459af6 0x119e5a4800088cb 0x2234cdb30001))) (q (q (w 0x2884000446f9b82 0x11fe6f8800088fb 0x2243cb730001 0x29ec000448b9bf2) (w 0x12766b28000891f 0x2021c0430001 0x276c00044a38c0a 0x12a66af8000894b)) (q (w 0x222bc4570001 0x2dc00044b19dbe 0x2160428000816f 0x20e7c1cf0001) (w 0x244c00043d187a2 0x130e64180008973 0x215ec2bd0001 0x13e4000439f873e)))))) (q (q (q (q (q (w 0x11e02380008993 0x2031c0630001 0x7b400041d583aa 0x2c6058800083db) (w 0x204fc09f0001 0xf400041c7838e 0x9c61388000807b 0x208cc1190001)) (q (w 0x12cc00044cd981e 0xb601680008967 0x20dec1bd0001 0x41c00042a38546) (w 0x61868000820f 0x261c4488a0b14a5 0x135e35b8998861b 0x287407282e506b9))) (q (q (w 0xb9610e80c90832 0x1f02107c20f14a1 0x14741824419997e 0x13a61c0835c860b) (w 0x2832174c2e903b5 0x165c2c5801f0be2 0x126c69e803489d7 0x251a01ac443155a)) (q (w 0x172401a44ed825a 0xa74168830509ea 0x13ac2cb858b0ad2 0x162c2cb8d030e82) (w 0x1bbc16340358b32 0x13be032897489d7 0x13ce12e86251b15 0x13ea27bc3d71d71)))) (q (q (q (w 0x1944488847087e 0x25d435b899507c2 0x13dc49d86ed06ee 0x18ac1c288ec89ef) (w 0x13e64c582ad1322 0x25d442380651d71 0x13f64c584f906ee 0x18e42fb80d50075)) (q (w 0x30c4049812502b2 0x1014081858d0602 0xee42cf842b05c2 0x37c11b842f083e) (w 0x178c2038a7f0b3a 0xab427e8a2d0dda 0x261c27c837712ea 0xd8206ac98b0bc6))) (q (q (w 0xe42092c11306ca 0x2144c589910c52 0x282c4ba88910746 0x33c2042c8c100ca) (w 0x37c52781599196 0xe464c385e3042e 0x5664c385e302b1 0xef44fc852101c1)) (q (w 0x1dd41e681df0386 0x11b406188e904ae 0x5640898405140a 0x23040518391035a) (w 0x224410b86cd01be 0x2dd44c582370bc6 0x23b431586c30fce 0x6d440f40e18952))))) (q (q (q (q (w 0x1b0c3f887bf01c2 0x12a447689910c56 0x1b0a070c891038e 0x23b44ef87e70c56) (w 0x26444c984a901c2 0x2bc202818e81c3 0x28b2056c1c5015a 0x224410b80ad01c2)) (q (w 0x26242db80df08f6 0x23045058891073e 0x1af44c340ad81be 0x12cc47640e1815a) (w 0x3844c587fb064e 0xf842de881f0a32 0x7544488a7f0452 0x23040568987038e))) (q (q (w 0x1b0a056c991080e 0x4c420140e18c46 0x15342f280071246 0x6d6360893082b3) (w 0x1b0420141c39342 0x166449141c78262 0x1b0449341c7838e 0x70c0e3899703ab)) (q (w 0x25240168992838f 0xf2193c1c702b2 0x25242a683270706 0xf7c0e381591262) (w 0xcec358415987b2 0xf346d889be838f 0xc9e3f384910f8a 0x49c0b980f70681)))) (q (q (q (w 0x7ac692433b8ac2 0x18fc12586088707 0xef611b89a08723 0xce637283390851) (w 0x37c08b83bd0581 0xef4252893c87b3 0x292c5a043bd927a 0x1e0c08f43df939a)) (q (w 0x47e101872f0e2a 0x135a20fc20310dd 0x261a236c8ef0c4a 0x9944bb43d987b2) (w 0x23bc1518ced0c36 0x21bc08b820315b2 0xf7c44942a3891e 0x2664629825d1dd6))) (q (q (w 0x122c35b859111de 0xa8c4cf86dd0b42 0xe9c1da8599132e 0x2684247886f062a) (w 0x2cd2151c987118a 0x224c08b87c1154a 0x94c04b811a87bf 0x2084449814907be)) (q (w 0x265c1de820b03ee 0x343208dc1170b36 0x15c4093899703ee 0x1b5c1ea81950316) (w 0x3f420b8925074e 0x3f61de8117082a 0xef40f4811b10dd 0xf545a389768237))))))))) (q (q (q (q (q (q (q (q (w 0x45c0318925101a 0x219c20c4063877a 0x116c34444178ae6 0x16644d0441982fa) (w 0x25dc3178419132e 0x23bc1de8117082e 0x94c031441781fa 0x46c07e88ef082e)) (q (w 0x46e1d382c081fb 0x25da07ec11701fa 0x1d4c148862f155a 0x208438783230f02) (w 0x86410a806d132e 0xef408b818f0322 0x177220bc315074e 0xc440ef82a30d06))) (q (q (w 0x267c1bd80c7124a 0xc9412b83cd0592 0x1cbc1d081a10626 0x21bc07a8291051a) (w 0x62c1ef87c100da 0x1c3c41082150292 0x3b43f987850eae 0x15cc4cb89770c5e)) (q (w 0x94c55284170ae2 0x45c462823f05c6 0x224c18a83a7077a 0x23ba07ac1170682) (w 0x3d608b80f50776 0x18a0a4c1170775 0x23bc07a80fd03c6 0x2adc38c40638292)))) (q (q (q (w 0x8ac41083230102 0xef43178419132e 0x52447780f501fa 0x25da031c063047e) (w 0x45c1d38063101a 0x652031c1170582 0x18c4c340f594e6 0xe9c45589a080c7)) (q (w 0x5261ec893c81fb 0x6864cf847d1341 0x314c0f885d51125 0x140429986170bde) (w 0x68449e42a38b5a 0x1b943cb86da8343 0x186c36187f10f7e 0x7f41a7886e85c7))) (q (q (w 0x1ac412782e303c6 0xb8e37286b31092 0x1ac436d86570475 0x93c17189970dca) (w 0x224a127c6e50d62 0x81c2ea85ef0d5a 0x14e4295882118a6 0x2082171c5ad0a02)) (q (w 0x1fc43df82a31936 0x185c171897701da 0x14bc11d42a38b5a 0x8ee36d82a3132e) (w 0xfdc0cc846d00a5 0x2494372823b079a 0x74a029c8ef1092 0x1adc2368999185e))))) (q (q (q (q (w 0x93a0e9c8ef124a 0x14e42481d300a6 0x20844fd807d1135 0x2ffc46c81e310de) (w 0x1d5c1fb81db085a 0x66409981290e7a 0x9743618d510fe6 0x19e4340899908da)) (q (w 0x23bc0e980530cca 0x255446289250342 0x21244cf893d0dca 0xf42029c6bb0292) (w 0x18bc02e407d843e 0x5262908bd680bb 0x68622185730759 0x2262d586550111))) (q (q (w 0x166412a41d38b22 0x6c28f813e8477 0x93e08e8aac827f 0x12d424c85350111) (w 0x18ec1bc843b095e 0x22612784430986 0x22409f852b00bd 0x22631d84a30886)) (q (w 0x249209fc06f1ab1 0x23ea0cccb250332 0x2524416806f08ee 0x92c11f802d03da) (w 0x3dc02f8539157a 0x2242c884bb155a 0x110c1bc84c30946 0x164c690405f8c76)))) (q (q (q (w 0x20b2044c1a117fa 0x140409f8089040e 0x28d428f852b0a72 0x74a044c63b0886) (w 0x110c222413f8b4a 0x26b2044c08903a7 0x93e2b2820784aa 0x22602f856f0112)) (q (w 0x93e02f856f049d 0x16dc32a806f05f5 0x68432a824f10aa 0x159432a89a08547) (w 0xa8c4d042e380be 0xa8e32a805f0aca 0x9ec4a483630079 0xb8c42a8435136a))) (q (q (w 0x68422186550546 0xa8e127805f0aca 0x184a171c4430722 0x1d5c3e2828d1c22) (w 0x97436187f30fce 0xa3647789990c4a 0xbee4da86250739 0x2c479827b11c9)) (q (w 0x1c42a800705f6 0x182411f82e3051a 0x68422182a31582 0x22402f85650c76) (w 0xb4026400b849e 0x93c0d0885500de 0xec44d0402d800e 0x74c016805f0aca)))))) (q (q (q (q (q (w 0x24940038930805b 0x13602f802d0aca 0x2263618c971185 0x21544d0806f1292) (w 0x2ac20a8a351392 0x1a3c0d0847b009a 0x17c2a2824f0aca 0x13635d84430c76)) (q (w 0xb402683b11261 0x1b1c72c83b4805b 0x17e0478148809b 0xba419b80c704e9) (w 0xdea037c21b03b6 0xcd2063c2bd0286 0x42c123414981f2 0x74e01687af0812))) (q (q (w 0x1c2204dc6330135 0x14541df404f809e 0x189c16d88ee84eb 0xa36313831a84f7) (w 0x2e2a151c5a511f5 0x8dc20388f90736 0x55c42f42db91f6 0xb6c1a888f10546)) (q (w 0x23d407f80be82af 0x189c47782a310be 0x23f40ab88e504f6 0x2fe1a888f1051a) (w 0x113c12d819d11e5 0xb0c3b286c10d7a 0xebc21e8e9109c6 0x1fcc3c2856711f6)))) (q (q (q (w 0x33943cd87e70f8a 0x217c1018bd30d9a 0x220c3f887bf0546 0x23ac47a86c30642) (w 0x20e4473835111e2 0xd6431388ef017e 0x69a0abc62711de 0x7320cec5ad0bae)) (q (w 0x85c161818d089e 0x10f41c18883029a 0x6742a381050a96 0x1e6c3df831f1d22) (w 0x1b0c0ab87f111ca 0x2fc41c856704f6 0x229447582a310be 0x189c477835111e2))) (q (q (w 0x2fe476832f11f6 0xd6a082c5131d81 0x1fbc3f087e71402 0x676129835c82af) (w 0x8dc1628cad1439 0x73601a8994834f 0x1c4ca425b8d72 0x261a13dc25b1346)) (q (w 0x1c4c591428d8b32 0x1b0c6a887f30cca 0x12a405f842304ba 0x1bb427d85cd055a) (w 0x1c27e860b026e 0x5a412d827b051a 0x15d411681ca84b7 0x72e2cc86ed108e))))) (q (q (q (q (w 0x72c42b81a11329 0x1c3427641cb84b6 0x16b41f0813b055a 0x147421f85f71122) (w 0x6844c380d509f6 0x72c23d86ed080e 0x211a12dc22d0aea 0x96c424827b800e)) (q (w 0x1ac01a884684b7 0x163428d425b84b6 0x3e008800e8547 0x2a424d85f90941) (w 0x3c27880170952 0x14745068349058e 0xd9c32f82a308c6 0x15a412d81690dda))) (q (q (w 0x3c37684cc801f 0x72c0328986801f 0x3e2cc800f04b6 0x10ac17081170619) (w 0x37c217839f0772 0x1bb4035822d0482 0x145c2384011846e 0x11f40428994802f)) (q (w 0x207c24180171322 0x289405f84e5045e 0x211c4c380d5026e 0x5e00789750022) (w 0x18bc05f861b0085 0x79475a404392ea 0x2fc04181751122 0xb92042c84712ea)))) (q (q (q (w 0x207c17b80ef0abe 0x16744fc8eb51de6 0x3dc1dc80850b1a 0x20c0ba817303c6) (w 0x25d446086ed017e 0xbf2042c237108e 0x21427281e3045e 0x10c0088c09108e)) (q (w 0x2160078237002e 0x2a611b80430d85 0x3564c885b1103d 0x2cfc0ec83e90355) (w 0x3bc064821d05ca 0x1f8415680d504f2 0x1fc43f787570f36 0x2fc4fc80a90fe6))) (q (q (w 0x172c2c684e50b3a 0x4bc448821f073e 0x5c0218085024e 0x3c42389751182) (w 0x3e2cc8011046e 0xd8200bc2371715 0x2ca2042c3630492 0x4dc041817503f6)) (q (w 0x3b43f9873d000e 0x942054c00f0806 0x1ba429d86b105be 0x102c0908a1509e6) (w 0x100c0038313064a 0x13dc12840d5801e 0x18bc003836f0e3a 0x5ce07687f30e26))))))) (q (q (q (q (q (q (w 0x298a0d5c1ff1651 0x139c2c1848d0a1a 0x1adc38389950062 0x3adc0d883ab0752) (w 0xda4335840d1322 0xa3c11f825104b2 0xd9c00282911b3e 0x1f9c3178371000e)) (q (w 0x1fcc3ab87850fd6 0x100c07687f10f36 0x5cc09e8139001e 0x1c13c886d01aa) (w 0x3540d5881e81ab 0x3560078403000e 0x18c41288455137d 0x14ec35886b50cca))) (q (q (w 0x48450a881f0dd2 0x1c18983250646 0x3b43f387c50c5e 0xc9a09cc00f0806) (w 0x94436f85d108aa 0xf5427b89951122 0x3b4317800707ae 0x192a09ec00f0806)) (q (w 0x83475b83ab04b2 0x26543a5874505aa 0x1cc35b87070e02 0x354128808100f6) (w 0x2d0c208840d09e6 0x1d5c0548139027a 0x1fcc3f387850e26 0xd9c002862f01da)))) (q (q (q (w 0x100c1b880070bc6 0x4944234073801e 0x26541e0824b0992 0x13dc20683a70d6e) (w 0x1e143f380070c6a 0x3c20186c30fe6 0x2a63748b8a80f7 0x17443658661061d)) (q (w 0x1c8406ac9950dbe 0xe9c09380a91322 0x22443c2840d17c6 0x2fc03d8251115a) (w 0x1f9c4ef847b00e6 0x100c36187f30e26 0x323a092c007001e 0xd4c4ca86650dbe))) (q (q (w 0x49409cc3cd07ae 0x94422a88ad1122 0x1fcc3f3871300f6 0x100c003847b0d86) (w 0x49603980bf001e 0x18a412883e50241 0x4f6003847b0c46 0xe42c680e313f1)) (q (w 0x13244488adf007e 0x265416a824b086a 0x2644194881f0d6e 0x100c003863507ca) (w 0x101201cc313001e 0x33fc07780e70186 0x2644194881f08de 0x211c2c6848b06ca))))) (q (q (q (q (w 0x2f8c67d8891024e 0xe41288455115a 0x1f9c4ef800708f6 0x1c4c0f181250626) (w 0x2fc09e86c30fe6 0xfe007840300e6 0x1b0c3f3803900f5 0x1f9c00381388073)) (q (w 0x1ee00784030d86 0x8644c8813501a9 0xe9c09388470152 0x1ec2078be319f6) (w 0x94422a88ad1122 0x1c4c4ef803f0072 0x1b0c3f987e70f0a 0x100c03980bf027a))) (q (q (w 0xe623d800f000e 0x212201fc27b10a9 0x2fa039c03f0d82 0x9c027407b88d2) (w 0x1bea013c48d090a 0x2a02027c1290266 0xc08440a9871e 0x5dc0b88ce500f2)) (q (w 0x2fa06ac73b0f7e 0x12dc2d440e38496 0x4c449240ef895a 0x145c2494109801e) (w 0x18c1bf8924824b 0xd5405c82328253 0x19a416084390616 0x37c2b3832d075e)))) (q (q (q (w 0x8dc2d540b9822e 0x8b469e85850582 0x54465f8191052a 0x133c2b3811701be) (w 0x112c05c4133875e 0x2e61ec83af0266 0x12e209ac2af017d 0x11a09cc11304a6)) (q (w 0xeec05f406b80d6 0x5ce1858360827b 0xf6405c806b1311 0x15840fa8dfe80d7) (w 0x24e04980b68173 0x2de11b84d517f1 0x77a0c8c1030681 0x33e06180cf083a))) (q (q (w 0x33a058c6eb0161 0x40c1dc40cf8452 0x156c06741ab81be 0x91c0a8808b0326) (w 0x2c40d582370272 0x33e06f82410452 0x29cc09cc0df0581 0x367c60a41b1846e)) (q (w 0x1e1c2dd87570f36 0x33476587f30fe2 0x20422f851301da 0x12440f8bb10402) (w 0x3b2a024c991131a 0xfca040c5bd03d6 0x37c0408891019e 0x25d44c8886d0bc6)))))) (q (q (q (q (q (w 0x21b402480d70266 0xbd40998975132a 0x11c0d880bf02d2 0xd82024c3d900d6) (w 0x124202824704a6 0x11c0d5823701be 0x25d40b7881e8093 0x124058822903c6)) (q (w 0x90403580df0086 0x10e0238237094a 0x1b04491823d0159 0x10c11b84a5132a) (w 0xf6435c804707b2 0x12635c83d88087 0x92c021863d0151 0x10ec05c40818086))) (q (q (w 0x61402382410356 0x106c111821702f2 0x2a604e80910bc6 0x2a402382410161) (w 0x10c03583d901be 0x20d2040c0810092 0x37c042824702a2 0x2e3a054c1ab046e)) (q (w 0x144c0f58461070a 0x26544c8886d1122 0x21415d827c8173 0x24c123408581be) (w 0x8dc06f80850226 0x2e452d40858356 0x1004049c41b14b2 0x8dc11182170d82)))) (q (q (q (w 0x29cc04940b9810a 0x19841a282ec8127 0xa7406f84d10486 0x1b04049820f046e) (w 0x106c04280b90152 0x1240408047053a 0x10e03583d90086 0x1264c485b91121)) (q (w 0x225443881e71045 0x2c4bc406b9a5e 0x2e4d789271312 0x11a040c1c5015d) (w 0x11a042c139046e 0x4402340938262 0x21408b80931246 0x113c0c181dc8023))) (q (q (w 0xc9c1c985ff0bf6 0x3bc6ff86c305ce 0x1b845fc80b71246 0x37c35d8047046e) (w 0x5a4339811714e6 0x40c0a9868f0022 0x2fc31080850226 0x248c05680468127)) (q (w 0x2a63478085022e 0x37945ad84d9018d 0x199c4c480a90b6e 0x54c3108093132a) (w 0x40c08b8a730226 0x10c0b48673010a 0x11a049c0bf0022 0x24c27680a9855a))))) (q (q (q (q (w 0x19cc259847b080e 0x1242f6409382d2 0x78c10b83130a26 0x388c214864f142a) (w 0x8dc3708bf90726 0x5a433980df008e 0x188c02180111312 0x21408b809314b2)) (q (w 0x207c7038cee815f 0x2c410b82291122 0x38342db8a61008e 0x19cc06f80af132a) (w 0x26240498a5902d2 0x10c0088085022e 0x24604880be8023 0x248c02380ad1d71))) (q (q (w 0x45c008898b0d7e 0x11a049c68f010a 0x1afc491862906ee 0x440498a591316) (w 0x460218085022e 0x21400880a914c1 0x10e0d089208023 0x354a042c2ab017d)) (q (w 0x290c049c5d70ba6 0x26242d0856503a6 0x5646e940a984aa 0x2be262844c815b) (w 0x2c60ff81e91015 0x2e60fd81e91065 0x2e605c82dd1061 0x2afc44a81ef1095)))) (q (q (q (w 0x80c0fb8858819b 0x840f4888c819f 0x224206bc1130206 0x37e2b8886d03d2) (w 0x22340ff80971015 0x25c404410390b2 0x40c0f481f30042 0x63c65f8195028a)) (q (w 0x2c4436409783c6 0x35c6f281930116 0x78c06f8097022e 0x7fc40f409786fe) (w 0xff4233811710da 0x25c203808b00b2 0x115414b408b86fe 0x262c27f8a590d86))) (q (q (w 0x23a45388257130e 0x21b40ff881f0186 0x11cc045818b022e 0x154435f88b3057e) (w 0x25c0a5837f03c6 0xdfc202818a8117 0xfe462640b18296 0x1d5c1a083b3047e)) (q (w 0x35e076862f0fe6 0x207c67f80bf12ea 0x15c42ba886d03fe 0x2c403684051bbe) (w 0x78c04b814b0116 0x101c0b482b906fe 0x25e21880468117 0xecc1fc408b8116)))))))) (q (q (q (q (q (q (w 0xdc1a0405980b2 0x1fdc0fb888c806f 0x52c0a781450842 0xdc0c540b18116) (w 0x2c41bf81e30226 0x16459a87f6806f 0xae41bf8a730316 0x1b406b405982d2)) (q (w 0xdfc20381690572 0x33fc0518979017e 0x7fc411837f0316 0x2c401b805910e2) (w 0xde045840703c6 0x225401b81171311 0x80c52740378116 0x2fc06b886a80b3))) (q (q (w 0x33c0cb82670146 0x101c0b482b906ce 0x62c036820b0406 0x2c401b805903c6) (w 0x21c201bc09706fe 0xdc0f481f7012e 0x166c42340378116 0xdc0e481ef019a)) (q (w 0x227c247889080b3 0xe2c4c9405980b2 0x56c08c408b8b36 0x28e01f8848812f) (w 0x6c0df85311db5 0xdd402d821d03ae 0xfe2058c0c30b1e 0x207c058837b0786)))) (q (q (q (w 0x4640518019040a 0x1b042cd808b012e 0x1640d6803703c6 0x201c104882280b3) (w 0x28c10482068117 0x16602c80370d82 0x7ec439803310dd 0xce35f86c10146)) (q (w 0xca02cc03700b2 0xdc0394033806e 0x25e2cf803280e7 0xcc04b859b1325) (w 0x199c35f89a4812f 0x2a44d640a39356 0x371a054cbfb12f2 0xbc436980930192))) (q (q (w 0x26b412a815f0b4e 0x22c01981e30146 0x1f9c5008037040a 0x1aec4d789ab0152) (w 0x24e0398209012e 0x13a41c6818716f1 0x2d4411f825706ba 0x1f9c3ab8a0101a6)) (q (w 0x93c4bc80ed0fe6 0x23241be80bf023a 0x81404580331312 0x25c35d89af006e) (w 0x24c039820900b2 0x28c20584748147 0x82404b86bb135e 0x169c6a940a380e6))))) (q (q (q (q (w 0x48c0598347188e 0x26b446482550b2a 0xcc0f180a30b5a 0x25c01b82050116) (w 0xce04980730412 0x25c01986bf1d01 0x1641be80730412 0x7bc2cd88908067)) (q (w 0xcc06680b900e6 0x3643614033806e 0x18ec69f40378b7a 0x1c944a640598a6a) (w 0x2494003892280e7 0x24e2d282728117 0x25e2e285c9097d 0xcec0b184eb0729))) (q (q (w 0x158c22480970ac2 0x25e0b48367184e 0x9621c80250f4d 0x309c1238d090f4d) (w 0x140404b87d68147 0x1cf43cd8d910d82 0x243f987f1089e 0x1f9430d843d01c2)) (q (w 0x19cc31e80bf0106 0x91c21c80a30c62 0x1f5a012c0250f3e 0x1e8a04bc131001e) (w 0x12543e04025804a 0x7f474e4025804a 0x19cc46d80250fee 0x2f4c08f40a38872)))) (q (q (q (w 0xe2411b80211162 0x1efc1ae8ce5074e 0x1fc422980f70f0a 0x3b40048e950fe6) (w 0x1f9405f86b90f6a 0x28c6f384970ce6 0xde43cf88db02d6 0x10e401287f70f46)) (q (w 0x1e44123843d184e 0x1e9c16280098866 0x1e9c0038692804b 0x1740a187d68147) (w 0x2514362879f0852 0x10cc3c884b1017e 0x91c37580250012 0x1e9c11b80970fee))) (q (q (w 0x2c637581a68153 0x2c444680c10ded 0x2412380210152 0x28c3da80970fee) (w 0x16943d380070f82 0x445fe40978f4e 0x12bc25d84b5012e 0x1c3e04097804a)) (q (w 0x263d38009075e 0x2fa051c0070f4d 0x3fc3eb40a98916 0x1e4435c87b50d82) (w 0x25c3d285990fee 0x169401080090fea 0x263d380a30f82 0x12d4004861b027d)))))) (w 0x1e9c0128599095e 0x9848e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106115422740637),(1,14647012062339038109700),(2,1491011),(3,16980287575),(4,117107787350148),(5,9372031480112165421128),(6,2435096330065307287556),(7,139103321989175),(8,1581209),(10,119860593524869),(11,140754468872385),(13,119860593524871),(15,119860593524883),(17,500914421684389411279827512961182669799440),(19,8296317647994327530687072294838290),(21,465560778405296640293640415946263891214352),(22,16174981321),(25,12281454625),(26,123709488275657),(27,572014333790789663),(28,9335065928866774720567),(29,7674566192526900969608),(30,138552827977912),(31,10201260056),(32,4685981954811332124697),(33,959366786456289334),(34,17047003262),(35,2064537),(36,1008922875367514199),(38,626470506366942352774293594274),(39,14351864157159685283844),(40,10330505465492771381255),(41,1148535560240545856),(44,1139543212849635529),(46,2576128492271235292016913336737817),(47,7969925795479465107591),(49,117660093456470),(50,76472380415405898078806041),(51,279808000370424893023302664236),(53,1008893188419747873),(55,62871263914442569658106001),(56,96718751479049957876768785),(57,13422321705),(61,12617965608),(62,8892344059559383679135),(63,11806488200064608370720),(64,594276508267661589861291466903),(66,8560118003803140194344),(67,21761550277852453192908804),(68,4685941422415625592857),(69,139102583701558),(70,116558367203465),(72,84121834545192),(73,16980230301),(76,954863736585379972),(77,1135039062996492484),(79,72543519138702026161258649),(84,16980516904),(85,106115153920072),(86,1720444884227981359),(87,490936893496999980),(91,140204712763585),(94,21103644608692608973194863281422131204),(95,1376296),(96,572010482681241625),(99,869295344537845910),(101,8214633400956403190416437894340614),(104,14093884491596093415511),(106,71282427402458384919758670520266203156),(109,17114824790),(112,25233776713),(113,1351720),(118,25233530921),(119,123159531085980),(120,31435281372242196123877401),(121,3837107432510172856337),(122,7969822190145430036616),(126,1148550410492624957),(127,314468810350066029730768068633),(128,468410099535675424),(130,13577312605488510935113),(131,631416521395998295361735254161),(132,1139534415145738326),(133,14295408787),(134,111225344837124888237309997),(135,2576128494387925527115876492705817),(136,13909308950172276285465),(137,10268876933),(138,16913326206),(139,14295441557),(140,116558232862748),(141,12349243453),(142,14295474325),(143,3568292112821534100119627774984186879459794973),(144,139104327958615),(146,111225344855152481691770897),(148,117658012532790),(150,131954348261448),(152,139103321989303),(154,8560118009300698333224),(158,12349243432),(160,212945636025492529259076435972),(161,12953526455),(163,16913195110),(164,3925075450783618357533251969228888729494536196),(170,1080973873946370102),(171,13909417050859064918063),(172,69825431330863),(176,1261025489527685125),(178,11990775497364351410180),(179,15385156547615750807578),(185,869295894159401108),(189,117110941868189),(190,3837359652233596559391),(191,70126220906302428157190279),(192,38387453524891682856165417),(195,1085469776657268881),(196,12101424440460527869977),(200,101166076862611),(204,963870386418819095),(205,12986944728737727979552),(206,12617678981),(207,3837215535394977980433),(208,14295834777),(210,1013428127148482695),(212,140754468872379),(218,16913195062),(219,99143871166973854233985028),(220,99135717629532080812924953),(221,126457260597391),(222,16175128749),(224,15237474523478155927577),(225,16912138294),(227,77380144857966262831407249),(230,1144038014840283262),(231,15839436933),(232,9445872508948649984162),(233,118211795820678),(234,123159731503158),(237,106115557081250),(240,4685896368825487982624),(246,2064408),(259,15034138720),(272,89464311009554755215458329),(275,131955824771184),(282,170982581846078),(283,16980123837),(284,1400689310483095607),(285,139102583955552),(289,11611218085),(290,61149193859985030140541259505046765672),(291,131951194325124),(292,11342749829),(294,38387564205335233721344032),(296,139103657705574),(297,1351813),(298,139103255052384),(303,14905541226988472623148),(304,435580207154399965940830382033066233430045),(305,108202919607636518232317959),(306,508963939007668256),(312,138552760508550),(314,12986944728737325260817),(315,33615953909756117758072579331456417519918586576900),(316,16980385949),(319,1035927981531652230),(321,12618140447804037193753),(323,13577884560991651110985),(324,140204712665261),(325,7181353014),(326,139103322161238),(329,89464680084040120937947153),(332,1540284404982276118),(333,14647043593583743614985),(334,1966243),(335,1004420928699408543),(336,828762947890700311),(342,16980517057),(344,1697926885889548343),(345,1585329197751476241),(346,3910984495092619116572),(347,67102504287595721525436558),(350,106115691372706),(352,12617973908),(353,7969961827575153287321),(356,102266259734690),(358,792345703524317254993402322985),(360,131956026753228),(361,3568500366793346693032449944603238202729480198),(362,15237582609869884022815),(364,89471284018418509091504132),(368,140754468348077),(371,12617973924),(373,25577460692159741781977912399438903222636397125650),(375,468430992404308041),(376,139104328728733),(377,62569327548896197049720968),(378,548888),(380,2150098845719558013830939430526982),(383,8032780027623381437812186888495159),(386,1080987620258488521),(387,4169401032363879858193),(388,89464680079549716725309476),(389,12953559197),(395,5192893616968946296755216076734496),(398,14610330271413866733609),(400,1697926885017133087),(412,77077913200375332196516015),(416,12349374612),(417,869296994543485073),(427,4685941425712683999273),(430,12617810068),(431,7646782891502649991184493312344096),(432,103366442385556),(433,12953526441),(434,12416524441),(437,19647332212727234408218646),(438,1396185707164606511),(440,876631),(446,12416639145),(447,12416639129),(448,12685107357),(449,1585336894332592157),(465,463918595274367001),(471,118211795779737),(474,139100905914530),(475,118208171581587),(480,15237582609869884022809),(482,9408979019154379514015),(483,139101174423700),(485,9408974489714014150812),(493,139101174423716),(494,140204713058477),(497,1585320401255981088),(499,140200686117036),(501,12953559068),(502,117107988676636),(503,8215069157966257656968425051930630),(504,139103656788055),(509,9408924951217289052320),(511,3837386685926861103129),(513,139102583783488),(514,10268876934),(527,7895909078421643730977),(528,12282175621),(530,6653437518339196800118881595760708),(539,262474119257666047147497807878),(550,490934144717930540),(555,9408979020802975932578),(558,3837386685925652897799),(562,9408623198495906717853),(572,17114497126),(575,6789185535631103860889),(579,1139511871801630873),(580,539068416266718458408634578121970246172713),(583,139102516609181),(590,16980443309),(593,15570903173),(595,1076479072627450006),(597,138553901777001),(606,1139543211977023664),(608,138554573111401),(613,9445818464106941358256),(614,140754468831425),(617,124830962956154845956333593),(622,132506654974153),(623,8855446084306689687696),(624,1612345848116158543),(628,102815344337044),(630,131948912115776),(631,76472380082117534414200857),(634,8043748802220925706402),(637,16980385998),(679,99136086636478846428848196),(686,1396149423549374486),(704,11806208975237504278545),(705,1891581668591591450),(748,11806488200064943972400),(751,77379554463065167250063519),(752,118211795427461),(769,7464206541841990534454105090670636),(783,126458937974886),(808,111225861386506744732450857),(809,200118431744044),(821,139104396042404),(837,1080995317645164718),(843,1720444884026351671),(844,13577312605488242360365),(852,12987079847173117632585),(866,1139543209829343394),(876,8560262140434176311432),(894,11437553313091718209561),(896,1787965337157812228),(897,62871558931741709610090631),(898,1751958533056086060),(899,1823994134176776196),(901,3514711),(905,3547447),(906,11806488200064071442464),(907,1540287703248461831),(912,1860056472676524094),(926,3547417),(939,3547433),(940,1769972931565568044),(942,1783483730447679532),(944,1819512527466643500),(946,14942340130748496445506),(951,38387564200847577683779625),(961,11806208965891655467037),(962,3547457),(965,3318085),(966,10330613552982870097937),(973,3514697),(977,116558031536260),(983,118211795820692),(984,31133418915280303409061913),(991,3514721),(993,15237582618668124790857),(994,3383655),(995,3449191),(997,3837386676580274069545),(1006,314470926191642825358326612016),(1008,3481969),(1013,3449209),(1044,10920940888539839766533),(1064,10920940892388331790341),(1069,1585320400987086873),(1087,77380661380308926490812592),(1109,140204713058492),(1110,1396163717603188767),(1111,4685909891719199383577),(1129,1720444882952609847),(1134,62569327476838052316414088),(1147,11806488200064876675101),(1199,508960089106292761),(1201,1157564208629153856),(1207,99136086640987943144554504),(1259,111225344864159680946511889),(1263,3383639),(1269,154485544902678),(1272,10330568524683647590420),(1273,1720444884228038718),(1276,119860996194508),(1277,10330361346456203501573),(1280,3383679),(1282,954847243776589854),(1283,111225344864159681416273961),(1285,69824827285535),(1291,1134995623226376222),(1292,68010047175512486482985096),(1294,869299742987010207),(1298,3800421132487614603289),(1302,119307280056392),(1304,13577312605488175251504),(1305,1720444884026400823),(1309,68009715161149554038136982),(1316,4685864843627156733983),(1334,1085494517682479270),(1335,123314603042287727034376258),(1345,84628386433217747979804692),(1351,633901771793504311495852531857),(1354,77380661308242536426627225),(1361,968358042658701342),(1362,689133764974657566),(1367,65289410566464070132859025),(1374,127557644656804),(1376,132506990731460),(1378,572004985794387999),(1384,572008833883758630),(1385,32039854985043497856811012),(1388,508942496047636512),(1390,139103791849673),(1394,5152281742740121736583994464714894),(1399,1585329197751541792),(1407,99136086609449551411879961),(1412,1540278906014343187),(1417,864776896871931929),(1420,596749970605233053198351302801),(1422,10330424401798990340103),(1424,4058752127205888040982),(1432,123625283020393905364606980),(1436,8855139752659871146012),(1437,508960088569397265),(1438,1720444884026400827),(1449,89464679944432381115809817),(1453,1720444884228038750),(1460,10330568524683177787400),(1463,77380144799408473029337248),(1466,1860056472676524126),(1471,9445818464106471563440),(1474,11806425149670160670752),(1476,126457259827241),(1477,140754468872380),(1478,1697926886091186270),(1479,1080990368634232943),(1484,1144053407868239900),(1487,111225344855152482161532969),(1491,468391955110477844),(1492,8855121781692070961176),(1493,71939277553794800009076881),(1507,16912465974),(1510,572010485298741280),(1511,1396149973036507155),(1512,9371914347487110922366),(1513,1585336894333083680),(1518,1396163716931985415),(1520,62871559003799854209179781),(1523,1585329197751574560),(1525,10330505466592283009046),(1533,25233858633),(1562,468410099401359392),(1584,77380144655278989489987729),(1586,999917878961684551),(1587,999917878961037335),(1589,1396163716931960851),(1590,122408425186410819356295234),(1591,119688342092277903713206338),(1599,131956831232073),(1606,1396151622303997977),(1610,1585329197751713865),(1624,1860043277261791305),(1641,227054990180374),(1644,1144031963700273247),(1645,1540278906014588953),(1648,10330613566177009647636),(1650,1585320400316342304),(1652,9445881516150320775343),(1661,1697904892972556313),(1664,118761551667348),(1668,139104396050596),(1672,1585320401456848921),(1674,14093884491596093202487),(1676,8191327264457945768071),(1679,314467903397401870129397424169),(1686,13208440776058102145062),(1693,1585336894333050912),(1699,572004985794191385),(1708,57181114859552),(1715,495453140528062505),(1721,119687567288493311217205314),(1741,9445881516150320652447),(1743,10920936392637465042952),(1745,1148522919883980959),(1749,1860034478551121945),(1767,13909417045358889328681),(1770,11806353092076257017881),(1771,141303419248704),(1776,623994323909180582197724250245),(1781,13577375657532561612848),(1786,139100905013276),(1791,1008928926306238620),(1793,933476915841682148304714448951),(1794,1035927981732978822),(1799,1585329197751148561),(1802,11806425167262682431505),(1808,99135754568056224505733137),(1809,1148557006153965730),(1813,84628017435285879810891796),(1815,77380661380295180246335647),(1828,140754468577468),(1840,500914421684396838920432223179100360376361),(1841,10330568516987066195975),(1846,314470926228392185669124931588),(1847,111225344864159680141066285),(1848,4685981958108659130390),(1863,131956832010345),(1865,468391955110461448),(1866,328785314934104084),(1877,127007888842916),(1881,1000352270494138392211066683424),(1883,14905446628856040898589),(1885,15237582615368918556697),(1892,3837359652233730818073),(1893,508960090515644448),(1898,1540300897656692758),(1906,84628386433217748785111057),(1907,1860034479222349855),(1909,9445881516149314019487),(1913,10330505459994743455761),(1918,1139533865322020892),(1919,17114497078),(1920,1261089810957910024),(1926,4219253766397522424581977686638737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612643 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12010c641017d 0xfb408c40258a6a 0x28e37084cc812f 0xce2058c5d71a31) (w 0xb422b40b987ea 0x27e2b6809e819b 0x41a032c00700c9 0xc2c03740cf803a)) (q (w 0x34e312818080df 0x2fa026c6c90099 0xcfc05f40d7867a 0x37e12180be81b3) (w 0x2fa081c331017d 0x18f405f41078696 0x48e31a80be8233 0x2fa099c63f017d))) (q (q (w 0xd3405f413986c6 0x51619980be827f 0x2fa050c0a1017d 0x29c05f40a5814a) (w 0x27604e80be814f 0x2fa04ac095017d 0xe1c05f414f8492 0x56e1be80be82a7)) (q (w 0x2fa0afc269017d 0x9b405f416384d6 0x5be13780be82d7 0x2fa0bcc365017d) (w 0xa9405f4181854e 0x2fe15480be8307 0x1e8a0c2c2810729 0x68449d40098012)))) (q (q (q (w 0x160c244418b9272 0x6bc07c870102ce 0xd9c00280fb0366 0x153401c825482cf) (w 0x65609c803c831f 0x10a20cbc2091869 0xc041bd41a78272 0x111c6f041ab82be)) (q (w 0x172c44841af829e 0x15c07241b1930e 0x4740b9405781d2 0x3a6003897481cb) (w 0xdba0b9c0a10325 0x6ce1f0812f046a 0x6ee2b081bb03bd 0x44e089814f06c1))) (q (q (w 0x2120a7c1790279 0xf9a0dfc1351c0a 0xb425541c581be 0x72e0fe8b988393) (w 0x220ebc02d1309 0x5600a801b003e 0x6e00781311241 0x24ec00781311245)) (q (w 0x26d45128930803f 0x162c5b7801483b3 0x7762b1821f0bbe 0x37c05980d905d9) (w 0x37e143897c81b3 0x19a086c2cf0219 0x30d42d782d7079e 0x4944eb8e15098e))))) (q (q (q (q (w 0x153c105832904ea 0x144c35c89870056 0x1f844ba898b1322 0x1e144ef879b0f7e) (w 0x1fcc3f387f10fde 0xd9c0028e8f0d86 0x262449d81691dfe 0x1ae41418986824b)) (q (w 0x1b0c3f389df0d9a 0x3bfc7478975108e 0xc5c6ac4125824a 0x46432a88ab074e) (w 0xcc41e41df8dba 0x188c0ef41e58412 0x64c050881e83bf 0x49c0ef81e30416))) (q (q (w 0x1154045815319a6 0x188c36187e7130e 0x39c064809282a7 0x21b409f80a10a02) (w 0x82c101881f0056 0x3b9c44881df03c6 0x1fc44ef879b02a6 0x5a431186c30fce)) (q (w 0x1ae42bb8993130e 0xae4ba898b024a 0x8244c581df12e9 0xac42381251326) (w 0x18a015c9891276 0x31416840a182f2 0x15e02b80e7016a 0x264c4c380391dfd)))) (q (q (q (w 0xae01589750d72 0x7400980190011 0x35c08184648027 0x661fb8213084e) (w 0x248a00ec01f1325 0x211c31186bb07fe 0x1ae44ba898b130e 0x362015c02b0022)) (q (w 0x89407a40b58cc2 0x39c0a28464818b 0x29438180c30166 0x2140b181be8167) (w 0x30e053817908fe 0x30a06bc0cd1325 0xac09980e30d76 0x91405f40c39182))) (q (q (w 0x2c2412b844f0c1a 0x5d4006806d18d6 0x4dc38b89f102c2 0x277c3f9873d0e26) (w 0x1b0c3f787e10fce 0x3bfc07181330c3a 0x211c10481ad12a2 0xac4c480c30af2)) (q (w 0x264435c89871276 0x5e406240c39316 0xd72062c575014e 0xc4c20980d9874e) (w 0x1b46358257017e 0x5840ba80f7001a 0x1cf4389878513e2 0x1c5c09b80e30fe6)))))) (q (q (q (q (q (w 0x187436187e713be 0x33c0d78246801b 0x9e405985d1012e 0x207c4488537014a) (w 0x23040f1820503de 0x4cc0628847035a 0x25c0068efe812f 0x6b44c889510266)) (q (w 0xac06180c5108e 0x262c35c89871276 0x30d41d382e6801b 0x4cc07181350626) (w 0x29c4c589910c3a 0x262410181790056 0x25e49d800d10da 0x264a059c20307c5))) (q (q (w 0x1a425080250b1a 0x4cc0718085037e 0xac2ba8179014e 0x8640408a18817f) (w 0x2fc04b40818aea 0xf4c1b740978d76 0x2fe09b871705a6 0x1cf44ef80c39dfe)) (q (w 0x1fcc3f387850e26 0x21b404b88470d86 0x24ec4c8861d001a 0x261c4c58951131a) (w 0x35c015400d8d72 0x6fa006c00d1182 0x62034c08500d2 0x344200cc30b0272)))) (q (q (q (w 0x25e4c488910092 0x2a0c5f381610291 0x25c00c886d03fa 0x1ae44c3813708ba) (w 0x1fcc3f8873d0f7e 0x263414e89890d86 0x4b44c5861d12a2 0x44423802b08f6)) (q (w 0x101c491801d001a 0x7f45f34019801a 0x6635d8018812f 0x4d40c0809504fd) (w 0x71408380210172 0x4e43728107034e 0x2e623d868f0156 0x5429c85d50461))) (q (q (w 0x33a426586b316fe 0xfec0ed83cb0d02 0x8dc00886e510fe 0x41c09c80b90616) (w 0xac00680190042 0x80c6ac400d9182 0x141c2da85ee8033 0x80c0598be704c2)) (q (w 0x16340128a948043 0x22b44ba8a2d1122 0x1adc00640258072 0x1d7400182d2801b) (w 0x19e03386028057 0x2bfa059c63315b9 0x26244ba857f18ca 0x4449d40b9908e))))) (q (q (q (q (w 0x5b43a382d8819f 0x35ca027c829009e 0x32c42a78b9f098e 0xa404387010a26) (w 0x1c5c1848d9f18d6 0x1d5c389832504ba 0x1e6c3f389df0fe6 0x1b0c3f787e10fe2)) (q (w 0x1aec49184790c56 0x1b0c3f887bf0566 0x5a4008893b0c56 0x264435c89871312) (w 0xa6006898d12a2 0x6141d380f70581 0x101c192819719c2 0x248c09b87f30e7a))) (q (q (w 0xa442386c30d76 0x262400689910c56 0x1a2a043c6b9130e 0x3bc19b83c50d6e) (w 0x86c547842d1bfe 0x8dc42d889107ee 0x21c49d86e1016e 0x1aec4918ee5103e)) (q (w 0x26244c388c11326 0x1fc43df87f30e7a 0x1ae401488470d86 0xa600689910c56) (w 0x143c53784371661 0x9449140878a0e 0x178c35c89870d76 0x1fcc389801f0dbe)))) (q (q (q (w 0x264431580290d86 0x30c4c54025801a 0x211c2cf886d0d6e 0x1c4c39e89df004a) (w 0x1b0c3f987e70f0a 0x261c3158951131a 0xa44c9801f0d72 0x2da200fc00d1322)) (q (w 0x52012c07710a2 0x38bc1d28e490346 0xf740e883b51b46 0x7c46086dd1b36) (w 0x1f9c77f8ee71122 0x264c35c89870d86 0x7c46080cc8053 0x16b465889751326))) (q (q (w 0x261c36187e70052 0x7e35b898b0d72 0x3400f862508f1 0x36ac423401f819e) (w 0x97435c8987003e 0x1b0c3f386bb1246 0x1adc006898b0c4a 0x7e2c88014801b)) (q (w 0x3402014c0cb07dd 0x215203bc567022e 0xb442240b78b42 0x1924519828a8187) (w 0x19e34c80668197 0x2d2066c61f1349 0x8ac0b940b58792 0x39e12e89b681af))))))) (q (q (q (q (q (q (w 0x2872077c0130591 0x4c0ed40f58026 0x4b600983b4824b 0x74209fc0130685) (w 0x4c27a41458026 0x54e0098e228293 0x1b120b9c0130579 0x4c0c341938026)) (q (w 0x1f6009807c830f 0x31a037c01300dd 0x4c02640c78026 0x4e0098e2e809b) (w 0x65e09984410db1 0x24820d1c6b91309 0xff451d41a78d82 0x1d603a8706835b))) (q (q (w 0x20f20d7c5271e19 0x398432841c58086 0x346192866701a2 0x17e2c8805f0029) (w 0x24c200ac5210029 0x3520e8c89f1416 0x3561b3800503fa 0x25ba0edc2cf1cdd)) (q (w 0x1e4a018c0790062 0x26d2013c425004e 0x1c437407984a2 0x14140c441df90f6) (w 0x3c4a1418988a2 0xa2c4e089bd1466 0x42449e41e38c92 0x1f9c50080ac8213)))) (q (q (q (w 0x79e22c81b6815b 0x24ca084c1091341 0x6da098c00f0262 0x26820b2c16d02ca) (w 0x14c4d1416d851a 0x249435c893280a7 0x36e06d89c8836f 0x7ae4a586b91279)) (q (w 0x1e2c383829b03cd 0x1e6c31187610eba 0x24c20f3c0e10fe2 0x66c3b2408b8116) (w 0x66e6728bd318da 0x168400f41ef8406 0x3360668872803f 0x1cf40b8804b1d25))) (q (q (w 0x265a025c6c30fe6 0x744c441098212 0x1ae409889ae83e7 0x262a098c0db0212) (w 0x7d64bd80790f5e 0x25ec03c80351315 0x7fe113899e83ef 0xa2a00ac52d0029)) (q (w 0xdc44cd420586e2 0x24e400d89788417 0x78e0f189a68037 0x95408480070039) (w 0x19c40ac86d28213 0x4c609881ea82b3 0x5dc025812b00e9 0x3a44bb404b82e2))))) (q (q (q (q (w 0x26140e689ae80eb 0x72426040e98d72 0x2404780568257 0x68c4bb405797c2) (w 0x21f435c886e811f 0x68e006899482ef 0x81a02bc01500ad 0x8040cd416d82da)) (q (w 0x7360d089848393 0x80649182cd1275 0x3422106c1a1111d 0xd5c439420f8232) (w 0x2b42109cb8910c6 0x113c161820d0b7a 0x7d41eb825d0f96 0x7c2b381170086))) (q (q (w 0x3adc08f4043808e 0x1c540658bd303de 0x142c3c28a010f7e 0x35643f987e70fe2) (w 0x84c10180430d86 0x16942a6816905ea 0x2e24023801f09b6 0x1b1c0e3812c8087)) (q (w 0x140428a882f06ba 0x2f441018d59094e 0x10c0bb81cd008a 0x16942b3854d022e) (w 0x2e2435c8047003e 0x32458c8ae4808b 0x2224293829f042a 0x38841c188171546)))) (q (q (q (w 0x1b0c3f8879b0f7e 0x11449c894b10ca 0x195435e80a91712 0x178403b81a10022) (w 0x10f4023801f0b4a 0x53a022c6b9075e 0xd5c4d24077822e 0x2e2449f8927135e)) (q (w 0x16640d086bd008a 0x4402380770d72 0x47e1018264808b 0x10c0bb81cd138e) (w 0x1ae402385a50a9a 0x199c6b340439712 0x251c4a58941029f 0x2e2435c80431236))) (q (q (w 0x199c06940438022 0x249c4d789ab134a 0x440228043127e 0x1af403b85990342) (w 0x10e36086b9008e 0x6ba022c62f06ad 0xa442d2801f0626 0x85408b818d00da)) (q (w 0x8fc2248aa50a86 0x6f43358ac1039e 0x224c410804500f2 0x5b4045832100e2) (w 0x1fcc3ab87850caa 0x100c031837f0d86 0x68403a862f0022 0x10c02380070142)))))) (q (q (q (q (q (w 0x7c775889280e3 0x3f4455817d025a 0x5b403889a30dba 0x1d431780110806) (w 0xdfc04580a10342 0x10c023800700c6 0x10442d2841e80c7 0x64437407187ae)) (q (w 0x1d431785130b4a 0x8ec2018007133e 0x4400380a100c6 0x6602181a1008e) (w 0x1af449884c101fd 0x1ebc08e86c110f6 0x26f400c8855005a 0x402021c9a101b6))) (q (q (w 0x2154104862301b2 0xf5c02189830032 0x21ea023c0e301b6 0x26d407f8047023a) (w 0x6442a86bd0956 0x10c06d89a1137a 0x3dc08d8100808f 0x11c74a81850c5e)) (q (w 0x824203836707ae 0x260c06d801910aa 0x10e4d081b50086 0x11e1eb89f3021d) (w 0x260c07087c30fcd 0x2712031c54d00f2 0x4ac01686c3171a 0x22c35f807900c6)))) (q (q (q (w 0x6442a85b7115e 0x1e2031c0430a9a 0x3661d180778d6e 0x10c2a6801910aa) (w 0xb44c180631392 0x3f635d808a81c3 0x2724021854d01c2 0x4cc55e40e180c6)) (q (w 0x1b0c0888983021f 0x10c07089c50c3a 0x446071801910aa 0x1e4755895f1305) (w 0x27142a680e30222 0x6442a804301c2 0xc24043810c8223 0x8411f83d3056a))) (q (q (w 0x15740b08b1d0532 0x1efc3f083611baa 0x1c4c39e875713be 0x1fc43f780f70f0a) (w 0x3c45d387f30fce 0xc940c283a70d86 0x4dc0888ad90c56 0x101c4de896d06ce)) (q (w 0x10c00c88550412 0x272407e80e1138a 0x86021854d00c6 0xdb41b78bcf05d5) (w 0x1e14389873d00fe 0x7ec36181010fe6 0x1af4095404387ae 0x18c02181c280c7))))) (q (q (q (q (w 0x166c01a887b1306 0x25b442a89a101b6 0x844d68019137a 0xd741c081de810f) (w 0x5ac07b81fb01de 0x120430c8b6902ea 0x1c2c3328cdb089e 0xdbc36187730472)) (q (w 0x1e40de83c10fce 0xb408c89830746 0xf5c4f580e30a9a 0x6442a8087026e) (w 0x199c15886c281c3 0x2fea088c61d01e3 0x3aac1e089830fce 0x3844e2811100f2))) (q (q (w 0x6442a80870a9a 0x3644c140e181c6 0x2154043854d005a 0x36607089c90032) (w 0x277c05f859b03bd 0x1f9c3c287130e7a 0x25b430e86c30fe6 0x1dc2a689ad137a)) (q (w 0x272406c89c500ef 0x8400c885501c2 0x1f9a05fc0870a9a 0x76407686b709a6) (w 0x2154043802d1306 0x36605f83670032 0x157402a82771cd9 0x33ec5e783730cda)))) (q (q (q (w 0xf5c15885d91daa 0x277c3898785026e 0x943f787e10fce 0x1fcc39e83250eae) (w 0x2722012c62b0d86 0x3644e2802500ee 0x844de896d017e 0x6442a80870a9a)) (q (w 0x2e9c0b782a08043 0xe9c07b8271081e 0xcc0ad807b027a 0x4ac36187f30f0a) (w 0x1534010808b0d7e 0x9600c8855010e 0x11540ba802f02c9 0x1cf404181b91d2a))) (q (q (w 0x1b0c3f8879b0fe6 0x1a8427080d0805f 0xc94328866705ae 0xb44e28b85178e) (w 0x1f84012802f1306 0x1fbc3c287c51402 0x4ac36187f30fce 0x22c35f803300f2)) (q (w 0x2154043854d0042 0xd02010c96d0032 0x60409a805b04e2 0x4e40718119020e) (w 0x156071810e804b 0x2f4c04b815700cd 0x1fc43df81fd0a26 0x16e33387ef0fc2)))))))) (q (q (q (q (q (q (q (w 0x57403782710581 0x140428b81bb105a 0x260c165869901ea 0x194a033c5cb0ac6) (w 0xcac0118deb0a1a 0xa43b487cd03f2 0x19c3b087590e0a 0x16c4d68a17015a)) (q (w 0x6cc1318697113e 0x25b442a860b0cce 0x18c43d80db137a 0x28043e287f30e7a) (w 0x2fec3f787e10fce 0x4e407280551306 0x944e289a101c6 0x6d400c80211292))) (q (q (w 0x964d086bd136a 0xfac014c11d06b9 0x26f44b6805d10f6 0x1d5c110823f1292) (w 0x77202ac0ed0fe6 0x227c02a89ad1bae 0x1c4c4a4825d0dfa 0x260c0a380ed0fe6)) (q (w 0x26840108855005a 0x156012801901b6 0x51c4e2862b029d 0x944d080db00aa) (w 0x3182012c9a1036a 0x3bcc416853b00de 0x26b46eb859b03be 0x1cf40e88ebb01ea)))) (q (q (q (w 0x1adc3f987e71392 0x260c0ec80ed037a 0x24c409b8195005a 0x25242a6803d0286) (w 0x6442a80250042 0x50c0e0893080ab 0x18ac36187e7007a 0x21544a4854d032a)) (q (w 0x16c04d807880b7 0x153402a89c50886 0x16e00c80250042 0x26b42cd816703bd) (w 0x1fac3f489bd0d52 0x2f743f787e10f7e 0x1fc43cd81890e26 0x1cf404181751c56))) (q (q (w 0x65431586c30fe6 0xf40a18931026e 0x260c0ec81150a9a 0x50c02a89c500b6) (w 0x942a68195007a 0x844a4801910aa 0x11ac04a849e8043 0x110c0e985650266)) (q (w 0xf633382b0804b 0x1f1c1b78c670c1d 0x15640287ff0e26 0x20fc01e86bd1099) (w 0x1c42486b910ae 0x8a02dc85317f6 0x1a5c34c87610392 0x1f9c500866702ae))))) (q (q (q (q (w 0x1fbc3f087f10f7e 0x4e417340238a26 0x2a402d8063846e 0x2124012884501c6) (w 0x16e00c8021000e 0x16c033c6c11079 0x8400380191092 0x1be054802080b7)) (q (w 0x1af474780f112f5 0x944c08007011e 0x1dc031893880ef 0x94071802100de) (w 0x1694023887880ef 0x1b0c3f38a010196 0xf44394047800e 0x3bf42cd88790d7a))) (q (q (w 0x28040658043008e 0x1400386c30fce 0x1af463f404786ce 0x1c4af81fe810f) (w 0x2542cc89ae812b 0x2a404386b9008e 0x11e02d80770042 0x3e42dd8ad3004d)) (q (w 0x8c5e98ecb01f6 0x2194589809701aa 0x1c4a385130b4a 0x1efc3cd8367000a) (w 0x37c03186c30fe2 0x1fbc3f0802501c6 0x24fa011c0870d86 0x8c2cc80e300c6)))) (q (q (q (w 0x16c03b80210152 0x18c0f54023808e 0x8400380470046 0x3adc759402381c6) (w 0xd7c431831903de 0x144c0f285ef0b4a 0x1fcc3c2892f000a 0x249a013c7f10f7e)) (q (w 0x1c0db80270b32 0x246a013c92f17f6 0x24840aa802700c6 0x8c10280a90d82) (w 0x38c0108019004a 0x38c08780748047 0x8ea012c0210046 0x11e003899f12be))) (q (q (w 0x21bc031c1fd15dd 0x100c0848139091e 0x2fec3f887bf008e 0x1c012806f133e) (w 0x8e011805b0042 0x9608082a1174d 0x199c1f085bd0fb9 0x201c42688330a32)) (q (w 0x18ac35e80b11752 0x214c425801f00be 0xd422181d30aca 0x215c42280c3016e) (w 0x11e35c80210032 0x3fc0c2848f10d5 0x16e4be8367080e 0x16c49c86eb0999)))))) (q (q (q (q (q (w 0x75c00586bd1712 0x1ae42cc8655005a 0x1e34405400b86ce 0x3dc00f805f0162) (w 0x168422181d30aca 0x16c047406f8f5e 0x1c4c39e8c8d00de 0x16e00386c30fe6)) (q (w 0x18ac31286bd1365 0x4bc0f8817080ef 0x1be3d7806f01ee 0x1473880bd16e9) (w 0x1af44bd408786ce 0x7f404b89fb010e 0x23c4be85a510d6 0x13b439e87bf00de))) (q (q (w 0x16c3f987e70fe2 0x2c03b80070d86 0x208c03580f280b7 0x47400f805f0162) (w 0x110c0e9856501ee 0xd601a87af0b42 0x1b0c01e86bd03ed 0xd44c089790036)) (q (w 0x2c03b805b01d2 0x8c0108019008e 0x6e36081c48017 0xd449783071029) (w 0x1dc07b86c100be 0x168422181d30aca 0x6c0d3802d0f5e 0x2e01080230016)))) (q (q (q (w 0x194428781db0899 0x2cf4503871515b2 0x1fcc3c28033064a 0x1fbc3f087e71402) (w 0x20fa00dc6670d86 0x1af44268045055a 0x34b201ac6b910ae 0x1ae442b884d04ba)) (q (w 0x214c36187e70f8a 0x19c35e862f006a 0x64011800b0042 0x13c12e8872806b) (w 0x3a545f5805d091e 0x101c10480cb030a 0x1cf423d8073000e 0x1f9c50087f30eae))) (q (q (w 0xf61b3862f0d86 0x250c247805d10c9 0xf41568367030a 0x2faa01ec47b00e6) (w 0x11ec0398e95009e 0x1b0c3f987570e7a 0x9740e580478c5e 0x3b2201ec03d136e)) (q (w 0x7bc3c18eb704be 0x1fc43df847b00e6 0x1fcc3c282090e2a 0x218a027c62f0d86) (w 0x13c3608185091e 0x1af401e8205080e 0x8c35c800b006a 0x246a02dc0190042))))) (q (q (q (q (w 0x1af401e805f8d82 0x64156805b0d72 0x840058023006a 0x16c360893280b7) (w 0x8400c86bd007a 0x8c00580350d72 0x1fc2d28b38807b 0x131c043405b8412)) (q (w 0x199c4b78031020a 0x88411f802910f2 0x1e6c3ab87e70106 0x1e1402d8df50fe2) (w 0x1f8406f805d0fe6 0x1cc31786c30fde 0x1694439402988f6 0x1cc02e80290d7a))) (q (q (w 0x1fbc3f0847b01be 0x9a014c62f0d86 0x1f8423d80df0d82 0xa431786c30fde) (w 0xc63608862804f 0x14449780410281 0x3dc07582d9078e 0x66c74a8beb0e96)) (q (w 0x169401881fd13f6 0x1c014802700be 0x1d5c39e80730106 0x37c3f887bf0fe6) (w 0x1b0c3f787e108f6 0x18c0bb40278c5e 0xf401381ff0b4a 0x1efc01080070032)))) (q (q (q (w 0x18bc01a86c30fe2 0x21c2013c0230016 0x101c0218185091e 0xd9c23d80730c5e) (w 0x24fc4b180168053 0x23dc0f340178052 0x169443889fb0f06 0xcc74a817501d6)) (q (w 0x1e1423d80730106 0x18bc36187f30e7a 0x1af44d286b9135e 0x5cc21440318b32) (w 0xf60c982370286 0x249c018893f12c6 0x26bc4d28159002e 0x78c00c85990d7a))) (q (q (w 0x1b0c3f38a01004e 0x8c005862f006a 0x5e01080070d72 0x1af443c87210199) (w 0xf5c02180290b36 0x28040f1847b00e6 0x1ae431786c30fce 0x166449f4029800e)) (q (w 0x106317814e8063 0x26ac02086bd1349 0x640148031001e 0x8c00580350042) (w 0x752007c017004e 0x84013800f0b32 0x2d4c07381b6801f 0x4c419286c10d7a))))))) (q (q (q (q (q (q (w 0x9c00b800f03fe 0xd436187f30eae 0x1c35c800b0c5e 0x21ba005c0230042) (w 0x5e02e800f8b4a 0x9e00389551092 0x3e003804f001d 0x3c20186eb0079)) (q (w 0x212401180270116 0x8403a820b000e 0x3e00c800b005a 0x2fac35d80130331) (w 0x1b741ee8209003e 0x1cf400789a300a6 0xb403a80ed0fe6 0x2c42480230d1e))) (q (q (w 0x3e00c8021000e 0x267c201832500e1 0xbfc18e4013800e 0x9e0ba82910006) (w 0x9c03688dd003d 0xa4c05d88210436 0x2cc24e823f04a6 0x21c03c8eab0c66)) (q (w 0x21bc0fe8be713f6 0x30444980130b4a 0x1cf43c289550416 0x1f9c50087f30eae) (w 0x18ac36187f10f7e 0x2124011800f133e 0x6401080070016 0x16b415b8cd88027)))) (q (q (q (w 0x49c0638b5b00c2 0x240fe882102e2 0x3dc085886f0526 0x5ec0b9823f04a6) (w 0x6c20183db078e 0x1d5c39e86bf00f2 0x1b0c3f38a010fe6 0x8c007899f0c56)) (q (w 0x84003800b1092 0x1d200dc6cd0032 0x6c0458013002e 0x212401189550416) (w 0x6401080070016 0xf4c4fd802a8027 0x375443783990756 0xc942478ad9163a))) (q (q (w 0x255420181850412 0x1b0c3f9873d0f0a 0xd9c00388490c56 0xc1cb831c802f) (w 0x1a1c590869f01de 0x1adc36d80790cca 0x7f44fd85eb0b5a 0xa24327886f003e)) (q (w 0x28c37085a502a6 0x1cf44aa820b002e 0x1f843f887bf0fe6 0x267c31586c30fde) (w 0x644248023001e 0x8400380131346 0x4c4d180fd0016 0x8ec0058021000e))))) (q (q (q (q (w 0x2122003c0210016 0x13a4077400b8142 0x4e0948848801f 0x5e0038179108d) (w 0x66004809d037d 0x137a00dc0a903d9 0x544250856101ba 0x65c00c8069026a)) (q (w 0x1af409980a7013e 0x7e2b680e30322 0x2140b1812d05cd 0x5ac09640218122) (w 0x6404e8113010a 0x860c880210012 0x25d44c8811f10d9 0x8430d80070047))) (q (q (w 0x38c0f68487003e 0x178c00d800b002e 0x5e09180208017 0x2e003800b108d) (w 0x262a00dc0071325 0x7e4ca8975008a 0x16f42b0814d1121 0x1f2c2278ad10b5a)) (q (w 0x262c1eb862504ba 0x1af42b68007132a 0x7a013c0071246 0x9c49180070d7a) (w 0x261c35c800b000e 0x2e0038847000e 0x211c00fc007019d 0x2c00f4027800e)))) (q (q (q (w 0x264a005c007108e 0xfc200fc0070152 0xf5c3618dcf1c06 0x80c2ca886c8053) (w 0xa1453681e113f2 0xfc426e8ad104ae 0x16dc31d80290c4a 0xae003899307ae)) (q (w 0x18bc1f886310051 0x264c01589751a3e 0x68c0038923000e 0xae0058007003e) (w 0x121c30d81330045 0x38c00389930042 0x43415a402182f2 0x25d42ec88d30a26))) (q (q (w 0x80c3c28a010fc2 0x1f9c3f782590c66 0x2b4401481e10fe6 0x18ac19283f10d86) (w 0x264c1b881210ede 0x26542db800707ae 0x2c01580211246 0x2c01f8007001a)) (q (w 0x22bc4ca400b804e 0x262a010c923001a 0x3fc31280238d7a 0x2eac100402990da) (w 0x1fcc22789750f0a 0x1b0c3e580470cca 0x262c312825d01a6 0x16b406088910d7a)))))) (q (q (q (q (q (w 0x7c2038987179a 0x26541eb82090042 0xae0058007001a 0x264c01580930051) (w 0x344c38995131a 0x2c0038021003e 0x8a014c0071246 0xae43680ff0c3a)) (q (w 0xbcc01d8303001d 0x52400a8bab0192 0xbc42d380b50422 0xac05280e30b2a) (w 0x2f344ba881f0b5a 0x2634104895f1676 0x22444c983d71322 0x1c00689950182))) (q (q (w 0x3c315824c801f 0x344c389951322 0xa44918209000e 0x3e003800b0042) (w 0x24ec00382ad1325 0xb9a00ac00f000e 0x264c11b813901c6 0x6740044021800e)) (q (w 0x2e4093815d1e02 0x25d40418c950b5a 0x178c2ca83b700ae 0xa6003899102d2) (w 0x344ca86a909dd 0x409f80288057 0x2e9a000c21b046e 0x31bc001870101f2)))) (q (q (q (w 0x2f9c4fd8b1d0bd6 0x261c000886d03fa 0x6c707881f0056 0x1fc439e879b0f7e) (w 0x8431586c30fe6 0x264449d80c11122 0x340028995131a 0x2c00a800f000e)) (q (w 0xd5a000c0071246 0x68c00f80038c4a 0x1c42380111276 0xa3401c8974800b) (w 0x3bc33e86bd00b2 0x1c0f686e90352 0x2624002898b037a 0x1600080071322))) (q (q (w 0x64409981a50031 0x5a005c0e302f2 0x2622007c0e302f2 0x13200ac001000e) (w 0x1ba45c584fb0a46 0x5e00a801b0232 0x12f4170830301dd 0x6637481a900b2)) (q (w 0xe00180070045 0xc00dc0070345 0xe42774003802e 0x1c0068995051a) (w 0x1400a80071326 0x1c0f940038006 0xe00180058002 0x264200bc0071275))))) (q (q (q (q (w 0x248a001c0070006 0xe001801f800e 0x275c09380d7103d 0x200438987e106de) (w 0x2e3c4ba8d15100a 0x1a3c4c5800b1d1e 0xc0bc80150ad6 0x74007800707ae)) (q (w 0x7b400a8007108e 0x34540d880548017 0x1534333861d0366 0x7cc2b4898b07ae) (w 0x40038003002a 0x3c4001400b8016 0xc3478e8f000a 0x1af4003898b0016))) (q (q (w 0x262c5c780d2800b 0xc34780070017 0x400381f3000a 0x440c540058d7a) (w 0xdaa007c007108e 0xc4c12b813b03d2 0x20409a80851122 0x31405383d710da)) (q (w 0x38c423800f02f2 0x1c4ba8133130e 0x3c0328992801f 0x1a3c003898712ea) (w 0x3e00280150006 0x14dc557817f0809 0x21b42c0881f0023 0x2b144488a050b3e)))) (q (q (q (w 0x19442383d70efe 0x67c40f4021930e 0x28142cf886d0022 0x128c01082d51122) (w 0x2c4238633145a 0x264c00e806507ae 0x18ac00a868f0002 0x144c3800f0006)) (q (w 0x261a001c00712ea 0x264a002c007000a 0x40038005031e 0x1c4c340018006) (w 0x7c000801a8007 0x264410789928003 0x2002c0e3000e 0x644004400b8d82))) (q (q (w 0x40ad80e30842 0x2440d581828013 0x1c21080090132 0x40af815b01c6) (w 0x2401288468013 0xe9c096815f0c3a 0x56c09e80f700f6 0x1afc4c58033000a)) (q (w 0x1c4c980070002 0x60c04680c6800b 0x24ec092810302be 0x4f403d80e3000e) (w 0x16002800102b6 0x28c432881db015d 0x1f845c28715167a 0x1f9c3f787851402))))))))) (q (q (q (q (w 0x188419280330fe6 0x2633380050002 0x9440d18625006d 0x1435f80071326) (w 0x3e00582070002 0x25d2008c0071329 0x18942e1801905de 0x264c12889910346)) (q (w 0x2c00986bf000e 0x14007800106ce 0x4c0198a48801f 0xc9400083670016) (w 0x3e00d8005001e 0x2c0078d47130d 0x3e00381a3000e 0x13ea001c00b0005))) (q (q (w 0x6a40008145035a 0x34ec4c482190dd2 0xcc36187f10f7e 0x1431289910006) (w 0x22440a586bf1316 0x264c0008007001e 0x2e00388470346 0x1c4c586250111)) (q (w 0x3e00280010d7e 0x207c3b082f90095 0x61c3c18b3d0826 0x21b40d486650626) (w 0x167c3748059097a 0x26344c9800f1312 0x254401789751322 0x1e1438a87e71402)))) (q (q (q (w 0x1fcc39e8e630346 0x1afc4c586250d86 0x40198003000e 0x24005c0050016) (w 0x262c0d186210d86 0x1400086bf000e 0x2e01380098016 0x1ec43618b8d0155)) (q (w 0x22444c480490c4a 0x1afc003898b1276 0x2c00280090002 0x2400e400b8006) (w 0x1c0d1800b000e 0x3e00480168017 0x2ac03e87c31311 0x3c0a1800b1322))) (q (q (w 0x1b0c3f3800d0022 0x1afc003898b0c4a 0x2e00180050002 0x2c5ba85b703e5) (w 0x262c31286c30fce 0x1400080090d7e 0xc003800d0022 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h58 h59 h60 h64 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,Z792,Z1599,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z160,Z3962,Z160,Z160⟩,Z989,Z1828,Z2841⟩,⟨⟨Z486,(R Z4035 u26 26),Z486,Z486⟩,(R u85 Z1157 85),Z2011,Z3321⟩,⟨⟨Z601,Z4110,Z601,Z601⟩,Z1423,Z2276,Z3616⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z814,Z1647,Z2654⟩,⟨⟨Z184,Z3980,Z184,Z184⟩,Z1033,Z1869,(R Z2884 u64 64)⟩,⟨⟨Z506,Z4053,Z506,Z506⟩,Z1197,Z2044,Z3378⟩,⟨⟨Z657,(R Z4131 u62 62),Z657,Z657⟩,(R u85 Z1481 85),(R u110 Z2372 110),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z908 u26 26) u50 50),(R u114 Z1750 114),Z2692⟩,⟨⟨(R Z323 u5 5),(R Z3996 u42 42),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),Z1905,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z538,Z4072,Z538,Z538⟩,Z1221,Z2061,Z3465⟩,⟨⟨(R u110 Z706 110),Z4160,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1542,Z2399,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3944 u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,Z954,Z1791,(R u114 Z2797 114)⟩,⟨⟨Z401,(R Z4017 u26 26),Z401,Z401⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z3294⟩,⟨⟨Z558,Z4091,Z558,Z558⟩,(R (R Z1338 u89 89) u122 122),(R Z2218 u105 105),Z3524⟩,⟨Z776,Z1572,Z2432,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3896,(R u1 Z11 1),(R u1 Z11 1)⟩,Z796,Z1608,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z164,Z3966,Z164,Z164⟩,Z1008,(R Z1842 u44 44),Z2854⟩,⟨⟨Z492,(R (R Z4039 u26 26) u42 42),Z492,Z492⟩,(R u85 Z1168 85),Z2020,Z3327⟩,⟨⟨Z611,(R Z4115 u42 42),Z611,Z611⟩,Z1431,(R u101 Z2317 101),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,Z820,Z1654,(R u60 Z2664 60)⟩,⟨⟨Z188,(R Z3984 u26 26),Z188,Z188⟩,Z1038,(R u37 Z1879 37),Z2904⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,Z1202,Z2048,Z3399⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1503,(R u110 Z2377 110),Z3690⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z923,(R u114 Z1755 114),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z335,Z4000,Z335,Z335⟩,(R u85 (R Z1075 u69 69) 85),(R u110 (R u101 Z1933 101) 110),(R u110 Z3204 110)⟩,⟨⟨Z543,(R Z4077 u62 62),Z543,Z543⟩,Z1225,(R u110 Z2161 110),Z3491⟩,⟨⟨Z724,(R Z4167 u62 62),Z724,Z724⟩,Z1546,Z2413,Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,Z1799,Z2812⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z3304⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,Z1358,Z2254,Z3546⟩,⟨Z780,Z1582,(R (R Z2457 u44 44) u46 46),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,(R (R Z1631 u28 28) u64 64),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z175,(R Z3970 u42 42),Z175,Z175⟩,(R Z1015 u28 28),Z1846,Z2862⟩,⟨⟨Z498,(R Z4044 u26 26),Z498,Z498⟩,Z1180,Z2026,Z3337⟩,⟨⟨Z615,(R Z4120 u42 42),Z615,Z615⟩,(R Z1442 u124 124),(R u110 Z2361 110),Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,Z825,Z1658,(R u114 Z2674 114)⟩,⟨⟨Z284,Z3988,Z284,Z284⟩,(R u21 Z1044 21),(R u101 Z1891 101),Z2909⟩,⟨⟨Z519,(R Z4063 u62 62),Z519,Z519⟩,Z1213,Z2052,Z3425⟩,⟨⟨Z674,Z4149,Z674,Z674⟩,Z1530,Z2385,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u114 Z927 114),Z1770,Z2769⟩,⟨⟨Z346,Z4007,Z346,Z346⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z547,(R Z4081 u42 42),Z547,Z547⟩,Z1229,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3508⟩,⟨Z764,Z1557,Z2418,Z3817⟩⟩,⟨⟨⟨Z150,Z3952,Z150,Z150⟩,Z972,Z1809,Z2824⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R Z3311 u124 124)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4101,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2262,Z3577⟩,⟨Z784,Z1586,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,Z1637,(R Z2643 u113 113)⟩,⟨⟨Z179,Z3975,Z179,Z179⟩,Z1026,Z1865,Z2875⟩,⟨⟨Z502,(R Z4049 u26 26),Z502,Z502⟩,Z1191,Z2031,Z3352⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,(R u21 Z1449 21),(R u110 Z2367 110),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2683⟩,⟨⟨(R Z297 u69 69),Z3992,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1061 85),(R u101 Z1896 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z528,Z4067,Z528,Z528⟩,Z1217,Z2056,Z3436⟩,⟨⟨(R Z695 u46 46),Z4154,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1538,Z2389,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3940,(R u65 Z116 65),(R u65 Z116 65)⟩,Z941,Z1775,(R u114 Z2792 114)⟩,⟨⟨Z363,(R Z4013 u62 62),Z363,Z363⟩,(R u21 Z1086 21),(R u101 Z1941 101),Z3247⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,Z1328,(R (R Z2196 u41 41) u59 59),Z3517⟩,⟨Z772,Z1562,Z2427,Z3824⟩⟩,⟨⟨⟨Z156,Z3957,Z156,Z156⟩,Z983,Z1817,Z2837⟩,⟨⟨Z460,Z4030,Z460,Z460⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R Z3316 u124 124)⟩,⟨⟨Z596,Z4105,Z596,Z596⟩,(R u123 Z1387 123),(R Z2272 u124 124),Z3602⟩,⟨Z788,Z1591,(R u114 Z2579 114),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,Z793,Z1600,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z161,Z3963,Z161,Z161⟩,Z995,Z1837,Z2842⟩,⟨⟨Z488,(R Z4036 u26 26),Z488,Z488⟩,(R u85 Z1159 85),Z2016,Z3322⟩,⟨⟨Z604,(R Z4112 u62 62),Z604,Z604⟩,Z1425,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3618⟩⟩,⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z815,Z1650,(R u60 Z2655 60)⟩,⟨⟨Z185,Z3981,Z185,Z185⟩,Z1034,Z1870,(R Z2885 u64 64)⟩,⟨⟨Z507,(R Z4054 u42 42),Z507,Z507⟩,Z1199,Z2045,Z3384⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,(R u85 Z1487 85),(R u110 Z2373 110),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z920,(R u114 Z1752 114),(R Z2698 u124 124)⟩,⟨⟨Z331,Z3997,Z331,Z331⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z539,Z4073,Z539,Z539⟩,Z1222,(R u110 Z2154 110),Z3467⟩,⟨⟨(R u110 Z713 110),Z4161,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1543,Z2401,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,Z956,Z1796,Z2803⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z3298⟩,⟨⟨Z559,Z4092,Z559,Z559⟩,(R (R Z1339 u89 89) u122 122),Z2250,Z3525⟩,⟨Z777,Z1577,Z2435,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3897,(R u1 Z16 1),(R u1 Z16 1)⟩,Z797,Z1614,Z2594⟩,⟨⟨Z172,Z3967,Z172,Z172⟩,(R Z1011 u28 28),(R Z1843 u44 44),Z2855⟩,⟨⟨Z495,(R Z4040 u26 26),Z495,Z495⟩,(R u85 Z1169 85),Z2022,Z3328⟩,⟨⟨Z612,(R Z4117 u42 42),Z612,Z612⟩,Z1432,(R u110 Z2356 110),Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z821,Z1655,(R u60 Z2665 60)⟩,⟨⟨Z190,Z3985,Z190,Z190⟩,Z1039,(R u37 (R Z1888 u5 5) 37),Z2906⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,Z1203,Z2049,Z3415⟩,⟨⟨(R Z669 u69 69),Z4137,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,(R u110 Z2379 110),Z3716⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3931,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u114 Z924 114),(R u114 Z1758 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z336,Z4003,Z336,Z336⟩,Z1076,(R u101 Z1934 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z544,Z4078,Z544,Z544⟩,Z1226,(R (R Z2167 u105 105) u122 122),Z3495⟩,⟨Z747,Z1550,Z2415,Z3792⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,Z968,Z1800,Z2813⟩,⟨⟨(R u1 Z408 1),Z4022,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1112 85),Z1983,Z3305⟩,⟨⟨Z566,Z4096,Z566,Z566⟩,(R (R Z1362 u25 25) u28 28),Z2256,Z3550⟩,⟨Z781,Z1583,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3901 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z806,(R (R Z1632 u28 28) u64 64),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z176,Z3971,Z176,Z176⟩,Z1016,Z1848,Z2865⟩,⟨⟨Z499,(R Z4045 u26 26),Z499,Z499⟩,Z1182,Z2028,Z3339⟩,⟨⟨Z616,(R (R Z4122 u42 42) u62 62),Z616,Z616⟩,(R Z1444 u124 124),(R u110 Z2362 110),Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3919,(R u65 Z62 65),(R u65 Z62 65)⟩,Z829,Z1659,(R u114 Z2676 114)⟩,⟨⟨Z287,Z3989,Z287,Z287⟩,(R u21 Z1049 21),(R u101 Z1892 101),Z2910⟩,⟨⟨Z520,Z4064,Z520,Z520⟩,Z1214,Z2053,Z3427⟩,⟨⟨Z683,Z4150,Z683,Z683⟩,Z1532,Z2386,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3936,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u114 Z929 114),Z1771,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R Z349 u69 69),Z4008,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z548,(R Z4082 u42 42),Z548,Z548⟩,Z1230,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3510⟩,⟨Z766,Z1558,Z2421,Z3820⟩⟩,⟨⟨⟨Z151,Z3954,Z151,Z151⟩,Z979,Z1812,Z2829⟩,⟨⟨(R u65 Z443 65),Z4027,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R Z3312 u124 124)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4102,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),Z2264,Z3578⟩,⟨Z785,Z1587,(R u110 Z2465 110),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3905,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,Z1639,Z2647⟩,⟨⟨Z180,Z3976,Z180,Z180⟩,Z1027,Z1866,Z2878⟩,⟨⟨Z503,Z4050,Z503,Z503⟩,Z1193,Z2033,Z3353⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,(R u21 Z1461 21),(R u110 Z2368 110),Z3658⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3923 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R u114 Z2685 114)⟩,⟨⟨(R Z298 u69 69),Z3993,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z531,(R Z4068 u42 42),Z531,Z531⟩,Z1218,Z2057,Z3437⟩,⟨⟨(R Z697 u46 46),Z4155,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1539,Z2390,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z944,Z1782,Z2793⟩,⟨⟨Z378,(R Z4014 u62 62),Z378,Z378⟩,(R u85 Z1103 85),Z1958,(R Z3261 u125 125)⟩,⟨⟨Z555,Z4086,Z555,Z555⟩,Z1331,(R u123 Z2202 123),Z3519⟩,⟨Z773,Z1563,Z2428,Z3825⟩⟩,⟨⟨⟨Z157,(R Z3959 u62 62),Z157,Z157⟩,Z984,Z1818,Z2838⟩,⟨⟨Z470,(R Z4032 u62 62),Z470,Z470⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z3317⟩,⟨⟨Z597,Z4107,Z597,Z597⟩,(R Z1388 u89 89),(R Z2273 u124 124),Z3612⟩,⟨Z789,Z1595,(R u114 Z2580 114),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,Z794,Z1601,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z162,(R Z3964 u26 26),Z162,Z162⟩,Z996,(R Z1839 u44 44),Z2850⟩,⟨⟨Z489,(R Z4037 u26 26),Z489,Z489⟩,(R u85 Z1166 85),Z2017,Z3323⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,Z1426,(R u110 (R u101 Z2304 101) 110),Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3911,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,Z1651,(R u60 Z2656 60)⟩,⟨⟨Z186,Z3982,Z186,Z186⟩,Z1036,(R u37 Z1874 37),Z2890⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,Z1200,Z2046,Z3388⟩,⟨⟨(R Z665 u69 69),Z4134,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1496 u89 89) u125 125),(R u110 Z2374 110),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z1753,Z2700⟩,⟨⟨Z333,Z3998,Z333,Z333⟩,(R u85 Z1069 85),(R u37 Z1908 37),(R u110 Z3198 110)⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,Z1223,(R u110 Z2156 110),Z3471⟩,⟨⟨(R u110 Z715 110),(R Z4163 u62 62),(R u110 Z715 110),(R u110 Z715 110)⟩,Z1544,Z2409,Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,Z959,Z1797,Z2806⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z3299⟩,⟨⟨Z560,Z4093,Z560,Z560⟩,(R Z1340 u122 122),Z2251,Z3543⟩,⟨Z778,Z1579,Z2444,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z799,(R (R Z1628 u28 28) u64 64),Z2613⟩,⟨⟨Z173,Z3968,Z173,Z173⟩,(R Z1013 u28 28),(R Z1844 u44 44),Z2858⟩,⟨⟨Z496,(R Z4041 u26 26),Z496,Z496⟩,(R u85 Z1170 85),Z2023,Z3333⟩,⟨⟨Z613,(R Z4118 u42 42),Z613,Z613⟩,Z1434,(R u110 Z2358 110),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3916 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,Z822,Z1656,Z2666⟩,⟨⟨Z191,Z3986,Z191,Z191⟩,Z1040,(R u101 Z1889 101),Z2907⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,Z1205,Z2050,Z3417⟩,⟨⟨Z671,(R Z4139 u62 62),Z671,Z671⟩,(R (R Z1525 u26 26) u62 62),Z2382,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u114 Z925 114),Z1760,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z343,Z4004,Z343,Z343⟩,(R u21 Z1077 21),(R u101 Z1935 101),Z3211⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,Z1227,Z2170,Z3501⟩,⟨Z748,Z1553,Z2416,Z3810⟩⟩,⟨⟨⟨Z141,(R Z3950 u42 42),Z141,Z141⟩,Z969,Z1801,Z2814⟩,⟨⟨(R u1 Z411 1),(R Z4023 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1128,(R u101 Z1985 101),Z3306⟩,⟨⟨Z567,(R Z4099 u62 62),Z567,Z567⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2258,Z3572⟩,⟨Z782,Z1584,(R (R Z2459 u46 46) u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,Z1634,(R Z2619 u59 59)⟩,⟨⟨Z177,Z3972,Z177,Z177⟩,Z1021,Z1854,Z2866⟩,⟨⟨Z500,(R Z4046 u26 26),Z500,Z500⟩,Z1187,Z2029,Z3341⟩,⟨⟨Z617,(R Z4123 u42 42),Z617,Z617⟩,(R Z1445 u124 124),(R u110 Z2365 110),Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,Z830,(R u37 (R u1 Z1666 1) 37),(R u114 Z2677 114)⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),Z2911⟩,⟨⟨Z521,Z4065,Z521,Z521⟩,Z1215,Z2054,Z3432⟩,⟨⟨Z692,(R Z4152 u62 62),Z692,Z692⟩,Z1533,Z2387,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3938 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,Z930,Z1773,(R u114 Z2790 114)⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1083 21),(R u110 (R u101 Z1939 101) 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,Z1231,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3512⟩,⟨Z768,Z1559,Z2424,Z3821⟩⟩,⟨⟨⟨Z152,Z3955,Z152,Z152⟩,Z981,Z1813,Z2830⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4028,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u21 Z1132 21),(R u101 Z1996 101),(R Z3313 u124 124)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4103 u42 42),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u123 Z1385 123),Z2267,Z3579⟩,⟨Z786,Z1588,(R u110 Z2475 110),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z812,Z1641,(R u60 Z2652 60)⟩,⟨⟨Z181,Z3977,Z181,Z181⟩,Z1028,Z1867,(R Z2880 u64 64)⟩,⟨⟨Z504,Z4051,Z504,Z504⟩,Z1195,Z2042,Z3359⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,(R (R Z1470 u25 25) u61 61),(R u110 Z2369 110),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z868 65) 85),Z1712,(R u114 Z2686 114)⟩,⟨⟨Z300,Z3994,Z300,Z300⟩,(R u85 Z1064 85),(R u101 Z1901 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,Z1219,Z2058,Z3439⟩,⟨⟨Z699,(R Z4158 u62 62),Z699,Z699⟩,Z1540,Z2392,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,Z945,Z1785,Z2794⟩,⟨⟨Z399,Z4015,Z399,Z399⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z3292⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,(R (R Z1336 u89 89) u122 122),(R u123 Z2204 123),Z3521⟩,⟨Z774,Z1566,Z2429,Z3826⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z985,Z1824,Z2839⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4033,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,Z1154,(R u101 Z2000 101),Z3318⟩,⟨⟨Z598,Z4108,Z598,Z598⟩,Z1421,(R Z2274 u124 124),Z3613⟩,⟨Z790,Z1596,(R u114 Z2583 114),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3895,(R u1 Z10 1),(R u1 Z10 1)⟩,Z795,Z1606,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z163,Z3965,Z163,Z163⟩,Z999,(R Z1840 u44 44),Z2852⟩,⟨⟨Z491,(R Z4038 u26 26),Z491,Z491⟩,(R u85 Z1167 85),Z2019,Z3325⟩,⟨⟨Z610,(R Z4114 u42 42),Z610,Z610⟩,Z1428,(R u110 (R u101 Z2311 101) 110),Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3912,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,Z1653,Z2657⟩,⟨⟨Z187,(R Z3983 u26 26),Z187,Z187⟩,Z1037,(R u37 Z1878 37),Z2903⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1201,Z2047,Z3394⟩,⟨⟨(R Z666 u69 69),Z4135,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1500,(R u110 Z2375 110),Z3680⟩⟩,⟨⟨⟨Z87,(R Z3929 u42 42),Z87,Z87⟩,(R u114 Z922 114),(R u114 Z1754 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u110 Z3200 110)⟩,⟨⟨Z542,Z4075,Z542,Z542⟩,Z1224,Z2158,Z3488⟩,⟨⟨Z718,Z4164,Z718,Z718⟩,Z1545,Z2411,Z3787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,Z1798,Z2811⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z3300⟩,⟨⟨Z562,Z4094,Z562,Z562⟩,Z1341,Z2253,Z3545⟩,⟨Z779,Z1580,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,(R (R Z1629 u28 28) u64 64),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z174,Z3969,Z174,Z174⟩,(R Z1014 u28 28),Z1845,Z2859⟩,⟨⟨Z497,(R Z4043 u26 26),Z497,Z497⟩,(R u85 Z1171 85),Z2025,Z3335⟩,⟨⟨Z614,(R Z4119 u42 42),Z614,Z614⟩,Z1437,(R u110 Z2359 110),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3917,(R u1 Z44 1),(R u1 Z44 1)⟩,Z823,Z1657,(R u60 Z2667 60)⟩,⟨⟨(R Z270 u5 5),Z3987,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1041,(R u101 Z1890 101),Z2908⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,Z1206,Z2051,Z3418⟩,⟨⟨Z672,Z4140,Z672,Z672⟩,Z1527,Z2383,Z3721⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R u1 Z92 1),(R u1 Z92 1)⟩,Z926,Z1765,Z2753⟩,⟨⟨Z344,Z4006,Z344,Z344⟩,(R u21 Z1078 21),(R u110 (R u101 Z1936 101) 110),Z3231⟩,⟨⟨Z546,Z4080,Z546,Z546⟩,Z1228,Z2188,Z3506⟩,⟨Z761,Z1554,Z2417,Z3816⟩⟩,⟨⟨⟨Z149,Z3951,Z149,Z149⟩,Z970,Z1808,Z2815⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z1986 101),Z3310⟩,⟨⟨(R Z586 u28 28),(R Z4100 u62 62),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2260,Z3575⟩,⟨Z783,Z1585,(R (R Z2460 u44 44) u64 64),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1635,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z178,Z3974,Z178,Z178⟩,Z1022,Z1861,Z2869⟩,⟨⟨Z501,(R (R Z4048 u26 26) u62 62),Z501,Z501⟩,Z1189,Z2030,Z3351⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,Z1447,(R u110 Z2366 110),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3921,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2679⟩,⟨⟨(R Z296 u69 69),Z3991,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,Z1216,Z2055,Z3434⟩,⟨⟨(R Z693 u46 46),Z4153,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1537,Z2388,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,Z1774,(R u114 Z2791 114)⟩,⟨⟨Z353,Z4010,Z353,Z353⟩,(R u21 Z1085 21),(R u110 (R u101 Z1940 101) 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,Z1232,(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨Z771,Z1560,Z2426,Z3823⟩⟩,⟨⟨⟨Z155,Z3956,Z155,Z155⟩,Z982,Z1814,Z2832⟩,⟨⟨Z459,Z4029,Z459,Z459⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R Z3315 u124 124)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4104,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u123 Z1386 123),(R Z2270 u124 124),Z3591⟩,⟨Z787,Z1589,Z2486,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3907 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z813,Z1646,Z2653⟩,⟨⟨Z182,(R Z3979 u62 62),Z182,Z182⟩,Z1029,Z1868,(R Z2881 u64 64)⟩,⟨⟨Z505,Z4052,Z505,Z505⟩,Z1196,Z2043,Z3372⟩,⟨⟨Z656,Z4129,Z656,Z656⟩,(R u85 Z1475 85),(R u110 Z2371 110),Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,(R (R Z1737 u42 42) u50 50),(R u114 Z2689 114)⟩,⟨⟨(R Z322 u5 5),(R Z3995 u42 42),(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1065 85),(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,Z1220,Z2059,Z3458⟩,⟨⟨Z702,(R Z4159 u62 62),Z702,Z702⟩,Z1541,Z2394,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3943,(R u65 Z125 65),(R u65 Z125 65)⟩,Z946,Z1788,(R u114 Z2796 114)⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z3293⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,(R (R Z1337 u89 89) u122 122),(R u123 Z2206 123),Z3522⟩,⟨Z775,Z1571,Z2430,Z3828⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,Z988,Z1825,Z2840⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4034 u26 26),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u85 Z1156 85),Z2009,Z3319⟩,⟨⟨Z599,Z4109,Z599,Z599⟩,Z1422,(R Z2275 u124 124),Z3614⟩,⟨Z791,Z1598,(R u114 Z2586 114),Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
