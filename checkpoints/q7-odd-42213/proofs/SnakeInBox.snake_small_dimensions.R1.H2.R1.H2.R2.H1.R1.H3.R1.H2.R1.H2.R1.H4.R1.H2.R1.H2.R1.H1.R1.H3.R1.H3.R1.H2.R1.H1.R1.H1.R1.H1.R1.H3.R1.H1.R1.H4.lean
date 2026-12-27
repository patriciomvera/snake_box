import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2598598 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 186923151433748) (lf 3227907)) (node (lf 96217938927759) (lf 4228358203) (lf 139103053717661) (lf 3178861)) (node (lf 12416393367) (lf 106115691389105) (lf 1925347) (lf 13087506460)) (node (lf 99517145063557) (lf 1794243) (lf 843831) (lf 126455112319016))) (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 15101255893) (lf 3326245)) (node (lf 12013707411) (lf 68723839311917) (lf 123710025195679) (lf 3539321)) (node (lf 121508719730843) (lf 1859779) (lf 9298240007368015970476) (lf 13087522846)) (node (lf 783718705347707014) (lf 15906480269) (lf 208915598639164) (lf 12885426230))) (node (node (node (lf 11208417415) (lf 16644923512) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 16711950489) (lf 3359031)) (node (lf 117108525670547) (lf 103915996946589) (lf 1585320401457348688) (lf 117657408552976)) (node (lf 999903581552459926) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 1335350)) (node (lf 828759099802173576) (lf 1712209) (lf 140204578824415) (lf 109964048269376))) (node (node (lf 92918464454789) (lf 34638307581975) (lf 53332555767885) (lf 3195211)) (node (lf 30238650343447) (lf 96114251522628260181950494) (lf 127008761233574) (lf 109961363914776)) (node (lf 6509764625) (lf 12101532530700077023240) (lf 1153054011597390000) (lf 16107044899)) (node (lf 12684992677) (lf 132506252353681) (lf 141304358904001) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 117661971955796) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 14832804051) (lf 3416479)) (node (lf 113811198828687) (lf 16845873339) (lf 9298167940976811344028) (lf 3342703)) (node (lf 828746454143238280) (lf 141300197695665) (lf 68727060930605) (lf 123155772080156)) (node (lf 12148121765) (lf 7315529805) (lf 17249018041) (lf 12080037940))) (node (node (node (lf 13221666949) (lf 15772418144) (lf 13221666949) (lf 13221666949)) (lf 106114751766673) (lf 15101255881) (lf 3522857)) (node (lf 14161240211) (lf 106115557187765) (lf 140202833862815) (lf 3416479)) (node (lf 990895282651873420) (lf 13758963909) (lf 140203907735783) (lf 123155906297886)) (node (lf 10920940892388331929636) (lf 7449731143) (lf 141304224653533) (lf 14227767350))) (node (node (node (lf 1122313) (lf 136355548954736) (lf 1122313) (lf 1122313)) (lf 169328347742228) (lf 1558297154291458074) (lf 3277119)) (node (lf 99516071190661) (lf 7084401006900703232156) (lf 1892579) (lf 136349106503696)) (node (lf 6509813789) (lf 127007083520135) (lf 13577312605488510992432) (lf 13422362659)) (node (lf 1417379) (lf 53331750363153) (lf 1153061709118554302) (lf 126456722931776))) (node (node (lf 110512261243017) (lf 136902151184565) (lf 68725718556749) (lf 3391829)) (node (lf 87421443301523) (lf 140200686117039) (lf 62129454243881) (lf 126454038577176)) (node (lf 303139) (lf 14027399367) (lf 1859795) (lf 16912449571)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 141304224751809) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 131955623329876) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 990909030104334484) (lf 3547567)) (node (lf 792713258540826760) (lf 12550824091) (lf 53332690034719) (lf 3482023)) (node (lf 120407060603027) (lf 1153027620231151792) (lf 16175177901) (lf 138548935098396)) (node (lf 1368103) (lf 14832771277) (lf 16980598971) (lf 109963242962996))) (node (node (node (lf 1543577607) (lf 139653010145376) (lf 1543577607) (lf 1543577607)) (lf 132504104607913) (lf 14430052505) (lf 3309867)) (node (lf 29139004497941) (lf 139100906021045) (lf 140202699579599) (lf 3383707)) (node (lf 2080595991) (lf 13758931077) (lf 140203907735727) (lf 136350046027806)) (node (lf 97318121824421) (lf 16040730831) (lf 1153060609606779068) (lf 876598))) (node (node (node (lf 40134926016521) (lf 139654620758136) (lf 40134926016521) (lf 40134926016521)) (lf 103916265447589) (lf 14967070931) (lf 3473729)) (node (lf 117110136348821) (lf 35738356244535) (lf 129757540286628) (lf 10200834072)) (node (lf 6509813777) (lf 127008023044231) (lf 141303419363565) (lf 14362001443)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 141304359002361) (lf 136352327729216))) (node (node (lf 95118293082253) (lf 106115288604825) (lf 139103053766869) (lf 3539285)) (node (lf 118207768879239) (lf 864796144299262110) (lf 66528037642281) (lf 138548666662936)) (node (lf 1466531) (lf 12175328519692063703106) (lf 1040505) (lf 98967321215016)) (node (lf 7449468967) (lf 14698602707) (lf 141303956250817) (lf 16644595832)))) (node (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 97318524493969) (lf 14967038151) (lf 3473689)) (node (lf 936845489248256136) (lf 68723839311931) (lf 53332689936415) (lf 3424633)) (node (lf 86322065875085) (lf 581699) (lf 16980484301) (lf 92369580261406)) (node (lf 96218610196615) (lf 15906480325) (lf 9372081034554964132026) (lf 12080472116))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 16711852233) (lf 3424565)) (node (lf 46732801122309) (lf 139101174472885) (lf 9371954918371161194702) (lf 98965710602256)) (node (lf 122608365592731) (lf 47834058006599) (lf 131407143362735) (lf 11275624488)) (node (lf 6789194545579406164104) (lf 13893165199) (lf 141304358985967) (lf 16912449590))) (node (node (lf 92918464454791) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3408201)) (node (lf 1237015) (lf 35738356146207) (lf 127008828350631) (lf 10200989720)) (node (lf 6509797401) (lf 40136939708425) (lf 1153054011731837104) (lf 15435874339)) (node (lf 11879686309) (lf 123709085556881) (lf 141304358969585) (lf 13423370312))) (node (node (lf 112711552966797) (lf 864792845361676440) (lf 123709890863261) (lf 3440993)) (node (lf 1253401) (lf 1581121) (lf 893035) (lf 92369446043676)) (node (lf 29139809902597) (lf 1925325) (lf 1040487) (lf 13087604776)) (node (lf 16040468655) (lf 1744981) (lf 9482770506746634698944) (lf 116561655005256))))) (node (node (node (node (node (lf 1106053) (lf 136352864600136) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 186922681532436) (lf 3252619)) (node (lf 113810124972175) (lf 12819341499) (lf 139103053652125) (lf 3342701)) (node (lf 101715094446217) (lf 141300197744817) (lf 2056427) (lf 109961632350236)) (node (lf 12148088997) (lf 1053962173398220994) (lf 712759) (lf 136350717116456))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 14430150857) (lf 3424553)) (node (lf 14161191059) (lf 68723839311901) (lf 140202833862871) (lf 3187075)) (node (lf 846763051944411276) (lf 1613893) (lf 1957999) (lf 109961766567966)) (node (lf 1035923583015338118) (lf 8707854109071898083468) (lf 1711436585126035516) (lf 548918))) (node (node (node (lf 13355901063) (lf 16913358972) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 16711753881) (lf 3408183)) (node (lf 86321931657349) (lf 139100905971885) (lf 15101305041) (lf 123154966773776)) (node (lf 999903581552459918) (lf 127007486189767) (lf 9372022478413690945710) (lf 12885426211)) (node (lf 828759099802157192) (lf 53331750412361) (lf 140204578824383) (lf 116561118134336))) (node (node (lf 110510650499205) (lf 1396149973036613654) (lf 68725987057749) (lf 3244363)) (node (lf 30238247673863) (lf 106115691405471) (lf 130857387475110) (lf 116558433779736)) (node (lf 6510092313) (lf 12101532530700077006856) (lf 2056419) (lf 16107462768)) (node (lf 11611185293) (lf 8855446076609906966728) (lf 141304358772929) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 14295916741) (lf 3449251)) (node (lf 927837190414786694) (lf 12819325107) (lf 9298167940976408625308) (lf 3408241)) (node (lf 87421711769747) (lf 869299194305118384) (lf 13429734148749316948012) (lf 126454307012636)) (node (lf 11611185285) (lf 6241755205) (lf 17181909176) (lf 105565196386356))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 16711950551) (lf 3162411)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 140202699612375) (lf 3441021)) (node (lf 8117414155484147122316) (lf 14295834821) (lf 132507192058063) (lf 126454441230366)) (node (lf 10920940888539839889416) (lf 7449862223) (lf 141304224653501) (lf 14362001462))) (node (node (node (lf 40134925950983) (lf 138554572243056) (lf 40134925950983) (lf 40134925950983)) (lf 1387141674136010772) (lf 14967087323) (lf 3350935)) (node (lf 117110136316053) (lf 9298023808194401697964) (lf 15839543492) (lf 139647641436176)) (node (lf 2080579601) (lf 127008023109831) (lf 111225344864161882050265136) (lf 13423108168)) (node (lf 1532077) (lf 62127843385361) (lf 1153061709118423230) (lf 12885778496))) (node (node (lf 7379454317793297612932) (lf 101716973658265) (lf 68725718556701) (lf 3424597)) (node (lf 118207768879251) (lf 140200686117023) (lf 66527500754985) (lf 15771828248)) (node (lf 319523) (lf 13490512009) (lf 1859763) (lf 16912769148)) (node (lf 15906218125) (lf 14430150867) (lf 141304224686305) (lf 16107044931)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 62126769446953) (lf 1761367) (lf 3211529)) (node (lf 936828446616682632) (lf 16845856923) (lf 53332690001999) (lf 3506545)) (node (lf 120409073885339) (lf 1153027620231119024) (lf 139104396091597) (lf 139648446742556)) (node (lf 30239724216359) (lf 15906513101) (lf 17114816731) (lf 117659824472116))) (node (node (node (lf 4764803079) (lf 15772467302) (lf 4764803079) (lf 4764803079)) (lf 132503030800529) (lf 16711868569) (lf 3326251)) (node (lf 46731190542357) (lf 139100906021021) (lf 122609976598687) (lf 83572547584016)) (node (lf 6375596055) (lf 14295801989) (lf 132507191861423) (lf 138549069316126)) (node (lf 101716168335525) (lf 14027448463) (lf 1139548160517701820) (lf 1925174))) (node (node (node (lf 40134926082057) (lf 139654889193596) (lf 40134926082057) (lf 40134926082057)) (lf 101716973625493) (lf 14967070875) (lf 3522881)) (node (lf 7822230220957885309074) (lf 35738356244511) (lf 15839297700) (lf 10939990040)) (node (lf 6510092319) (lf 7896134315035445444742) (lf 132507192107185) (lf 14362632278)) (node (lf 1417261) (lf 132505178595473) (lf 141304359002353) (lf 138551351017536))) (node (node (lf 112710479126669) (lf 136902151184553) (lf 121510733455517) (lf 3391835)) (node (lf 118208171532435) (lf 1144019871287689390) (lf 62129453998121) (lf 139648178307096)) (node (lf 1859747) (lf 1695949) (lf 991335) (lf 11274731560)) (node (lf 11879702695) (lf 14430134419) (lf 141303956119745) (lf 16913031292)))) (node (node (node (node (lf 9463472261) (lf 126458199326806) (lf 9463472261) (lf 9463472261)) (lf 132503030849705) (lf 14967038103) (lf 3490073)) (node (lf 936845489248239752) (lf 68723570860085) (lf 69825498701855) (lf 3449251)) (node (lf 103914386186389) (lf 1614019) (lf 16980484269) (lf 98966650126366)) (node (lf 127005338443943) (lf 13758931085) (lf 2072701) (lf 131953475846196))) (node (node (node (lf 10134610055) (lf 139653412798566) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 16711852185) (lf 3473717)) (node (lf 86321931657363) (lf 106115557073053) (lf 8265145767599913156766) (lf 9664118800)) (node (lf 105014031999119) (lf 56630151028807) (lf 140203773255855) (lf 12080021539)) (node (lf 828759099802173604) (lf 16040845519) (lf 141304358887647) (lf 17046683702))) (node (node (lf 110510650499207) (lf 828761849185206420) (lf 1810525) (lf 3424585)) (node (lf 17044108140563) (lf 34638576148511) (lf 131407143297191) (lf 105563317338136)) (node (lf 6509797393) (lf 12101532530700077023300) (lf 1085498367919390896) (lf 15436374118)) (node (lf 12685025453) (lf 132505178579089) (lf 141304358969569) (lf 14227767363))) (node (node (lf 918828892453707908) (lf 1116998273120764072) (lf 139103322218653) (lf 3490145)) (node (lf 1261021641035644936) (lf 4362592317) (lf 909419) (lf 98966515908636)) (node (lf 10773132750418740527108) (lf 1695939) (lf 1040471) (lf 116559507521576)) (node (lf 12819226791) (lf 51132995510293) (lf 9482770504547611443392) (lf 117661166649416))))) (node (node (node (node (node (lf 1204357) (lf 138551887888456) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 1531274456545656852) (lf 3326211)) (node (lf 96217938911367) (lf 12685107379) (lf 9298167940976811344076) (lf 3211631)) (node (lf 12416393365) (lf 141300197728441) (lf 1941613) (lf 116558702215196)) (node (lf 11342749829) (lf 1679437) (lf 2039929) (lf 138549740404776))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 16711868629) (lf 3457321)) (node (lf 10403111059) (lf 68723570810925) (lf 123710025162911) (lf 3219847)) (node (lf 990878240020267148) (lf 46734412161093) (lf 62129856897071) (lf 116558836432926)) (node (lf 1384489) (lf 6376005711) (lf 1711436585126035516) (lf 1597494))) (node (node (node (lf 13356032135) (lf 17046683755) (lf 13356032135) (lf 13356032135)) (lf 169328817643556) (lf 1008923978503880856) (lf 3473719)) (node (lf 99516339658901) (lf 139100905971869) (lf 17248821469) (lf 126453501706256)) (node (lf 999903581552427150) (lf 127008023060679) (lf 1974385) (lf 12886237248)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 140203773386943) (lf 117660629778496))) (node (node (lf 92919001325701) (lf 106115288703145) (lf 53332555767837) (lf 3293515)) (node (lf 30238650327059) (lf 140200686117051) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 6510092305) (lf 114912455614661) (lf 2056403) (lf 16643981347)) (node (lf 15906218149) (lf 8855378520966094717072) (lf 141304224751857) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 14832804037) (lf 3482023)) (node (lf 927837191354310790) (lf 12819325083) (lf 1826911) (lf 3441009)) (node (lf 102815008792731) (lf 9445602264933595545776) (lf 16980517101) (lf 131951865233436)) (node (lf 12148056197) (lf 7315497029) (lf 17114833147) (lf 12080144436))) (node (node (node (lf 7231862348606289805445) (lf 136354475212896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833297) (lf 15101255833) (lf 3244331)) (node (lf 1220629) (lf 139101174472891) (lf 122610245099679) (lf 3506557)) (node (lf 990895282651824268) (lf 13490495621) (lf 132507192058031) (lf 10604077086)) (node (lf 10920940892388331929608) (lf 14027448519) (lf 1153060609606910172) (lf 15033172022))) (node (node (node (lf 40133852209157) (lf 139654083887216) (lf 40133852209157) (lf 40133852209157)) (lf 101716973740197) (lf 14832853203) (lf 3408193)) (node (lf 99516339626117) (lf 9298023808194401632412) (lf 15839543460) (lf 85772107743256)) (node (lf 4362330137) (lf 118211393151111) (lf 13577312605488242360368) (lf 14227767331)) (node (lf 1532079) (lf 114912858284177) (lf 1153061708313116862) (lf 15772155968))) (node (node (lf 86321394720901) (lf 136901614280873) (lf 139103322218715) (lf 3473749)) (node (lf 87421443301511) (lf 140200551866527) (lf 57731273269289) (lf 131951596797976)) (node (lf 1351843) (lf 14027399365) (lf 1728691) (lf 17046683683)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 141304224686273) (lf 16107724912)))) (node (node (node (node (lf 873787397950718084) (lf 138552693194836) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695639569) (lf 14967038163) (lf 3375385)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 69825498701911) (lf 3539313)) (node (lf 981886983818403986) (lf 1153027620096901296) (lf 139104396091565) (lf 10603487262)) (node (lf 56628003282983) (lf 14027432077) (lf 17114816699) (lf 123157382692916))) (node (node (node (lf 9597689991) (lf 131956831289446) (lf 9597689991) (lf 9597689991)) (lf 132504104607889) (lf 15101239497) (lf 3375413)) (node (lf 46732801155093) (lf 106115557138605) (lf 140202699579551) (lf 85771570872336)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 140203773452495) (lf 139648580960286)) (node (lf 101716705222823) (lf 14966972615) (lf 1153060608667254972) (lf 16107044918))) (node (node (lf 79790579942186610048679940) (lf 103915996881045) (lf 14698569883) (lf 3547567)) (node (lf 7822230218758660702340) (lf 35738356211759) (lf 1892455) (lf 92369177608216)) (node (lf 1946361873) (lf 8486430125394151096454) (lf 141303419347121) (lf 15033172003)) (node (lf 7315267629) (lf 114912724066449) (lf 141304359002337) (lf 139650862661696))) (node (node (lf 95118293049477) (lf 136902151184537) (lf 139103053766813) (lf 3318163)) (node (lf 118208171532423) (lf 1144019871287689374) (lf 66527500509225) (lf 86871887822876)) (node (lf 1351717) (lf 1679555) (lf 991319) (lf 105564391079976)) (node (lf 12819243183) (lf 14698569875) (lf 141303419248833) (lf 17046683715)))) (node (node (node (node (lf 10000343173) (lf 15772336214) (lf 10000343173) (lf 10000343173)) (lf 106114751783057) (lf 14430036119) (lf 3522841)) (node (lf 10134659219) (lf 35738221977629) (lf 123710025195735) (lf 3473785)) (node (lf 121506572230805) (lf 1630403) (lf 15906480301) (lf 10603642910)) (node (lf 127004935774343) (lf 15906611405) (lf 208915598770268) (lf 136351522422836))) (node (node (node (lf 11208351879) (lf 16108052592) (lf 11208351879) (lf 11208351879)) (lf 12550824083) (lf 16711950537) (lf 3506485)) (node (lf 99516071190675) (lf 139101174472877) (lf 1843297) (lf 105562780467216)) (node (lf 855771350710796430) (lf 43435608825863) (lf 9372026984762366017742) (lf 12080930868)) (node (lf 792726454291169416) (lf 16040714383) (lf 141304358887615) (lf 12885450816))) (node (node (lf 92919001325703) (lf 846776247694688404) (lf 53332555817045) (lf 3457353)) (node (lf 30238247673875) (lf 34638307647519) (lf 130857387704518) (lf 10201096216)) (node (lf 6510092317) (lf 12101424440460528091144) (lf 9445818464107209818288) (lf 1335403)) (node (lf 11879686285) (lf 132506252353737) (lf 141304358969537) (lf 14228676692))) (node (node (lf 87420906365063) (lf 1116994424494424216) (lf 139103053717709) (lf 3514795)) (node (lf 10268893333) (lf 1441187619047702576) (lf 1941739) (lf 10469425180)) (node (lf 99517413531813) (lf 1794255) (lf 1040439) (lf 117659019165736)) (node (lf 11745419407) (lf 186923151433796) (lf 9482761497348356702400) (lf 123158724870216))))) (node (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 3350935)) (node (lf 113810124955783) (lf 12685107355) (lf 8265136760400524181660) (lf 3285391)) (node (lf 12416393353) (lf 141300197728433) (lf 68727060930637) (lf 117658213859356)) (node (lf 99517413499013) (lf 6241787981) (lf 25233924200) (lf 139649252048936))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 14430150809) (lf 3506473)) (node (lf 12013756563) (lf 68723570810909) (lf 140202833862863) (lf 3391869)) (node (lf 990895282651873428) (lf 46734143692805) (lf 110621361574202983892762670) (lf 117658348077086)) (node (lf 26940786647049) (lf 7449747535) (lf 139105067180253) (lf 13422362678))) (node (node (node (lf 7305658333200028598407) (lf 17047576702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 169328817643540) (lf 1117015867118911640) (lf 3506487)) (node (lf 117108525703317) (lf 139100905906333) (lf 1153045214564942032) (lf 131951059927056)) (node (lf 2080612377) (lf 118210990497927) (lf 13577312605488510992464) (lf 1597603)) (node (lf 1433773) (lf 62128917192777) (lf 1153061709118554334) (lf 123158187999296))) (node (node (lf 92919001391241) (lf 106115288703129) (lf 68725987057693) (lf 3342667)) (node (lf 30238650327047) (lf 106115691307167) (lf 62129454243913) (lf 123155503644696)) (node (lf 10625612833327407104016) (lf 13490512069) (lf 2056371) (lf 16644333688)) (node (lf 12684992653) (lf 8855446076609906933904) (lf 141304224751841) (lf 15435874371)))) (node (node (node (node (lf 1597575) (lf 15772319828) (lf 1597575) (lf 1597575)) (lf 35737416605737) (lf 14295802005) (lf 3514795)) (node (lf 114910844559503) (lf 16845889723) (lf 53332690034775) (lf 3457393)) (node (lf 120407194837147) (lf 1153027620231151800) (lf 16175177933) (lf 136349911810076)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 16980599003) (lf 13087703092))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 16711868617) (lf 3260715)) (node (lf 46732801122323) (lf 103916399665309) (lf 140202699612319) (lf 3539325)) (node (lf 1302559) (lf 14295867589) (lf 140203907735759) (lf 131951999451166)) (node (lf 10920940892388331913224) (lf 14966989007) (lf 1153060609606910140) (lf 15435874358))) (node (node (node (lf 40133852274697) (lf 138555109113976) (lf 40133852274697) (lf 40133852274697)) (lf 103915996995749) (lf 14832853147) (lf 3440961)) (node (lf 117108525670533) (lf 1564735) (lf 15168209060) (lf 86871619387416)) (node (lf 6509813785) (lf 127007486173319) (lf 13577312604388730732592) (lf 14228414548)) (node (lf 1925295) (lf 132506252353743) (lf 1148555359906676926) (lf 131954281152576))) (node (node (lf 112709673787525) (lf 136901614280857) (lf 123709890977949) (lf 3490133)) (node (lf 118208171548823) (lf 140200551768223) (lf 66528037642313) (lf 136349643374616)) (node (lf 1368227) (lf 13490495625) (lf 137454121795762) (lf 17046986878)) (node (lf 4228243495) (lf 14295916691) (lf 141304224555201) (lf 16643981379)))) (node (node (node (node (lf 1409359877) (lf 139652204838996) (lf 1409359877) (lf 1409359877)) (lf 106114751783081) (lf 14430134471) (lf 3408153)) (node (lf 936845489248256140) (lf 1548349) (lf 53332690001951) (lf 3408249)) (node (lf 981886983952621714) (lf 565315) (lf 132507057627309) (lf 10940039198)) (node (lf 30239321546759) (lf 14832738501) (lf 16846119099) (lf 126455917625396))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497320616) (lf 16711950549) (lf 3391797)) (node (lf 46732801187861) (lf 106115557138589) (lf 140202699514015) (lf 86871082516496)) (node (lf 105014032031887) (lf 1630279) (lf 140203773452463) (lf 11274616867)) (node (lf 101716168335497) (lf 16040714439) (lf 2089087) (lf 16643981366))) (node (node (lf 84122371432583) (lf 846777897163571364) (lf 16846119067) (lf 3342663)) (node (lf 7822230220957885309060) (lf 35738356211743) (lf 131407143526599) (lf 98966247473176)) (node (lf 4362313753) (lf 1646665) (lf 1153054011731837136) (lf 15033720928)) (node (lf 7315234853) (lf 132506252353741) (lf 141304359002305) (lf 13422362691))) (node (node (lf 112710479093893) (lf 136901614182553) (lf 139103322218701) (lf 3408225)) (node (lf 711652314142883974) (lf 1144019871287591070) (lf 13282196226605860044840) (lf 10940022812)) (node (lf 29140078370853) (lf 1794253) (lf 991287) (lf 11274838056)) (node (lf 11879702671) (lf 8043744303020015894674) (lf 9482770506747171700960) (lf 17047249022)))) (node (node (node (node (lf 11074084997) (lf 131955757547606) (lf 11074084997) (lf 11074084997)) (lf 132504104607919) (lf 999917328870719638) (lf 3293473)) (node (lf 10403094675) (lf 68723839311925) (lf 140202833862875) (lf 3506553)) (node (lf 103914386186381) (lf 1728707) (lf 139104127393965) (lf 105563719991326)) (node (lf 127005338427527) (lf 14832738445) (lf 208915598770236) (lf 139650057355316))) (node (node (node (lf 13355835527) (lf 16643981419) (lf 13355835527) (lf 13355835527)) (lf 837768498751226002) (lf 15101141145) (lf 3522869)) (node (lf 99516339626131) (lf 139101174472861) (lf 6510338141) (lf 116557896908816)) (node (lf 999886538786652302) (lf 47833655336967) (lf 8855513644349823500462) (lf 442403)) (node (lf 828755251310133384) (lf 8781650092566125265038) (lf 141304358756543) (lf 13087801408))) (node (node (lf 84122371432581) (lf 846777897163456660) (lf 68725718605909) (lf 3490121)) (node (lf 17044108140551) (lf 96114251527134608856891438) (lf 130857387704486) (lf 13087473688)) (node (lf 4362280977) (lf 12101532526851584983048) (lf 1153054011731607728) (lf 1925283)) (node (lf 15906250925) (lf 132505178546321) (lf 141304358904033) (lf 14362001475))) (node (node (lf 113809185431687) (lf 1116998273120665752) (lf 121510330736797) (lf 3342697)) (node (lf 10268893321) (lf 106115691421881) (lf 1958123) (lf 105563585773596)) (node (lf 11611218085) (lf 1925327) (lf 843863) (lf 123156577386536)) (node (lf 16040452263) (lf 1531274456545656852) (lf 3195139) (lf 126457259802696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3340c382c104bd 0x3340c0825e90ab 0x7840f1812290af 0xb9417481d090b3) (w 0x217605a824690b7 0x1a9a320c6b10c81 0x167433b86b18d52 0x2186102808a90bf)) (q (w 0x16b2431c5650b8d 0x219e2c788658a1a 0x4940968287022d 0x21ae2c685ac90d3) (w 0x21b605e80c90029 0x21be08580bf0245 0x21c607480ed0029 0x1674439c6b10d15))) (q (q (w 0x2c412348758a8e 0x1f4413b877490ef 0x21ee2e8886a90f3 0x21f617182e703a1) (w 0x21fe22184410ff9 0x21fc416843f1005 0x1b8421e86e6887f 0x16c221fc43f0dde)) (q (w 0x193243fc58d0bae 0x9d443c48818d52 0x17742e887d29107 0x214c2f487d4910b) (w 0x1a943304887910a 0x220c13887828cc3 0x16342d8487990f2 0x222615c887e9107)))) (q (q (q (w 0x18e2445c5050a95 0xbac2e5488d8d36 0x175c3e8488f896a 0x2246443884f10a2) (w 0x19a2449c5290b91 0x9c43b948958d52 0x138244bc6d90f42 0x19f433d4899868a)) (q (w 0x220644086368cf7 0x1bba44dc6370491 0x21e436a86db04e6 0x227e34d866a913b) (w 0x16ba356c6ad0b41 0x67402348a18b1a 0x229611181d09147 0x1992453c50d0b69))) (q (q (w 0x7141b886310cea 0x22a611d82588ccb 0x18ca455c3470029 0x512319c1c50c0e) (w 0xb142d848ad85d6 0x22c62bd8850915f 0x1dca459c59103a1 0x18da45ac78904d6)) (q (w 0x1fc400a48b78d52 0x19f431e47f18ece 0x92445dc66f1173 0x110c41048bd8806) (w 0x10cc3fd48bf8862 0x19ba460c8bf1006 0x17442c548c38cfa 0x231e136858a918b))))) (q (q (q (q (w 0x70a455c31d1155 0x5bc0df48c98462 0x1a6c34c48cb82da 0x23362c784588d33) (w 0xe0a467c50d0ab1 0x18c40e248d188ea 0x22be23d88ae8c63 0x4461fa811108b1)) (q (w 0x52456c4a91159 0x3ac38bc7170e42 0x1c9a390c0ef01e2 0x1c843a987e110e2) (w 0x234e15f83148e43 0x91c46ac88d0d55 0x119c15388d78b42 0x23542d048d98162))) (q (q (w 0x91a46dc24b11ab 0x15f441248819102 0x237e28284cc91bb 0xe4c26548e182ea) (w 0x23961f188e3871e 0x239e36c826f0f11 0x23860d488e10a9d 0x23a60fd81f30615)) (q (w 0x23ae06180bb0029 0x23b63e185dd102d 0x12e2477c3990a41 0x51409e83b508a6) (w 0xcae19584ce91e3 0x1bca479c5970add 0x15ec37948f58afa 0x23e62c186d891ef)))) (q (q (q (w 0xf1c10984f311c1 0x23ee0a986ce91c3 0x1a1247ec8f90dc9 0x1b62330c3710cc2) (w 0x2382342c6f30afa 0x182c30686230d1e 0x196a306c64f0ca2 0x16342e346518d36)) (q (w 0x141419184ca91c3 0x24062ce835b11ff 0x132c26781e50a41 0x77c0f281c29207) (w 0xb0c0e849058a42 0x188e34d8622920f 0xac448349098d1a 0x241e282859e8563))) (q (q (w 0x173a42fc85f0981 0x1a9c2d0490b8ace 0x109447e490d8c12 0x2540b286b2921f) (w 0xac266852103be 0x240c19a80250042 0x1aa432c49118dd6 0x244436d49138cd2)) (q (w 0x15ec37985dd0bb2 0x23da488c357063a 0xee41d689110ba2 0xc74209835306e6) (w 0xd5c48784d9008a 0x24462e8868491ef 0x2456087847508b1 0x133248bc5190995)))))) (q (q (q (q (q (w 0x16442b749198a32 0x62412b491b847a 0xacc16381d0923b 0x234624188d08567) (w 0x5428f80290745 0x43404f838303a2 0xacc0968129021e 0x163c088491f91a2)) (q (w 0x1cc0368383002a 0x7b248fc8d1123e 0x27c0e88015004e 0x16cc09681290b22) (w 0xf8c1c98395011e 0x22c04682b3123e 0x23e468816f03fa 0x51409f828d05e5))) (q (q (w 0x1816303860485e7 0x133c0ef855511dd 0x9b40c184cd0386 0x8fc2c9856e8c0f) (w 0x148413981cb0bf2 0x176447a48ef920a 0xcd400288ee923f 0x181c1c1890307e2)) (q (w 0xa2418585f891df 0x8f42b78595051e 0x614144c015082e 0x74426781b30362) (w 0xc74477851d0732 0x2486022816f097a 0x5fc0c2828903a1 0x1334144c1b30362)))) (q (q (q (w 0x12f418e891f1242 0x1b64375804502de 0x237c2ce492386ae 0x182433483fc91bf) (w 0x1241ae8659124b 0x1bc423183371246 0x247c14449238dc6 0xc744918323099e)) (q (w 0x1bac022816f097a 0x247c37642898db2 0x66c36c8289078e 0x243c372834b09b2) (w 0x247e0b781a08513 0x17643424923808a 0xe4400e812c924f 0x21bc0488097002a))) (q (q (w 0x1b3435986cf00e6 0xa8c0b281530dae 0x21be17e8297053e 0x1824024865906c1) (w 0x168403986a70122 0x57417d86b30d9a 0x164c1c1886f02ca 0x84c2fc860d0b9e)) (q (w 0x12f419b831d05f2 0x13cc1e386f10dd6 0x177447a460d8dda 0x7cc36c860d0db6) (w 0x6440b781fd03f6 0xd2c26c84db008a 0x1b8c37884630dca 0xa2436a8927121e))))) (q (q (q (q (w 0x5bc0d088f71222 0x23dc4888289008a 0x1b841a288fc8c1b 0x22a2306c60d10df) (w 0x13cc48048a9817e 0xcdc37882890daa 0xd5c1a9841309b2 0x1a9c02283b5063a)) (q (w 0x182c32d86770c12 0x1bb41e384c10cf2 0x2444306848d124e 0x2444378428990de) (w 0x243c371828908c6 0x18362c7856e8513 0x19e623280b70801 0x16441c1851f03a1))) (q (q (w 0xacc2da85b10b1e 0xc8c267486f91a2 0x92247ac3fd11a3 0x182431b84cf02ea) (w 0x182c33588f48c6f 0xa7c2d088f58d56 0x9b40d9889d0dae 0x118c26c8585034a)) (q (w 0xa242c5890f0dc6 0x24062c186e491ef 0x6840fd85cd0832 0x23dc022816f0db2) (w 0x23de14484db0d0a 0x16342e3841911f9 0x23f447b86f091fb 0xa2626d82890d0a)))) (q (q (q (w 0x1e24342c5830f25 0x182c355859c91ef 0x243e20088fd8cd6 0x118c26589118a0a) (w 0xc42494c0b5124f 0x9a447b492b852e 0x58404c86bc925b 0x24c62c187a0925f)) (q (w 0x24d60b189338f8a 0x11141b38929125a 0x136425e858b0832 0x1f3a494c3f90512) (w 0x2d4200492d82c6 0x1aac305866b126f 0x24ee0b1878a9273 0x6cc23188df1272))) (q (q (w 0x162c0d0826d04e6 0x5bc49485cd03f6 0xa2426c84db008a 0x157c0ef85569253) (w 0x68413982f09273 0x171c2e6859503f6 0x162c21c8353076a 0x1140b7831d1012)) (q (w 0x24fe20c85cc927b 0x1f0a4a0c4190b8d 0x9cc212894382c6 0x162c49f81fb0342) (w 0x1f124a2c04502de 0x1734175894782c6 0x24f421c8353076a 0x11418e89451012))))))) (q (q (q (q (q (q (w 0x25162c18788927b 0x6d40db8163125d 0x17340fd82eb0342 0xd4c1dc83ad076a) (w 0x104c022816f063a 0x1ea2497c58b127a 0x252e21c89498b06 0x24be26d893d125e)) (q (w 0x17241da85930975 0x114425d494d8b9a 0xa2c2e3856f076a 0x68413982f1051e) (w 0x24bc2c5894d03f6 0x5bc25e893d0826 0x114626c84db008a 0x12ee0f981b50341))) (q (q (w 0x1146144892908a1 0x1eaa494c59503a1 0x24f6412892f8afa 0x15ec4a6c5830f75) (w 0x25462be87b4929f 0x197a4a9c5090b3d 0xd8431389558cfa 0x84c27983c7035a)) (q (w 0x25664a7893c92af 0x18724adc57d0f51 0x256c40b461d8c22 0x11444ac842512bb) (w 0xc4c15d887c92bf 0x2cc37d4961862a 0x25962be879e92c7 0x227c35549678f12)))) (q (q (q (w 0xc8c2ce83ff12d3 0x25ae26684cf0a0a 0x25b605a846309b2 0x25be14f88d510b9) (w 0x6cc463896d12cd 0x180400049678b16 0x5d44b546018c06 0x25b614f88d68c07)) (q (w 0x23fc203497188c6 0x183c355866f0b3a 0x92431c863d0c16 0xd72203c0b50c06) (w 0x101a301c3ff1226 0x101e144846309b2 0x7ec0d0460f92be 0x7ec0f9831091ff))) (q (q (w 0x25d62be877292e7 0x542cc84570155 0x934129818d0ade 0x1e224bbc1cf039a) (w 0x5bc0d089770afa 0x13344bcc58b0b36 0x16724bdc59d0a0a 0x25dc46f497d8a0a)) (q (w 0x1a9c4bd879f0342 0x237e231859b02de 0x1f524bbc3c10abd 0x1e7c134897b82c6) (w 0xd744bb852092ff 0x133426783230732 0x25e40e381cf03e6 0x5bc19b831d0342))))) (q (q (q (q (w 0x5020e7c59b008a 0x73c4bf4977821a 0x237c304865900a6 0xfe42228417083a) (w 0x259c3078357097a 0x1364228895f0512 0x73e18e804509b6 0x259c0e789750f0d)) (q (w 0x162c144845112be 0x237e14b85a0839f 0x1e441a2857b0f25 0x259e2c1882492bf) (w 0x201c1a289798f76 0x26062be87a692ff 0x257c1348935068a 0x183c0e7858b12fe))) (q (q (w 0xff20e7c28908a2 0x1146355860b0cd6 0xa22307c3f111e5 0xe342ce493582c6) (w 0x18a63088628871b 0x215c4afc23b0029 0x66c0e8485784b2 0xf1c279836092ff)) (q (w 0x4a24c2c0531307 0x24dc3c44987821a 0x262e05a82489313 0x182c335857d1311) (w 0x132c282859d0d56 0x184431f466b88c6 0x1dcc117809a8c23 0x14c1c7839b0d76)))) (q (q (q (w 0x180c19a81610092 0x1ed44b583c70056 0x1e243d385f1016a 0x19ac191857d0f42) (w 0x118c1fc8337063a 0x19ae1e386028c7f 0x18fe1a284d90c7d 0x1aac30586391315)) (q (w 0xa2231cc5050b3a 0x18fe49a81cf0c7e 0x1aac2d0829711d1 0x9640c6895e91d3) (w 0x260c3da495f84be 0x17c419b80530afa 0x23a4305865b12ea 0x5bc0d0826908c6))) (q (q (w 0xe6419a460b808a 0x181c26684cf0042 0x7340d048e98306 0x8ec1bb856f0b32) (w 0xac00a833507e6 0x5bc18e84cb099a 0x7cc04a4975808a 0x182c0d086bd03fa)) (q (w 0xf041e48021004a 0xc8c1cc835d066a 0x1140b78337063a 0x196402981a507f2) (w 0x14142ce86a70c12 0x15f43d0460b88c6 0xddc48185f11313 0x5bc0d081cd0b32)))))) (q (q (q (q (q (w 0x8ec2b785b70b36 0x133c0c6801507e6 0x182c3ba498d82de 0x71c29085f10f82) (w 0x23a44c683990342 0x1140b7831d09fa 0xd141fc828909b2 0x18fc49a81cf0b36)) (q (w 0xcd41bc89748c17 0x132c266802b0306 0xc742db863f0c16 0x166c1a283f909b2) (w 0x18fe0b086bc8c17 0x7f40f9809502c6 0x16542ee81d1131b 0xe3c1cd856f12ea))) (q (q (w 0x1ac1f9823b06f2 0x60c0c48015066a 0xc7426584cd0056 0x26321bcc04502de) (w 0x14840e883a10726 0x5bc2ee85d90b2a 0x17c44bd497589fa 0x1e1c0298983109a)) (q (w 0x182432c8975100e 0x8ec2b7859d0d4e 0x63400a806b07e6 0x5bc19b831d0312) (w 0x1a9e282859b008a 0x14842f885d912f5 0x133c1cc81a1038e 0xde427e88e90d4e)))) (q (q (q (w 0x166c022816f063a 0x1964191863686f3 0x17c442689830cd6 0x14c05a89710faa) (w 0x118c40387870f3e 0x1a9e05a889a8cd7 0x14c3c589570f35 0x226e0ba88d08f37)) (q (w 0x2d433486a707fe 0x19644c1892c8d4f 0x14c3cd86a70c12 0x25bc3b846a788c6) (w 0x25bc3e047718eea 0x1dc435387910f37 0x118c33585dd0bb2 0x180c02489208cd7))) (q (q (w 0xcdc26684cf0646 0x8f42b746a787f2 0x7441f987718b2a 0x1e460c2817f002a) (w 0x17e43e783c70d4e 0x1140b784bd063a 0x17643ea48d18f9a 0x2d43cd896f11a2)) (q (w 0x10023cdc4630b36 0xff2304c6090cd2 0x1e6c49d46698646 0x1e6e19b81910cd6) (w 0x8f42b7828f0615 0x5fc14b801503a2 0x1a9c46b81850362 0x213405a83c7082e))))) (q (q (q (q (w 0x9cc42388070f3e 0x66c3cd85dd0be2 0xc7430583790cd6 0x1140c8816f066e) (w 0xd141fc828909b2 0x73c231859b0696 0xde631681c48363 0x742305c66306e1)) (q (w 0xabc0e8462d8552 0x9b442b86638582 0x1a3e348868e8cd7 0x1a9e2e885d91095) (w 0x1a9c42985e51099 0x1e6e2c689408d4f 0x1c4c43782bf12e5 0x5bc0b181590faa))) (q (q (w 0x43c22c4857908e 0x255a437c593095e 0x147426648d180a6 0x6cc1c181d11243) (w 0x171c0d085930b2a 0x162c49f841903f6 0x24b6022816f063a 0xe6419a802111dd)) (q (w 0x742477c4cd099e 0x6140bf80150ee2 0x1e140cd841711de 0x221c35385d911a2) (w 0x20144218853125a 0x5bc25e8337063a 0x136426d80450322 0x221a3b8c34b068a)))) (q (q (q (w 0xac19a478582c6 0x1e143cd88569087 0xfe426d831d0ee2 0x7c03547718696) (w 0x162c0da88ce8f0b 0x6c43b889510bca 0x162a42bc4db0512 0x25062f4893b84e6)) (q (w 0xbca4b8c5e512a1 0x1f3437f871f011e 0x12f40b18159029e 0x1976348865c811f) (w 0x8fa4b1c0b512c5 0x15f43d940a7814e 0x106420e808e92eb 0x66c4a088570a8a))) (q (q (w 0xd2c1a28045063a 0xa240d887710b6e 0x215e036812c811f 0x25ee3d088d10ee5) (w 0x25ea4c6c51b0b65 0x1dc40c883370afa 0x25ee04782890362 0x25cc0a282bf0de9)) (q (w 0x7f40fd8159029e 0x17a420c841d0342 0xa24022816f12f6 0x146c2664973811e) (w 0x6c44c0877092f7 0x25ce4b983450512 0x162a4c7c3230805 0x56437f497192e2)))))))) (q (q (q (q (q (q (q (w 0x233c4a8499182c6 0x6840f984db0b12 0x25cc4b8804502de 0xa240d88771011e) (w 0x233e44a8616811f 0x1ee2474c8e90341 0x5023b8c7710afa 0x23c3b849518216)) (q (w 0x1ee2047c2890362 0x1dc641181b18b06 0x1a443124971811e 0x1a462bd88868c4b) (w 0x15ec3d085dd0f75 0x24a24b9c583110f 0x233c20049298a06 0x25342ee89309327))) (q (q (w 0x262a4cac57b02c6 0xd9c493499782d2 0xfe426c84bd088a 0x682493c08f12e2) (w 0x1b02335c16f0cd6 0x8c04a899982c2 0x96412f823b002a 0x266e0f981fd02de)) (q (w 0xdac4cd82b7128d 0x12f418e844506d2 0x19a42654369808a 0xda4134894686d7) (w 0x2b405987070cd6 0x20742038793124e 0xa24022831d132a 0x25c40e7808f07f2)))) (q (q (q (w 0x101e2bd892e86d3 0x19a61b485d1129d 0x24f2335c57b0f75 0xda404786690ba2) (w 0x249e2c685c88cd3 0x1bf225dc16f0975 0x15ec3d5492f88ca 0x250447f8926927b)) (q (w 0x5bc2c187c5104a 0x1eec0fd892691ff 0x1e840b789410342 0x136c49e88ff91fe) (w 0x24d447f857d008a 0x11404783690cd2 0x10e41a9408f89b6 0x19a618e880906d3))) (q (q (w 0x253a47fc5830f69 0xc741a983b511c2 0x136c022894b0826 0x10e4404494b811e) (w 0x15f440b4971868a 0x1ea4222879b132b 0x252c4b884db097a 0x238446e479b811e)) (q (w 0x109433487ab076a 0x252c26d80450f36 0x17444ae4669811e 0x101a3cdc08f0cd2) (w 0x20924a5c79b084a 0x1eec4b8c583084a 0x19a44a585d10f36 0x1e6e2bd87868cd3))))) (q (q (q (q (w 0x133a4a5c18d0029 0x58c3d0499b8666 0x20442ec895c933b 0x267e2c1880892bb) (w 0x23b24d0c5d91329 0x23c4a449a38afa 0x23444ad88ec934b 0x6444ae87f9066e)) (q (w 0x19a440a81cf0512 0x23c4d28809068a 0x15bc494899491a3 0x540e88417047a) (w 0xc74477818502fe 0x203c022816f097a 0x1dec0cd87a91342 0x20241a2834b11a2))) (q (q (w 0x136440a81cf134a 0x1094047c669011e 0x23b6085812691a3 0x2576022831d06d1) (w 0x25a468c8d1080d 0x10944ae49a180e2 0x1eec2ee899c92bb 0x91a144c8d10512)) (q (w 0x160c41148b99172 0x160c21287c4934b 0x24d6144808f126a 0x23c4ae834b12cd) (w 0x234414489350bba 0x234611680968513 0x74449ac2ed0b9d 0x73c3b8495d9252)))) (q (q (q (w 0x73e334834b0512 0x73c18e842506d1 0x24a047c045011e 0x1444ab41cf80be) (w 0x2441ca83e28513 0x10cc04743698132 0x157a203c4070cd3 0x17444bc49a78bca)) (q (w 0x213414486ca9353 0x41c3c389a70132 0x9d425d88070faa 0x26a42c588e104ee) (w 0xed41d683b9080e 0xcdc0c8866906a6 0x23c26d8045063a 0x26a60878126934f))) (q (q (w 0x269e0478443134d 0x269e4d386690ee1 0x26ae3dc84331349 0x26b615380b711ad) (w 0x15ba4d7c44306a5 0x26ba4d8c2930522 0x22e433749b3876a 0x101c21989788cdf)) (q (w 0x24c245cc08f080f 0x25e645c85dd02a6 0x17744bc81530f89 0x161446049799172) (w 0x73e03681ce936b 0xeb41dc8903066a 0x26d41ab835306e6 0x5740b287070d82)))))) (q (q (q (q (q (w 0x11418e881d0f8a 0xb2a4dac3f90b36 0x4940ed8287850e 0x132a165c097025a) (w 0xcd416580710a42 0x166c0b788eb039e 0xfe42ee85d90482 0x255c37c42cb86ae)) (q (w 0x2572475c04900ce 0x26404981f303ba 0x64416586f511d6 0x24d2165c15d02de) (w 0x160c35d48eb8b2a 0xee424282cb126b 0xdcc1be83b5075a 0xcdc1ab835306fe))) (q (q (w 0x166c25e8045063a 0x17642ee89b507f2 0x7f404542cb82ca 0x24d60b289348117) (w 0x4fa4aec443011d 0x73c00a88710216 0x73e1da83ad0772 0x25741a987230e06)) (q (w 0xc740b782cb126a 0x25e44da84db008a 0x23c45c85d90bba 0xb2e0ae89a709b2) (w 0x1b1c4d7831d039d 0x594165870d0e5e 0x11418e816f02ba 0x25e445c85d9011e)))) (q (q (q (w 0x269c49889b4839f 0x17740e784d9011e 0x24ca0e7c8b90bb2 0x1ea2165c8b90bba) (w 0x73c2c1808f0876 0x1b1c21d88088d8f 0x20220e7c1cf011e 0x10cc0e746c79292)) (q (w 0x9bc34241cf811e 0x73c04780f911ce 0x19a447b48718cd2 0xad431641cf839e) (w 0x22e60c6825a8c5b 0x262165c6690595 0xa244ab86bf0092 0x15f440b85d91022))) (q (q (w 0x7cc0cd877b0f52 0x136447442898322 0xeb41dc87f90512 0xdfc19b89a70b36) (w 0x19a418e844306a6 0x10ec0b781cf008a 0x257a144c2cb011e 0x23d42d248e782de)) (q (w 0x173c2fc855b0a0a 0xbe42cd8567049e 0x252c12d424f852e 0x17644ac48f590da) (w 0x23d400283351206 0x13640f981fb049e 0x239c14484630876 0xdcc1da83ad0596))))) (q (q (q (q (w 0x19a4221835306fe 0x73c047816f10da 0x136c25e859b10e2 0x23a44d3831d008a) (w 0x73c221835306fe 0xc740b786690876 0x166c04784d9008a 0x9dc2c541cf934e)) (q (w 0x5bc144c1a1049f 0xb2e0e7808f008a 0x17321bfc8430999 0x19a618e893f1366) (w 0x73c16581fb080e 0x23e26d8045011e 0xa220e7c4411061 0x5bc0e7866903f6))) (q (q (w 0x160c40c41cf808a 0x10f4165c7ad0513 0x24fc2e683b506a6 0xc740b781a103f6) (w 0x25bc35c4407808a 0x131c04c845b0d7e 0x116c263466982be 0x20243c9896f1087)) (q (w 0x1b62436c5830dca 0xee4499886d0cd2 0x10f41a983b5075a 0x1dc418e82cb086e) (w 0xd4a334c0450b1a 0x19a42e383b5087a 0x101c4638273036e 0xc7426d808f0976)))) (q (q (q (w 0x6de04782cb008a 0x128c394814d0f8d 0x140c4964669896a 0x1b9a334c6690b8e) (w 0xd2c334886d8856 0x13642038273036e 0x6de2c5808f09b6 0x20c43dd842b12cd)) (q (w 0x23c0e781b7080f 0xe6426641b789b6 0x101a334c4cf039f 0x11442d24407811e) (w 0x21c648481ac88a3 0xdcc481852106fd 0x10cc21d844306a6 0x71c4148045063a))) (q (q (w 0x1364022816f0342 0x23c2ec81a50ba2 0xdfe0db84070bb6 0x252473c1450e51) (w 0xb2a3c2c7850742 0x23c0db84070bb6 0x133c3c284ca8597 0xf041e586c31206)) (q (w 0x197c1af83610646 0x13cc0d686270cfa 0xb2c1a287fd00a6 0x84c41484d9066e) (w 0x7f40f9837f0dce 0x17442ee87c70342 0x6940c885d91056 0x101c2ed804502de))))))) (q (q (q (q (q (q (w 0x1eb20d0c08f036e 0x11ac4d6437f8b06 0x17643c888ee8cbf 0x10942ed85d11052) (w 0x1364022831d02de 0xd2c0d0877f0336 0x101c2ed82cb068a 0x16820d0c08f036e)) (q (w 0x11ac0dbc40112d2 0x157c1c985588597 0x13660fe808c880f 0x1e161a583430889) (w 0x18b23c8c0530359 0x23a6189830f043a 0x1002477c0b30df9 0x8a442d48f588d6))) (q (q (w 0x95a47bc30f062a 0x77c2d7856703b2 0x24b604080989213 0x4b2499c4c909c1) (w 0x14dc0e8493580e2 0x25264898362927f 0x252e15582bb03a1 0x15024abc4a90b95)) (q (w 0x1a6c3464959876e 0x257610f83128d37 0x21f22d1c9690b45 0x257e18783150456) (w 0x148c4b3c33709c9 0x101645d840492d3 0x196a4bcc0c504bd 0xd8c2a7865b8d36)))) (q (q (q (w 0xc4a34dc0510796 0x18b443e89a783e6 0x8a443e49ad856a 0x81a4d7c30f062a) (w 0x26b443e821d0102 0x26b64d782b50c5a 0xa524d9c5f30b15 0x13ac3ff4295821a)) (q (w 0x141426849b589ea 0x26e628685ae936f 0x2b406288f50e1d 0x26f601c84e09377) (w 0x21ce2ce88730a9d 0x172247ec8fd07f9 0x15ac12b49bf8ac6 0x270e1e583629383))) (q (q (w 0x17224e2c56b04b5 0x181400049c783f2 0x272602883628c0b 0x272e42682150d95) (w 0x173a4e6c0810289 0x195432949cf8a46 0x19561f0809a8ca7 0x8da4e8c0230259)) (q (w 0x20c1df49d383b2 0x275e49485c893ab 0x276635f82151021 0x276e01b803d0121) (w 0x7424eec1f91251 0x23d24efc2bd055a 0x132426e49e1816e 0x22c62ba88b093c7))))) (q (q (q (q (w 0x27963dc82a30df9 0x17342e585311251 0x13d4278880093cf 0xad4115831493d3) (w 0x27b62b184d093d7 0x24a40e882ed0b95 0x21861de886093df 0x22a26cc03d09b1)) (q (w 0x5c411f403d807a 0x8fe28185988117 0x14f2281c4ff0a85 0x13fc29f453d89fe) (w 0xd5618e83548a7f 0xfda1a9c31d06a5 0xc6c19a43f7863e 0x68e0b781a2866b))) (q (q (w 0x14822a0c4ff0a81 0x5b40c7452189fa 0x29e14880a6831f 0x142a148c4ff12b1) (w 0xc641a0450b89f2 0x149e27d85268683 0x24220bdc16902f5 0x13f448245438586)) (q (w 0x166610a869a89fb 0x712000c5ff0001 0x18bc0e245ff8c56 0xdc63338370838b) (w 0x112635486730891 0x17fa30dc67d0c35 0x1a9400045ff8d46 0x71634381c48003)))) (q (q (q (w 0x188230fc6750c3d 0xdec00a46218c96 0xc7e18f801486f7 0x5218dc31b0029) (w 0xc8400a431d863a 0xdd61ba80148643 0x521c0c3810029 0x1f6400a462b8ef2)) (q (w 0x192e3ee80148c5f 0x52333c7bf0029 0x1fdc00a46738fe6 0x19f63f680148ceb) (w 0x52343c7e10029 0x1fa400a469b8f4a 0x1a9636f80148d47 0x52354c7e50029))) (q (q (w 0x1c0400a46df8f1e 0x4e0098382802b 0xe0a380c7470705 0x3c1c140098012) (w 0xe0e3af8700801f 0xc82053c171014d 0x1ce4315432182e6 0x18be3a5862e8c57)) (q (w 0x199a325c74f0c95 0x1dac33946678e8a 0x19d63b786748ce7 0x1a1a33ec7630cf9) (w 0x1d0434d46878ea6 0x1a8e3ad86a28d37 0x1aa2352c6d30d49 0x1cf436f46a98eae)))))) (q (q (q (q (q (w 0x5637b80148dbf 0x1fc22ccc4f30b31 0x2104004800f0026 0x8e428882cc8def) (w 0x271412f825b099a 0xf5c2ab47018306 0x8ec12d47478a1e 0x14a42ac475f8306)) (q (w 0x14440cd89288ef3 0x14a43bc85c909be 0x76c4ee478f8992 0xc4c18785cb0b9a) (w 0xc4a3d2c4b505d6 0x80404847bf85d2 0xf1c1b147d983ea 0x1f86246841e8fbb))) (q (q (w 0x16d42d881df1165 0x1fa62c685ca8fcb 0x1fb6114821d03a1 0xa5206ec0dd0c01) (w 0xfc448a47f38472 0x2aa3fbc58f095a 0x42c11d83f301e6 0x1fb436440ab817e)) (q (w 0x1fb2459c7671082 0x241635d87b30e82 0x24263dd82eb0e39 0xeec48ac4ab0ded) (w 0x16c24acc9270fd2 0xbac3f449dd8b22 0x16c24f8c5d7096a 0x22844ac89f3873a)))) (q (q (q (w 0x12b437b49598b1a 0x4c33349f58966 0x19d24fbc009001e 0x27e64238009001e) (w 0x27ee03680630135 0xc424fec5d70fd1 0x1c404849ff85d6 0x372501c07d1403)) (q (w 0x3d43f840dd81c6 0x175c45040e381e6 0x281e43e8310940b 0x2382504c5e113fd) (w 0x174c3f44a0b8ba6 0x283e14c85a0941b 0x284638f84b50fa9 0x1cd2509c4b50b95))) (q (q (w 0x281e3b78847140e 0x6aa50ac5290abd 0x175c3e74a1780a6 0x17b44264a198ba6) (w 0x214a50cca190faa 0x286442587d30bc2 0x14a41a284dc9433 0x28761f584109437)) (q (w 0xd8250fc4b50e39 0x287c3dd4a2180a6 0x288e015831a943f 0x172c2e785290bf9) (w 0x289e4aa869e944b 0x28a61f580d10821 0x27da511c16d1445 0x8d435d47cd8f9a))))) (q (q (q (q (w 0xf4c04b49f78f6a 0xe242ce4a2b8106 0x279c11583108713 0x137a516c5e105d6) (w 0x3c3434a2f8a52 0x207640e80130012 0x107a170c64905c1 0x16442d94a3187d6)) (q (w 0x178442d89e69467 0x87c42d89d6946b 0xd7a4ebc5e10456 0x158c26f4a378646) (w 0x28e62ec85290b8e 0x23c2e3856309b9 0x28e62ec8a390a52 0x198c51dc2ef13cd))) (q (q (w 0x4c4fc4a3d8582 0x174445049f9908e 0x23a4101862c947f 0x95a474c9af135a) (w 0x96a4d6c17102da 0x15a42704a418ace 0x118c3dc4a43883e 0x4c007867c948b)) (q (w 0x43c0914a47907a 0x13740ff891e9493 0x80c29f4a4b89c2 0x293e3f488e1149b) (w 0x21aa4f9c9f3147d 0x242528c51308fa 0x11342b74a5380fa 0x295e1d8854094ab)))) (q (q (q (w 0x199a1a0c6570681 0x26404d807d00da 0x26400d80968caf 0x38416b82628037) (w 0x13740d084de94b3 0x167a52dc5b70343 0x29408b4a5d853e 0x122c1bb848894bf)) (q (w 0x122e33d869e8913 0xbd617a81cd05ed 0x134a17bc52913ad 0xdc4de4a618a0a) (w 0x298e2eb8926937b 0x29964f5885b061d 0x299e28881890999 0x29a626e808f09bd))) (q (q (w 0x162a535c4c90999 0x17c0844a6d8bb2 0x13242654a6f8186 0xc8c539c50514e3) (w 0x29de2f2858a94eb 0x29e615587ed12c1 0x29ee15f848110fd 0x26ba53ec4c914d1)) (q (w 0x33445c49af94f2 0x247615a891c94f3 0x172a53fc7ed0615 0x13242b74a818bba) (w 0x2a162be87f49507 0x288a543c57d0f45 0x288e12f82590476 0x19e2544c5830fbd))))))))) (q (q (q (q (q (q (q (q (w 0x8140a24a8b8cde 0xf842634a8d8b9a 0x2a462bb87ee951f 0x2a4e29a834309b9) (w 0x2a56135818304bd 0x1e8a54bc5290b8d 0x1dc4344a998aee 0x289e513835e90d3)) (q (w 0x14bc54dc4a70b99 0x2a7e05b8246953b 0x16c2550c1e5031d 0x97a551c5d7057e) (w 0x1732552c18304ca 0x12dc2e64aa78952 0xaf42d74aa98a5e 0x16ca555c51b0b1a))) (q (q (w 0x146c51f4aad8a32 0x2ac60338108955f 0x172a559c5d10fd1 0x2a22149c293051a) (w 0x18441244a898856 0x172c1758116956b 0xa4e149856507e2 0x150255bc29f10b9)) (q (w 0x138426e819f0776 0x2aee07a841e9573 0x133a55ec50d0999 0x63a55fc919066a) (w 0x2d42014ac18a3a 0x9442664ac3862e 0x171c52685ca958b 0x2b1e1a6841e949b)))) (q (q (q (w 0x1572564c5530621 0x7ac2904acb83ea 0x2b3e26484ce959b 0x1162337c66f0805) (w 0x254a568c49f0b26 0xf2c2a642a18542 0x2b4e0f4852092a7 0x193a56ac5830f45)) (q (w 0x2a243f74ad78ca2 0x1532544c7a31532 0x1ef42918a998426 0x1e343f3826914fa) (w 0x22543498ac30b02 0x13cc4c2865912aa 0x10cc36e87a30632 0x1f8c21787d7078e))) (q (q (w 0x58c3de43199512 0x1b7418c877704e6 0x10942c587db0866 0x2a243f18ad50fbe) (w 0x10cc0b186dc8633 0x2b543ef8a890fc6 0x1ef42ee8a848dbb 0xc6618c87a30dba)) (q (w 0xcd42d5802904bd 0x109426784cd1232 0x26a36ec26d0306 0x162a3bbc3db00e6) (w 0x14a453e478d84d2 0xc643f585810fce 0x1fd454487e30f46 0x14bc2af4319950e))))) (q (q (q (q (w 0x1e8c18c8a908faf 0x133c55084ca8633 0x16b23edc5690f47 0x1f7e2c6850d0ba6) (w 0x1f8e0c180bd04b5 0x133a3f3c1e3031d 0x132450d47eb881e 0x24009864a950b)) (q (w 0x1fca325c80f001e 0x24a433187f385da 0x203e116822103a2 0x228e1a8807d1145) (w 0x95a543c1f90a81 0x2292544c1830472 0xac0c748a5842e 0x2a8626581e11523))) (q (q (w 0x229c2d68563099a 0x2752561c5e50a1a 0x58c47d49d5879a 0x1e962f187a491f7) (w 0x28ce0e882b31465 0x2b5605780b90c09 0x163417785d11425 0x2b6623189249427)) (q (w 0x1a9256dc4ef0b0d 0x1bac004800f0026 0x456146811495bb 0x7a456fc28303a1) (w 0x291a570c5b10b5a 0x4fa41ec83d0012 0x14742684115822a 0x75e0eb85a4948f)))) (q (q (q (w 0x169610283bd0a7d 0x22dc15281d70489 0x160c39f41d78d62 0x2b962be876c95c7) (w 0x285e0b4816b142d 0x1d963b285770e7d 0xcd2573c50d14d5 0x16043ac4ae9831a)) (q (w 0x2bb60c4897a95d7 0x1b4413481630e85 0x249a577c58b04de 0x1644514af18a52) (w 0x15bc26b841e9147 0x2bce0b186d089af 0x1d542c187510866 0x1db42ee87430bb6))) (q (q (w 0x1b4257ac73f0afa 0x2bd45774af78866 0x2bbc215875495df 0x2bbe39f85830ea2) (w 0xcd257ac50514d5 0x2bee0108af98732 0x2bf62e78565083d 0x1e3257fc5db0b15)) (q (w 0x118c2004b018bba 0x2ac61358ab09607 0x13f2577caef0ec9 0x2c1626684cf0732) (w 0xaa613282a91511 0x27ac316885b12b9 0xedc1a9495d94ca 0x162a532c4df13d7)))))) (q (q (q (q (q (w 0x14a452d4b078bba 0x2c2e2f588649613 0x1042586c5d31371 0x14c44ef44118aca) (w 0x24b610c892c961f 0x1002588c32314e1 0x28e45754b139176 0x29643b68715096a)) (q (w 0x1cfc31a86410afa 0x1d5421986d1132e 0x2bbc39d816b0856 0x1d320b5cae30ea2) (w 0x1d440b58635884a 0x17c449d416b95c6 0x1db60b587430e2b 0x1d0c52cc5f10b15))) (q (q (w 0x2c245724aeb82d6 0x285c27687590992 0x2b8c3a8842f0e92 0x18ec312876d0e6e) (w 0x1b440b4873f1316 0x1cec0b5874304ea 0x1cea0b4caeb15de 0x18d20b5caef132e)) (q (w 0x5a6571875102d2 0x18d657184250ea1 0x1d5239fc46311ad 0x1d44215843315e6) (w 0x24dc368475995c6 0x1da43aa84630866 0x9cc2c585e90be6 0x18d43a68ae30ea2)))) (q (q (q (w 0x18f44618aef0e76 0x285a39dc7590e86 0x10bc368874909e6 0x1d8457187510866) (w 0x1cdc31d862502d2 0x5ac3a641698e76 0x1d4457b81690c6a 0xcd20b4c76515c6)) (q (w 0x8fc2b7416b8056 0x18d64d880a7021e 0x2aaa368c3a11599 0x174c57847378bae) (w 0x1d0e11a8a088e77 0x1f8a3a4c0f51145 0x16344f9474d84d6 0x1d562f0895c8ea3))) (q (q (w 0xf9e1f4837307cd 0x34e069800501ad 0x1d4206bc23b0e99 0x2a414943e98ba2) (w 0xe2623483888527 0x1d361cb839b0251 0x1d4622e846106e1 0x23823acc94907f9)) (q (w 0x177c54747618baa 0x92e45d824a8ecb 0x13343b4c39702d5 0x1f8e1f8841e8edb) (w 0x2254234838d07f9 0x7fc0dc438d8d62 0x24de2bb87ba9147 0x14dc271495d8ae2))))) (q (q (q (q (w 0x27ce2dc856e932f 0x28262ba85770f55 0x208250bc5370b9d 0x2824555c7b70b06) (w 0x139427f893e959b 0x2b8e2e888e0927f 0x131a572c4a3083d 0x255a575c3d708f2)) (q (w 0x79c56f495785d6 0x4fc09281270402 0x5a400041e78282 0x18160b486048003) (w 0x18c2300c1690c01 0x5a4319463182d2 0xde60b483788c67 0x7122ffc1690bfd))) (q (q (w 0x5a433241c582d2 0x3760b480dc8ccb 0x20820b4c16915a9 0x1b9256ac6ef084e) (w 0x2b5456fc4250876 0x202421986e295ab 0x2ec06187f095df 0x161456a8aee95e3)) (q (w 0x2bce0b4837095df 0x2bde3dd8ae30f71 0x1aa258ac3c70a99 0x20a40098009001e) (w 0x2c5e30283709053 0x2c66241847515b9 0x2c6e1e1833906b5 0x2b7258ec94b0629)))) (q (q (q (w 0x298c3f4844b0776 0x2814444839d0bae 0x1a642c34b1f8572 0x2c7c39b885a8d33) (w 0x298a375c6d30dd6 0x7c0dd4b0f961e 0x7a40964b1f8382 0x5bc4bf4b2183d6)) (q (w 0x7a40ef831092ff 0x71c0e682c89647 0x2c9e1a884e0964b 0xa7454f4b29833a) (w 0x2a7e1928b16853b 0x1a824b3c19112cd 0x5ac2664b2b956a 0x21042bb87b282d7))) (q (q (w 0x2cb601c83529083 0x2cbe26f804509b9 0x1eca598c3511575 0x3ea3d9c8330b02) (w 0x14243324833816a 0x2cd62ee85c89667 0x132a59bc0290669 0xd4a548c4cd1522)) (q (w 0x42259cc42b087a 0x118c4b74b3b81de 0x2cfe22f859c967b 0x1a225a0c053035d) (w 0x116c09646338c66 0xdae44a836a8d13 0x140427f8a5b0f65 0x13fc4ba884689ff))))))) (q (q (q (q (q (q (w 0x14060ba81ae89ff 0x91a3d9c03f06a9 0x17fc3404847852e 0x1a0602983628bff) (w 0x25d61bc81970c01 0x18025a1c35109c9 0x13fc4204b458172 0xeac1d2854c89ff)) (q (w 0xeae2ea87e8874b 0x279a420c10d0279 0x2c5a516ca2d0576 0x1bca19cc3270672) (w 0x1bae36b86f10dd6 0x6ba551c58d1545 0x1f402341d583aa 0x2d1e29489e2962f))) (q (q (w 0x2d2637e82bf0f41 0x2d2e108820d06f1 0x2d3616982d906f1 0xce25a7c26704bd) (w 0x4b2192c325067e 0x8c3f3433980f2 0x1f9e2648a2e8047 0xcfe19f804b06bd)) (q (w 0x63a5a8c5370ec1 0x84c2a74b538a36 0x216e27f885a96ab 0x21f20e8c4ff03a1) (w 0x13fc4b0487d89fe 0x181e27f860692c3 0x198a159c4ff0565 0x13fc481466389fe)))) (q (q (q (w 0x18b627f862c9207 0x257a4a5c4ff1295 0x13fc4ef495f89fe 0xac627f82b093bf) (w 0x224f7c4ff13dd 0x13fc47b400989fe 0x1f9627f87e491ef 0x3a3f6c4ff0fd9)) (q (w 0x13fc009400f89fe 0x275e27f89d68027 0x28f251ac4ff1469 0x13fc4744a3d89fe) (w 0x1d5627f875491d3 0x29fa17bc4ff05ed 0x13fc4d74a7f89fe 0x2b8627f8ae0935f))) (q (q (w 0x203a452c4ff1149 0x13fc519480f89fe 0x79e27f81e69467 0x25fa58ec4ff1639) (w 0x13fc587497f89fe 0x1d8c3f3875a89ff 0x1b62587c16f0ede 0x2d5e316825f04ce)) (q (w 0x1a6a36fc0090dbd 0x1a8a5acc0090026 0x2d6e0048013001e 0xc4c18a82b510b5) (w 0x18b442d830e96bb 0x2d765ae82170446 0x1b7a5afc51110b5 0x1a6a36fc013001e))))) (q (q (q (q (w 0x2d860088007001a 0x18ae00480130c55 0x5125b1c2ef03a1 0x4560768087022a) (w 0x1b625b2c51b1141 0x2da63c48b67816a 0x96a5b5c06d0059 0x2a320b8c17102da)) (q (w 0x2dc36b4a8d85de 0x285a4b1c9630d9a 0x2a344f74b6d85de 0x1a6c03b8b5896df) (w 0x2dc60c18ace80ef 0x2425b9c2190121 0x4340e84b758102 0x4b4093807116ef))) (q (q (w 0x1bac36d4b798566 0x2dee23a87cc8dd7 0x2df60cc8085008d 0x1b625bfc1e10b69) (w 0x42c0f348ef91de 0x2e0615885b083cf 0x18aa5c1c4a90e39 0x3c5ac462b801e)) (q (w 0x2e16232871296b3 0x79a292c5250a99 0x1740dc41e781d2 0xc9c54f4b878332) (w 0x79e00881e6953f 0x131a5c4c19d037d 0x7940e84b8b879e 0x11ac15385a2971b)))) (q (q (q (w 0x299427045a393c2 0x299614884de93c3 0x2ce38780b30ddd 0x2e3e26986d10059) (w 0x273a5c8c1490e61 0x15fc35149cf891a 0x2e562bf883a9727 0x702441c5d11105)) (q (w 0x5fc4bd4b97965a 0x2e6e29684de9733 0x1bda5cec46f0ded 0x1fca1e8c3d107b2) (w 0x280a3f9c1d11252 0xb144bc4a0380b2 0x2e7e28d81d092f3 0x2b325d0c97b03a1))) (q (q (w 0x27045d04ba38826 0x70c0f982b11512 0x3a434d4a89837e 0xc8c282845081d3) (w 0x1eb426784cd08c6 0x2a5422089c5052e 0x1482228c0c50306 0x2e8626784cd0732)) (q (w 0x11465d1858308a1 0x162c16685f10a41 0x133411c81e90732 0x2a544e2825b099e) (w 0x15fc3d742cd8306 0x1a6c02e8b89138b 0x60c06b82cd0192 0x2e2657c84cc859b)))))) (q (q (q (q (q (w 0x2e8c22885830599 0x314331825e859b 0xb3616681b088a3 0x2a260c188cb1511) (w 0x19402e8321157d 0xfe40c180d71512 0x1a454440d7859a 0x133206bc2cd01ae)) (q (w 0x2dc42c5860715f6 0x2be2166c1830992 0x2a2626784cd0052 0x2afe2bf85830f5d) (w 0x11142f383f9059a 0x2e8c20983f9118e 0x174446340d781ae 0x8e40be81d0859b))) (q (q (w 0x2be6331825904be 0x20ea501c2251405 0x181a57dc7c90bba 0x13245b88ba586de) (w 0x2cce2838b32974f 0x160c2c58ba71389 0x253a06bcba301ae 0x35e5d180d7059a)) (q (w 0x4a166c9bd13c1 0x2a024e2c46f08f2 0x35c4a24a8185d6 0x153c1d3854881af) (w 0x14ee29d85ce874f 0x35c209826d1599 0x2e9e19a890281af 0x251251dca3b13dd)))) (q (q (q (w 0x14d43b040d781ae 0x2e7623c8b9c9753 0x121a5d5c23903a1 0x27045444bad8896) (w 0x13245844aa5954a 0x7444bf8b9a975f 0x1eda5d8c5630b22 0x16942e74bb38b06)) (q (w 0x22343464bb5828a 0x2e8c2ed894e911b 0x3a607680e8929f 0x19e633c88bb0539) (w 0x68a45dc94f06fd 0x61458241a383e6 0x176413b84c900ca 0x1b6438e87af01d2))) (q (q (w 0x15ec2bf85830f76 0x22ec59e8ba302a6 0xfdc54140e981ae 0x29c087810b129f) (w 0x1bf40a9871d0282 0x197c2dd85b90b7a 0x160c3d787bb14fa 0x104c1fc857b0afe)) (q (w 0x22ec07480d70482 0x1f22074c1b11746 0x22ee3ea85bb8af2 0x1992582c579104d) (w 0x142a5dbc46908be 0x187c31845ff8bfe 0x25cc5d1416782ce 0xbb44bb40e981d2))))) (q (q (q (q (w 0x18c62be87b68c3f 0x2e8a4b9c5830f4d 0x167a4bbc8f90882 0xc8c30886af14e6) (w 0xa7c55f866f048e 0x25dc49880d7016a 0x93c36c466f8362 0x2e8c074858312ef)) (q (w 0x29cc59e837e94e7 0x6c4498866f01ae 0x19be53687ba81af 0x35c13980e90b15) (w 0x8640e840d79746 0x15ec44840e9844a 0x11b423b86f694e7 0x2eee1a984e49773))) (q (q (w 0x19aa5decb130539 0x160c5d180d70ba2 0x1e9c22186d8977f 0x1eb421e87a69783) (w 0x2f065e08ba29787 0x2f163d684410db1 0x2b84236847716b1 0x16343f4853516a2)) (q (w 0x1d043d68af70f5e 0x1eb45c1859b0f76 0x2f140a6857f0f76 0x15ec5df80d71746) (w 0x25dc07c844481af 0xfe41ab80d7097a 0x35e5df8ba30826 0x58c5e149779782)))) (q (q (q (w 0x25dc5d180d715ef 0x146c25b89ee81af 0xacc2d885af1632 0x35a4bbc6d30b1a) (w 0x120c5bd40d78b06 0xed41d684c696f7 0xeec1de82f29707 0x110c3d342f38a72)) (q (w 0x2f0639b885a977f 0x9d42c54bc58b96 0x2f260288982978f 0x1fa247ccbc711f1) (w 0x2f2e2c685c90776 0x292a47cc8f91261 0x1a4447c49eb93d6 0x21f418846918b36))) (q (q (w 0xc5e18b8a9e91f3 0x2d625e6c57f0f01 0x16342d883e90896 0xa5c5458b48979f) (w 0x216c3f48bcb179e 0x17a43dd87410e6e 0x1a442bd8583016a 0x2a2e2f4878c8d23)) (q (w 0x1fa45e5844b0dbd 0xfa443f873710b6 0x17a4545879f0e7a 0x1b7c15c87888dbf) (w 0x1a46348857b0b06 0x216c2368bcb16b1 0xfa443f87410f5a 0x14dc55f46df8bd2)))))))) (q (q (q (q (q (q (q (w 0xbfc3a085c913be 0x1b7c2c5858d0bd2 0x17a42c187bb0e6e 0x1e22348c6910af6) (w 0x1a4449846df84d2 0xac45b289ee8d23 0xff23cfc7e905de 0x24c622d85a91622)) (q (w 0x228418781df10b5 0x1ec2469c2bf11a6 0x145442d4b118b06 0x2f3e2c186de96cb) (w 0x7425e8c1e1031d 0x112c37b4bd3810a 0x277c450887f073a 0x1fa45318bcb0a6e))) (q (q (w 0x1cde3b3873710b6 0x1a442ba88371162 0x22c62cd857514e6 0x29ce2658b53099d) (w 0x14a439d8b650ab1 0x1cdc4284b5385ee 0x1cde2cd857b1122 0x2d96196818d099d)) (q (w 0x7025eac04109c1 0x298a465c8cb114a 0x277e5e089df0a6e 0x22c2531c53709bd) (w 0x299427048b18afe 0x2f5e0058a4a94cb 0x18ba450c5191141 0x18be0098009001e)))) (q (q (q (w 0x2a9613281831549 0x298e0e8897f14c5 0x1f4248bc329122d 0x1a4634888b10aea) (w 0x27e2458c4750b61 0x7425ecc5290a56 0x1e437b4bdb8a2a 0x1e6093812d021e)) (q (w 0x2f7613c88c50de5 0x13341b681d90ac1 0x1db42648a711522 0x1c221b6c4c914e2) (w 0xdb455f476d82ae 0x17941fc850d1586 0x2f7e001818e86db 0x2f8654881d90999))) (q (q (w 0x2d8a1b6c36d1765 0x7ac0914b6385da 0x2f9629f892697c7 0x26c04981f7046d) (w 0x2f9e0b18690846f 0x2f725cfc591173d 0x2f9c34882f90886 0x23144184bdd92e6)) (q (w 0x211c2d84be7887a 0xbe413c8be6908f 0x160c3d380f90d22 0x16b221fcbdd087e) (w 0x2a425eec5190906 0x10fa5f3c5ad0ac6 0xc4f5443f8af6 0x100c1918a7317d3))))) (q (q (q (q (w 0x148c54c868b112a 0xd5c20984c914fa 0x2fae34883c709e6 0x116c41d858d108d) (w 0x184444a84010afe 0x1caa423c6950d16 0x249c15982ef02a6 0x20ec385875b147e)) (q (w 0x153428285230afe 0x5745f588470a9e 0x23fc27983c70426 0x2c443a848478d22) (w 0xfec19f8b1b02d2 0x1a4c328867b0982 0x29f42918a990d1a 0x1a441e384f30632))) (q (q (w 0x1d4642388ff157e 0x27bc38682c7155d 0x1cbc55982ef0cf2 0x12343488763109a) (w 0x12fc20042c7892e 0x148c54c868b112a 0x146c4f7467995c6 0x12c54f875d0e5a)) (q (w 0x90c1fe8a3f035e 0x225417e84bf052e 0x1a5434586530c52 0x19e44a644bf9532) (w 0x1a441e384f3091a 0xb3c10184be8cf3 0x25345718ab30a46 0x84c33c80af0632)))) (q (q (q (w 0x125c16384f3078e 0x1d442468493091e 0xacc45842c78d22 0x2f7429a85370c56) (w 0x1be42c6873914fa 0x1e1c5e6869102ba 0x110413c42c7858e 0x1a4417c858b06fe)) (q (w 0x2e7c2da42c7858e 0x2f921bfc2b30b62 0xa0c16444979796 0x74428f85b48593) (w 0xcd453944bf8566 0x25ea33cc0030c57 0xb1a396c51b16fe 0x30c4e842c78af6))) (q (q (w 0x29c453984cf0b56 0x225420189310646 0x29f42918a990d16 0x166c35386910992) (w 0x2e542e885e71062 0x1c4c27981630de6 0x166c35383c702ba 0x17442f388310d22)) (q (w 0xcfc58d8af28e73 0xcfe1fd846108ba 0x2a7c192804b1305 0xff42608493091e) (w 0x2254328867b067e 0x13cc345868d0d26 0x2e52192c0af078e 0xc9458a852314fa)))))) (q (q (q (q (q (w 0x211427982130e72 0x166c35388310fea 0x15ec2e885e70d22 0xb1c2e8879b058e) (w 0xb1e21f836d128a 0x120c1ea80730745 0x215a192c5190652 0x54c398433f8186)) (q (w 0x10fe229811686db 0x2a6054845507ed 0x1fc2229c88105f9 0x8145dd445580ae) (w 0x1f8a042c089010a 0x178c4ab40898956 0x118633187f288bb 0x2be2247c26516b9))) (q (q (w 0x17845a9417182e2 0x45600581148927 0x234a179c53505e5 0x13e459947398bae) (w 0x2160fe80848ea3 0x22a23aec2eb1459 0xdf408a479b858a 0x79e05d81e6822b)) (q (w 0x2d623aec5e10eb9 0xfa42d8823914aa 0x16343a082b103a2 0x14d429b85830ba2) (w 0x25342648aed14b6 0x12a43cf42c7858e 0xb1e1638abe8f3f 0x13b627984ed1069)))) (q (q (q (w 0x1a42163c57b058d 0x2f6a06bc2c701ae 0xacc2d885b50b22 0x1a4613b86d8858f) (w 0x2eca3f1c3970b59 0xd640d640d781ae 0x12dc29a89d486b3 0x18ce31985268fe7)) (q (w 0x5023fac3170805 0x58c3664845821e 0xbbc29d484782ba 0x14d452d453b896e) (w 0x2dc37e48578992 0x22063188850816f 0xcd2454c581106d 0x35a1b2c365071e))) (q (q (w 0x2a8453540d78aea 0x27740e848d38992 0x28bc3b748ff8562 0x28da498c16f02e6) (w 0x10dc3d6494d866e 0x35c0b189578f52 0x2d624e8c6d90f6e 0x16d429c858f0a32)) (q (w 0x2d24240837f0b62 0x17a43a081590dfa 0x1ea44ab8a7d0f42 0x21fa4abc9d101ae) (w 0x255c36c487f93be 0x274439b87d092af 0x8743f2473792ae 0x14d42e747e58622))))) (q (q (q (q (w 0x1b4067812c92af 0x2756041814493a3 0xb8239bc5750e6d 0x7d40e842e1838a) (w 0x2236446854683eb 0x277626481851335 0x23b239bc5830e6d 0x1cb45f340c18182)) (q (w 0x3c009831a91db 0xe0e199832f0706 0x4a516c4f30d01 0x147c0e84a2f8222) (w 0x295600689e0946f 0x1eb254fc07d0125 0x9d43ea4aa18afa 0x2f045e54aaf8de6))) (q (q (w 0x234e28688d295c7 0x13fe15e885b09fd 0x28fa579c3ed0add 0x2be627f885b0a2a) (w 0x2c460e381cb05e1 0x14ac20688670705 0x219e2868a7d14e2 0x2c6e0b98b090eb5)) (q (w 0x2aa2599c49f152d 0x14042674aa985d6 0x2b0c2b18ac48a03 0x14344328a77114e) (w 0x200427487fe9587 0x2b407d44ed89da 0x2d262538ba8958b 0x1ba201fc03f0289)))) (q (q (q (w 0x20ea5a9c70b02b2 0x8840e84b5d8b02 0x26b64d6873c8443 0x4220e2c1c50c91) (w 0x5d4269464980ae 0x6bc5bfc3230a0a 0x85402889c90a9e 0x2e7e2bb86d89393)) (q (w 0x1e9a245c48b0b0d 0x21ba5d4c7b509de 0x7e40de486f87da 0x17942f687d09767) (w 0x5740b286b49777 0x2f3622784848d6b 0x4b409183910986 0x118c4874bdb8136))) (q (q (w 0x1f2a5f3c0b517cb 0x278a3ccc79914ba 0x17944334a5d8a56 0x2fae2c1881e90cf) (w 0x2c524bac19312e9 0x248c26e4bed89e6 0x7ec4d3492389be 0x293e2ea8a4e934f)) (q (w 0x1ea25f7c5711049 0x53435b4bf18aee 0x52c35e46b782be 0x16d235bc6b70e3e) (w 0x2fce28a82bd857a 0x20725fac57910a1 0x35c3254bf78a32 0x3c1aa464b903a))))))) (q (q (q (q (q (q (w 0x25743db4bf9875a 0x2ff645487b697f7 0x21425ffc5710c61 0x19d2600cbff12ba) (w 0x3da601c69b0afa 0x16342424c058006 0x11cc4374c078b26 0x14d41a584dc90df)) (q (w 0x21de15388769813 0xeaa605c5730f91 0x16342fd43ab8946 0x1f9a606c5b50b66) (w 0x1ea2607cb47008a 0x2722608c7ab01ae 0x174412749c98796 0x304e14f82fc849f))) (q (q (w 0x13f260ac94b061d 0x166c5d04c178042 0x7260b9816d0392 0x110c5d0c43b0669) (w 0x133c2668399000e 0x1b4c3b3817302da 0x306e2bb869a9833 0x307600680070022)) (q (w 0x5be0b9816f14a9 0x2c323b0c4a30ec1 0x120c5564a558b1a 0xee41de8afc955b) (w 0x2bc5a24afd828a 0x2d1660e8c18961b 0x26b21aac3ad06a9 0x13024d6c73d0572)))) (q (q (q (w 0x5b43344c198932 0x16342e7466982e6 0x1a6a60fc5cd0bfa 0x1c0088c218b06) (w 0x15e43514c23801a 0x133c2128334984b 0x5cc0b680070cd2 0x15dc3f84c2786ae)) (q (w 0x141e283859c9853 0x3400380111851 0x1a1c6138c2996c2 0x3400880071846) (w 0x1cf413389ac9847 0x309e60e87f0935b 0x722351c5730d45 0x10bc34341c98a8a))) (q (q (w 0x44195874f01ae 0x5cc0b6800d000e 0x30a43b58c230e96 0x1aaa0e4c1c902e7) (w 0xd4a195c5a10d32 0x15c43f846999706 0x308e2b886749707 0x10ac614cc1b0fe1)) (q (w 0x2e0e5c186749857 0xc7420f84b50866 0x1c5c39081c9063e 0x20a40b1815315ba) (w 0xdd41bd83811856 0x107a615c4130392 0x117c2d04c2d896a 0x30c62c28446985f))))) (q (q (q (q (w 0x15141ba83211205 0x141a619c1c90636 0x7fc2a0450788d2 0x151461ac4e109ba) (w 0x7241bd831d0642 0x20ca612cc250b6e 0x2044a5483380a6 0x30e623184c0986f)) (q (w 0xdec6158b070f99 0x309433a83750702 0x292c29f4c3b8392 0x22c0e682e5166a) (w 0x15bc61d826904e6 0xc7c18e83210a8a 0xe041bd8c2b0f9a 0x309433a81c906ea))) (q (q (w 0x2cd42c68c32966b 0x2cd66148c250cea 0x2072612c0710245 0xdd41bd8b351842) (w 0x22a59ac1c90702 0x164c5794c29839a 0x20f40048b349867 0x30ee02d8a9e907b)) (q (w 0x25c63dd897110a1 0x29725cacb951049 0x25c440b4c3d8696 0x30fe5ae87ba92e3) (w 0x310604d83b30121 0x304a621c50f0995 0x16043dd4c458426 0x24de49b8970988f)))) (q (q (q (w 0x224b8cbd51495 0xc2a5eac47f08e6 0x2940914c4990fa 0x113c08b40a5813a) (w 0x313627a8b409897 0xa1e09282870259 0x313e13282310375 0x682628c2b915a5)) (q (w 0x177c50a41a18992 0xddc23c886898a7 0x3156102808c90d3 0x315e2c5843304f1) (w 0x13342678399182d 0x2c1c3ce4c17830a 0x26fe4df8a68960f 0x1e4c3ce8bcf160d))) (q (q (w 0x316605489b0979f 0x316e58386850dbd 0x1e5a3aec4b50eb9 0x1efc58e47978b02) (w 0x1e742198bce8f7f 0x1fb40b086b898bb 0x12d40a7871a98bf 0x1ae43f685950b96)) (q (w 0x1e542ee873d02c2 0x1b5c3ce8bcf0856 0xb9462f46b998ba 0x10ac3ca873d0d72) (w 0x317436b879d179e 0x10ac0a787948d73 0x317436b879d179e 0x252c29b879698bb)))))) (q (q (q (q (q (w 0x25842e683110dbe 0x317438d82eb096a 0x1e745e785dd0e7a 0x56436b46b98d72) (w 0x10ac3ca8b0704ea 0x316c35c86fb0f3a 0x2a4235cc9650f3a 0x1b7e43a81c70a0a)) (q (w 0x25844af821f1295 0x13cc108854e843f 0x1ae635c87888423 0x278c26f80450d31) (w 0x12ea34cc43d0992 0x12ee26e84df008a 0x29c237dc5770f11 0xef462a471b8a1e))) (q (q (w 0xc2c61b81428e7b 0x2d1c60783528f2f 0x257e2f08a9690eb 0x2f1237dc6fb0f39) (w 0x175c571479d8bae 0x13240ff84e092c3 0xd1629e8541068a 0x1f8a29ec4a3149d)) (q (w 0x8d418847e38732 0x14bc2588a0a92cb 0x2c1e2648b28949f 0x156c2b085e10a05) (w 0x2df45bb813e8a07 0x2dde07a807d1406 0x8743f6894b130d 0x2df62c98a4c930f)))) (q (q (q (w 0x2942199c3331439 0x80c4704a1d8ba6 0x29462c685cb15c2 0x8040464ae18ba6) (w 0x2f1614681f48403 0x15025e7c4190b9d 0x13245cc4c378406 0x941cd83349733)) (q (w 0xa0c0ed81f4804b 0x1a5c35882a083b7 0xa0e1ea8c3a83eb 0xa863f682e31081) (w 0xb2420c4f50b0d 0xfd44794c3b820e 0x724573876287eb 0x2cd433e48f382da))) (q (q (w 0x31562bd86868cfb 0x14c27a8a271081 0x1d8e0e487629083 0x2fba306c3f10c19) (w 0xb0c12e4a278aea 0x62452342c38312 0x14d4619800e948f 0x2fc066867c97df)) (q (w 0x1dec06b877c9867 0x3176231890c98b7 0x1c1a62fc3830995 0x20243c988230cbe) (w 0x317c5608ace98c3 0x29c2631c4c90706 0x8fa1d0c3a10736 0x1122632c291039a))))) (q (q (q (q (w 0x147c15e444988be 0xdcc1bb84b8857b 0x29c43b48ae68973 0x66c33147698a1a) (w 0x2a2454a870109be 0x1c0613584c90306 0x2cd2324c0ed0c91 0x97c0c682590476)) (q (w 0x2b9e60e885a952b 0x15cc0e485b7161d 0x319e2ea8a50983b 0x92c2014c6988f6) (w 0x100e08681428497 0x1d8a0e4c1c9161d 0x24c43b14b0f9636 0x2aa62f08aa89263))) (q (q (w 0x2bf225fc483097d 0x144344afd896e 0x2c6e3b18b6e90d3 0x314a556c58d1559) (w 0x2c8c2654b6f87ba 0xa7c1fd890c9647 0x1b44590828698d7 0xaa44bf8c4e9643)) (q (w 0x313e2648a670306 0x1c6a3ccc4f90f31 0x7cc4914c6d8652 0x2cca2adc55b09be) (w 0x137a599c5df0b26 0x7ce2b1892903e6 0x2e22637c5e3098d 0x2e262648b710306)))) (q (q (q (w 0x133401085530385 0x2dc40c18b890e02 0x1c061358c4f0992 0xb2627c5f10f19) (w 0xe3c143812d03c2 0xcb42674c718722 0x2266264889898e7 0x297263ac0c9169d)) (q (w 0x1324621800f069e 0xa0e0398282869f 0x156a52ec0710251 0x13740c6818306ca) (w 0xd965388a6b0992 0x1ffa2adc53708c1 0x12bc4224c778b02 0x31e62bb87b8908b))) (q (q (w 0x2692467c8cf1065 0x24a24d2c7b90856 0x11bc22c4c7b8a6e 0x14445734c7d821e) (w 0x8c42f087790f1e 0xd4c02188f08ef3 0xa441db80850406 0xdcc0018ba68087)) (q (w 0x2162648c351496 0x11423c7c3531495 0x29c2478c4610312 0x14a44df4c7f872e) (w 0x12bc2e549bf8bb2 0x5fc1434c818b26 0x2c8453884cd004a 0x5d445e4b218992)))))))))) (q (q (q (q (q (w 0xbe4442858a917b 0x178450a488584e6 0x15bc2e08ab8942b 0x2c020808b083e) (w 0x17062b988388083 0x26ae63c89ab109d 0x19ec26089cf0a99 0x273e34e868f0d3e)) (q (w 0x5d4499894d159d 0x188c0d68b410322 0x30d2311c0530ca2 0x8b4110494d866e) (w 0x251421587928443 0x1e4e1c984d2845b 0x49e093839f0245 0x292a1cdc39b0125))) (q (q (w 0x1a121cfcb2d137a 0x215c43a46858866 0x1a163428788928b 0x1e2605480a70add) (w 0x2a64641c6230d19 0x84c1e38a7d0a46 0x29d42ce4c8589e6 0x1e540b186d694eb)) (q (w 0x161435c878b045a 0x1c4468422d8d0a 0x1ae628e8c5e8d0b 0x136e20f84db0b9d) (w 0x7b236bc52317d9 0x824626478b804a 0x84628482108f2b 0x2bf2284c51f1819)))) (q (q (q (w 0x229a468c0ef05d6 0x1341b148d391a6 0xdf61be8b7c809b 0x1eca116c22d0df5) (w 0x43453f43b98772 0xebc08a46fb8246 0x264048839507c6 0x1d5208ac07d00ae)) (q (w 0x2f044fe43af84ce 0x17340ed855c8eab 0x2074253852f079e 0x14344dc846d08ee) (w 0x14be2c687531616 0x2e2a1d7c3af0459 0x132449147b3894e 0x18b411649b98a52))) (q (q (w 0xaa6154822c8c5b 0x27f623684771039 0x207215cc2b90459 0x242a585c49f094e) (w 0x1324533490b8762 0xad4114831094cf 0x2e2e2c985ca96fb 0x1fae4e087eb04bd)) (q (w 0x2dd2643c4651029 0x26a25bac94b130e 0x21f420149a988e6 0x2452201c7ed0452) (w 0x17c45e349158962 0x2faa5e3c4431002 0x160441a4beb885e 0x20045f587b49913))))) (q (q (q (q (w 0x322e1168c4f17d7 0x1cfa1bec4ab06f9 0x15fc0e4473f816a 0x1eec50a8abe8393) (w 0x1aec4fb83df0af6 0x15822bfc58302c2 0x8d41ef831116be 0x23743a985f11332)) (q (w 0x2c4c05a8247052e 0x2d4231857f0f56 0x249c5648a3e87bf 0x17c44128af909fe) (w 0x304406b857d0ea6 0x10e436383df0ee2 0x2a021efcc8b17d6 0x10bc1ef457f896a))) (q (q (w 0x154e2a98be087bf 0x682363c3df1301 0x1e9c63b88dd8a52 0xf7c5f586c7100e) (w 0x1b1e1398a7687bf 0x1b64480c42f1201 0xf7e5e383df0dc2 0x260621e842f0511)) (q (w 0x1ff421589730ff5 0xf7c5e183df1302 0x25ce05a899287bf 0x31f24c0c42f103d) (w 0x128c3ce44a18942 0x185c44a8b029333 0x225405a8b0293ef 0x2d45954a3f8d2e)))) (q (q (q (w 0x2b262ba881a9503 0x1c1257cc18718e9 0x2062589c46308ce 0x17743354b2b8aea) (w 0x2f1e2c587ab16bf 0xdbc0e1855509f9 0x103c1cc8a891822 0x162c2648acf099a)) (q (w 0x15562bd866e89fb 0xc8c207824b0f51 0x2ce2125c29f015a 0x110461a80d50016) (w 0x236c23187ad15fe 0x8b426480ad0f52 0x1b640b187ac8cdf 0xdcc337843b086e))) (q (q (w 0xa7c2aa824b1206 0x1e843d584c90f72 0x8b40138175178e 0x1cda125c4fd0306) (w 0x1eac1258c110876 0x63c139899c8497 0x2b3c0f28253004e 0x10dc20787ad14e2)) (q (w 0x278227ec1050db2 0x9c0d980d50016 0x2cf43d6843d1512 0x1b6426482730f42) (w 0x8b427e87a9020a 0xcdf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,936845489248256133),(17,98967322140813),(18,116561655931021),(30,113260906021007),(31,8191250689517163823239),(32,326710787616271231615346812798761843351687),(33,42207857236281117949029383035246141599),(38,99135754491495030840303621),(59,65894057934701073666195510),(60,5030582337589516297595148469174392),(66,628949711139086504742924894376),(68,1148538315932745878),(69,102266662445202),(71,1121523314164293729),(82,846763051743076492),(83,12081062043),(84,117661972979867),(85,968373436358566035),(89,9150287705672744869909),(91,702608274738290709),(96,8117526762517597233299),(105,954862087519273109),(107,16979255381),(110,14647012062339038109700),(113,9150553421901131186296),(116,837766848812695697),(136,9224371956933029240979),(138,4868332962466785702914012541493383),(147,923341288241315988),(179,2150093891843227276655378194169872),(180,15089819494550180372486),(181,8707881132868618485957),(183,127007955943587),(184,6789217066326523355284),(185,1335420),(189,1315079681447600132),(199,810742502202318980),(208,136905171460222),(209,126455716831366),(216,16912449623),(219,563000536660934676),(226,1436706559140151340),(228,10939777111),(231,124258572869796),(232,102266259734690),(234,89464532510089730620424200),(235,1878069770264682541),(237,105016045478050),(243,8191345248066774179987),(249,77078282337941328869294242),(250,1697925786579247149),(256,927846537203146886),(264,111225787599515054718165033),(271,77380144655275689210273949),(272,1085469776657268881),(278,1474612),(283,594274090083926928477748560008),(287,1144052860663316666),(293,75264155630644206607966262),(295,1148557009911881881),(321,7564070381167729320071),(323,623988277804270929959699251340),(324,123159664394295),(328,1144046262788087982),(329,77380661294731187990306971),(330,75564874335441879278280861),(334,1387155418836803613),(336,477898356109135971996419629198),(340,106115422822452),(344,1139514621721690274),(345,1139514621251829917),(348,139101174472756),(350,9445872497405053116589),(353,1139510223473844372),(355,77380587593326032367927453),(356,7084410015749225414812),(357,562996686692261908),(358,8523413693230765883529),(368,311992928758686608703401328670),(377,8818584112559427936406),(378,139650863194270),(379,9408924972108614082722),(395,262470492295739760873408970758),(396,67),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(402,1139523419156750481),(405,563016480854868028),(409,990910129816895621),(410,954875284611965060),(412,8117490733721517793428),(415,8117414155484079988869),(416,15053002578593220976646),(418,9372026984761090752713),(423,1085494518420635783),(425,963883583378350214),(426,1035942826683719814),(428,732891938021799531370334461990),(434,8892402629997194018997),(436,594278926303840326245927731336),(437,1878130802152931413),(438,1116979577060335681),(440,15053020595190753755202),(442,923326993851793540),(444,1783483730447679532),(445,932334193106534532),(446,9445881515601102069975),(447,9445872497402972487837),(448,986377388634980484),(449,119861063303365),(452,1711436583582441549),(454,229256563695693),(461,7674768880898411708552),(463,69823804974949734934708361),(464,15503827085),(466,13577312602189103489072),(467,13577312604388730724400),(469,1148557008301646014),(471,9408924951215812583476),(476,126457260597391),(488,9150598490336890331256),(495,136902150586440),(499,1080987069898621072),(500,1148557009912176828),(506,1017933924859789459),(507,981902380739747986),(513,549703714644382320567417708686),(514,1391662868097171476),(515,1153054011731583152),(520,1130524467044843668),(543,1004404982089474194),(548,15385147559110341468186),(552,55617266207344130883035289),(553,2398355985748044677140),(554,74959046177398833338679416),(558,1148555359034024095),(560,77075699505508196780597405),(580,1135030266232471708),(581,23690420328),(583,9445881489759290073250),(585,9408979020804250935458),(587,77380661434356521609183406),(592,9224385467181551575197),(604,1144037465621446861),(605,1071983720075305137),(607,77380587431177754084917405),(619,619042261483807790925434208406),(620,113260906135695),(621,5172633488774476053746941877870742),(630,1080990367828746281),(638,9187518997331684007990),(639,9408979020801700765858),(640,89468849462566580436410376),(641,596758434045349691514223460526),(643,1711436585461522509),(644,5132063720527172475002407752269997),(645,1639371844329504812),(656,1135039063399170220),(658,111225344837137533896097839),(659,13503584176538181550126),(663,77380661434357071029649494),(669,1148555357825917087),(670,77078356133924276428005582),(671,1080995317645164718),(672,1144046262788145326),(673,9445872477612233072813),(681,8892407128095840411816),(682,1121528810715144246),(685,631421661876476922446981882013),(703,9408965514402341593247),(716,4169450589554852831249),(721,563009332753899549),(722,131957436235919),(733,126456723136576),(736,138553901154425),(767,33853944816841031409844268),(768,1787965337157812228),(769,227806659853984634505198206984),(770,1842008532686258180),(771,77682782190773638266167432),(772,229254349103124),(773,14610298737421724516418),(774,1139534965237276850),(775,1017933926738911410),(776,3547445),(781,3514649),(782,3547417),(783,9408839379524156366998),(784,3350821),(785,127247965378616271093178393),(786,3481897),(788,3547433),(789,626465972009548977187404972164),(790,869298643609600052),(791,981897982156275784),(792,16644038776),(793,311994441502579288907440308268),(794,628949710622483077491944824987),(795,1878125302581207060),(796,71633466912563104508575769),(799,864770299802419225),(800,3383607),(804,6789117975588439728263),(805,9335034403677772824780),(808,3449161),(809,3547457),(810,8892344050210917417096),(811,4219216619733235869011128433573952),(813,3023177),(814,3481929),(815,68725181423645),(816,13540387581146570522690),(817,851279847053607069),(818,262470492037476332793191841836),(819,864771401797632064),(820,1679523),(821,17046364214),(823,5050891984291773236680654005968950),(825,1134987379439861884),(826,1143994578694602878),(828,626465972009548977187404972167),(829,3514721),(830,131951194325124),(832,99135754491495030840434713),(834,8892267487368790024334),(835,963850593599782998),(836,846763051541692509),(839,3481969),(840,1121498023382663192),(844,77380440005868694546383062),(845,80273342496822),(849,1035908187637710969),(850,684627416702812184),(851,1157562001888608368),(852,1008886589873487968),(854,235303877705788),(856,3416445),(858,85771571437633),(859,105563720646681),(860,8338910223147298562221),(867,1139547611097211049),(872,138554573168781),(875,111229993457173206344794153),(878,636377653938272567027515695273),(879,37554342147982323956710756263582728272),(885,5608377720134768689176),(891,1117012568181407864),(893,32071479521656860587651390155357560972),(896,5111763977042444903178739010257049),(906,136905372475561),(907,711649014467035166),(909,132506654974148),(912,689133764974657566),(918,1153060607996166317),(923,139103724306519),(924,9408978994412817498269),(925,1148557009375518910),(926,131402243891334),(927,4612122914324513988633),(929,9408924951217557463185),(931,1153054011731747021),(932,8523364128893101547655),(934,923346238124040346),(936,309519165997544756919495245870),(938,1148557008100139170),(940,31435465893739874790965256),(942,77077913299456171521073309),(943,828761848581095571),(944,1148557009174143191),(945,1966243),(946,9408924968812025708689),(948,9335137995815655211208),(950,1008892084880941081),(952,16913186940),(955,8892253978219175354504),(956,77077913371513766028787833),(962,8523404684932469547160),(964,9224389968032534266011),(965,584371778990724007074964283556),(966,140754200043701),(967,69823804974949734934708358),(968,89464347903039054343880729),(969,114912724025508),(970,89467041343860341947531289),(971,36889991858557752255602829653089403025),(972,1711473423597674603),(973,1139511872942481555),(974,9408979025751449280674),(975,77380661434348271983411359),(977,1017921280006226052),(978,77077323003645814291841183),(985,9445881516150522347727),(991,77380661164109754017267869),(998,981897982156210240),(1003,9445881516149381390512),(1004,860283745827127432),(1005,950367285595668612),(1006,99136086640987943144554504),(1007,140204713058524),(1008,968389381894357087),(1009,1153060609606656197),(1010,633901772789642017670159417489),(1011,140203907670182),(1012,1153061709319749822),(1013,959370087072440484),(1014,869296994543485073),(1016,1116972980930379896),(1017,77077544328550300773507217),(1018,6896281735733863683902935557881862),(1019,1139531116677685405),(1031,631422264494694302494345109649),(1038,981902380337037398),(1044,1008926177124515936),(1049,84627943648308485461057558),(1054,8855419053362740609158),(1056,4464440867097980248089),(1057,1153045214564843613),(1058,9408825870374541697174),(1059,85772108308545),(1066,828761848849604741),(1067,140204444541135),(1068,779213455781740692),(1069,1148524020670759074),(1070,1387155418501259289),(1071,4612172460519766851664),(1072,131401304367238),(1073,1153061708313116883),(1074,1153060609606951132),(1075,9335174030110903410785),(1076,8301958157964865077381),(1077,1153061709319864540),(1078,1121514514916573208),(1079,1148538315798208669),(1080,13614165527149926465544),(1081,37783101313563760603562032),(1082,9408924972110023606472),(1083,1387177408263856153),(1084,833250051756654632),(1085,1148557009912430812),(1086,869299742987010207),(1087,9408979015305954599074),(1088,17047683192),(1089,1148557009912299708),(1090,1148554807130529916),(1091,1157561999270871094),(1092,1148557007965921461),(1093,111229919670204060412805168),(1094,11400596804790783901776),(1095,9445881521097653362847),(1096,1157494381789249600),(1097,9445881521099398504638),(1098,3416405),(1099,833201119059836952),(1100,127008023060646),(1101,15167168549),(1102,833231906056503320),(1103,3449173),(1104,1153061709319610556),(1105,72240106916522971331068040),(1106,869296994543542434),(1107,1153060609002799292),(1108,136354877866039),(1109,7933005284632488460420),(1110,9408852893621573304462),(1111,9445872513899069612189),(1112,9445872513898667016349),(1113,9150454357554480742416),(1114,833250047327371304),(1115,3416373),(1116,828761849185075333),(1117,139653413339200),(1118,743140672324149268),(1119,110511187230806),(1120,84120693293128),(1121,3514709),(1122,140204713124024),(1123,140754199945385),(1124,8892199939422498881672),(1125,7121280983148990349448),(1126,9335052421375286984858),(1127,103064062397431580375326742),(1128,9408807865324162769049),(1129,77380587593332082769035432),(1130,169882935853116),(1131,563000534983155732),(1132,563003283292266521),(1133,4612100382582011887636),(1134,1148554810352263294),(1135,208919893876828),(1136,1153061709319880926),(1137,15168315597),(1138,8855455092055700259016),(1139,67708037108554362927185950),(1140,77378373727310567179542673),(1141,1148548761762881695),(1142,77380587570811335853113512),(1143,702645110458204181),(1144,631405037301751283229723435161),(1145,16980435107),(1146,1531292598487195668),(1147,77380661164111953577394321),(1148,77378373745322217581068447),(1149,86871619936321),(1150,563009333223923780),(1151,77380587498728999716487330),(1152,1121506818334842904),(1153,1135039062660972740),(1154,869296994542600208),(1155,208923115102268),(1156,869299739899117598),(1157,9408839391622005768371),(1158,229256563753020),(1159,563009333223923732),(1160,1067421837338255380),(1161,2793801),(1162,9408956492909435781240),(1163,139103389196489),(1164,139103389196452),(1165,1139534964633067667),(1166,869295895300423853),(1167,95668787273862),(1168,124258572673188),(1169,1071983720075215016),(1170,229254349103172),(1171,1153061709319880894),(1172,1148555905367113890),(1173,1153027620231053373),(1174,7674633757517367353480),(1175,702614874425565238),(1176,15503483006),(1177,15503769766),(1178,8117414164280441471121),(1179,17046683732),(1180,1153054011731607725),(1181,140754200043689),(1182,14362337334),(1183,631419243840446821342454792354),(1184,139104932602025),(1185,954868680629059609),(1186,9408961006405741625544),(1187,963875879883816985),(1188,12581147876616525348872),(1189,869298643609600157),(1190,9372026980363782438983),(1191,75566387103578757971460242),(1192,8191210140077953040531),(1193,111225344864159680946372625),(1194,3514697),(1195,9408965504507206820030),(1196,633902378470284645573112332408),(1197,14228119636),(1198,2080889),(1199,9408965510005369061569),(1200,1148557007093506210),(1201,810733705034899477),(1202,9445818439365111021713),(1203,1071983720074371111),(1204,1040455769877504071),(1205,8338666980381257539604),(1206,563000535318700052),(1207,4612100396326712680473),(1208,1040455772025454743),(1209,1265562078530674713),(1210,2150098843603716459575852614696964),(1211,633902378469951348412146450456),(1212,9334881263145278742681),(1213,139103388934308),(1214,208923115102300),(1215,1040433780048076967),(1216,1121528262100385878),(1217,99136086609449551411879944),(1218,99136086609449551411879961),(1219,544751954487240799467821211788),(1220,12885942336),(1221,1387155418031357977),(1222,1139548159443697837),(1223,186930197864468),(1224,105563586043929),(1225,154487558414356),(1226,139652204494903),(1227,1148544911861473446),(1228,77078356178957523251372194),(1229,124259109470341),(1230,105559626268697),(1231,117661971939383),(1232,7674638263315883761806),(1233,9482747966747794997303),(1234,138555177050236),(1235,1153027619828392103),(1236,8080633274370178130068),(1237,16912687228),(1238,1139516819536814132),(1239,77378373727300121617735825),(1240,124258908332187),(1241,136904298733752),(1242,1035937873579024425),(1243,124257968619629),(1244,1148550411634196648),(1245,841874186793285181288087486549),(1246,127008760733831),(1247,9408961006405741428833),(1248,1022420481855627428),(1249,99136086640974748669059080),(1250,1013431426018943123),(1251,9445881521095975510191),(1252,911223011752229737491532685329),(1253,9372026932528314458153),(1254,8191210148874180280465),(1255,62645041934840539475104434952243642416),(1256,8117526762517462917253),(1257,8855301943827497287845),(1258,8191286718314182787217),(1259,9408924975956904779938),(1260,8855391997672062066729),(1261,792725353370058887),(1262,127007888580741),(1263,9408979015304142626978),(1264,8523413693230765883526),(1265,15973802182),(1266,1134992872366907446),(1267,77380661380303427791585442),(1268,1080973869852729385),(1269,72241841135667323954593926),(1270,138004548583588),(1271,77380661294708645384437919),(1272,1148557007630377119),(1273,9482775003198496850098),(1274,9150589481488032718968),(1275,1265580221278101524),(1276,1144034165945630846),(1277,7674750854955835465861),(1278,9335065932723589333078),(1279,9445881489759759892639),(1280,6494033123002691993736),(1281,6383334645262242160775),(1282,1148557009039663292),(1283,633902074024950215651345023006),(1284,1753209),(1285,1148557009375576286),(1286,1148557009375445182),(1287,1711436584052072507),(1288,8228216236355917185054),(1289,9408979025201223557279),(1290,9408924972109620846768),(1291,9408965504507206680751),(1292,1157494381789184064),(1293,9408924972110828986569),(1294,1148557009375371469),(1295,1004420922859765790),(1296,99135754491495030974652441),(1297,7268863942938726662278),(1298,5172638446277990141194655717916862),(1299,17047404665),(1300,8117535783463230546077),(1301,8892262985418564313228),(1302,99136086532888357612363801),(1303,75566055071188231870718099),(1304,999917329072046230),(1305,76473265944715673285705885),(1306,9408924967160811716770),(1307,9335119967121145446562),(1308,9408961006405741690977),(1309,77380661380303426583543967),(1310,5192928280800835009900675947815069),(1311,13909408034862441865241),(1312,1130504673687797908),(1313,8523395679381877997718),(1314,1134960438653132854),(1315,1017926228882399405),(1316,8080520668436440973452),(1317,1040455772025454726),(1318,77380661420845722727334094),(1319,1148557009375387855),(1320,9445881522747390787746),(1321,6493970066010503446663),(1322,140204713058492),(1323,1144046262788169902),(1324,136905372475576),(1325,1148554810150936802),(1326,8117414164280441520273),(1327,981886983952621719),(1328,13154680941),(1329,77077544414110445611589794),(1330,9372026980363782176934),(1331,132506654777517),(1332,1121527164602957921),(1333,15839584420),(1334,140204444623032),(1335,6789108968389319204997),(1336,15839584452),(1337,9335070422577039343748),(1338,1711494860383158341),(1339,139104932995256),(1340,828761849185149061),(1341,1148557007496159389),(1342,136905171460193),(1343,58337681405932864185581713),(1344,1697903792319922201),(1345,137454457340082),(1346,1148550411634532553),(1347,1144046262788145329),(1348,1017930077441392789),(1349,139104932602037),(1350,9445881505701805940886),(1351,9445818456959444811921),(1352,1062973768954380456),(1353,1148544913740783817),(1354,6936804533561963102321),(1355,9445881521099398504670),(1356,111225344864159681416273961),(1357,9445881514501254799550),(1358,9445881516150522241214),(1359,7674561686727914750087),(1360,15033426016),(1361,1148557007965921437),(1362,7822320313293814014121),(1363,9445881514501254660255),(1364,1148550410023739551),(1365,16644751480),(1366,1148557006959247517),(1367,9372067487464949284888),(1368,6678482547142590365841),(1369,1148557009912316094),(1370,238047824478228),(1371,11363757346092111798297),(1372,76775645023140106882039943),(1373,8191322758108935348359),(1374,139104396001444),(1375,1884247),(1376,8744680027829260558468),(1377,9445872513350387859624),(1378,1261089810957910024),(1379,8191322758109539254407),(1380,126458199482470),(1381,77380144857966262831538351),(1382,2031830),(1383,15503753380),(1384,9408852908469007302810),(1385,1135039063399170237),(1386,117106042126360),(1387,2695489),(1388,1878069770600489028),(1389,206716307120201),(1390,981897982155882520),(1391,136903492550680),(1392,9408979020803647176866),(1393,9445881522746383933602),(1394,9408852905719624155286),(1395,1148524020670759033),(1396,7822338331541218173093),(1397,9445818456959444689053),(1398,139103388999853),(1399,136894969708568),(1400,9150292209824074612856),(1401,1126024166355148978),(1402,15503491181),(1403,1121435893996371993),(1404,7121289988699245977733),(1405,9482747976646218530880),(1406,9408807865323961442454),(1407,140204444491960),(1408,140204444229813),(1409,1531292599292960788),(1410,126458870620256),(1411,127008022798471),(1412,1148554810352263394),(1413,9408852910117939150934),(1414,14647097636781151133702),(1415,140204443983974),(1416,105565935476894),(1417,954848891298914397),(1418,111225344864159682557190192),(1419,59847953106111429574983815),(1420,9335047910074916995096),(1421,77380661375799826956148886),(1422,77378373727307819205804189),(1423,828759099802173573),(1424,343044507381960894788538155750727353606292),(1425,9445750887020169248941),(1426,864795044384989340),(1427,1040455773166289031),(1428,1040455773166313607),(1429,123159664599136),(1430,963883583378350217),(1431,130857387704455),(1432,8523395679382683246727),(1433,1148550411634614491),(1434,80273342496881),(1435,954875284611965077),(1436,1121520016099434630),(1437,7932928701447986643080),(1438,4612122914324849532953),(1439,1711436585126027349),(1440,89464347903039054343864345),(1441,8781690634858912858247),(1442,1335320),(1443,140203907670214),(1444,1148557008704381135),(1445,14610330271413866733609),(1446,14610298723676822274079),(1447,7121289988698641997972),(1448,9408979015306290380975),(1449,1035913686403563617),(1450,111225344855152482161532969),(1451,477899565477699965141404532760),(1452,119860593524790),(1453,1035947774888738918),(1454,139653412798519),(1455,1157562006384599094),(1456,1335350),(1457,1148522919883980959),(1458,124258304303237),(1459,684593876228808725),(1460,810731501515096085),(1461,59243416400319521383055493),(1462,9408965504507206557855),(1463,9408924972110761762992),(1464,127006747828393),(1465,6457121613859492298888),(1466,4462608014786254088084278891085960),(1467,36890438091371539232572340068531896455),(1468,626464157218677831915835392145),(1469,9335047910077265846336),(1470,9445602264933125693585),(1471,7315431461),(1472,77380587633858429484122274),(1473,1144050654592942212),(1474,9371648620262064889941),(1475,55617081744409742328144007),(1476,8523350635138126258308),(1477,1153061707239350462),(1478,1067455377946484898),(1479,76171181955672715442585733),(1480,1116979577060335645),(1481,1035908187637710935),(1482,139653413519486),(1483,529900603873446858035872211110),(1484,139103724478633),(1485,1085494518957334694),(1486,9150598491985956544632),(1487,10201538584),(1488,9187397392995724763268),(1489,2031703),(1490,636377351706817655673439297705),(1491,76171182090807096301387908),(1492,1080973869852729398),(1493,815249950523097250),(1494,8265145769249046364316),(1495,140204444623079),(1496,76473819441644812828483746),(1497,8818331890087829471368),(1498,631424986754742959875395149974),(1499,2535563671855448907461402672087084),(1500,9335169517714511872120),(1501,1157564208629350464),(1502,3394583751268568899604),(1503,136899465904182),(1504,1148557006153965730),(1505,136895640698934),(1506,860284847150874779),(1508,99136086609449551411879953),(1509,1153061709319626942),(1510,9298167940976408625307),(1511,9408965508355027689662),(1512,851279296895164548),(1513,6862963503626974257287),(1514,995412629462950021),(1515,1040455772025454739),(1516,8892407130847169839230),(1517,5111692163522885431019296615661704),(1518,1153060609606656157),(1519,810742502202318983),(1520,1062973768954421416),(1521,8744603462786566275220),(1522,563009333559468052),(1523,4612172460519162552345),(1524,72241841135667323954593925),(1526,111225344864155832655675433),(1527,631421661876679606973020651655),(1528,14228070484),(1529,9445872508950931841197),(1530,139654620708967),(1531,9335119974269850337366),(1532,8486484173537817460935),(1533,17047683126),(1534,16644882552),(1535,2031743),(1536,2081016),(1537,139647775719556),(1538,711652314142883973),(1539,9408970004258476425420),(1540,1148544913740849359),(1541,126456723087424),(1542,626472622134718654160500687036),(1543,140203907670151),(1544,139102583947318),(1545,11806479192865823432752),(1546,77378373754333815016538269),(1547,9298240001317346287749),(1548,12986944727638283509791),(1549,80273342496889),(1550,17114095737),(1551,631424382291869182459486142654),(1552,80273342496855),(1553,1143994578694602873),(1554,6936754980772325261457),(1555,1116982327584538756),(1556,98968060420242),(1557,7932757550916841644097),(1558,9408807866973765755030),(1559,1711436583985127484),(1560,1008922878186553465),(1561,1080963426908545158),(1562,9372026980363782439110),(1563,1144046262788145343),(1564,12987070831177568526416),(1565,59244191195098563556245637),(1566,132506655056079),(1567,17047535742),(1568,932341889620869256),(1569,132506319429828),(1570,96718677764131257546350633),(1571,17046683751),(1572,58337607600936672474448031),(1573,995397782834733202),(1574,89464975092337560468619289),(1575,136905372475573),(1576,8855504620655411175605),(1577,9408924972110761820336),(1578,963850593599783039),(1579,9445854480256892043432),(1580,1017931177758515355),(1581,1139528367697362984),(1582,1878069770600489020),(1583,1062973771504853198),(1584,9298122900030184718422),(1585,571994192466255513928947007620),(1586,76776087835077566113988807),(1587,9408979012007554154658),(1588,9408979012007553679517),(1589,126035128763687424691183637),(1590,132506654974153),(1591,9408852909568586023105),(1592,41874921398445464383470955333569020037),(1593,124258304163973),(1596,16912449657),(1597,9408970012505484394658),(1599,129757876035789),(1600,1153061707037786271),(1601,111531929723626091821998105),(1602,616563959199603171693353574425),(1603,9298113844446847803421),(1604,131956831289399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598598,get4 s2598598 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598598 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c1db836706a5 0x79400589230996 0x9c0c780d5038e 0x2f5c06a4bc78992) (w 0x2b3c544802906ce 0x414264866f178e 0xd5c57b436789fa 0x9a412987a11512)) (q (w 0x1b64264841306ce 0xcd21b3c4fd020a 0x2f440f284cb0e9a 0x27c3d08273031e) (w 0x8b406980d5167a 0x2a243d68253004e 0xd9c3d5842f0856 0x41436c84fd0f52))) (q (q (w 0x17742a040d38992 0xcbc29041058be2 0x63c2648acf099a 0x15041de89a086cf) (w 0xa1a1dec1c714ae 0x2a443688521073a 0x13340f48be2850f 0x2b414384fd90b2)) (q (w 0x118c32f88d70dfa 0x8b414f87a90f12 0x2d62143c7a10f72 0x944096466f8d72) (w 0x1bf447782ca8d73 0x176c33542cb93ca 0x2166486868a8e9b 0x1eaa486cc831629)))) (q (q (q (w 0x279621d84250e6e 0x73452bc08b0c19 0x292c3c2829116b2 0x132431580050006) (w 0x71c5484af79822 0x2bdc1b985190a82 0x11d45d64af78992 0x277c3f483e916b2)) (q (w 0x1d0442b8bc110fe 0x1da44694bd78bd2 0x24ec3c68bd715ee 0x132453484bd0bd2) (w 0x234e4f28c110866 0x2e645d8876910c9 0x1b64469899c95ef 0x234e4f28c110866))) (q (q (w 0x27963d08c850f69 0x3042561c7691585 0x30425d8c439085e 0x234c3d684370856) (w 0x2c2433548d39762 0x10ac3d584c91763 0x12ec2af4bd78f5a 0x13340c68a9097c7)) (q (w 0xdcc4818521066a 0x13740e3819f06a6 0xd4e264892309be 0x132c26680250d71) (w 0x55c2a486fd0a0a 0x1e8410986230d1a 0x110436c84c90f1a 0x2f0c3b987b509e6))))) (q (q (q (q (w 0x10ac5eb83530a46 0x34c3d68437087a 0x1ae646987b90b16 0x132c26683231179) (w 0x115c29b823e917b 0x4b43c4894b0556 0x1b4432f86fd024a 0x8b45b48279117a)) (q (w 0x1ea43a084c90d72 0x10ac5eb83530882 0x34c3d68437087a 0x115e46987b90b16) (w 0x844e1809b0d75 0xcd432e832303be 0xe7433689030a42 0x2da445e84010da2))) (q (q (w 0x1b6402987a9045a 0x1ae622d87b509e6 0x11e42658ae90999 0x55c2a486fd0a0a) (w 0x1e8410986230d1a 0x115c26186b90f1a 0x13cc22086d90992 0x148c5e187730f6a)) (q (w 0x10f42158bd706a6 0x1d3446987ad086e 0x115e3d6842b0f56 0x8b4590865f0df9) (w 0x131460b824b1712 0x1ee426485890be6 0x1ea4215843d11a6 0x1ae622b87ad086e)))) (q (q (q (w 0x197c22d8b210df9 0x2da43d0829f11ae 0x231c49d80d3045a 0x234c3dc86b90b16) (w 0x110421b87a9087a 0x1eac5d884570f5a 0x115e26487ad0856 0x1a441168b3d0f41)) (q (w 0x1ee42c588c71276 0x24f2348c45711a6 0x8b459e86d90866 0x15443d084cd0306) (w 0x1ee458487bb0be2 0x132422b8a6911a6 0xe5c59046b98d22 0x2c823a6cb89066a))) (q (q (w 0x1d345388903073a 0x2e240ae86fd0e9b 0x115c21984430496 0x234c3488589182e) (w 0x1e843d486b90992 0x2dc45d28b888497 0x2cf444347898992 0x110c21786d90f56)) (q (w 0x10cc5b44887845a 0x232c0248b2d0c06 0x30d40e6819b066e 0xf1c23185dd020a) (w 0xdcc19187b50f4e 0x29a43c48887066a 0x162460b87b908ae 0x234c3d486b90d22)))))) (q (q (q (q (q (w 0x2cf436c46038992 0x1ee43d0824b117b 0x305c3c4822d08ae 0x1a4426486b90b12) (w 0x512125c8d30f52 0x81438e87ab083a 0x30dc246849b092a 0xdcc42f8105186a)) (q (w 0x1eec53889030a0a 0xf1c12585dd0c06 0x1ed43c488870f4e 0x1a442c486b9182e) (w 0x234c3dc87a908c6 0x92e264845714d2 0x10943d58b5f1275 0x10ec36c899d0496))) (q (q (w 0x2162125c4570496 0x2efc3d48bed08c6 0x84c14f82790876 0x1324534852305f2) (w 0x1ed4116824b0ee6 0x125646987b908ae 0x1d0449485930cdd 0x19bc0458af28937)) (q (w 0x2c00183670396 0x234c21c849b0f1e 0x215c2db88dd0496 0x132422b8a690a6e) (w 0x1b441ce81248937 0x1fb45f08b59021a 0x1c7448483111902 0xa5c0b0814f0d76)))) (q (q (q (w 0x1ea432f873f0dfa 0x1e8413a86d90936 0x92c3a084c9092a 0x16dc46e8857045a) (w 0x1ee4069858908ae 0x26c4095449591a6 0x2a442e5839d082a 0x180e0e582e50b2a)) (q (w 0x147426583970259 0x14dc1d0860303a2 0xffa301c4c914d2 0xc8c516866f9226) (w 0x1bf414b86031206 0x118c5b4865f0e7e 0x1b643d387a9078e 0x10cc217842518ae))) (q (q (w 0x13242c480d3092a 0x8b412587730e82 0x115c2db88dd0f6a 0x1e9a069c8d30f72) (w 0x10cc21786d913ca 0x1256125877308ae 0x16e424a849b050d 0x2374069858b0bba)) (q (w 0x115c53488d30b6e 0x19ac069c24b0992 0x4142b08540850f 0x71c19a8373071e) (w 0x132c5f08a910056 0x1e840ba8639092b 0x118c5b48b3d12d6 0x10bc21286d90f52))))) (q (q (q (q (w 0x34c14387ab0866 0x29a446987b9045a 0x34e12584c908ae 0x8140a781450e39) (w 0x106420e8291186e 0x2c042f880850f0a 0x29a425e88d30f1a 0x109406984c908ae)) (q (w 0x92c21986d9085e 0x115c21986d9133a 0x14141b5868a850f 0xf1c279887317da) (w 0x9bc2aa87b50426 0x148c25e87a7088a 0x1dcc264845714d2 0x234c3dc80d30496))) (q (q (w 0xdae14387ab0f52 0x110c24dc1630db1 0x27921b5c45706d6 0x10e436c87a71762) (w 0x115c3d0836b0876 0x1eac12587730992 0x2c04335436b850e 0x34c14387ab06d6)) (q (w 0x2c0446e89e4850f 0x92c3b984570b6e 0x1e9c21d86d901a6 0x10943d5866b0872) (w 0x1ee414384630f52 0x4a069c45711a6 0x31ac492424b87ea 0x2fb446b868b050f)))) (q (q (q (w 0x118c109829f0dc2 0x1484548436b8dc6 0x212c59e881087eb 0x196c4c244578dda) (w 0xcdc1e384f30a8e 0xd1461a85050f82 0x71c29b85391522 0x1dd43e785230992)) (q (w 0x1afc2cc87f8868b 0x17e22aac77b1022 0x222dcc58b0856 0x269441746038662) (w 0x127e24f8b8a8c73 0x2a0a32dc009174d 0x265a226c597089a 0x30459a45978336))) (q (q (w 0x177449d466b93a2 0x1c1406b87068d23 0xd2c259841e8d73 0x217e625812290b3) (w 0x101a439c42f0ff9 0x1fea443c4e3036a 0x34a465c8050e6e 0x244e41288d38b06)) (q (w 0x24960ba8323159d 0xc8c38d8bd90341 0x265e1c486648e37 0x1e8a4d2cbcd0245) (w 0x279600189c3866a 0x196444a868907fd 0xc525833706be 0xc8c01283991386))))))) (q (q (q (q (q (q (w 0x1c4c56784cd1512 0x262c43b829702ea 0xfe405a805310ba 0x13240d28241100e) (w 0x29a621986f28d13 0x26c40914ae99226 0x2f6428883f103a2 0x213401283990a5a)) (q (w 0x13cc56784cd1512 0x1a2414b81750e26 0x2ba442e898b10ee 0x201c48983f90ede) (w 0x2aba344c1a10992 0x162c62b80b505f2 0x1334191855107fe 0x13241208913159e))) (q (q (w 0x9c0914aaf8342 0x1c4c3d1810f1296 0x564191871b0e6a 0x2cf41ff80e10faa) (w 0x8c57480b51066 0x14b44188463155e 0x201c489876f0856 0x132406981a50482)) (q (w 0x18f4461861b0342 0xf2c2a540238d12 0x7c04a89cb0d96 0xe641c98acf031e) (w 0xfd454883a10a0a 0x13cc0e381f9040a 0x8c42680850522 0x148c344863b0d1e)))) (q (q (q (w 0xfe42cd84c90342 0x8e0d28241100e 0x27e41e5c00514ad 0x14e454885190c56) (w 0xfd626481c7039a 0x150452583730cf1 0x2b0a2a5c4c90522 0xfd42a586798bca)) (q (w 0x214c48983f90342 0x8e12081a50046 0xc2a1fac42b1225 0x2e9c1b98c37150e) (w 0x13240d08c170d13 0x1c6e14b827307f2 0x1cd6489816314d1 0x1cd44e5c42b1061))) (q (q (w 0x1c6c39f47359226 0x10ac41884330de6 0x1cd43ea894110a6 0x8c3c389130a8a) (w 0x214c3538af68e37 0x1f541fc876f167a 0x1e1c38d884d0e2a 0x272c4898a690046)) (q (w 0x10cc48940239226 0x1c6e6198a948e2b 0x17a43b7c08506a2 0x313c3c682b7109a) (w 0x69439a87d504d2 0x8c116891307f2 0x1f5415b8aa48e6b 0x1e1c011822d07f2))))) (q (q (q (q (w 0x1c5437981630e6a 0x181a011c3f51062 0x2e245b886dd0042 0x1c4a303c4c9118e) (w 0xfd4418802302b2 0x244c21787150de6 0x15442664023926e 0xcbc56987ea87eb)) (q (w 0xcbe26484cd159e 0x1e2219cc47f0671 0x1b9236ec4c9182e 0x15f4011471591a6) (w 0x1e1e4698aee8e6b 0x34a3c4c57d01a5 0x214e34887eb8e6a 0x1b92489c8d31031))) (q (q (w 0x244c06985830882 0xa7c14388d6926f 0x24941fe428788c6 0x1aac308889f048a) (w 0x132460b49cb8d5e 0x1cd24fcc59b0a8a 0x295e13b80d314da 0x31844fc84c90e99)) (q (w 0x235c056859b07f2 0x118c3e2822d053e 0x1d3613b8a57103e 0x166c13b83f90db9) (w 0x234c3a68701118e 0x2d143c383f90b36 0x1c06221893710a6 0x1c043b8824f0fd5)))) (q (q (q (w 0x10bc303424f8e2a 0x1c06127878707f2 0x16c420c85970565 0x1cd42e8858d14a2) (w 0x118c23286f10d9a 0x34c5a2824f0f0e 0x165e127886d08b6 0x8b42cb829f1395)) (q (w 0xa7c2d087870e02 0x165e380822d0b2e 0x12ac306828b1565 0x146463f887a8517) (w 0x215c531828b15ba 0x1c065cc84c9049e 0x1d362c8823d1505 0x165c37887010fd5))) (q (q (w 0x2ecc26f4597968a 0x165a380c97f03a2 0x1b6a2cbc24f0866 0x93c219859710a6) (w 0x13242a984ba849f 0x2f8c26186988aa7 0x1cd2261c58b0992 0x10ac38a459795fe)) (q (w 0x150449147878dce 0x24de29a8a9a90db 0x1e1c22084331225 0x18ac1e580088883) (w 0x26c28e8be08f0f 0x18a42804237846e 0x15343ac86950646 0x8dc35e821500a2)))))) (q (q (q (q (q (w 0x110c3e084f304de 0x10ec3e187cf0eea 0x2b3c4788ac08a03 0xc8c37f871f14e2) (w 0x1443ac815b02a2 0x14dc3ba84f3168a 0xc5d383a10a02 0x29f4291839f0f1e)) (q (w 0x15f4011885711ca 0x118c26484bd01a6 0x10ec3e180d70362 0x1f041e384330f8a) (w 0x93c3e784410886 0x7440c489208a9b 0x153435e82370472 0xfdc280858b13e6))) (q (q (w 0xc5d383770742 0x148c29b839f0016 0x29f442b878f11ca 0x15f423180230992) (w 0x1f0c1e380d70362 0x110c21d87c50f82 0x93c06987cf0866 0x8de5a28441097a)) (q (w 0x13241cfcb090e69 0x8de11b850181a6 0x34c2a6cb010e69 0x162c2ee87348eb3) (w 0x8de11b80d304ea 0x9d642b85390a95 0x5d40d3888b0999 0x197434782490fba)))) (q (q (q (w 0xffc338866d0c22 0x29920d3c4f3078e 0x23c306879d1852 0x169c5258487175a) (w 0x29c400280030a32 0x258c0d3832314e6 0x2bbc11682751632 0x12f42f484250f1a)) (q (w 0x1b6c369824f0daa 0x1bb446986e506ae 0x8dc53e85230992 0x1222047c45b0882) (w 0x110425e858515aa 0xc4411488608c1b 0x252c175814513de 0x2f841ce8c068453))) (q (q (w 0x1aca445c3110b96 0x268442d491382a2 0x1cf4489888b0602 0x10741a882290d9e) (w 0x14dc4a584c9097a 0xe5c3ed43018da6 0x25c4001841f174e 0x14d447283011496)) (q (w 0x2a42180c4bd0992 0x10456e81cb073a 0x105425589331496 0x14d42c583010832) (w 0x183421287eb0bba 0x234c37283570db6 0x8dc53e84c9049e 0x1c6a020c08f0882))))) (q (q (q (q (w 0x2142448351056e 0x1041348b01084a 0x110425e824f011e 0x234c37283570db6) (w 0x1dba020c2370dda 0x2a2c58082b7084a 0x1b7c148408f84d2 0x1324378808508c6)) (q (w 0xa4637186ed0a46 0x14642c780090c55 0xafc47682750b62 0x1b6c12782910bd2) (w 0x110453e84c9046e 0x1cf404989128603 0x107420c82290d9e 0x14dc3698a4b00d6))) (q (q (w 0x2c06a812c882b 0x17745d383a1082a 0x12f4264853511ca 0x21fc53e85371296) (w 0x1b54279808f0602 0xd5c37683c7049e 0x1b940208adf0db6 0x110411b86d311a6)) (q (w 0x4b400e8092882b 0x1b3c39e891300da 0x292c20e84190452 0x23944a584150006) (w 0xc042ee85350a6e 0x1b4c25e808f15be 0x234c37283570db6 0x1b5437684f3078e)))) (q (q (q (w 0x8dc53e84c9049e 0x2bba00ec0410882 0x1b4c43f86f10cbe 0x23e11682370db6) (w 0x9d428c81cd0f0d 0xa442f488ed0a96 0xf1c37283570db6 0x132412786d509e6)) (q (w 0x1b34047844114fa 0x8dc3768041003a 0x34c56f854d11a6 0x140411b88d30db6) (w 0x7448086e0803b 0x1fca00ec23701a6 0x2c243f540418686 0x8a60ef8be0811f))) (q (q (w 0x27ca11bcba1159d 0x50213ac5371756 0x8e462c8a83051e 0x17e425c852d03a2) (w 0x162c21d83f704ea 0x12f4127818f04de 0x132400e82f9168a 0x9d61bb844114fa)) (q (w 0x296a0e7c1cf159d 0x54c00e428f93d6 0x9d419a42918882 0x299c2a88a71099a) (w 0xc005843b0b16 0x93c137844313d6 0x9d6264844114fa 0x14dc0ae88f10e0d)))))))) (q (q (q (q (q (q (q (w 0x1c9c39082750bf2 0x162c4f580030522 0x2d1425e826f0886 0x93c38a859b05f2) (w 0x234c53e84c9003a 0x23941cd42758882 0xbcc03e8acf046e 0x59412286c102ea)) (q (w 0x26f407686950c22 0x1fec4f58bed0006 0x132438a82f9097a 0xa7c2208a7d0a46) (w 0x207c1098275045a 0x93c469877d003a 0x234c39387150886 0x1104264808f02a6))) (q (q (w 0x10cc3674237803a 0x8da180c23704eb 0x148c1b543438866 0x1b542178a7d084a) (w 0x1104127822d0686 0x16721a1c237003a 0x2fb434586b115ea 0x741098a7d0a46)) (q (w 0x8dc21786d50dc2 0x11043718463049e 0xd4407a8a4286d7 0x6340d48c2b0322) (w 0x1304246836b02ea 0x13cc1e386e308c6 0x1a4c33d86950c52 0x84c53e852317da)))) (q (q (q (w 0x10bc370801d0882 0x2b5412786d5046e 0x2ac11b84130b0a 0x8dc00e8441108e) (w 0xd0e11b84330686 0xc041a184330dd9 0x8de2808291046e 0x9bc31587e314e5)) (q (w 0xc2c685d1118a 0x110c21d828f0ee2 0x10cc11b824f0992 0x8e42268adc8523) (w 0xac45c081d107d2 0x231429b827915da 0x29f442b858d0ba2 0x93c14886f10992))) (q (q (w 0x7417c8b450882 0x760698735046e 0x50a11bc5d114a1 0x3092127c08105de) (w 0x42c12784610cc6 0x1c423040bf817e 0x25a148c24f0246 0xc065438541040a)) (q (w 0xd0e2958383069d 0x26404981dd00f5 0x776007883c80f7 0xd3e23c89c508de) (w 0x2e9a0eec01303b9 0xdae264835317d2 0x319411f81cd1245 0x2e9c11d83771506))))) (q (q (q (q (w 0x8fe04284c90cfa 0x73a129c2531511 0x319404241cf8992 0x6241268a8318f6) (w 0xdac1bb83f7039e 0x9b44f5800b02de 0x9442da439b8992 0xfde48c851908ee)) (q (w 0x16c429c858f0c95 0x169c4a7441591fe 0x934128841508da 0xfdc19a8acf14e2) (w 0x2c001839b15da 0x9b40b784c913d6 0x2a40a186b682df 0x11ec2d3807b1506))) (q (q (w 0x8ec5388699003a 0xfdc33e806b066a 0x248c26f81fd03f6 0x2cbc59c83b5075a) (w 0x5bc1a989e30992 0x7407c84450b12 0x1b02035c22d04da 0x35c40f87fb0b32)) (q (w 0x9401080950aaa 0x133456785050646 0x7f41d6806b031a 0x137c25d8c5b1672) (w 0xd4c4f18b2f1246 0x8b4136858902de 0x7407c84450992 0x34c22285010b2e)))) (q (q (q (w 0xa22035c01d01f2 0x1ae069806b087a 0x1ee069857d0341 0x1ca419b855b0109) (w 0x189c4aa814d06be 0xc8c0ba81891682 0x1c242828a71099a 0x188c34681570a92)) (q (w 0x8b441584f30426 0x1ff402987570992 0xe7c291801d0efe 0x181c26480d300f6) (w 0x1ee215842f045a 0x255443d894d06bd 0xcd43138373072e 0xc8c0ba818d035e))) (q (q (w 0x13241168a71099a 0x239a04ac01d00a6 0x10640a681fb03fa 0x278c26f8923083a) (w 0x25428285490a46 0x13cc10986230d1a 0x1dfc03d86791056 0x10bc30387fd0f8e)) (q (w 0x74264806b0856 0x10ac3e2406b845a 0x12c4470407b8f8e 0x109414440958a6a) (w 0x1ae069806b086e 0x2a6270804309bd 0x73c2668ad304bd 0xd4411f818d1512)))))) (q (q (q (q (q (w 0x17740b7c085082e 0x162c26486070bd2 0x234c40c8425085e 0x8b40358c4f04d2) (w 0x8b403582691366 0x3e40b7844480d7 0x313c03584bd003a 0x162c2f48b010992)) (q (w 0x8b20b7c22d04d2 0x243400e41a18eb2 0x1ac53e852309e6 0x740b1806a83fb) (w 0x936642801c847f 0x162459b80031445 0x12ac5c58903174e 0x1324212822d06ee))) (q (q (w 0x9a60a7871e84a3 0x196c0e7818908c2 0x215c264835704a2 0x14dc33187c5084a) (w 0x74469823f14fa 0x2c3c116806b0342 0x94626a87890046 0x9442e88b7b06fd)) (q (w 0x8fc53e88570a6e 0x8c58781a100d6 0x8c4df84d50f12 0x29f2128c06b0f12) (w 0x1ac264818307ea 0x1112144c22d118e 0xe6e0688c331652 0x19f21dac2c50bf1)))) (q (q (q (w 0x2cb42fc83510f36 0x14dc58f84e10382 0x5c40cd81f90a72 0x14dc1da439b8736) (w 0x135a1dac17104b2 0x30cc17a83bb01ea 0x80c1da85bd0a82 0xbd62b4856b0ac6)) (q (w 0x5c417a80d10889 0xa2453e82030736 0x7407c826d118e 0xd5c03584bd045a) (w 0x1aa0b8c2510342 0xce40ee428994fa 0xbd63b18b6310de 0x2fbc20483a10255))) (q (q (w 0xbc411c828d1506 0x1094068828f05ea 0x198c0b881a106ae 0x13243b1822d0406) (w 0xa2412885c30a6a 0x80e0b1801c8257 0x2d8c4d0813709f9 0x82410a86bd04d2)) (q (w 0x8fc3ba87cf03fa 0x162c472812b04a6 0x12f411685bd0a6a 0x740b8835700d6) (w 0x132412887630342 0x1fac5d787eb0512 0x5c64a287348257 0x740d0812b1321))))) (q (q (q (q (w 0xcbc36e412b80d6 0x8b4463826d0306 0x7f64c088008343 0x8fe3b8842f1009) (w 0x4ac469850103f9 0x10e421287fa84a3 0x166c2a281a084a7 0x58c3e041a184a2)) (q (w 0x74129816f0513 0x4ac469806b0342 0x8c580894682df 0x34c00e822d0afa) (w 0x234c0b7842f00d6 0x1fe4217880882df 0xa2c31741a184a6 0x14dc15881d107d2))) (q (q (w 0x2bb43c4802310ae 0x1ac11684c914fa 0x8fc12885450ec6 0xa36217812b02de) (w 0x5bc11f85d10fd5 0x8e4226428f8256 0x14dc47f81d103ba 0x8c576891710ae)) (q (w 0xa3c3c484c914fa 0x8fc06b828d0ff6 0x1d8c095806b045a 0x1ae0b782510a8a) (w 0x4ac03585830341 0xfa40ee406b81a6 0x21fc4ef879d0896 0x174426a8b0f18ae)))) (q (q (q (w 0x1ac12085450b1a 0x11d40ac86b88257 0x21fc4ef83e903ba 0x14d409588c504f2) (w 0x90439b825314fa 0x2c3c035801d01f2 0x4ae2a2802309aa 0xfa42d8844b03b9)) (q (w 0x1f120b7c58d0ba2 0x7407c87370406 0x68421782888343 0x4ae00e812b1282) (w 0x106425588870c5d 0x29dc2e8842f149e 0x28e413c89470a52 0x4ac1ef81fd14ee))) (q (q (w 0x7407c82410e6e 0x2062095c02300d6 0x1cdc2cd88cb087a 0x21ca0d0c01d01f2) (w 0x15f409581a10856 0xf2c315412b81a6 0x294428c8b0a8343 0x7f62f3875310f6)) (q (w 0x111439b80d30e6a 0x4ac1ab801d01f2 0x13240b58a7084a3 0x27f45a4873482d7) (w 0x1cdc069844504a2 0x4ac1ab801d01f2 0x6cc5ef891e84a3 0x14e42c582539266))))))) (q (q (q (q (q (q (w 0x207428d85a9076e 0x11c423e8a71159e 0x10dc40c8a7d081a 0x1ac120873704a2) (w 0x94a144c01d01f2 0x1ac12083b70a72 0xc4ee878e84a7 0xa145f7428d8992)) (q (w 0x21ec528816f0a32 0x132439681d10a82 0xfb42c78a82851f 0xbd45fb8c5e85eb) (w 0x2c14781cd0116 0xa340c781b313c2 0x1d4c2c5872d04a6 0x3e403582410e6e))) (q (q (w 0x2e5a0d9c4c9003a 0x15045438c3503fe 0xdec1f7874c83ff 0x14e449981d1033a) (w 0x2e640c281ff076e 0x17443e28c850efa 0xd5c0d985890bd2 0x29f426487530256)) (q (w 0x10dc40c8867103e 0x7407c873704a2 0x215c39a41b38512 0x16c2147c0d3051b) (w 0x1f1404585e9055a 0x1df43c7824d0016 0x3e403582410e6e 0x2e2648357003a)))) (q (q (q (w 0x734142816f0a81 0x25fc16687008117 0x29c466800b0116 0xa3c40e858f05ea) (w 0x73c567897b0816 0x219c40f82890366 0x94421b881914fa 0x90439b87530992)) (q (w 0xd5c00e80f900d6 0x120c0ee400b8256 0x298c39a408b88ea 0x23cc26480d31732) (w 0x179457b8ac2814f 0x2c212812b06ae 0x6840ee416f91e6 0x71c43d886c8343))) (q (q (w 0x14645388a91072e 0x1ac12080a70342 0x2c212812b06ae 0x772053c16f0992) (w 0x248c28c85410516 0x132403582411522 0x1db2095c1cd0396 0x29f422c87c70116)) (q (w 0x26c461a85410832 0x10ac00e83f10516 0x25042c881cd0992 0x2c0b780a70256) (w 0xc6c1f9874c8343 0x14640e78a71030a 0x4ac58381a103ba 0x5bc479800b014e))))) (q (q (q (q (w 0x772005c0d3051a 0x21fc053c47108fa 0x5be11e824a8257 0xffa0d0c2050279) (w 0x184446186af14ea 0x25ac0ba82490c7a 0x202426480b508c6 0x2064035801d0872)) (q (w 0x2c11f842f087a 0x6ce069858306ae 0x8f600e88d900d5 0x1aa11fc1590039) (w 0x10ac404424b8cbe 0x8fc31c824b1016 0x109440c423f8016 0x208a125c23f086e))) (q (q (w 0x1094125800b047a 0x30dc0d0423d847e 0x42c0798373020a 0x9cc60b8673174e) (w 0x2c49d8885160e 0x502082c4c90366 0x107420c8c370c6a 0x13240428785082e)) (q (w 0x252c11483108343 0x14dc25a82eb13de 0x4140d082298bba 0x1ac120801d01f2) (w 0x1324005876b0366 0x4140a78732820b 0x7400584bd0a8a 0x212a082ca7d084a)))) (q (q (q (w 0x2c0698105073e 0x58c3e941058992 0x2c00e8711020a 0x77c32b863e820b) (w 0x5ac29080050042 0x2c00e8903174e 0x187a0b5c4c90366 0x5fc33e81d101e6)) (q (w 0x2c1c0b581cf030a 0x29f429b874507f2 0x6cc264885711ca 0x2cf4508871f097a) (w 0x6862db806b003a 0x20cc19186370c2d 0xc0211fc0b5034e 0x94c1d0824b91ca))) (q (q (w 0x25ac0c2817f174e 0x5840d086bd0b72 0x2c11f8775029e 0x118c05a83f9097a) (w 0x151453e85230992 0x1ac00e8b3d0f82 0x12d430f41a18366 0xe840bf830114c6)) (q (w 0x1af43a2816b039e 0xbcc472801d02c2 0x12f40d984c914fa 0x2b3c5c68a7082d7) (w 0x69c25a83230c3e 0x315c3ba83450bf2 0x12f4005824102d6 0x7403580b507f2)))))) (q (q (q (q (q (w 0x13243a281b30f82 0x1c7c2a28a7d0a46 0x34c0d080d901c2 0x1ac00e8b3d08c6) (w 0x5ac1cf87ce82d7 0x7459e80d30992 0x7459e86ff00d6 0x1f0a0b5c10500d6)) (q (w 0x305a0b5c16b084a 0x61426685890aa2 0x8f4101816a8343 0x2d44fb883282d7) (w 0x1ac12082288407 0x125426642298992 0x13240d9806b0482 0x252c43e8964847f))) (q (q (w 0x9362f8852d0a22 0x214368834b0495 0x13240d9800b049a 0x151a125c229047e) (w 0x20444ec84f31906 0x252c47c424d803a 0x29642a9852d0a22 0x1afc1e4824d0be2)) (q (w 0x8a411f85050496 0x148c25e806b0482 0x92e3a781a514fa 0x1c14125814f0e49) (w 0x1cba125c01d084a 0x2234124424d829e 0x2b3c53881750a0a 0xf1c27981a70646)))) (q (q (q (w 0x2d453e85230992 0x69e231806b003a 0x16740ba8ab50d5d 0x132411f850512d6) (w 0x1ac00e80b514fa 0x8a4126425188c6 0x9445878b090e1a 0x13540d2824b034e)) (q (w 0x132400e8425020a 0x53c38c41a794fa 0x29f434886f90452 0x92e00e8763034e) (w 0x1cfc60b82970d11 0x2c125825104e6 0x6cc212806b020a 0x92e53e84c9003a))) (q (q (w 0x92c3bd89a31275 0x69c21282f901a6 0x24ec128877a8497 0x69c12585f11612) (w 0x4162648425020a 0x1a44114814f0e45 0x4143a587030fd6 0x6cc00e816b14fa)) (q (w 0x10ac3fe4105847a 0x24941af416b8366 0x186445b865d1316 0x69e00e806b0c2e) (w 0x1cd4264822914b5 0x186c41980e10e52 0x1dfc3ab80d30c7a 0x740b588530e12))))) (q (q (q (q (w 0x13cc415422980d6 0x20cc01188dd034e 0x292439480e10afa 0x292c19b834b1052) (w 0x73c01289c30006 0x5d414b8a89159e 0x14c114898b10ba 0x90406987090efe)) (q (w 0x740b583f90366 0x10ac42984c900d6 0x10ac212880a82d7 0x614544416b82d6) (w 0x2c03582411642 0x1e420d3c4c90366 0x84c41984f304c2 0x186c31d8625188a))) (q (q (w 0x217445b864d0c7a 0x27cc4f74229853e 0x2a2405180a102fe 0x2c1c59081a70cfa) (w 0x1ca425a82290efe 0x2d446b845b029a 0x20ac29b84251016 0x34c1208b0914b6)) (q (w 0x6cc3fe84c9003a 0x1f1c14f87090eae 0x2c31c806b02d6 0x41421580d30e6a) (w 0x2f4409640a1847a 0xe844f58bc70006 0xdac1a98479039e 0x1ac120801d01f2)))) (q (q (q (w 0x28438381b30016 0x24ec2648437047a 0x143c4f240a38be6 0x2514261823f13d6) (w 0x10dc264893b0146 0x6cc03582410be6 0x8a440f40a38142 0x1ac00e80d3011e)) (q (w 0x28441181b30ff6 0x5fc58d408f8016 0x35404e85db0952 0x69c59080231512) (w 0x53422d857d0e4e 0x208c12080f912de 0x6cc03580d30016 0x1df411e8707003a))) (q (q (w 0x1f1440484c9011e 0x34c0b880a10146 0x8e21b80a10366 0x28401181631031) (w 0x318c40e408f803a 0x27ac64084450006 0x215c2ee869105d6 0x1ac120801d01f2)) (q (w 0x206453e84c90366 0x28404787c50046 0x1a1c20680c0813b 0x14e40ce89031296) (w 0x7fc22280a906e6 0x24ec13985f10342 0x6cc005801d01f2 0x206453e84c90ea6))))))))) (q (q (q (q (q (q (q (q (w 0x1f1411e87070046 0x28e04e80a1011e 0x252c20789a90685 0x3e429687a3088a) (w 0x1c1c3a9806b0482 0xc04787c5047a 0x53c39380a313d6 0x8c40c8a7d003a)) (q (w 0x2a626480a10366 0x2ae41b384030779 0x1f40548043010a 0x27405189eb0006) (w 0x53c0b087270d82 0x2c0358241003a 0x8f438387530366 0x8c40c8a7d0992))) (q (q (w 0x234c050808f0f8a 0x761ec84c68017 0x1eea011c26d0459 0x16ea021c7af0af2) (w 0x15f43d7406b8016 0x23e0058579010b 0x27615388d510ed 0x28607980f50ccd)) (q (w 0x2c3c085810ee5 0x2a615b822c8147 0xadc11c82e30529 0x34e4be855c8183) (w 0xbac25a80f312a1 0x5ae0678332820b 0x28e05185770f05 0x1dca0b8c4b713a9)))) (q (q (q (w 0xe41aa40a38146 0xee403889a10122 0x69e5ea83328343 0x1722068c0d10459) (w 0x28ea0d9c5311596 0x31411641cf896a 0x7fe11d822c818b 0x8a608d81db0279)) (q (w 0x8b211dc5ed17e5 0xb04116423d84ce 0x61e0c3822c847f 0x8b20bec17d0459) (w 0x95c116424b84de 0x94612d822c849b 0x8b2129c8550459 0xad4116425784b2))) (q (q (w 0x32e065822c84b3 0x8b212dc25d0459 0x90406a425d84be 0x336066822c81ab) (w 0x8b205ec0bd0459 0x99411640c98192 0x986135822c84bf 0x8b20c0c1810459)) (q (w 0xabc11642398472 0x60e0c1822c84cb 0x8b20c4c1890459 0x90413e418d831a) (w 0x9ae120827884cf 0x63a136c24104f5 0x954116418f8482 0x9be162822c84ab))))) (q (q (q (q (w 0x8b213cc6630459 0xac4116427b8a86 0xa164dd822c84fb 0x8b2144c8b90459) (w 0x2ac116428b9382 0xa363af822c8157 0x8b2147ca290459 0x28f411642959112)) (q (w 0xabe457822c855b 0x8b2158c8e90459 0x1e3411642b594f2 0xb06407822c856f) (w 0x8b2162cab10459 0x90459242cd9602 0xbce230822c85c7 0x8b217acb570459))) (q (q (w 0x11441164301891e 0xce64bc822c865f 0x8b21a1c79f0459 0x2d9411643458f36) (w 0xb2612082c886a7 0x8b21afcb4f0459 0x9043cc436798a2 0xe6e523822c86d7)) (q (w 0x31c2161c2c30459 0x30cc11642418482 0xe8654a822c873f 0x8b21b2c3650459) (w 0x2df411643b59482 0xef657c822c8777 0x8b21e4ca670459 0xa4411640bf817e)))) (q (q (q (w 0xf2e48e822c8523 0x26a060c0c10459 0x2c406422d87b6 0x4ec10043db9026) (w 0x8062648c728277 0xaa618582a91149 0xfa60d6896706c1 0xfb6239847f03b9)) (q (w 0x2c40d85810f55 0x15841c784d287df 0x2f2c4fe43f58a1e 0x15f44128bc103fa) (w 0x15ba0fec5f30ea6 0xbca1fbc5950472 0x96a204c279126a 0x9e2132c23904ca))) (q (q (w 0x2142148c291049e 0x12ac2e3440b8afa 0x1604406440d8b26 0x35c0d8440f8016) (w 0x10562bb87a08363 0x280220bc5710f75 0x10660e586c91166 0xaec21bc85f0259)) (q (w 0x5dc0ea44398396 0x107c0778a5e83ab 0xca4621443d9362 0x30c05d83748883) (w 0x111610e830a8887 0xaca225c3ef1041 0x16b42d7808b0a76 0x5d446d444d8b1a)))))) (q (q (q (q (q (w 0x249c0ed855888a3 0x9bc062825683b7 0x1186504844a88b3 0xb2237c1ff04ad) (w 0xb60c584d103d6 0x7ae37e82a70f71 0x1eda238c20d0a49 0x16043e444798b02)) (q (w 0x15cc374447d8f42 0x12562b98826891f 0x1b62254c5730f5d 0x20a225bc6e90b02) (w 0x12e62b185930882 0x1eaa25dc581104d 0x177c54e44c38aea 0x13f6019860489af))) (q (q (w 0x61e11f818704b5 0x28aa280c18904b5 0x902292c2c100da 0x2b1a120c07300be) (w 0xafc4e8452b81ea 0x184455b452d8902 0x33409645418d42 0xf1c61c454380da)) (q (w 0xfc408988cc8a97 0x15c07881088a9b 0x154e0fd84e48aa3 0x122401283971349) (w 0x155658684008913 0x4309816500a9 0x1f741ad8033015e 0x146024001878e)))) (q (q (q (w 0x15613880a28067 0x20ea2adc8cf0801 0x2c3ad8ae30afa 0x2b8c205456f8bde) (w 0x17bc2c0856f0ece 0x16344cc456f8aee 0x1bdc0058b5a8b13 0x165e2c184608b23)) (q (w 0x17bc251885b0fd1 0x2ee411d840b0b33 0x10ac2cb87670ade 0x165a2d3c5770b2e) (w 0x10ac20545a98842 0x17bc23b82bd0b32 0x102a15ec5a70ec6 0x1274215858f0f3a))) (q (q (w 0x1d8c2b782bd03ba 0x208215ec5770b4e 0xaf406b8a0903fa 0x35e15e85a9133e) (w 0x9720fec51903b9 0x1fc215ec25f0302 0xb8c2d8440b83ce 0x107a171c58d092e)) (q (w 0x1643f841018202 0x84c04880a300c2 0x33c0d344978412 0x24403e8116834f) (w 0x7640e581178252 0x4a404f8377031e 0x13f204fc073025a 0x5e1b1835b002e))))) (q (q (q (q (w 0x24420ecc929139d 0x18c5b584d3015a 0x1194366432d865a 0xdde5cf86ee86c7) (w 0xc440a084a50bed 0x2eb224ec10b020a 0x1ea227ec79d0e72 0x9c4464456f948a)) (q (w 0x16660b4867e84e3 0x169e5898c870e21 0x1f3a2d4c92f0f51 0x1224096445788ae) (w 0xa240c68c3a8b5f 0x16c60c180a28513 0x134c42e83230809 0x16e60408b72880b))) (q (q (w 0x20842f5852f144d 0x70c051452f87de 0x16ee2bb87ac8387 0xd7a2e1c433105a) (w 0x11822edc0c9031a 0x170e230842d0b86 0x2812237c0bd08dd 0xae615c8295073a)) (q (w 0x1f822f3c56b04ad 0x130419b80eb07e6 0x25541e38983166a 0x2a41af45eb8cf6) (w 0x7fc12845ed818a 0xebc20b45ef817a 0x56c37e45f18e82 0x7c02f85ed0d76)))) (q (q (q (w 0xa5c2f586ac803f 0x15bc05e87b50742 0x7c213869b0be2 0x1242cd823d0f4e) (w 0x24cc254401f8146 0x10c400f80370072 0x7e2e184610aee 0x11821dec2590779)) (q (w 0x15dc25445eb8862 0x2f4064869a8bdb 0x1bf40a48a1e8be3 0x31423085770ae2) (w 0x82436b45f38b86 0xf2c42d830b0b9e 0xebc2b2856d0f6a 0xd44336841f0d1e))) (q (q (w 0x3c42f6895d1606 0xa5c230823d001a 0x32c58980ad036e 0x17c43d385c3018a) (w 0xc0c0a241b78aee 0x2fc208ac07d022a 0x28c06585f3036e 0xed450b40cb8bd6)) (q (w 0xef442d818d05ea 0x3c420d869b0f5e 0x8f407c810901d6 0x105c2bb857316c2) (w 0x118400f80cb0aee 0x32e3ec81d0803f 0xa542c682b909f9 0x26ac4d6842712ba))))))) (q (q (q (q (q (q (w 0x12f4230823d003e 0x228c2e7401f8b86 0xed420d862d060e 0x60403282bd10b6) (w 0x3ac078867d077a 0x6de3b18301047a 0x174032828d0cf9 0x6de11e81b70212)) (q (w 0xf2a146c7630551 0x6e4022841f0ada 0x2b9c2df830302fa 0x9541838b86808b) (w 0x174022828d0c5a 0x32405e867d01e2 0x1d8c11e8301036e 0x15dc20087a8808b))) (q (q (w 0x1140c18270817b 0xeba0c1c01f08c2 0x60c02e8c1b0022 0x60e230801f008a) (w 0x1140c18007075d 0x7e4ae801f08c2 0x118400f84331101 0x8f408a82b0808b)) (q (w 0x17c0ad86c8822b 0x3c43f841839676 0x60c5c840eb81d6 0x10cc387823d0192) (w 0x1cc44e686c88307 0x60c075814902b6 0x1d9c12c885b0c5a 0x60e21980a90e1e)))) (q (q (q (w 0x1c3c0c184b51721 0x11421985c30152 0xeba0c1c01f08c2 0x1b220dbc4330ece) (w 0x5240ad8731022a 0x22541424115891a 0x12f408a854a8373 0x45638788490ece)) (q (w 0x31408a81b90ced 0x176c11e846f0fe2 0x10fc09341159026 0xe420f84b5122a) (w 0x1b240ad870f0212 0x8e442d81d1088a 0xd7c12b81890ada 0x3ac2188767022a))) (q (q (w 0x176c11e846f0fe2 0x10cc21388c1036e 0x170c00f804508c2 0x2f044ac40398306) (w 0xbe401c89ab1122 0x60c21987670b6e 0x7e230801f008a 0x12d439881530fa1)) (q (w 0x1166078bfc8073 0x43c54f83910909 0x2a3414880710812 0x1b2402b836d1636) (w 0x17f40ae81650e1e 0x1f4407c8b450b36 0x456416803901e2 0x15b44ed89d304b5))))) (q (q (q (q (w 0x2d8c20f804700e2 0x1bdc0a2834d0a76 0x1fdc162805700fa 0x1c3c39886c9155a) (w 0x2d140ae815302ca 0x163407887d101f2 0xe402281151356 0x112c2168427105a)) (q (w 0x2e8c00f4039803e 0x7444e3830c808b 0x15dc3da40f190b6 0x1c740a886ba822b) (w 0x15e41ed41278f5a 0x60e0058abe82b7 0x2c1200fc045003e 0x15e43d740458016))) (q (q (w 0x6e62c0871c836f 0x28a02ec05d0145 0x15e4389423d8d22 0x60c219844a84ab) (w 0x103c3d441838b0a 0x6fe0df80a284af 0x21d417b83ad0abd 0x9662f08b470a52)) (q (w 0x9c661e84071051 0x12c4604856312bd 0x14a42068270850b 0x9c63ab82f70bc2) (w 0x1d5c17487791371 0x12e2146c00b105a 0x9c43ab82591526 0x14a414685c90ac6)))) (q (q (q (w 0x33412d42718bc2 0x113c1c88008851b 0x4b40918c410136 0x48e03683050612) (w 0xc4214ac22b03d9 0x20da154c5e110b6 0x10da158c4e709de 0x72c11f8071014a)) (q (w 0x4b43b2839e814b 0x1ca40a686e6857b 0x1db437342c591f6 0x58c36142f5908e) (w 0x59437343018d66 0x534377430382be 0x55c37743058e62 0x12c40ee43078e1e))) (q (q (w 0x2afc3d5430d8956 0x12f407c844686bf 0x21f21d7c357075b 0xa840a2809100e2) (w 0xcfc34d805700fa 0xef60f38741057e 0x74411081df1819 0x46c08687d90122)) (q (w 0x4fc0a28119085a 0x1a6c02b807d0aa2 0x1d040f3826d14de 0x2c5a110c0ef077a) (w 0x5145ac81fb069a 0x1a6c040807300ae 0x3142a18b79025a 0x79c219822104de)))))) (q (q (q (q (q (w 0x88607787f70e82 0xacc22180570fb1 0x1cc09c8129024a 0x27c4f685b2869b) (w 0xc3a080c50452 0xe3c1c9807d0122 0x27e02b8073153e 0x1544137843304d9)) (q (w 0x434074809f025a 0x15c03e8091027a 0x2d641a6807301de 0x27e3a087f70966) (w 0x10cc13785b904d9 0x3bc537833f00be 0x3a4085869a81d3 0x27c2218b79024a))) (q (q (w 0x12cc5ac80730e82 0x40c08b409f8fee 0xc2c05d8443021a 0xafc4c3812d0252) (w 0x2d64039834d013e 0x27e3fb87410966 0x280c08681190195 0x27c110813f028a)) (q (w 0x3b43a080c71822 0x2fe205dc07d00ae 0x2ddc2dc892d00e6 0x27c21882210e92) (w 0x2ec5bc80570fee 0x10ec3db40bb8e82 0x2ec063cc110986 0x1b42dc8b788177)))) (q (q (q (w 0x88434d80670186 0x2ec063809f03ce 0x11d45ac409f8e82 0x307418d40bb8906) (w 0x2e0a063c42b0fe2 0x3154063c0c70856 0x31c343831b0392 0x32e0058b92818f)) (q (w 0x1d12074c4250d0e 0xcd41ab83df02c6 0x2cd45a2866901d2 0x309c06386a90636) (w 0x13fc52a40c78636 0x3b60778c2c81d3 0x4ea081c6c70145 0x2c57d403b8076))) (q (q (w 0x4662518b0a822f 0x1eca09dc3030601 0x7c36c413d8bbe 0x88627d86328393) (w 0x11c2114c4f90bfd 0x2c512430189d2 0xc6e2ea83428607 0x307a05fc011017d)) (q (w 0x1c29243438016 0x76e2e981da869b 0x28a1dec7630899 0x88c051427784ee) (w 0x89611280a28447 0x28a113c2270145 0x85c051417d82fa 0x8be11780a2842f))))) (q (q (q (q (w 0x28a118c2310145 0x97c051427384e6 0x8ce11980a284bf 0x28a10dc21b0145) (w 0x6d405142198432 0x19e03380a2836b 0x28a034c0690145 0x184051406580ca)) (q (w 0x16602c80a280c3 0x28a0c0c1810145 0x66c05141998332 0x6760ce80a28337) (w 0x28a0bfc17f0145 0x9840514185830a 0x8e01180a284c3 0x28a0ddc1bb0145))) (q (q (w 0x6f405141c18382 0x6f60d2891e8147 0x9fa0c7c1a5031d 0x694133427f834a) (w 0x9ae0d2826a84cf 0x12720d2c1a504d9 0x1434265426d81e6 0x19cc33e80c70642)) (q (w 0x19f45a38c228797 0x133a1efc6a3063a 0x73c601440f8b62 0x176460144178cfa) (w 0x132c26781e5082e 0xc8438b83df0fe2 0x63a20bc67d018e 0x106e26584cf03ca)))) (q (q (q (w 0x20a420b814f0d49 0xdd41bd83810856 0xf7c3f884330fe2 0xdee02a87be86eb) (w 0x199c00a85e10462 0x19f41e5829f054e 0x7ee0fd81bc802b 0x15d43438b4506e9)) (q (w 0x29b433a438181f2 0x9dc21986870af6 0x9de1c087f10cfa 0x19d4536841b0495) (w 0x19f421986870af6 0xe043f88321018e 0x5b4267424b84ee 0x31e19080c706ea))) (q (q (w 0x14a4498831d09b9 0x5b633a83210cfa 0x9de0638c210d0d 0x1a1a065c0cb0fe1) (w 0x137a065c0cb018e 0x8cc32a431d8642 0x8b6119822c8643 0x3362b380cd030d)) (q (w 0x61e17785370685 0xdd62c782bf1161 0xe1c21a86811005 0x2edc33288130716) (w 0x7421c0c7ef107e 0x229a1c3c2270436 0xee421e438b9776 0x5140a085630aca)))))))) (q (q (q (q (q (q (w 0x3bc25a8845176a 0x26c01a80968797 0x173463d85ca806b 0x24640bf8a32812f) (w 0x16043d643df8a32 0x12ea20bc00b104e 0xe442da441b8016 0xd240ce84e2886b)) (q (w 0x13240c2899a8693 0x3240c0825c886f 0x70c0d181be8303 0x4345e980ca8347) (w 0x32e0a081450216 0x294a21dc21703a1 0x76c21a443d80b2 0x12ac41485130aae))) (q (q (w 0x16343ab8a970a52 0x12ac41441db812a 0x277c04a87551142 0x125221acb2b0eae) (w 0xe440d9443f84e2 0x144c45085ad04fa 0x76c41341b38b1a 0x76e4178b2b0ae6)) (q (w 0x110e255847514a1 0x16342558a971815 0x302a222ca5509fe 0x11143e6839714e2) (w 0x13fc52787df0a1a 0x14a41a4439794aa 0x7440be81c28693 0x2e6a222c199006e)))) (q (q (q (w 0x7f4435444b8336 0x25843aa80a70956 0x4ae04a812a814f 0x24007801304ed) (w 0x294423b846d0013 0x166c0b980950027 0xac0c741738946 0x63e49c81f28057)) (q (w 0x7420f9c52918a6 0xc442ca85370446 0x24820fec5cb0b9a 0x77429b81d102fe) (w 0x172c5c585cd0b2a 0x27b2226c4c90ec6 0xcc628e818b0662 0x113e49b849f03b9))) (q (q (w 0x6ea236c86315c9 0xf3c00441bb888a 0x2ccc1188a15080e 0x145c2ae44458a52) (w 0x1c006827688df 0x144453540078022 0x5fc266400d82fe 0x19413b40118a36)) (q (w 0x70a23ac05d08e3 0x2420f2c1df03ca 0x7040f18c4109b2 0x70603382250386) (w 0x1eb43d383af0db1 0x9a436d41e38b0a 0x61fd8000875f 0x2d8a1fdc9ed0b8d))))) (q (q (q (q (w 0x2ec04f41a18342 0x2ee37e86bb0e3a 0x11de57e88450011 0x70a241c32315b1) (w 0x99410d81bb08e2 0x9842f780c5065e 0xf0c60c41bb8b62 0x2f945bf83fe84cb)) (q (w 0x174c0ed43c39502 0x2f7408c41db905e 0x4662c685d518d2 0x1ee436c81570dfa) (w 0xec426344718aea 0x175429e876108f6 0x71416f43b18946 0x1cc03f81dc838b))) (q (q (w 0x2201ac0350132 0xb7e221807f8a26 0x22221c52f0ee1 0xf3c3eb447b8106) (w 0x177c2d883f50012 0x164c1f884a087eb 0x88c573830e892b 0x175c02a837b057e)) (q (w 0x88c10b81d8893b 0x1c2a0ecc30b0412 0x88c21d449f8b02 0x10ee2e583110b2a) (w 0x31a250c0070f49 0x47c21e8b7500c2 0x8bc18587970242 0x1f4c50c8396818f)))) (q (q (q (w 0x47e2a280070b6e 0x5c642281710011 0x15b41cf83471575 0x153a1a3c24d04ba) (w 0x12e659f83a7132e 0xca41b781e50a41 0xdbe2d8840f099a 0xf0a157c58d055d)) (q (w 0x1a5c44a87b90ade 0x103e0a786f08787 0x25841be8bdd0011 0x12ee3b185d70b1a) (w 0x25841be88a10011 0x1002263c7630bae 0x2b9c23b44e38486 0x3052274c07100e6))) (q (q (w 0x114210bc313042e 0xdec0e180b703d6 0x1eb444b856f00d2 0x1a600382f90db2) (w 0x31040f6839307c5 0x2ea05bc0710136 0xa1c14e87b902ca 0x1a5c0a98c090c22)) (q (w 0x1b6456d84c90d42 0x1e9c3d087b50f5a 0x13841a8873c83d7 0x7aa0f6c4d909be) (w 0x30c20f5c5ed0aee 0x161456681eb01f2 0x5ce2ea817283d7 0x2e7a143c5770f4d)))))) (q (q (q (q (w 0x2ea2189c1eb085a 0x12fc004437b8aee 0x150423842ed85da 0xdec2c3857701f2) (w 0x10540f580070626 0x61410041eb9412 0x7441f8891b02da 0x132448b80110012)) (q (w 0xc4e44c819b033a 0xc4c63c8b3d0b75 0x13245498431173e 0x7ac00384150b6e) (w 0x28221c9ca090bda 0x7ae0f583930852 0xff21c9c7690fbd 0x184444f82451136))) (q (q (w 0x15bc2d086af0d56 0x31e42bb829f0f5a 0x17b40f583930992 0x22f43d64245882a) (w 0x7ac542824487fb 0x22122ca090bda 0x158c0f98c0907ae 0x2ccc2ef84a3152e)) (q (w 0x7ac1228a0908a3 0x1c720f5c0070bda 0x27c40a4c6fd0292 0x1c0f187b9093a) (w 0x175c21a424583d6 0x7ac2f68245105e 0x88c4948bce848b 0x49a21ac0550616)))) (q (q (q (w 0x15457382eb0382 0x66c4a58434824f 0x161a0e0c4df09ba 0x70429b894b03b2) (w 0x15437e84c9024e 0x2ea40f183c70cbe 0x17b400387b50f4e 0x1eb4122846303d6)) (q (w 0x22c24341278aee 0x1d5443f88a10956 0x175c04a800713be 0x17b40f587b9012b) (w 0x9b40b641c18aee 0x8bc19689090e3a 0x5840ba86bb029e 0x2f433886110492))) (q (w 0x235c14b8899033a 0x16145b386d90dfa 0x7ac32f859b0b6e 0x15dc23185ed0862) (w 0x130c2dd81270382 0x1278aee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,245449061981886957309271193650006727960559795046621188),(3,163),(4,14631420108),(5,2040039),(6,132506654711848),(7,119860593524871),(8,139103388934184),(9,77380661434348274735235234),(10,5172415587750704074399627444920360),(11,8296317647994327530687072294838290),(13,936845489248256133),(14,9445746397716005101713),(15,12953264180),(17,136901613223976),(18,116561655931021),(21,887303695665373225),(22,8338811121961370976389),(25,86871620378757),(26,594277112988789783760586473607),(28,5172628524015820398903995317010484),(29,113262516691087),(30,113260906021007),(31,8191250689517163823239),(32,9408879922918737567889),(33,17047535670),(34,136904231084128),(38,99135754491495030840303621),(42,106115288473640),(44,79723788034088),(46,84121834545192),(48,79723788017704),(50,84121834528808),(51,84122371432488),(52,191585238100779891804291056846230879709704946540937240),(53,136902083600448),(59,65894057934701073666195510),(60,5030582337589516297595148469174392),(61,1121501866774675520),(63,1139543212782469326),(66,15436079206),(68,1148538315932745878),(69,1139542661952815261),(71,2039935),(74,631425893449112175548093333697),(75,77380661335267431517880482),(78,563000534513197081),(79,76472675374176390186410038),(80,7932964730244871258176),(81,792724804889280552),(82,52291871576608168582717492),(83,633902378470248616777636913314),(84,106115556941876),(85,968361341596360756),(89,9150287705672744869909),(91,39881383628531535882996300375347306632),(93,76472158838264095450562576),(94,1531340429659439124),(95,77077212070959999209316404),(96,9224241334397867106356),(98,86321931657268),(99,302206468743155601505826941051922516418600),(100,84122639835188),(101,4503165401215386983288350341890168),(102,1130498624762978356),(104,117108525670452),(105,940911810001746959790855135324),(106,7822104116319625445429),(107,139103321989175),(110,14647012062339038109700),(113,9150553421901131186296),(116,1148557009375207586),(117,9150553418602596302968),(118,9408807866973765755033),(120,5192928283519848188376467065110690),(128,8191322758108935561369),(129,1139547611097210920),(130,9408807857625299656851),(136,9224371956933029240979),(138,16107118704),(139,1157562001888428096),(140,9408979012003527106646),(143,77077913299455619214811200),(145,636359517689484320943453044869),(147,631421963849816992618075562024),(149,5192928284428276740701096485855394),(157,123155504037953),(158,1148550411231920335),(164,86871888371766),(173,116556756353108),(179,2150093891843227276655378194169872),(180,15089819494550180372486),(181,990910129816969349),(182,1040411787265081470),(183,1017926779175133331),(184,77076548127786034296701073),(185,1148557008704381143),(189,1315079681447600132),(190,95118829191208),(191,11611185192),(192,6936804518167793008680),(193,2039961),(194,11074052136),(195,631421964108125508378056581279),(196,11611185204),(198,11074052148),(199,5192928283823850755915922466545826),(204,96218475716648),(205,127005338427432),(206,127004801294376),(208,42373807815089200154133254437902459025),(209,8486331026406911295528),(210,1116998273119723561),(211,968391031698727045),(216,8322211925),(217,77380661434357069687046196),(218,101716705206312),(219,15436079158),(220,10604044318),(221,8892060312989568761896),(222,95668719894569),(223,828753601908244520),(225,828759099466383400),(226,311992928795602617048517427244),(228,106106496385048),(231,77380661380299578292846751),(232,102266259734690),(234,89464532510094128935411720),(235,1878069770264682541),(237,9408924968255692415072),(238,131956026753228),(241,8265096218104245985334),(242,1067454278367510568),(243,8191345248066774179987),(245,77076843284677517350707240),(246,8523413693780924285071),(249,633902378396466152879324528802),(250,1697925786579247149),(253,105014568730665),(254,5192928277778520478883451067711528),(255,12013690932),(256,127007083233413),(257,309514329408746007925499306006),(264,111225787599515054718165033),(267,77378373754333814211190824),(268,97318524297256),(269,132503030849576),(271,77380144655275689210273949),(272,38085258954455229361668140),(273,106114751766568),(274,97318390079528),(275,132503030833192),(276,4132561606655657492524),(278,8892253961175604199464),(279,106114751537192),(280,132504104607784),(281,132503030603816),(283,9408979025201693687970),(284,12550823988),(285,1139543211641413805),(286,140204444229672),(287,103915459944500),(288,41874921398445463534902713544755683381),(293,84122438516868),(294,846777896962129972),(295,9408839372927086575761),(296,828760198978109492),(297,828757449729155124),(298,139648446554140),(299,16711843924),(300,77077913371525312981508258),(301,846774597487591476),(302,846777896022474804),(303,106115287646248),(304,101715093651496),(306,12986944727638216351775),(307,1116994422614433833),(308,864777996383813657),(309,864792843481686057),(311,139100905775156),(312,9408924972110694588512),(313,136902151184424),(314,1121514515318685720),(315,9798992004),(316,851275997957562420),(317,9445872477611964604468),(318,1139514621251829812),(319,1116998273120534569),(321,7564070381167729320071),(322,9408924972110090723521),(323,13422764104),(324,59243932891139186405449780),(325,1022420481855488052),(326,6936777502618954014772),(327,8117535783463230349364),(328,5172564143275981133106339327909940),(329,77380661294731187990306971),(330,72846488364282292471103628),(334,1387155418836803613),(336,477898356109135971996419629198),(340,77077913200374231879483554),(342,5192928280800835009890230386008116),(343,9445881522747591598132),(344,1117019159009239113),(345,1139514621251829917),(346,828760198508224564),(347,140754200043572),(348,1148557006959288372),(350,42373706457516890374124801418073260084),(352,631422264347052794260856381492),(353,1139508573870653492),(354,123155906756673),(355,77380587593326032367927453),(356,7084410015748688412725),(357,76168082704488503928430646),(358,140204444229684),(367,5192928284428313661210841199165597),(368,311992928758686608703401328670),(369,42540468506036443022952400717771669557),(374,42540468506029793045370190432574890141),(377,77075441242078467832651828),(378,123155772538945),(379,9408924972108614082722),(384,13577312601638340780073),(385,631425591586592153365460287678),(386,1116979579208007745),(387,1116978479696379969),(390,1148549861341847756),(393,626467483277512967663932915752),(395,262470492295739760873408970758),(396,67),(397,9408979012003527122996),(398,8781690601868933251204),(399,950348591616016516),(400,8892344033168151609384),(402,1139523419156750481),(405,563016480854868028),(407,55617007907890002828402740),(408,138002468020357),(409,990910129816895621),(410,954875284611965060),(412,9334881253798960111668),(415,8117414155484079988869),(416,15053002578593220976646),(417,631421964366411451708906930366),(418,1139511871331786804),(419,39881343100854459209902005637700886580),(420,9408924972109150609448),(422,631422265453843926784230334516),(423,1080987620459790493),(425,124258303909940),(426,1035942826683719814),(428,732891938021799531370334461990),(431,15436791862),(433,5756068751473296187416),(434,8892402629997194018868),(435,8855504620655411175476),(436,594278926303840326245927731336),(437,1711473419906539573),(438,1116979577060335681),(439,76171182090801047644045352),(440,15053020595190753755202),(442,1153060607526183069),(443,16644243480),(444,1783483730447679532),(445,131954818097257),(446,9445881515601102069975),(447,9445872497402972487837),(448,245461394751185137425371283493017683808966182825173017),(449,119861063303365),(451,1085469776657268776),(452,1711436583582441549),(453,9335137989766125912128),(454,229256563695693),(457,9408979020804251091144),(459,633902378470253120373841141824),(461,1017926228882333748),(463,1080950232232017972),(464,6936804515419081547828),(466,13577312602189103489072),(467,13577312604388730724400),(469,1148557008301646014),(470,1117009269242994713),(471,864778000075071552),(472,77078356133924276428005533),(474,1130504672546816052),(476,126457260597391),(477,9445602264932588593204),(478,77380661434356522011582621),(481,7647092406433127072247967503294484),(484,132506654711860),(485,5172608729671200569255763060695193),(488,9150598490336890331256),(493,116556286443604),(495,626465972304701371671525957672),(499,1080987069898621072),(500,446499651663900788226638423720145010892808),(502,1080985420899664029),(503,16711860310),(506,77077913344505912628772904),(507,1148542163887808564),(509,77380661366800327638548644),(510,67705454271614328515248181),(513,549703714644382320567417708686),(514,584357267895887438068339384340),(515,1153054011731583152),(516,5172559195142712139902418035023924),(517,5030587293579843824550280906702968),(518,1153061708313092311),(519,1134990677303369759),(520,1130524467044843668),(522,12885893184),(523,16711942240),(524,614076596539625614927100575760),(525,136904230830135),(539,127007888285736),(540,58337054081510423905058956),(541,633902377326338801279584976936),(542,6493970066010503438376),(543,9408924968260322926688),(544,132506319429833),(545,1085491219616727126),(546,77380661380308377942892584),(548,15385147559110341468186),(549,1085494518957334568),(550,633902377990592742312363147304),(551,77380661375804778315612350),(552,9408924972110761877666),(553,2398355985748044677140),(554,74959046177398833338679416),(555,623994323171292798251346698293),(556,9334881261495541506100),(558,1148555359034024095),(560,1753174),(566,633902377916778744420364763286),(567,77380144857950869467300013),(570,84122438541352),(571,77076954019223093254529174),(572,16643981415),(573,981896879624298639),(574,15436611648),(577,1878109354898235477),(580,623989487800145831447951278228),(581,23690420328),(583,126454038732824),(585,9408979020804250935458),(586,9408852907918982635677),(587,5030399104025886063096356072333361),(589,83569393803318),(591,126454306627612),(592,9408852905718483189919),(596,15436030006),(603,15436283928),(604,34714767393885434938667962935482419152891448508460),(605,77078356133924275756736669),(609,14362288182),(611,77078356133924275756736700),(619,1148550411231813822),(621,5172633488774476053746941877870742),(625,12544200348021551439909),(628,5172546821484606239793667619528825),(630,1080990367828746281),(640,846774598091571252),(641,596758434045349691514223460526),(643,1711436585461522509),(644,5132063720527172475002407752269997),(645,1639371844329504812),(656,1135039063399170220),(659,13503584176538181550126),(661,8191322758109539328135),(662,9335011874131072393349),(671,1080995317645164718),(673,8117414155483543019572),(677,106390084321065885277790281),(678,76472749435906351315771549),(681,8781690634857772212399),(682,119998431797099967476572166),(685,227806659595640129534912806932),(695,1135023660840230966),(703,9408965514402341593247),(708,9408979012007084171426),(712,981897982155620454),(715,1753143),(716,13318932063474063417350),(721,563009332753899549),(722,131957436235919),(723,1135023664799686749),(724,954848889419833398),(727,5111721881338268821715183434104972),(728,11073388584),(733,15033376864),(736,138553901154425),(755,1022420481855356980),(758,1884281),(759,828752501658509364),(768,1787965337157812228),(769,119860593467525),(772,229254349103124),(773,14610298737421724516418),(775,1017933926738911410),(776,3547445),(782,3547417),(783,9408839379524156366998),(784,3350821),(786,3481897),(788,3547433),(792,16644038776),(796,138555176222816),(800,3383607),(804,6789117975588439728263),(808,3449161),(809,3547457),(814,3481929),(815,68725181423645),(816,13540387581146570522690),(818,262470492037476332793191841836),(821,544757999522153730336105742449),(823,1481734860644581396),(829,3514721),(830,131951194325124),(834,8892267487368790024334),(839,3481969),(851,1157562001888608368),(856,3416445),(858,85771571437633),(875,111229993457173206344794153),(885,5608377720134768689176),(891,1117012568181407864),(893,32071479521656860587651390155357560972),(918,1153060607996166317),(925,1148557009375518910),(927,4612122914324513988633),(929,9408924951217557463185),(931,1153054011731747021),(936,309519165997544756919495245870),(942,77077913299456171521073309),(952,16913186940),(955,8892253978219175354504),(965,584371778990724007074964283556),(968,89464347903039054343880729),(969,114912724025508),(970,89467041343860341947531289),(991,77380661164109754017267869),(1006,99136086640987943144554504),(1007,140204713058524),(1010,633901772789642017670159417489),(1011,140203907670182),(1014,869296994543485073),(1016,1116972980930379896),(1018,6896281735733863683902935557881862),(1019,1139531116677685405),(1049,84627943648308485461057558),(1056,4464440867097980248089),(1057,1153045214564843613),(1068,8523364151436311257238),(1069,1148524020670759074),(1070,1387155418501259289),(1072,131401304367238),(1073,1153061708313116883),(1074,1153060609606951132),(1076,8301958157964865077381),(1079,1148538315798208669),(1080,13614165527149926465544),(1084,833250051756654632),(1085,1148557009912430812),(1086,869299742987010207),(1088,17047683192),(1089,1148557009912299708),(1095,9445881521097653362847),(1096,1157494381789249600),(1097,9445881521099398504638),(1098,3416405),(1100,127008023060646),(1102,833231906056503320),(1108,136354877866039),(1109,7933005284632488460420),(1110,9408852893621573304462),(1113,9150454357554480742416),(1114,833250047327371304),(1115,3416373),(1117,139653413339200),(1119,110511187230806),(1121,3514709),(1128,9408807865324162769049),(1131,563000534983155732),(1132,563003283292266521),(1135,208919893876828),(1137,15168315597),(1141,1148548761762881695),(1143,702645110458204181),(1146,1531292598487195668),(1147,77380661164111953577394321),(1149,86871619936321),(1150,563009333223923780),(1154,869296994542600208),(1155,208923115102268),(1156,869299739899117598),(1157,9408839391622005768371),(1159,563009333223923732),(1162,9408956492909435781240),(1172,1148555905367113890),(1173,1153027620231053373),(1177,15503769766),(1182,14362337334),(1183,631419243840446821342454792354),(1185,954868680629059609),(1188,12581147876616525348872),(1189,869298643609600157),(1192,8191210140077953040531),(1193,111225344864159680946372625),(1194,3514697),(1195,9408965504507206820030),(1197,14228119636),(1198,2080889),(1204,1040455769877504071),(1205,8338666980381257539604),(1206,563000535318700052),(1207,4612100396326712680473),(1209,1265562078530674713),(1210,2150098843603716459575852614696964),(1211,633902378469951348412146450456),(1218,99136086609449551411879961),(1220,12885942336),(1222,1139548159443697837),(1223,186930197864468),(1224,105563586043929),(1225,154487558414356),(1226,139652204494903),(1230,105559626268697),(1232,7674638263315883761806),(1235,1153027619828392103),(1237,16912687228),(1239,77378373727300121617735825),(1242,1035937873579024425),(1243,124257968619629),(1252,911223011752229737491532685329),(1254,8191210148874180280465),(1256,8117526762517462917253),(1258,8191286718314182787217),(1259,9408924975956904779938),(1261,792725353370058887),(1267,77380661380303427791585442),(1268,1080973869852729385),(1270,138004548583588),(1271,77380661294708645384437919),(1272,1148557007630377119),(1274,9150589481488032718968),(1277,7674750854955835465861),(1279,9445881489759759892639),(1283,633902074024950215651345023006),(1284,1753209),(1285,1148557009375576286),(1286,1148557009375445182),(1287,1711436584052072507),(1288,8228216236355917185054),(1289,9408979025201223557279),(1292,1157494381789184064),(1293,9408924972110828986569),(1294,1148557009375371469),(1295,1004420922859765790),(1296,99135754491495030974652441),(1302,99136086532888357612363801),(1303,75566055071188231870718099),(1304,999917329072046230),(1306,9408924967160811716770),(1307,9335119967121145446562),(1311,13909408034862441865241),(1318,77380661420845722727334094),(1319,1148557009375387855),(1322,140204713058492),(1324,136905372475576),(1326,8117414164280441520273),(1328,13154680941),(1332,1144051208979202072),(1333,15839584420),(1334,140204444623032),(1335,6789108968389319204997),(1341,1148557007496159389),(1343,58337681405932864185581713),(1345,137454457340082),(1346,1148550411634532553),(1348,1017930077441392789),(1350,9445881505701805940886),(1351,9445818456959444811921),(1353,1148544913740783817),(1355,9445881521099398504670),(1356,111225344864159681416273961),(1360,15033426016),(1361,1148557007965921437),(1363,9445881514501254660255),(1364,1148550410023739551),(1365,16644751480),(1366,1148557006959247517),(1369,1148557009912316094),(1371,11363757346092111798297),(1373,8191322758108935348359),(1374,139104396001444),(1375,1884247),(1378,1261089810957910024),(1380,126458199482470),(1382,2031830),(1384,9408852908469007302810),(1385,1135039063399170237),(1386,117106042126360),(1387,2695489),(1392,9408979020803647176866),(1394,9408852905719624155286),(1395,1148524020670759033),(1397,9445818456959444689053),(1399,136894969708568),(1400,9150292209824074612856),(1406,9408807865323961442454),(1407,140204444491960),(1409,1531292599292960788),(1414,14647097636781151133702),(1416,105565935476894),(1418,111225344864159682557190192),(1419,59847953106111429574983815),(1421,77380661375799826956148886),(1422,77378373727307819205804189),(1425,9445750887020169248941),(1427,1040455773166289031),(1431,130857387704455),(1432,8523395679382683246727),(1433,1148550411634614491),(1434,80273342496881),(1435,954875284611965077),(1437,7932928701447986643080),(1441,8781690634858912858247),(1444,1148557008704381135),(1445,14610330271413866733609),(1446,14610298723676822274079),(1448,9408979015306290380975),(1449,1035913686403563617),(1450,111225344855152482161532969),(1454,139653412798519),(1457,1148522919883980959),(1459,684593876228808725),(1462,9408965504507206557855),(1463,9408924972110761762992),(1466,4462608014786254088084278891085960),(1468,626464157218677831915835392145),(1474,9371648620262064889941),(1479,76171181955672715442585733),(1480,1116979577060335645),(1482,139653413519486),(1486,9150598491985956544632),(1487,10201538584),(1489,2031703),(1491,76171182090807096301387908),(1502,3394583751268568899604),(1506,860284847150874779),(1508,99136086609449551411879953),(1517,5111692163522885431019296615661704),(1518,1153060609606656157),(1523,4612172460519162552345),(1526,111225344864155832655675433),(1528,14228070484),(1530,139654620708967),(1533,17047683126),(1534,16644882552),(1535,2031743),(1536,2081016),(1540,1148544913740849359),(1541,126456723087424),(1543,140203907670151),(1545,11806479192865823432752),(1559,1711436583985127484),(1566,132506655056079),(1567,17047535742),(1568,932341889620869256),(1570,96718677764131257546350633),(1571,17046683751),(1572,58337607600936672474448031),(1574,89464975092337560468619289),(1582,1878069770600489020),(1587,9408979012007554154658),(1590,132506654974153),(1591,9408852909568586023105),(1596,16912449657),(1604,131956831289399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598598 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178420682850011 0x1a412c41c18a52 0x101c0e0877117ce 0x156428280070926) (w 0x9c411885290bc2 0x15dc0f585ed024e 0x164c08880d480d3 0x2440ee812d00c2)) (q (w 0x3561a783d900e2 0x7b406a814b0d75 0xbac48482230576 0xd3c2268c6f15ce) (w 0x197c37e84c91812 0x16dc36c85890f72 0x128c2f18445000e 0x7ac0348a09085a))) (q (q (w 0x972034c5770bda 0x14dc59741118b56 0x8e40be816d03a2 0xd1419c81810bce) (w 0x16dc13780c508b2 0x57437e412784c2 0x26ac3d087ad024e 0x78c03485ed000e)) (q (w 0x13245498312824f 0x49c003817d8b6e 0x972093c7b90bda 0x133c544839915a6) (w 0x76626485b1099a 0x133c282832311f9 0x15bc26485b1099a 0x17b4093859b0f5a)))) (q (q (q (w 0x1034004412780d2 0x6ce52785d30366 0x2a240e8823904a1 0x13241e485b10896) (w 0x8e412641eb800e 0x9263308526848b 0x94603882250135 0x966225856316d9)) (q (w 0x49e5048577024d 0x2a4c0e8816f02d9 0x16c463682010896 0xd242db84c90792) (w 0xe641b3825c82df 0x16c426684cf1512 0x49c100c25f0992 0x31e2136c5ed00d2))) (q (q (w 0x9c609385ed012a 0x9c42cd84c906dd 0x101c0e0426d84da 0x8c40e0c5e10a52) (w 0x49c12f826d04e3 0x49e50485ed00d2 0x31e425185d50025 0x17b409384c91812)) (q (w 0x2d24009426d800e 0x2c5a009c4a30baa 0xd440ce805901ea 0xed45b682f2850b) (w 0xcc26d431384a6 0x22d4165849505e2 0x7942c983f10146 0x180c0e381cb03be))))) (q (q (q (q (w 0xe6429083350042 0x13342678c090f42 0x10a425184c90b62 0x17b403481270026) (w 0x28242bb826d000e 0x5bc0da81ea8397 0x2ccc00387e707ea 0x49c03485ed0396)) (q (w 0x1114214820082df 0x49c0b785e31412 0x1a65f885ed00d2 0xbbc0408219040d) (w 0x91a093c5370336 0x12ec37a416f961a 0x2b458141b593e2 0x1ee451f86d88397))) (q (q (w 0x81e057840083cb 0xfcc18f811d0c91 0xd2c04180ed027e 0x1aec05d809f14de) (w 0x287c38e80ef02ca 0x69414e81530dfa 0x1c2db85850f42 0x161c35086110bda)) (q (w 0x2543d6806909e2 0xa7c2d0409f8bda 0x161c34b86b10f42 0x6ba10cc7b909e2) (w 0x1554332804b041a 0xc6413284910c16 0x6a40f88220848f 0x59a0f8cbed074a)))) (q (q (q (w 0x91c0f8820d042a 0x8442d0829b0486 0xf1c283854b017a 0x13542db84310f4e) (w 0x1ac444a86a10c52 0x1a3c34f867b0d2e 0x3e427885870d3a 0xbe43dc865f0f62)) (q (w 0x27c3d6856f0432 0x1e9a04fc0690bda 0xcf41b040bd8862 0x27a0b3c3c50096) (w 0xd4413b409f8aee 0x164c0ee8a2f0112 0x2541d7421983ba 0x17b40978153081e))) (q (q (w 0x28dc2d94221813e 0x9b604f849a848f 0x1ee438e89f10f41 0xf0a110c22104da) (w 0x13c42c386d916ce 0x27c03482210b36 0x21041e28316813f 0x1eb2110c4f11442)) (q (w 0x27e08a8577013e 0x27a136c4290f4d 0x5cc2f6429d885a 0xb2e63c8173813e) (w 0x1d4421481670dc1 0x2d340a684b902de 0xc6461782d905a6 0x1ac44aa868f1826)))))) (q (q (q (q (q (w 0x1a740fa86530c22 0x161c35086970d3e 0x5be14f821309e2 0x5bc34b86b106d5) (w 0x13c404f82f90b0e 0x5be165829d00d2 0xaac19b89a7127d 0x23dc11082bb1296)) (q (w 0x4c409986bb0892 0x20cc0a580db01be 0x1bf42f1826d0992 0x161436c82670f42) (w 0x1a5c32f87b1000e 0x1a7c4aa86a10c3a 0x17b403484f10b0e 0x5bc165829d013e))) (q (q (w 0x5cc3dc40df8aee 0x184442e86d882df 0x13c414f85870d42 0x12843d0417380d2) (w 0x5bc0b982670e3a 0xa74034809f0b0a 0x282408a857701be 0x3b42b682c2813f)) (q (w 0x2ec5b180c50696 0x148c0ae83430dfa 0x287c21887a7162a 0x1eb40b281530e3a) (w 0x1a3c00f80070b6e 0x13c42c382130d3a 0x17b42bb809f00d2 0xfdc0e840bb9356)))) (q (q (q (w 0x7c05d841481bf 0x22ac55d40bb813e 0x18c09141158cfa 0xa0c02081dc80c7) (w 0xbcc129867d088e 0x9fc0c380ab0fee 0x10616282f50276 0x1a4003858505f2)) (q (w 0x4ee2f680bb013e 0x17b409d80950829 0xb1413486ea8277 0x4ec25a830d0572) (w 0x4ee05d809f0b6e 0xbe402084b50589 0x2ec03480070b0a 0x1f1a020c09f0bda))) (q (q (w 0x17b409d8041012a 0x13a44ed404198f2 0x3d402d807d008e 0x27fc031867d1156) (w 0xa4408687ed14fe 0x1aec0e580a90156 0x242438e86fd03c6 0x16dc0a7815902c2)) (q (w 0x11e36c809f000e 0x18e508814f0db5 0x5d4242839d07f5 0x2c540f884090a46) (w 0x43c2a583c70422 0x120c14887a7030e 0x1aec218871d018a 0x54c0b28a0f0dfa))))) (q (q (q (q (w 0x1c2db821302ba 0x7c26a84630b36 0x15dc00f87a10d62 0x1a74314867b0d1e) (w 0x161c35086970d3e 0x27c2c2801f0bfa 0x1042cd806909e2 0x11c3d040bb8bda)) (q (w 0x161c34b88950936 0x1a427880410176 0x54c50f40418aee 0x15dc00f87a1008f) (w 0x53c50f40bb8b6e 0x10405d86d9021b 0x1062bb85b7013e 0x2ee0038115088d))) (q (q (w 0x10b4020c0410b75 0x4ee0a6848e822b 0x1124110833b0fe9 0xbc098813301b6) (w 0x1874056839f158a 0x255434b88950d42 0x14c27885870d3e 0x36e11f8500805f)) (q (w 0x4c608a813b1815 0x15ac5268373174d 0x1e54188413b8ace 0x36c12d8ae702ea) (w 0xedc572416f8152 0x159c2b68a4d0b8e 0x1ebc3d3802f02de 0x128c09885e30db2)))) (q (q (q (w 0x161c35086290f62 0x45421487b909e2 0x27c02083b100d2 0x2b1409d816e805f) (w 0x1b643d3803300a6 0xbc06c81310bc6 0x161c350861d0c52 0x1a4278809f0852)) (q (w 0xec409781150946 0x53436c402f8082 0x2b9c22d8a5c8067 0x159414985cb0802) (w 0xd440a58ae50d76 0x178c25180ad073e 0xe5409641318152 0x128c1a78c6f0432))) (q (q (w 0x14d41a5846c8277 0x150c1f2416f8946 0xd3c09d8c6f10d2 0x4bc251813102de) (w 0x25a098c0a90bc6 0x2b14052409795ce 0x3643d386bb00a6 0x1b64098814b012e)) (q (w 0x225401987a10bc6 0x161c35086970c3a 0x454251806909e2 0x27c020802f025e) (w 0xbe0208429000e 0x45436c81470df9 0x9e415e402f805e 0x514039808100fa))))))) (q (q (q (q (q (q (w 0xc72019c4a308ee 0x2d8c2de82531686 0x9da019c0ab0066 0x36407a8ac50626) (w 0x131401940978156 0xd3c00e80088067 0x1aec04b803302de 0x6440ba84c91392)) (q (w 0x9fc1098791189a 0x187425185850f42 0x1a7c4aa86a10c52 0x13c42c3869d0d1e) (w 0x1254003809f0bda 0x14c020802f0e3a 0x7608a86d900d2 0x82429189531209))) (q (q (w 0x11744ff85cd0b2a 0x742f180a91212 0x27c2db871d0f4e 0x1a74347802f0946) (w 0x1a402084f10b0e 0x1ee200ec0410852 0x4c37e88ef11ea 0x225400e85ed000e)) (q (w 0x13c408a85870d2e 0x4e2bb80690082 0xaba00ec2390c1d 0x4c3da402f8baa) (w 0x15dc2ba87ab0aee 0x15241c482488027 0xce1098b55074e 0xf141b083a91531)))) (q (q (q (w 0x4c3d4404180a6 0x25426340138aee 0x62c02f80b6812f 0x252c3f681d10496) (w 0x1f4040861f020a 0x27e07782eb028a 0x296257810f0521 0x54c417873b104d)) (q (w 0x2de16780130ae6 0x1ee42db8a1f1419 0xb3c009810f8f56 0xe5a05bc0b70362) (w 0x11843dc8013000e 0x15142db8a190362 0xcaa05bc0b70026 0x1e9a08ac29f08c6))) (q (q (w 0x4be27a84a9150a 0x2dc0348013022a 0x1eba08ac7ad1412 0xa22098c7a7150a) (w 0x24064806f0c06 0x2242b683f3063e 0x5141dc807d01da 0xd5c0b286bb13aa)) (q (w 0xb3c00380bd01de 0x1be2db8a1f0e3a 0x14a42ce850506c9 0x1ac400986d900de) (w 0x58c23185870d2e 0x4bc05b811502a6 0x22037c0690026 0x1bc26140bd8882))))) (q (q (q (q (w 0x237c188406f8f5a 0x1ac42f680c985ee 0xb3c00385870d2e 0x4c3d085e108c6) (w 0x4560098069025e 0x452097cc5d0d2d 0x2de50480b700de 0x2dc08ac43f0f8d)) (q (w 0x1be2bb801300de 0x16842cf84690451 0x173429485c0816f 0x4c2ef83ab0946) (w 0x4c221806f059e 0x2da09dc06f0aea 0x151416982d905f6 0x2de2c386970d62))) (q (q (w 0x1ac40b7c8430b41 0x210c2ce41738d2e 0x5ec31086830a16 0x7bc0d481ad0032) (w 0x5cc14f829905c2 0x1a5c31486b1016e 0x15142db85870d42 0xe1409d87b100d2)) (q (w 0x172c2c9800907ae 0xb3c26b85df0946 0x2dba00cc01300de 0x177c2948893031e) (w 0x643d540b787ba 0xf5c0b740198aea 0x27b401282948277 0x145c2b187a10882)))) (q (q (q (w 0x7140f781a902ea 0x16dc09d82970502 0x172c2c980090f62 0x128c4f387b909ae) (w 0xb3c1d585df000e 0x642ba801308c2 0x1a5c35886a10c52 0x15dc034806f0b0e)) (q (w 0x158c2c980bc8033 0x128c22885cb136a 0x135c2ef8069000e 0x2dc3fd40bd8026) (w 0x13ac27a80bd1592 0x2de0098069000e 0x11842ef84a313cd 0x15d405b801903a6))) (q (q (w 0x4c00382cf00de 0x76c0a9810e8033 0x17c13b406f8026 0x5140b8877700fa) (w 0x1c7407782c1017e 0x54c023849b0d76 0xa8c37e87ad02ca 0x194c17e806f053e)) (q (w 0x1c2db85870d42 0x1be2ba80190026 0x1c3dc80e9023d 0x1bc3d040b78026) (w 0x1ac406484a8817b 0x178400385870d2e 0x2f421f84630026 0x15dc009806f016e)))))) (q (q (q (q (q (w 0x2f65b1871c80df 0xbf414b8a550025 0x642c386a10ca6 0x1a1205bc0b70f72) (w 0x102424281370722 0x3140528291038e 0x11c35d80bd0e3a 0x1eb40b281530936)) (q (w 0xbf414f82a30dfa 0x16dc2c386a10ca6 0x11e2cd8013000e 0x4bc0c884e30351) (w 0x118c0098c0b0fce 0x1a5c44a86a10c52 0xc5a052c0690b0e 0xd6c1f480bd8096))) (q (q (w 0xcdc3d384990922 0xf040808a1b0982 0x2a5c06988630ac6 0x79458e85ed0a52) (w 0xba448486fd0456 0x81c05285e1146a 0x225435889550cf6 0x1a8434b869f0c52)) (q (w 0x1c2db865f0b0e 0x166c3d8801300d2 0x53c0e440a588c6 0x16dc05287a11212) (w 0x2b9c4eb846e814b 0x1c26083c10f42 0x17142df848d0026 0x122c25584b10012)))) (q (q (q (w 0x11c08a8463014a 0x1bc00c8013016e 0x1f9c60781fa8033 0x11842bb8018808f) (w 0x11442f640198aea 0x15d40098461000e 0x4c400940198032 0x64037c4f509d6)) (q (w 0x1a200cc4c300d2 0x15dc00c406f80de 0x1784495812e8033 0x6410480130f42) (w 0x2de14d85a0814b 0xe3450782290b39 0x9f205fc4630d62 0x32652a81b30a62))) (q (q (w 0x4c54283930f71 0x34e2bb84c30bda 0x83c2c380bf0d2d 0x11c05240bf8416) (w 0x6406980bf0b0e 0x4c2f6854500d2 0xc0a00cc5bb0aee 0x143c00485930956)) (q (w 0x14a461e804706ca 0x130c037801880d3 0x1c22840198aee 0x642ba801308c2) (w 0x662bb87a90bda 0x177c59987470011 0x11c2e6406f8a52 0x19f2052c5290bc2))))) (q (q (q (q (w 0x310202cc05900c2 0x53c38e40bf80da 0x236437e40d38f5a 0x1dc5ba40e98f5a) (w 0x3d4437866b00b2 0x1aec0a7871d01e6 0x641f687ad02c2 0x29ec0a44077800e)) (q (w 0x4063d687b913e2 0x1aec1178059017d 0x14ac082867d02c2 0x1eb4074814f0e3a) (w 0x267205fc01907d6 0x109c5cf810f8aee 0x6208ac5bb0032 0x175c095411f884e))) (q (q (w 0x252c335412b800e 0x13c35d80d3024e 0x107c19b835106c2 0x2fc074807707da) (w 0x1e9c36c87b9078e 0x4ac21183eb0f6a 0x255400c85ed022a 0x1c08f85870d3e)) (q (w 0x108c1bd85bb0aee 0x13e00c84210032 0x7fc0b6819d164d 0x133c1c185931506) (w 0x10dc2d884c91812 0xfac2db85ed009e 0x1cc116404f8032 0x2fe07486d880ef)))) (q (q (q (w 0x9c420a811f0589 0x742069c5ed009e 0x34c12c88eb001a 0x1c2f6804f0a52) (w 0x2672006c0190842 0x47c2bb86d90202 0x1042027c5bb0032 0x252c5b6824f0242)) (q (w 0x1aec067806d0df6 0x41419181610cfa 0x1c744848a2d1662 0x2fc0a783c7133a) (w 0x16dc3da87a70db2 0x13c2c2826707d6 0x47c2c3869f12aa 0x17b4211800d13d2))) (q (q (w 0x16ec2bb80070032 0x2fe08f8b9e809f 0x43c00680a50bd9 0x13e2dd804f017e) (w 0x6e12d890b0035 0x3d414881210741 0x107c14780d10e3e 0x1af41918991029e)) (q (w 0x26144e487dd066e 0xfac02981630f9e 0x18a407c827f0032 0x1a3c34f89550d42) (w 0x161400685870d3a 0x13c05f8287000e 0x6a052c00d13d2 0x2cd4041818d0806)))))))) (q (q (q (q (q (q (q (w 0x34407a80f307da 0xa3c38e89090152 0xc8c0a786fd083e 0x1f740ac83370d76) (w 0x16dc3da89851392 0x18a4029801907d6 0x1a3c34f89550d42 0x1c00685870d3a)) (q (w 0x344f480bf0aee 0x37a006c04f014a 0xe0c00484c90736 0x51457e83b90102) (w 0x6e00383eb083e 0x69a006c00d050d 0x2cc40d040a5869a 0x28413b801b083e))) (q (q (w 0xb0405280ab10de 0x26440a786bd0e3e 0x641f5816302c2 0xf242f6401b800e) (w 0x2fc00d8007146a 0x64211800d009e 0x3600c84210b76 0x128c2db810d0f59)) (q (w 0x3605f8577001a 0x205a00dc16300c5 0xd8c371404f970a 0x1ddc23d809880c7) (w 0x2641e980088133 0x1eea04cc2330eee 0x15418540a1801a 0xd6c05e836080ab)))) (q (q (q (w 0x16345ee830c814b 0x1eec05ec2370ba2 0x1ee4003845b0f6e 0x12d413a40bf88c6) (w 0x54c0038a69046e 0x2bc45bc40cf88b6 0x82424b843d0102 0x8945e240d3800e)) (q (w 0x54142843d0796 0x79c14b833f0252 0x114c00ac007096a 0x37e25a81e701a6) (w 0x1b40388b630195 0x194400040e9800e 0x37c17e80b90c9e 0x79c07480d3002a))) (q (q (w 0x1cc436484b501de 0x1bbc428845b02ca 0x58c18c8357019e 0xacc123400182a6) (w 0xf2c5b6861f08ee 0xb5c39884b501de 0x1bbc2c68001059e 0x2fc0b180cf10a2)) (q (w 0x6003835708b6 0x15f43db84330db1 0x3222000c00102c6 0x2fe42480158016) (w 0x1b82000c0010f6a 0x1bba067c42f0866 0x58c06788030862 0xb7c43d40018002))))) (q (q (q (q (w 0x33e00385e5149e 0x33c021857d16b9 0x1f7c42840438016 0x10c3db80d38afa) (w 0x30fa000c45b0002 0x34a021c00b019e 0x772069c7b708b6 0x17ec48a8c090a9a)) (q (w 0x441bf83df03a2 0xda2008c0070992 0x81436486ef00ce 0x5940b1834b03f2) (w 0x440cd84e109be 0x116c40182b10992 0x212400084bd05f2 0x5f441b401181a6))) (q (q (w 0x1edc00380110b02 0x238c00440119102 0x15642b1853301bf 0x143443287f70ac2) (w 0x10c2be81530e3a 0x1c2f282c70436 0x2f600380bc8087 0x2f440384e71075)) (q (w 0x116c2be800b002a 0x1e9c27387ae802b 0x10c00580150f6a 0x622d80010022) (w 0x200ac5810f69 0x2452000c011085e 0x460038ae1143a 0x109c021c1630ddd)))) (q (q (q (w 0x3d600080f39026 0x10943d480cf1329 0x33e07a800108b6 0x21ec11b85190619) (w 0x56c00388170203 0x407a80cf08b6 0x1c3a000c0f5084a 0x3d600080cf82ba)) (q (w 0x4360058465093d 0x21ec11b84ab00fd 0x1c1203fc007149e 0x4362d4810d02ba) (w 0xc34171851f0591 0x21ec11b88830ba2 0x432087c0070016 0x43a000c0f50002))) (q (q (w 0x1094000410d80fe 0x118c079400181ea 0x15ba07ac001109e 0x118c1ed810f8b02) (w 0x45600080f5084a 0x14440bf878b09a5 0x43c41c411f844e 0x3d408a84250016)) (q (w 0x9ac53640018002 0x3cc0b18aee81eb 0x204a08ac41308c6 0x12d40c3412995aa) (w 0x192453782768257 0x1cc09281a50216 0x14e42a9412581de 0x27d437b81450696)))))) (q (q (q (q (q (w 0x3bc5bc8081024a 0x20600384c90fee 0x187c159898d03a1 0x496003858d030e) (w 0x67c1bf85fb096a 0x2bc41a88057162e 0x3bc0b286c90102 0xbe422d81530e62)) (q (w 0x4544278001097a 0x119438781630dde 0x15e41b800701e6 0x15c08a80d3109d) (w 0x21441d405788f2 0xf6c232870b017a 0x45441c845b084a 0x132a040c0570016))) (q (q (w 0x21942b18abd0056 0xb1c0e3802b8a1a 0x10941ed84650e16 0x116c41c80810bca) (w 0x15c00581150002 0x2f440b4081800e 0x13a042c42512b6 0x2054042810d12b6)) (q (w 0x45417c845b084a 0xfe4087408580ae 0x116c05e8c4681a7 0x952069c57901a6) (w 0x119406985a7021a 0xbe422d808507f2 0xaa042c08100ae 0x9ac2c5402b8bca)))) (q (q (q (w 0x151417c85790d4e 0x15c04080850866 0x2732000c001022a 0x1c30f81d116c6) (w 0x10ac000841680af 0x16b42b1872c8103 0x2162f2802b0a2a 0x20b4069c4211025)) (q (w 0x18c2079c0010102 0x2bac00441158102 0x462097c13d0bbe 0xca08cc0070826) (w 0x13cc020838103aa 0x20fc214880300a6 0x189422f84d50fde 0x1abc31d868f0cba))) (q (q (w 0x311416a82d10c22 0x213c55b88b70c9a 0x2ff43db88490232 0x3cc22d8495025e) (w 0x441684a30dde 0xce040811510a2 0x17545a48b5105d9 0x125425183b10756)) (q (w 0x241c1d14041800e 0x4c600480e30c06 0x5fc28e898f09a5 0x230c357813100ae) (w 0x1cc55b863d0c22 0x13241e88c090012 0x2d45fe815f0d92 0x4bc020884f053e))))) (q (q (q (q (w 0xcc37784a3092a 0x45442880f308b6 0xc140008081105a 0x19c03b40338102) (w 0x20b421680328083 0x1cc2019c0010102 0x1bbc2528057829a 0x1de0038c6680e7)) (q (w 0x213c069c46b01a5 0x1cc08a885100ee 0x1c3c000882d08b6 0x20b421680810066) (w 0xaa000c0010102 0x214081402b8476 0xce000845b1312 0x2a84212857d0add))) (q (q (w 0x2962019c03300e7 0xd54049407784e6 0x160437e40818772 0x6e439540858e16) (w 0x10741df4093829e 0x7e41f384b3028a 0xc443f2800903ee 0xdfc2da82e70a32)) (q (w 0x21400382bf06ea 0x2c21785e908b6 0x2140058092810b 0x1094035815b08ca) (w 0x162a019c0010066 0x2c25b406b84e6 0xce0228033010b 0x11641c84631019)))) (q (q (q (w 0x1f52019c03300e5 0x432015c07f0056 0x402039c7d5017a 0x53c50340bd800e) (w 0x1c15f86cb0fda 0xdfc0e381cd02c2 0x1c22d80bd009e 0x116c0158073084a)) (q (w 0xae000859b1122 0x1cc03f81030fa9 0x224422d802b00d6 0x18a015c0010b36) (w 0x1b6c3798aa3084a 0xae000845b0056 0x2c212810f0089 0xae20b80330056))) (q (q (w 0x4405340338c62 0x116c01988511122 0x166c01580010fa2 0x2a8c4284011800e) (w 0x204c232870f0066 0x1f44416845b0022 0x2dd2008c02b0002 0x1c4e8806d00c2)) (q (w 0x13e15d8a5c808b 0x204c233816b0e1d 0x20b4008884f08c6 0x28c2031c45b0056) (w 0x4140718277007e 0x1cc201fc4b505d6 0x1bbc416806b829e 0xcc4288063007e))))))) (q (q (q (q (q (q (w 0x118c40984670e1e 0x1f444168011109e 0xfa008c02b0002 0x35c3db402b82d6) (w 0x136193804c8067 0xcc42780d30e1d 0x18e00880010fa2 0x3541f2838f0f25)) (q (w 0x88c15d817f03da 0x3024226885b05d6 0x10a425188a90992 0x108400387b70bc6) (w 0x2204251806318de 0x4400087d108b6 0x1fe13384a080e7 0x14dc13388b31639))) (q (q (w 0xfc4568840d0226 0x31bc2f186c907a2 0x1cc40a580070946 0x22040318bfd00fe) (w 0x1f44377845b00e6 0x2ff2039c0110002 0x442fa8881088a 0x2f603980010fa2)) (q (w 0x34e0038267043d 0x1b24069814b0e61 0x18c377845b151e 0x1f4403980bd0bea) (w 0x2fd2031c0110002 0x4441b80630946 0x30f4037888080c7 0x10ac008807300c6)))) (q (q (q (w 0x2a8c44040118022 0xc3a031c4650e1e 0x163411180f105ca 0x21e442888910f7e) (w 0x1c3e8884f057e 0x214444880a680e7 0x1f4440987b70afa 0x29e003884f0002)) (q (w 0x43e88063109d 0x18e41680a708b6 0xafc38784650251 0x3e422d84130716) (w 0x4442780630fa2 0x4a2000c82d0002 0x104c416800108c6 0x42000c01101f2))) (q (q (w 0x440c18001085a 0x460ac882c8003 0x3102031c6ef0e1e 0x514071806d00c2) (w 0x1aa030c22f0106 0x20b42be885113e2 0xfb2036c7b70dde 0xbac01f804500c2)) (q (w 0x58439886c9096a 0x29844874045829e 0x7f40918029004e 0x31c05a82771296) (w 0x414142812700b2 0x1b2440984b505d6 0x53c0b080450e62 0x42be88511152))))) (q (q (q (q (w 0x1b442780630dde 0x9e3db8007105a 0x20da014c2711101 0x15f4428858104e2) (w 0x22013c7b7004e 0xde2022c47f08e6 0x1f4202cc29b054a 0x9e41680270086)) (q (w 0x204a021c1630fa1 0x5643874061977a 0x4e459888a880db 0x99c185887d009e) (w 0x1f415087b7000e 0x1b24296866b01c6 0x12040a781610e62 0xfac41686ef057e))) (q (q (w 0x26ba027c007004e 0x1cc436480a784ce 0x13c2fb814f02c2 0x20b40318849004e) (w 0xc2a027c0070dde 0x50c20182670242 0x12d401583ed0106 0x58439886c905d6)) (q (w 0x20b4377804f029e 0xae0038063004e 0xf3420189a11891 0x1bdc4fa82670106) (w 0xc9400387f7057e 0x53c39884470d92 0x44387882d02c2 0x1bbc01387d10056)))) (q (q (q (w 0x1ac00380a6809f 0x584364804f0bee 0x1f44008870f105a 0x25a027c6ef004e) (w 0x6f444c4083857e 0x100c475807d0b4a 0x99c1858a7f043a 0x1ac00384b505d6)) (q (w 0x213c39f8297088e 0x44387804f0106 0xac40981610d92 0x9c41686ef0fa2) (w 0x46377882d02c6 0x2202013c00111ad 0x1c00880630eba 0x1f4441686ef00d6))) (q (q (w 0x4641686ef02c6 0xa9c37780b1004d 0x1c3c0088033109e 0xae2108010804f) (w 0x136193866f0099 0x862027c14b0d91 0x2e74046837d0006 0x31041e883d90076)) (q (w 0x3ec024809b0832 0x52c36480711326 0xbac111873101c2 0xa5c21d885b05d2) (w 0x128c2f187b711ae 0xac40980b51102 0xcc42786ef0002 0x1c00887d1004e)))))) (q (q (q (q (q (w 0x1edc070855a804f 0x1cc401dc6ef016a 0x4318885100fe 0xac40988030022) (w 0x216a013c7d1004e 0x1c0e84063800e 0x1f6003887c80d7 0xaca03fc0071251)) (q (w 0x1c13c4083800e 0x25e003894a811b 0x27ba04dc00704f9 0x1c3f640a7800e) (w 0x31e0038a34817b 0xbda069c0070559 0x1c17940d5800e 0x3c6003832e81af))) (q (q (w 0x2de2079c0070635 0x1c5b14101800e 0x436003821e8207 0xaa2087c007039d) (w 0x1c0654113800e 0x45600381ba8197 0x85a090c0070eb9 0x1c1c34123800e)) (q (w 0x4a600381f2824f 0x32204fc007013d 0x10a40084007800e 0x4be32f88128193) (w 0x1c3a013c0c9004d 0xcc4278001013a 0x27637780110fa2 0x1c407d80490641)))) (q (q (q (w 0x25cc398804f01c2 0x15f442881210226 0x204c05a88d7052e 0x213c000809d0842) (w 0x9c11880110066 0x13e3db86ef0fa2 0x14141f082350ac1 0x1c3c0aa85a30d92)) (q (w 0x204c01d8731021a 0x213c00082670056 0x1f4401385f50066 0x200c377804f0022) (w 0x182013c0110852 0x2c400880010842 0xce013870f0dde 0xcc00881191101))) (q (q (w 0xac4b788128023 0x9c0008011109e 0x27c45c840118dde 0x1f44387863110a2) (w 0x3e456a4027905a 0x213c09784130022 0x20b4067870f004e 0xae2188010804f)) (q (w 0x9e013842d0021 0xce3248a6f0fe1 0xee07380e50c01 0x46c065822300a9) (w 0x50423a8b3b0186 0x9c25a82eb020a 0x674499404f8022 0x544364405586a2))))) (q (q (q (q (w 0x154578810900ce 0x22745fe804f0e62 0x9c44087d101f2 0x16ba027c82d0022) (w 0x2e3c29b8025012e 0x1074264818509ba 0x13c07e80ff01d6 0x22042db80730b36)) (q (w 0x9c00887d1084e 0x1424007402597fa 0x21c041806b0116 0x22409584b50c3e) (w 0x154578400f86a2 0x2441d9808a809f 0x3a40808251044a 0x1b24033861f00d6))) (q (q (w 0x4409584b502ca 0xbe44168bfd004e 0x2ff4013804f06da 0x20b401280111102) (w 0x9041c8840a809f 0x3a41288c4107c6 0x1b240338af1044a 0x4ac25a80a702ca)) (q (w 0xbe42fe8881004e 0x440278055004a 0x941b68bfd105a 0x3bc1b6404f905a) (w 0x44012804f00ab 0xa43e84025905a 0xc42cc402997fa 0x98c1ad835d09ee)))) (q (q (q (w 0xc8c24186430cb2 0x1f9c26983370322 0x2240f481e10782 0x19c04c8bdb04a2) (w 0x1040748171059e 0x25b405681650d92 0x282c093806b109e 0x14a425a861f04b2)) (q (w 0x9c3f780011102 0x20b4014854509aa 0x2ff401287b71006 0xdb400884271026) (w 0x154012882d0052 0x20b400880250052 0x2dc2838664804b 0x25a45f640298d62))) (q (q (w 0x18a44aa86951792 0x2c0a018c2150c4e 0x1ac405b8975015e 0x1b5c1f44041912a) (w 0x13cc1e386590d16 0x6bc0bb81790082 0x14410a8031035a 0x132404f86c9007a)) (q (w 0xbac42781450f6e 0x3bc4f884b511a2 0x2ff441f87ef0002 0x1f4442484f3105a) (w 0x442138813004e 0xc640180251102 0x5a01ec09517f9 0xdc4052820d06b2))))))))) (q (q (q (q (q (q (q (w 0x152c13284910cca 0x191c312865d0cf6 0x5e27983c70c8a 0x189c33d81330a95) (w 0x16845a582430352 0x25d400b82630076 0x141c30480b9015e 0x13cc35881d7016e)) (q (w 0x243c14d8750802f 0xd04052403b91ae 0x65c01d80af02d2 0x124409982630326) (w 0x196433b854b04ca 0x5c27983c70c86 0x20fc3f780010826 0x20b44018bfd09aa))) (q (q (w 0x5e42780251026 0x59c2a584910051 0x6ac31389550cf6 0x25d402585a10486) (w 0x100405c80af161a 0x225435881d706f2 0x4d42a5402989e6 0xb6c16e80290cee)) (q (w 0x20fc3f78001002e 0x204c401882d004a 0x1cc43db803d109e 0x212421388810062) (w 0x4fa00bc0110fa2 0xdc0078109023a 0x14d41a584e5037a 0x12d4092812b0116)))) (q (q (q (w 0xbe40d2857d10a2 0x3bc0138bfd0992 0x3112007c7b70022 0xcdc167836115ae) (w 0xfcc08580ed0282 0x42401984b50092 0xf1c2be81a510a2 0x3bc01382f909e6)) (q (w 0x25b405687b70022 0x594364800f109e 0xdb4000882d1092 0x944018017105a) (w 0x9c0908880801f 0xe4c4404017801e 0x44213800f17fa 0x12d402389508053))) (q (q (w 0x15f40d288510066 0x44077802717fa 0x59405686c90f6e 0x1f44014884f12da) (w 0x944168001002e 0x3540e04017801e 0x1edc5fe857d10a2 0x20b2007c00f0fa2)) (q (w 0x3c00b873102a6 0x3e0158011085a 0x3c0058c3f011e 0x8340ca88708023) (w 0x25241ff40178602 0xef428d8102804b 0x40c06540279566 0x58c11e847c8053))))) (q (q (q (q (w 0xae00780110016 0xff2018c085001d 0xac01840338b02 0xc621584168057) (w 0x6d2015c00f0056 0x12dc005814f02b2 0x58c3e440378016 0x6c013871e8077)) (q (w 0x16dc0a781631322 0x284c4bb401b8ba2 0x1b6c2e882f511f6 0x6e21580370036) (w 0x2f2013c42504ad 0x36425a89ff0c3e 0x53c10186c50e56 0x235c0b08b53052e))) (q (q (w 0x2c8a01bc0b51072 0x12d41758b1b0ac6 0x14fa01ec5dd111e 0xbac54685cd15fa) (w 0x3644194041896a 0x160438e8993007a 0x14c1e380250646 0x2c2ee8037029e)) (q (w 0xdc00a8027016a 0x12dc2ee800b004e 0x5600d800b09da 0x20cc02c80dd0f41) (w 0x1f2c3e989930e7e 0x58c02680170f7a 0x14c4a180b50076 0x1bc200bc457078e)))) (q (q (q (w 0x1ba457786db0066 0x104c00d8015002e 0x2c276842b084a 0x1ffc2c087a6802b) (w 0x165405e40178016 0x5a00dc88f13fe 0x440158417002a 0x5600780010856)) (q (w 0x5600a8433001d 0x5600a842f001d 0x5400580771175 0xa5c2024017801e) (w 0x2d408f851102fe 0x1f0c0a7871f021e 0x1764212823d0db6 0x9411e807a804b))) (q (q (w 0x3c0008413002e 0x37c2814001802a 0x8ac28885630b26 0x43c554857f038e) (w 0x2c04985d90016 0x3c00a8011010a 0x4407a800f0062 0x58c00a800f0002)) (q (w 0x3c042800f0062 0x3c219800f085e 0x25a007caab0003 0x32a008c5cd0a6e) (w 0x17c22a401580fa 0x961118062802f 0xe5409682ff0021 0xd3c2f18c6f07ca)))))) (q (q (q (q (q (w 0x455f83ee8023 0x22000c00f0016 0x15dc000400f879a 0xae2b88000804f) (w 0x9e01580270f75 0x9c000800d1411 0x178c1758aa68003 0xae5988276804f)) (q (w 0x20c2018c0a10f55 0x2132019c819001a 0x3a006c81f001a 0x16c01a400f87aa) (w 0x2f401ac9fb04ee 0x6440b4037801e 0xf600c895c8077 0x2a5a007c00f0069))) (q (q (w 0x1bc1e784a70252 0x400e40358bbe 0x11e210882c803b 0x1262bb858315a9) (w 0x20b2025c5771151 0x15dc024842102c6 0x560718014809b 0x96c022856712ad)) (q (w 0xfc25a818d0666 0x21440a7873105d6 0x2a42c088370afa 0x1084416804d0fa2) (w 0x1242bb870f01a2 0x564024403f8002 0x11c2bb8821007e 0xfe2c185771042)))) (q (q (q (w 0x15d401f85710061 0x109401fc03f0f6e 0x2c55f803f07de 0x9841bb403f807e) (w 0x8cc35a40458002 0x4542d8805d0386 0x1940d140478002 0x7ac023804984ee)) (q (w 0x16c401f85ef0862 0x118402283770002 0x26c122806a808f 0x70c0df827b0332) (w 0x26a026c00100ba 0x1940c081bf0336 0x17bc02682770092 0x76445440498002))) (q (q (w 0x136000803f0026 0x29ac54481110091 0x1edc0268bfd0992 0xfc2188c010026) (w 0x118402380450b62 0x22a2022c3770002 0x6400387b700d2 0x11425e803f1802)) (q (w 0xf2003c00105f2 0x28244104045807e 0x22fc3774007800e 0x122403c4047808a) (w 0x9dc08383b7005a 0x15b401c85c701da 0x8fc07885670ad6 0x2c6c546818901b6))))) (q (q (q (q (w 0xfc25a80ef0156 0xdb400080c51042 0x12f42fe815d0e1e 0x202016c6ef05f2) (w 0x1b240768859002e 0x96c0b280750ada 0x2423b818d0206 0x2ac01c8aad04ee)) (q (w 0x3bc062826f0fee 0x1cc406780011042 0x18c4428802d02a6 0x1c02286ef008e) (w 0x1bbc00f87d0800f 0x2e8c0008007008a 0x1cc2004c163000f 0x5840a786c90e86))) (q (q (w 0x1f44054857d10a2 0x1c3db80011092 0x1c03680450012 0xa3405d4017808a) (w 0x2ac01f856b0ad2 0x12b401b401f8002 0x2a42b1801f0182 0x2ea00fc0010156)) (q (w 0x133c1a9832913ea 0x1a016c001007e 0xfc40164037829e 0x7c1a38309001e) (w 0x425a80ab0036 0x12f40b086c9159a 0x1c07c80170a8a 0xdc3988bff10a2)))) (q (q (q (w 0x3e02280090fa2 0x63456684b50029 0x243e8800f0312 0xdc3988bff10a2) (w 0x10a004c001008a 0x11400380090152 0x114003806d0002 0x1e01f8007075a)) (q (w 0x1c00584b70306 0xadc3e4400982c6 0x1604000800b022e 0x3e00480070afa) (w 0x56003800b036e 0x1e8400a82cd0f75 0x40038009001e 0x26000823e800f))) (q (q (w 0x94a007c0010499 0x412d40158002 0x6e000825c802f 0x62200fc00103fd) (w 0x40c6402d8002 0xe6000808c806f 0x2aa021c0010515 0x406940478002)) (q (w 0x13600082b48093 0x3ca027c00101ad 0x41dd40518002 0x16600083c880ab) (w 0xe7a02dc0010151 0x4011405d8002 0x17e00085b08047 0x332030c00104bd))))))) (q (q (q (q (q (w 0x410040658002 0x6000802e80cf 0x209c005803d1059 0xbe2c08007007e) (w 0x1a6017842d0b2d 0x2c377803512b9 0xbc2c080690dd2 0x2c01e8848806b)) (q (w 0xfc2c08035106a 0x143c00e8590806b 0x30f42258a6b00d6 0x17c41b84c900b2) (w 0x10ac01f8581007a 0x10c268401d805e 0xb42888015066a 0xfc087804915d6))) (q (q (w 0x15c18384a30bbe 0x15f402288510852 0x3e4215801d04fe 0x165c01a82f9005e) (w 0x31c02c88a8803b 0x1f442be88510946 0x74017842b008a 0x15b4598401d8b2e)) (q (w 0x3e00d800f00ba 0x104c2be800d017d 0x2fea006c597003a 0x1c00687ad0856) (w 0x76006893d0b6e 0x1edc005842b06bd 0x1eb400e87bb0032 0x36003803f001a)))) (q (q (q (w 0x204a00ec639109d 0xcc41640358076 0x11421488028067 0x15f400380330077) (w 0x208400c88248087 0x160c2be803f0086 0xcc21686ee8033 0x15f40228821000e)) (q (w 0x3dc26d80a28087 0xfc42c981df1622 0x140018021092a 0xe645d381dd0a42) (w 0x132426684cf1812 0x342a282f91152 0x2084251835700be 0xfc00c804301f2))) (q (q (w 0x15f401988510002 0xc52000c007008a 0x18402d8123004a 0xcc00087d10bc6) (w 0x15f40228851000e 0xe0ab870e8003 0xc3e880671151 0x151402280430002)) (q (w 0x641ab803f001a 0x1c20d80018b06 0x10ac57f8b94800b 0x40058023000a) (w 0x160c02140018afa 0xb401b8028800b 0x20c4009882c8033 0x15142be803b0027))))) (q (q (q (q (w 0x8601f8007001a 0x14d421c80710021 0x7c2e585c700c6 0x178c00b801b0ace) (w 0x2cdc4db401180b6 0x31bc1e083d90a8e 0x13942918535069e 0x190434782630322)) (q (w 0xd4430a86190d92 0x4402e8ac50296 0x128c27983570a8a 0x1cc40a687d101c2) (w 0x46264803f00a6 0x17342e5853700fd 0x154364401780c6 0xb400882cf0296))) (q (q (w 0x178c25188a9002e 0x84398814d0fa2 0x1144288001000a 0x342a2857d0026) (w 0x1c3a008c03f000e 0x1143988011028e 0x159c0264011800a 0x241778b6d0196)) (q (w 0x6400740098072 0x2db402740098012 0x38c02680150ace 0x19401540098012) (w 0x178c22e80170aca 0x11c025800904fe 0x128c00280f90002 0x15f4009804510a2)))) (q (q (q (w 0xfc003800d0a8a 0xdc07140018022 0x22b2004c04112d6 0x154198886101c6) (w 0x2400b844f1662 0xbac22e85630aca 0x11ac3e885e3004e 0x438780b30006)) (q (w 0x128c00280f9006a 0x21440088051003a 0x342a2857d0026 0x165c0038045007e) (w 0x4215802e8003 0xf43db40018b2e 0xc421587b68007 0x1c00087ad0af2))) (q (w 0x2c00140058826 0x401f80050f5e 0x1edc005835e8007 0x80030986) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h59 h64 h91 h108 h114 h116 h122
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598598 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3321⟩,⟨Z334,(R u21 Z1449 21),Z2374,Z3810⟩,⟨(R u108 Z601 108),Z1637,(R u101 (R u85 Z2745 85) 101),Z3948⟩,⟨Z923,(R u101 Z1898 101),(R u59 (R u57 Z3014 57) 59),Z4027⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,(R u108 Z2250 108),Z3496⟩,⟨(R u65 Z440 65),Z1515,Z2412,Z3864⟩,⟨Z707,(R u101 (R u65 Z1704 65) 101),Z2803,Z3968⟩,⟨(R Z983 u91 91),(R u101 Z1941 101),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4050 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,(R u108 Z2268 108),Z3572⟩,⟨Z492,Z1543,(R (R Z2456 u44 44) u64 64),Z3908⟩,⟨(R Z773 u80 80),Z1791,Z2856,(R Z3986 u91 91)⟩,⟨(R Z1040 u116 116),Z2011,Z3251,Z4067⟩⟩,⟨⟨Z179,Z1358,Z2340,Z3663⟩,⟨Z518,Z1579,(R (R Z2644 u116 116) u123 123),Z3928⟩,⟨(R u16 Z795 16),(R Z1843 u44 44),(R Z2911 u116 116),Z4009⟩,⟨(R u85 Z1107 85),Z2057,Z3299,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u108 Z2144 108),Z3331⟩,⟨Z346,(R u85 Z1482 85),Z2378,Z3825⟩,⟨(R Z612 u80 80),Z1650,Z2768,Z3952⟩,⟨(R u114 Z927 114),(R u37 Z1908 37),(R u108 Z3097 108),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4136,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1222,(R u108 Z2254 108),Z3515⟩,⟨(R u65 Z450 65),Z1527,Z2418,Z3875⟩,⟨(R Z721 u80 80),(R u114 Z1750 114),Z2837,Z3972⟩,⟨(R Z1011 u28 28),(R u37 Z1970 37),Z3198,(R Z4054 u91 91)⟩⟩,⟨⟨⟨Z141,Z4162,Z141,Z141⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2299 u41 41) u61 61),Z3610⟩,⟨Z499,Z1547,(R u121 (R u114 Z2516 114) 121),Z3915⟩,⟨(R u16 Z781 16),Z1801,(R Z2881 u64 64),Z3993⟩,⟨(R u85 Z1061 85),Z2029,(R Z3259 u123 123),Z4072⟩⟩,⟨⟨Z187,Z1433,Z2346,Z3708⟩,⟨Z539,Z1588,Z2654,Z3933⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z1849 108),(R u121 Z2942 121),Z4013⟩,⟨(R u85 Z1111 85),Z2063,Z3303,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1195,(R Z2168 u122 122),Z3339⟩,⟨(R Z400 u80 80),(R u85 Z1490 85),Z2386,Z3830⟩,⟨Z651,(R Z1656 u80 80),(R u114 Z2792 114),Z3959⟩,⟨Z936,(R u101 Z1933 101),(R u121 Z3138 121),Z4038⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1226,(R u108 Z2258 108),Z3524⟩,⟨Z471,Z1533,Z2425,Z3881⟩,⟨(R u16 Z725 16),(R u114 Z1757 114),Z2841,Z3978⟩,⟨Z1016,(R u101 Z1987 101),(R Z3207 u122 122),(R Z4059 u91 91)⟩⟩,⟨⟨⟨Z160,Z4166,Z160,Z160⟩,Z1325,(R u101 Z2313 101),Z3617⟩,⟨Z504,Z1554,(R (R u114 Z2592 114) u122 122),Z3920⟩,⟨(R u16 Z786 16),Z1811,Z2887,Z3997⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,Z3291,Z4076⟩⟩,⟨⟨Z287,Z1437,Z2361,Z3715⟩,⟨Z547,(R Z1600 u91 91),Z2665,Z3938⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),(R u59 (R u57 Z3000 57) 59),Z4017⟩,⟨(R u21 Z1142 21),(R u121 Z2102 121),Z3308,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,(R u108 Z2201 108),Z3436⟩,⟨(R Z404 u80 80),Z1504,Z2391,Z3860⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R u114 Z2796 114),Z3963⟩,⟨Z968,(R u101 Z1937 101),Z3155,Z4044⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),(R u108 Z2263 108),Z3566⟩,⟨Z479,Z1539,Z2429,Z3901⟩,⟨Z766,Z1770,Z2851,Z3982⟩,⟨Z1036,(R u101 Z1997 101),Z3239,(R Z4063 u91 91)⟩⟩,⟨⟨Z173,(R Z1337 u122 122),Z2325,Z3653⟩,⟨Z512,Z1561,Z2636,(R Z3924 u91 91)⟩,⟨(R u16 Z790 16),Z1822,(R Z2907 u116 116),Z4003⟩,⟨(R u85 Z1103 85),Z2052,Z3295,Z4080⟩⟩,⟨⟨Z293,(R Z1441 u91 91),Z2370,Z3760⟩,⟨Z565,Z1606,(R u37 (R u21 Z2710 21) 37),Z3943⟩,⟨Z897,(R u101 Z1892 101),(R u59 (R u57 Z3010 57) 59),Z4021⟩,⟨(R u85 Z1159 85),Z2117,Z3314,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3322⟩,⟨Z335,(R u85 Z1475 85),Z2375,Z3817⟩,⟨Z605,Z1641,(R u101 (R u85 Z2746 85) 101),Z3949⟩,⟨(R u114 Z924 114),(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3015 57) 59),Z4031⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R u108 Z2251 108),Z3510⟩,⟨(R u65 Z441 65),Z1516,Z2414,Z3866⟩,⟨(R Z718 u80 80),Z1712,Z2806,Z3969⟩,⟨(R Z988 u91 91),Z1957,(R (R Z3183 u58 58) u61 61),(R Z4051 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,(R u108 Z2269 108),Z3574⟩,⟨Z496,Z1544,(R u108 Z2472 108),Z3909⟩,⟨(R Z774 u80 80),Z1797,Z2858,Z3987⟩,⟨(R Z1041 u116 116),Z2016,Z3252,Z4068⟩⟩,⟨⟨Z180,(R (R Z1362 u25 25) u28 28),Z2341,Z3665⟩,⟨Z520,Z1582,(R (R Z2645 u116 116) u123 123),Z3929⟩,⟨(R u16 Z796 16),(R Z1844 u44 44),(R u121 Z2939 121),Z4010⟩,⟨(R u85 Z1108 85),Z2058,Z3300,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,(R u108 Z2145 108),Z3333⟩,⟨(R Z349 u69 69),(R u85 Z1484 85),Z2381,Z3827⟩,⟨Z645,(R Z1653 u80 80),(R Z2776 u50 50),Z3954⟩,⟨(R u114 Z928 114),(R u37 Z1910 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4035⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4137,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,(R u108 Z2255 108),Z3517⟩,⟨Z455,Z1529,Z2420,Z3876⟩,⟨Z722,(R u114 Z1752 114),Z2838,Z3974⟩,⟨(R Z1013 u28 28),(R u37 Z1972 37),Z3199,(R Z4055 u91 91)⟩⟩,⟨⟨⟨Z151,Z4163,Z151,Z151⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3613⟩,⟨Z501,Z1548,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3917⟩,⟨(R u16 Z782 16),Z1808,Z2882,Z3994⟩,⟨(R u85 Z1062 85),Z2030,(R Z3260 u123 123),Z4073⟩⟩,⟨⟨Z191,Z1434,Z2348,Z3710⟩,⟨Z542,Z1589,Z2656,Z3935⟩,⟨(R u21 (R u1 Z842 1) 21),(R u108 Z1853 108),(R u121 Z2943 121),Z4014⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),Z3304,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,Z2170,Z3352⟩,⟨(R Z401 u80 80),(R u85 Z1493 85),Z2387,Z3831⟩,⟨Z654,(R Z1657 u80 80),Z2793,Z3960⟩,⟨Z941,(R u101 Z1934 101),(R u121 Z3143 121),Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4149,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1227,(R u108 Z2259 108),Z3525⟩,⟨Z472,Z1536,Z2426,Z3895⟩,⟨(R u16 Z731 16),(R u114 Z1758 114),Z2842,Z3979⟩,⟨Z1017,(R u101 Z1988 101),(R Z3209 u122 122),(R Z4060 u91 91)⟩⟩,⟨⟨⟨Z161,Z4167,Z161,Z161⟩,Z1328,(R u101 Z2317 101),Z3619⟩,⟨Z508,Z1556,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3921⟩,⟨(R u16 Z787 16),Z1813,Z2889,Z3998⟩,⟨Z1076,Z2047,Z3292,Z4077⟩⟩,⟨⟨Z288,Z1438,Z2362,Z3735⟩,⟨Z551,(R Z1601 u91 91),Z2666,Z3939⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),(R u59 (R u57 Z3001 57) 59),(R Z4018 u91 91)⟩,⟨(R u85 Z1156 85),(R u121 Z2106 121),Z3309,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4126,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1215,(R u108 Z2203 108),Z3437⟩,⟨(R Z405 u80 80),Z1507,Z2392,Z3861⟩,⟨Z703,(R u101 (R u65 Z1692 65) 101),(R u114 Z2797 114),Z3964⟩,⟨Z969,(R u101 Z1938 101),Z3158,Z4046⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1271 121),(R u108 Z2265 108),Z3568⟩,⟨Z486,Z1540,Z2430,(R Z3902 u91 91)⟩,⟨Z767,Z1771,Z2852,Z3983⟩,⟨(R Z1037 u116 116),(R u101 Z1998 101),Z3245,(R Z4064 u91 91)⟩⟩,⟨⟨Z174,(R Z1338 u122 122),Z2329,Z3654⟩,⟨Z513,Z1565,Z2639,Z3925⟩,⟨(R u16 Z792 16),(R Z1839 u44 44),(R Z2908 u116 116),Z4004⟩,⟨(R u85 Z1104 85),Z2053,Z3296,Z4081⟩⟩,⟨⟨(R Z298 u69 69),(R Z1442 u91 91),Z2371,Z3762⟩,⟨(R (R Z589 u28 28) u44 44),(R u16 Z1609 16),(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨(R Z908 u50 50),(R u101 Z1894 101),(R u59 (R u57 Z3011 57) 59),Z4023⟩,⟨(R u85 Z1166 85),Z2135,Z3315,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),(R (R Z2142 u41 41) u58 58),Z3327⟩,⟨Z343,(R u85 Z1478 85),Z2376,Z3820⟩,⟨(R u108 Z607 108),Z1645,Z2753,Z3950⟩,⟨(R u114 Z925 114),Z1905,Z3052,Z4032⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,(R u108 Z2252 108),Z3512⟩,⟨(R u65 Z443 65),Z1518,Z2415,Z3868⟩,⟨(R Z719 u80 80),Z1723,Z2813,Z3970⟩,⟨Z989,(R u37 Z1960 37),(R (R Z3184 u58 58) u64 64),(R Z4052 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u108 Z2271 108),Z3577⟩,⟨Z497,Z1545,(R u108 Z2473 108),Z3911⟩,⟨(R Z775 u80 80),Z1799,Z2859,Z3988⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,Z3257,Z4069⟩⟩,⟨⟨Z181,Z1431,Z2342,Z3668⟩,⟨Z524,Z1583,(R Z2646 u123 123),Z3930⟩,⟨(R u16 Z797 16),Z1845,(R u121 Z2940 121),Z4011⟩,⟨(R u85 Z1109 85),Z2060,Z3301,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R u108 Z2154 108),Z3335⟩,⟨(R Z352 u69 69),(R u85 Z1487 85),Z2382,Z3828⟩,⟨Z647,Z1654,(R u114 Z2790 114),Z3957⟩,⟨(R u114 Z929 114),(R u37 Z1911 37),(R u121 Z3132 121),Z4036⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,Z1224,(R u108 Z2256 108),Z3521⟩,⟨Z459,Z1530,Z2421,Z3878⟩,⟨(R Z723 u80 80),(R u114 Z1754 114),Z2839,Z3975⟩,⟨(R Z1014 u28 28),(R u101 Z1985 101),(R Z3205 u122 122),(R Z4056 u91 91)⟩⟩,⟨⟨⟨Z156,Z4164,Z156,Z156⟩,Z1316,(R u101 Z2307 101),Z3615⟩,⟨Z502,Z1550,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3918⟩,⟨(R u16 Z783 16),Z1809,(R Z2884 u64 64),Z3995⟩,⟨(R u85 Z1066 85),Z2044,(R Z3262 u123 123),Z4074⟩⟩,⟨⟨Z284,Z1435,Z2358,Z3712⟩,⟨Z543,Z1595,Z2657,Z3936⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 Z1855 108),(R u121 Z2944 121),Z4015⟩,⟨Z1128,(R u121 Z2096 121),Z3305,Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1201,(R u108 Z2197 108),Z3432⟩,⟨Z402,Z1496,Z2388,Z3832⟩,⟨(R Z669 u69 69),(R Z1658 u80 80),Z2794,Z3961⟩,⟨Z943,(R u101 Z1935 101),(R u121 Z3144 121),Z4041⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1228,(R u108 Z2260 108),Z3563⟩,⟨Z475,Z1537,Z2427,Z3896⟩,⟨(R u16 Z734 16),Z1760,Z2849,Z3980⟩,⟨Z1020,(R u101 Z1995 101),(R Z3210 u122 122),(R Z4061 u91 91)⟩⟩,⟨⟨Z162,Z1331,(R u101 Z2320 101),Z3620⟩,⟨Z509,Z1558,Z2594,Z3922⟩,⟨(R u16 Z788 16),Z1814,Z2900,Z3999⟩,⟨(R u21 Z1080 21),Z2050,Z3293,Z4078⟩⟩,⟨⟨Z290,Z1439,Z2365,Z3756⟩,⟨Z556,(R Z1602 u91 91),Z2667,Z3940⟩,⟨Z883,(R u101 Z1890 101),(R u59 (R u57 Z3002 57) 59),Z4019⟩,⟨(R u85 Z1157 85),(R u121 Z2109 121),Z3310,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4128,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1216,(R u108 Z2205 108),Z3439⟩,⟨(R u65 Z434 65),Z1512,Z2409,Z3862⟩,⟨Z704,(R u101 (R u65 Z1698 65) 101),(R u114 Z2798 114),(R Z3965 u91 91)⟩,⟨Z972,(R u101 Z1939 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1280 121),(R u108 Z2266 108),Z3569⟩,⟨Z488,Z1541,Z2435,Z3903⟩,⟨(R Z771 u80 80),Z1772,Z2853,Z3984⟩,⟨(R Z1038 u116 116),(R u101 Z2000 101),Z3246,Z4065⟩⟩,⟨⟨Z175,(R Z1339 u122 122),Z2330,Z3656⟩,⟨Z515,Z1570,(R (R Z2641 u116 116) u123 123),Z3926⟩,⟨(R u16 Z793 16),(R Z1840 u44 44),Z2909,Z4007⟩,⟨(R u85 Z1105 85),Z2054,Z3297,Z4082⟩⟩,⟨⟨Z331,(R Z1444 u91 91),Z2372,Z3763⟩,⟨(R u108 Z595 108),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),(R Z3945 u91 91)⟩,⟨Z920,(R u101 Z1895 101),(R u59 (R u57 Z3012 57) 59),Z4024⟩,⟨(R u85 Z1167 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3316,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,(R (R Z2143 u44 44) u58 58),Z3328⟩,⟨Z344,(R u85 Z1481 85),Z2377,Z3823⟩,⟨(R u108 Z611 108),Z1647,Z2767,Z3951⟩,⟨Z926,(R u37 Z1907 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4033⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,(R u108 Z2253 108),Z3514⟩,⟨(R u65 Z449 65),Z1519,Z2416,Z3874⟩,⟨(R Z720 u80 80),Z1727,Z2832,Z3971⟩,⟨Z1001,(R u37 Z1961 37),Z3192,(R Z4053 u91 91)⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u108 Z2275 108),Z3578⟩,⟨Z498,Z1546,(R Z2485 u80 80),Z3914⟩,⟨(R u16 Z778 16),Z1800,(R Z2880 u64 64),Z3992⟩,⟨(R u85 Z1060 85),Z2028,(R Z3258 u123 123),Z4070⟩⟩,⟨⟨Z184,Z1432,Z2345,Z3670⟩,⟨Z529,Z1587,Z2653,Z3931⟩,⟨(R u16 Z798 16),(R u108 Z1846 108),(R u121 Z2941 121),Z4012⟩,⟨(R u85 Z1110 85),Z2062,Z3302,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,(R u108 Z2158 108),Z3337⟩,⟨Z389,(R u85 Z1488 85),Z2383,Z3829⟩,⟨Z648,(R Z1655 u80 80),(R u114 Z2791 114),Z3958⟩,⟨Z930,(R u101 Z1932 101),(R u121 Z3137 121),Z4037⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1225,(R u108 Z2257 108),Z3522⟩,⟨Z469,Z1532,Z2424,Z3879⟩,⟨Z724,(R u114 Z1755 114),Z2840,Z3977⟩,⟨(R Z1015 u28 28),(R u101 Z1986 101),(R Z3206 u122 122),(R Z4058 u91 91)⟩⟩,⟨⟨⟨Z159,Z4165,Z159,Z159⟩,Z1319,(R u101 Z2311 101),Z3616⟩,⟨Z503,Z1553,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3919⟩,⟨(R u16 Z784 16),Z1810,(R Z2885 u64 64),Z3996⟩,⟨(R u85 Z1068 85),Z2045,(R Z3263 u123 123),Z4075⟩⟩,⟨⟨Z286,Z1436,Z2359,Z3713⟩,⟨Z545,Z1599,Z2664,Z3937⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z1859 108),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩,⟨(R u21 Z1140 21),(R u121 Z2100 121),Z3306,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4123,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1213,(R u108 Z2198 108),Z3433⟩,⟨(R Z403 u80 80),Z1500,Z2389,Z3859⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2795,Z3962⟩,⟨Z944,(R u101 Z1936 101),(R u121 Z3150 121),Z4043⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1230,(R u108 Z2261 108),Z3564⟩,⟨Z478,Z1538,Z2428,Z3897⟩,⟨Z764,Z1765,Z2850,Z3981⟩,⟨Z1023,(R u101 Z1996 101),Z3211,(R Z4062 u91 91)⟩⟩,⟨⟨Z172,(R Z1336 u122 122),(R u101 Z2322 101),Z3651⟩,⟨Z511,Z1559,Z2632,Z3923⟩,⟨(R u16 Z789 16),Z1818,(R Z2906 u116 116),Z4000⟩,⟨(R u21 Z1083 21),Z2051,Z3294,Z4079⟩⟩,⟨⟨Z291,Z1440,Z2369,Z3759⟩,⟨(R Z559 u91 91),(R Z1604 u91 91),(R Z2669 u50 50),Z3942⟩,⟨Z894,(R u101 Z1891 101),(R u59 (R u57 Z3003 57) 59),Z4020⟩,⟨(R u85 Z1158 85),Z2112,Z3311,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4129,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1217,(R Z2222 u123 123),Z3473⟩,⟨(R u65 Z437 65),Z1513,Z2411,Z3863⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),Z2799,Z3966⟩,⟨Z981,(R u101 Z1940 101),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4049⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1282 u91 91),(R u108 Z2267 108),Z3570⟩,⟨Z491,Z1542,(R u16 Z2439 16),Z3907⟩,⟨(R Z772 u80 80),Z1774,Z2855,(R Z3985 u91 91)⟩,⟨(R Z1039 u116 116),Z2009,Z3247,Z4066⟩⟩,⟨⟨Z178,(R Z1340 u122 122),Z2335,Z3658⟩,⟨Z517,Z1575,(R (R Z2642 u116 116) u123 123),Z3927⟩,⟨(R u16 Z794 16),(R Z1842 u44 44),(R Z2910 u116 116),Z4008⟩,⟨(R u85 Z1106 85),Z2056,Z3298,Z4083⟩⟩,⟨⟨Z333,(R Z1445 u91 91),Z2373,Z3800⟩,⟨(R u108 Z600 108),Z1633,(R u101 (R u85 Z2742 85) 101),Z3946⟩,⟨(R u114 Z922 114),(R u101 Z1896 101),(R u59 (R u57 Z3013 57) 59),Z4025⟩,⟨(R u85 Z1168 85),(R (R Z2139 u41 41) u44 44),Z3319,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
