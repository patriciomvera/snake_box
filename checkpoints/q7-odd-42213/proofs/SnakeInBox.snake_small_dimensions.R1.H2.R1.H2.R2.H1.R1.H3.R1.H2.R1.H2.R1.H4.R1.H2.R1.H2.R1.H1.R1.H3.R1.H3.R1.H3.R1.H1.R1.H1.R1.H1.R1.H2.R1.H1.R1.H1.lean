import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2722820 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1532079) (lf 1531274456545656852) (lf 1153060609606910172)) (node (lf 25840603766799) (lf 1396149972701069334) (lf 68725987057693) (lf 3408183)) (node (lf 87421443301511) (lf 141300197744817) (lf 9445746397716005126304) (lf 3391859)) (node (lf 53328528793629) (lf 1794253) (lf 139104127590573) (lf 125354929586206))) (node (node (lf 13221601413) (lf 1433647) (lf 122610110881943) (lf 9445881518900173848766)) (node (lf 1543675923) (lf 12550824091) (lf 121510330736797) (lf 3195211)) (node (lf 720660063086346376) (lf 55530236715013) (lf 128108474179749) (lf 3383707)) (node (lf 123705863954585) (lf 14832738445) (lf 811059) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 11879702673) (lf 123709622493385) (lf 3227907)) (node (lf 46730922074117) (lf 106115557138589) (lf 69825498701855) (lf 3490135)) (node (lf 981886983952629915) (lf 56630151028807) (lf 131407277777063) (lf 86871619387416)) (node (lf 15369347237) (lf 13893165199) (lf 16712130775) (lf 123159530176596))) (node (node (lf 10268844169) (lf 29140480991253) (lf 14832853147) (lf 3375389)) (node (lf 117108257235077) (lf 106115691405471) (lf 9371954918371161194702) (lf 3391845)) (node (lf 8117414157133615890572) (lf 1646665) (lf 136904835916005) (lf 109961632350236)) (node (lf 11879637157) (lf 5839167571) (lf 8523833403) (lf 139653010145376)))) (node (node (node (lf 9798992004) (lf 7315234853) (lf 990910679573217476) (lf 1153060608667254972)) (node (lf 96217938927759) (lf 532505) (lf 68725718491165) (lf 3178813)) (node (lf 118208171532423) (lf 141300197728417) (lf 194620404039779) (lf 3424633)) (node (lf 53328528777241) (lf 7315497029) (lf 1957999) (lf 138549069316126))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 9076798002144061571222) (lf 141304359002305)) (node (lf 10403094675) (lf 68723570860085) (lf 9298167940976811344028) (lf 3342667)) (node (lf 972865490711117960) (lf 125908377215173) (lf 1044961022799544484) (lf 3539327)) (node (lf 106113677893785) (lf 5436465223) (lf 2023651) (lf 1572928))) (node (node (lf 40133852209157) (lf 106114751766673) (lf 119311307448473) (lf 3350935)) (node (lf 46732801122309) (lf 139101174472861) (lf 69825364418639) (lf 3490139)) (node (lf 51129237069845) (lf 56630687883271) (lf 131407143297191) (lf 116558433779736)) (node (lf 99517413499013) (lf 53331750395977) (lf 2039929) (lf 136353669906516))) (node (node (lf 42333143965709) (lf 103915996995749) (lf 1810525) (lf 3473695)) (node (lf 117110136283269) (lf 140200686117023) (lf 1843297) (lf 3359079)) (node (lf 86441664369572614550765582) (lf 12101532530700077023240) (lf 15638257865) (lf 125354795368476)) (node (lf 15637815461) (lf 5839151123) (lf 17114816731) (lf 139653278580836)))) (node (node (node (lf 2483134469) (lf 12685025453) (lf 990910679573102740) (lf 1720444884831944766)) (node (lf 927837190414786694) (lf 1531963) (lf 121510733455517) (lf 3547567)) (node (lf 10330320810210796666888) (lf 1153027620231151776) (lf 59930162520101) (lf 3219847)) (node (lf 53330676293657) (lf 14027432133) (lf 1648386740299874350) (lf 123157382692916))) (node (node (lf 11208302727) (lf 11745419407) (lf 123709622509781) (lf 141304224751841)) (node (lf 14161240211) (lf 68723570745373) (lf 53332690034775) (lf 3424597)) (node (lf 50029859676187) (lf 117111747289221) (lf 57731273482279) (lf 98965710602256)) (node (lf 106113677861009) (lf 7449731143) (lf 2056403) (lf 116561655005256))) (node (node (lf 10268778631) (lf 434227) (lf 136904298930329) (lf 3383707)) (node (lf 117108257235091) (lf 9298023808194401632412) (lf 140202833862875) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 127008023060679) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 1368103) (lf 123709085573321) (lf 140754200477912) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 99517749035156) (lf 68725718605909) (lf 3326247)) (node (lf 2080579607) (lf 1144019871287689374) (lf 12986944728738600452128) (lf 3506535)) (node (lf 8191075032088930599054) (lf 119310502109321) (lf 16712016073) (lf 138548935098396)) (node (lf 127555161342116) (lf 14698602707) (lf 68727732019293) (lf 2031736)))) (node (node (node (lf 10000343173) (lf 12684992653) (lf 1540278906820018198) (lf 9445881521099734106334)) (node (lf 7674566190327676371080) (lf 16845873339) (lf 123709890928797) (lf 3424585)) (node (lf 88520954912905) (lf 46734412161093) (lf 13134568224772871192612) (lf 3441021)) (node (lf 106113677910173) (lf 14832738501) (lf 139654017433774) (lf 138550545711156))) (node (node (lf 13355835527) (lf 16040452239) (lf 123709622509721) (lf 1157564759124410592)) (node (lf 29139004465171) (lf 139101174472891) (lf 69825498701911) (lf 3359063)) (node (lf 102815008776339) (lf 1026937276696404100) (lf 13208364209916567371846) (lf 1179664)) (node (lf 55528894341157) (lf 16040730831) (lf 1728691) (lf 1638472))) (node (node (lf 9731907717) (lf 12148170899) (lf 6376104027) (lf 3227925)) (node (lf 86321931657349) (lf 69823350956063) (lf 122610245099679) (lf 3228003)) (node (lf 121508719763613) (lf 127008023044231) (lf 66527500755045) (lf 139648178307096)) (node (lf 11745419399) (lf 1008921229322190992) (lf 8523849851) (lf 126458870415456))) (node (node (lf 918828892453732493) (lf 516135) (lf 68725987057749) (lf 3326251)) (node (lf 5838725143) (lf 4362575905) (lf 141302345474209) (lf 3309935)) (node (lf 1318945) (lf 8560262142083443769480) (lf 68726792429613) (lf 109961766567966)) (node (lf 385069) (lf 1531274456545771588) (lf 1711436585126035516) (lf 139654620758136))))) (node (node (node (node (lf 1106053) (lf 12483674284) (lf 121510599237829) (lf 1153060609606910140)) (node (lf 43432789811215) (lf 532533) (lf 68725718556749) (lf 3473719)) (node (lf 118208171548823) (lf 141300197744801) (lf 9445746396616225063072) (lf 3252619)) (node (lf 53328528793625) (lf 1794255) (lf 138554371768492) (lf 126454441230366))) (node (node (lf 11074183301) (lf 7449468967) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 1812111379) (lf 16845856923) (lf 139103053717661) (lf 3244363)) (node (lf 972865490711134356) (lf 55531042086981) (lf 130307497435301) (lf 3408255)) (node (lf 106113677910161) (lf 15906480269) (lf 679987) (lf 123158187999296))) (node (node (lf 1122313) (lf 106114751783057) (lf 136904298930389) (lf 3252619)) (node (lf 46732801155093) (lf 139101174472885) (lf 69825364451415) (lf 3539287)) (node (lf 981886983818403986) (lf 56630687899719) (lf 128108608413863) (lf 98966247473176)) (node (lf 12148056197) (lf 16040714383) (lf 17114783975) (lf 125358553464916))) (node (node (lf 13490069641) (lf 4094074901) (lf 14967070875) (lf 3522845)) (node (lf 117110136316053) (lf 140200686117051) (lf 8265145767599913156766) (lf 3424613)) (node (lf 1302559) (lf 57729796874311) (lf 15638257893) (lf 116558702215196)) (node (lf 11208532105) (lf 6107603027) (lf 17114833147) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 7315365933) (lf 990910679573217428) (lf 2089087)) (node (lf 96217938911367) (lf 991297) (lf 123709890978005) (lf 3350935)) (node (lf 963857191810515078) (lf 141300197630113) (lf 15504023779) (lf 3449251)) (node (lf 53328528777233) (lf 7315628109) (lf 69826438291535) (lf 139648580960286))) (node (node (lf 1105927) (lf 11879702671) (lf 9076770979996205891734) (lf 141304358969569)) (node (lf 10403111059) (lf 68723570860061) (lf 9298167940976811278492) (lf 3391821)) (node (lf 1269787) (lf 117111478853765) (lf 1062975421309026468) (lf 83572547584016)) (node (lf 123705863938201) (lf 6376005711) (lf 2023635) (lf 136352327729216))) (node (node (lf 40133852274697) (lf 12953460881) (lf 136903762026649) (lf 3416479)) (node (lf 83417800140907063963435012) (lf 103915996946589) (lf 69825364418591) (lf 3211615)) (node (lf 33537319477269) (lf 12027736546106405347334) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 125906229502117) (lf 44535388905489) (lf 25233924200) (lf 138552693194836))) (node (node (lf 9887797121270329483268) (lf 103915996881045) (lf 53332555817045) (lf 3522847)) (node (lf 6641530511650192507012) (lf 140200551866527) (lf 1585320401457348688) (lf 3408231)) (node (lf 105014166282391) (lf 12101532530700077006856) (lf 136904835899593) (lf 126454307012636)) (node (lf 15637717129) (lf 14430150867) (lf 17114816699) (lf 1884262)))) (node (node (node (lf 2483200005) (lf 15906250925) (lf 1761367) (lf 1720444884026638398)) (node (lf 1187857) (lf 4228358203) (lf 139103053766813) (lf 3227975)) (node (lf 88520954929301) (lf 1153027620231053472) (lf 13134568226422340206660) (lf 3375485)) (node (lf 53330676293649) (lf 14832771277) (lf 140203773452463) (lf 125356405981236))) (node (node (lf 13355786375) (lf 16040452263) (lf 136903762043093) (lf 141304224751809)) (node (lf 7748434236364146507923) (lf 95507501207548606221221916) (lf 69825498701915) (lf 3473749)) (node (lf 10404369013426501148690) (lf 125908377182341) (lf 61029942616135) (lf 109960827043856)) (node (lf 123708011454617) (lf 7449862223) (lf 2056371) (lf 123158724870216))) (node (node (lf 110511187370119) (lf 3557187603) (lf 136903761928345) (lf 3178765)) (node (lf 99516339626131) (lf 1564735) (lf 123710025162959) (lf 3440993)) (node (lf 88521223397525) (lf 118210990497927) (lf 9076870068535266164902) (lf 1245208)) (node (lf 6912598055) (lf 123709085556937) (lf 136905708339416) (lf 138552827412566))) (node (node (lf 112710479126669) (lf 103366241058964) (lf 51133398294557) (lf 3162411)) (node (lf 47830836387863) (lf 1144019871287591070) (lf 1585320401457250336) (lf 3178861)) (node (lf 8191210140627843104918) (lf 7969930299079227113608) (lf 1117020816129425608) (lf 139648446742556)) (node (lf 127554490237064) (lf 14430134419) (lf 1711436586065690716) (lf 2064508)))) (node (node (node (lf 11074084997) (lf 15906349229) (lf 1540282755446259734) (lf 9445881521099734106302)) (node (lf 7674638256168252850316) (lf 12819325107) (lf 139103322218701) (lf 3457353)) (node (lf 119307817394325) (lf 55530505183301) (lf 13134568226422339960868) (lf 3506557)) (node (lf 123705863954589) (lf 15906480325) (lf 1007715) (lf 139650057355316))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 136903762043081) (lf 1157564759124213952)) (node (lf 46731190509587) (lf 103916399665309) (lf 53332690001951) (lf 3408215)) (node (lf 120407194820755) (lf 1026937276964839556) (lf 13208364209916567371814) (lf 136349106503696)) (node (lf 55528894275589) (lf 14027448463) (lf 1126035161941164210) (lf 136352864600136))) (node (node (lf 10268778629) (lf 102266662445202) (lf 8255135771) (lf 3375385)) (node (lf 99516339658901) (lf 8523341883) (lf 140202699612319) (lf 3309923)) (node (lf 6936696433977169445004) (lf 963883583378350214) (lf 57731273498697) (lf 86871887822876)) (node (lf 15503581351) (lf 1008921229322158224) (lf 8389615707) (lf 1835104))) (node (node (lf 918828892453707908) (lf 516119) (lf 53332555767837) (lf 3375413)) (node (lf 5838659591) (lf 11806208975238779502624) (lf 141302345375905) (lf 3342703)) (node (lf 18144022470681) (lf 8560262142083443753096) (lf 1639370194458083372) (lf 116558836432926)) (node (lf 163831125229612) (lf 1531274456545771540) (lf 141304224653501) (lf 139654889193596))))) (node (node (node (node (lf 1204357) (lf 3288703013) (lf 121510599237781) (lf 1153060609606779068)) (node (lf 87420906365063) (lf 434201) (lf 51132995575837) (lf 3506487)) (node (lf 118207768879239) (lf 106115557105825) (lf 1859683) (lf 3375481)) (node (lf 53328528793617) (lf 14631420108) (lf 130307430383788) (lf 1294366))) (node (node (lf 13221666949) (lf 7449600047) (lf 9076798002144061571270) (lf 141304359002361)) (node (lf 82814444134824463330082835) (lf 9224227824150620029082) (lf 139103053652125) (lf 3260747)) (node (lf 972861642219094152) (lf 117111747322053) (lf 1062977070778040516) (lf 3441023)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 1666398938913718322) (lf 125357211287616))) (node (node (lf 40133315338247) (lf 12953460909) (lf 123709622493337) (lf 3293443)) (node (lf 46731190509573) (lf 106115557073053) (lf 52232909938719) (lf 3359067)) (node (lf 1286173) (lf 47833655336967) (lf 131407143526599) (lf 105563317338136)) (node (lf 15369412773) (lf 1712209) (lf 17114783959) (lf 126458065109076))) (node (node (lf 13490135177) (lf 33538661720085) (lf 16846119067) (lf 3408159)) (node (lf 99516339626117) (lf 106115691307167) (lf 9371954918371161129118) (lf 3457381)) (node (lf 34636831121435) (lf 12101532530700077023300) (lf 136904835915977) (lf 117658213859356)) (node (lf 15637733541) (lf 5704933395) (lf 16980599003) (lf 1867876)))) (node (node (node (lf 1409359877) (lf 7315234829) (lf 972894631594852500) (lf 1720444884832075870)) (node (lf 113810124955783) (lf 991257) (lf 139103322218715) (lf 3408193)) (node (lf 1253401) (lf 869299194305052832) (lf 15436906723) (lf 3506553)) (node (lf 53330676293661) (lf 7315496973) (lf 69826438291503) (lf 105565196386356))) (node (node (lf 4764917767) (lf 16040468655) (lf 9076798002144061472918) (lf 141304358969537)) (node (lf 12013723795) (lf 68723839311901) (lf 9298167940976408625308) (lf 3375445)) (node (lf 17044376608787) (lf 125907571875973) (lf 1062977070777794724) (lf 85771570872336)) (node (lf 106113677893777) (lf 7449747535) (lf 2023603) (lf 138551351017536))) (node (node (lf 84122371432583) (lf 864788446912544912) (lf 136904298930377) (lf 3449251)) (node (lf 86321931657363) (lf 139100905971885) (lf 105785658228184424664121374) (lf 3318163)) (node (lf 85837127537679366701088780) (lf 118211393167559) (lf 9076870068535266394278) (lf 123155503644696)) (node (lf 125906229436549) (lf 53331750395921) (lf 141303956185305) (lf 139652204838996))) (node (node (lf 86321394720901) (lf 103366241173668) (lf 68725987057755) (lf 3309861)) (node (lf 7822230220957683957892) (lf 140200551768223) (lf 12986944728738600452128) (lf 3424615)) (node (lf 122606352326807) (lf 119310502125705) (lf 16712016101) (lf 1277980)) (node (lf 15637815433) (lf 14698586323) (lf 1144052860663316666) (lf 138553901154406)))) (node (node (node (lf 4630683653) (lf 12684992677) (lf 1540282755446358086) (lf 14093884496544365527102)) (node (lf 114910844690577) (lf 8254873627) (lf 123709890928845) (lf 3375433)) (node (lf 119307817394327) (lf 1153027620096835744) (lf 13134568226422340206628) (lf 3391869)) (node (lf 88521357631641) (lf 15906513101) (lf 140203773255855) (lf 126455917625396))) (node (node (lf 10134610055) (lf 12819226767) (lf 119311441764505) (lf 141304224555201)) (node (lf 1220629) (lf 106115557187765) (lf 53332690034719) (lf 3490133)) (node (lf 87421711769747) (lf 954875284611965060) (lf 61029808365639) (lf 123154966773776)) (node (lf 123708011454609) (lf 14027448519) (lf 1859795) (lf 125357748158536))) (node (node (lf 13490004103) (lf 417811) (lf 9150593986187843240136) (lf 3522835)) (node (lf 117108525670547) (lf 4362592287) (lf 140202833862815) (lf 3490145)) (node (lf 103914386186381) (lf 127007083520135) (lf 9076870067985174806694) (lf 136349643374616)) (node (lf 6912532487) (lf 1008921229322191048) (lf 140754200363224) (lf 139652339056726))) (node (node (lf 774704907479523460) (lf 417831) (lf 68725718605853) (lf 3244331)) (node (lf 5838675991) (lf 1144019321196232862) (lf 1585320401323032608) (lf 3211631)) (node (lf 8191210140627843104910) (lf 8560226109437932765320) (lf 1941613) (lf 98966650126366)) (node (lf 127555161342088) (lf 981902380739747986) (lf 1711436586065559612) (lf 2080894)))) (node (node (node (lf 13221568645) (lf 15906218125) (lf 12617996332616565440534) (lf 9445881521099733975230)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 139103322218653) (lf 3490121)) (node (lf 119307280490633) (lf 55531042054213) (lf 130307766132933) (lf 3539325)) (node (lf 88521357598865) (lf 13758931085) (lf 1007699) (lf 109964048269376))) (node (node (lf 13355901063) (lf 1450033) (lf 119311441666201) (lf 3162371)) (node (lf 46732801122323) (lf 139100906021045) (lf 69825498701903) (lf 3424599)) (node (lf 837756402579759250) (lf 1630279) (lf 13208337187768711561254) (lf 139647641436176)) (node (lf 1315079681447600132) (lf 14966972615) (lf 17114800375) (lf 138551887888456))) (node (node (lf 110511187370117) (lf 1482805) (lf 104576584825608357357961242) (lf 3522841)) (node (lf 117108525703317) (lf 8523341871) (lf 140202699579551) (lf 3342691)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 66527500755017) (lf 98966515908636)) (node (lf 15503515783) (lf 1008921229187940496) (lf 8389615675) (lf 136354475212896))) (node (node (lf 1171471) (lf 319511) (lf 68725987057741) (lf 3473717)) (node (lf 87421443301523) (lf 106115691421857) (lf 9445746397716005191888) (lf 3482023)) (node (lf 18144022470673) (lf 181425459019852) (lf 1639378441399271468) (lf 117658348077086)) (node (lf 1433773) (lf 1531270608053633044) (lf 141304224522429) (lf 1433773))))) (node (node (node (node (lf 1204359) (lf 7315267629) (lf 119311307415701) (lf 1139548160517701820)) (node (lf 96216999387271) (lf 991285) (lf 68725718556701) (lf 3522871)) (node (lf 118208171532435) (lf 141300197728433) (lf 6913040483) (lf 3408249)) (node (lf 53330676293663) (lf 7315529805) (lf 138554371571884) (lf 136350046027806))) (node (node (lf 13221798021) (lf 11879702695) (lf 8191327264458147414166) (lf 141304359002337)) (node (lf 10134659219) (lf 1548349) (lf 8265136760400524181660) (lf 3293515)) (node (lf 972865490711134344) (lf 125907840344261) (lf 1062977070778040484) (lf 3506559)) (node (lf 88521223381137) (lf 1695823) (lf 2056439) (lf 126456722931776))) (node (node (lf 40133852209159) (lf 11879686289) (lf 136903762026697) (lf 3326211)) (node (lf 46732801187861) (lf 139101174472877) (lf 69825364451359) (lf 3391835)) (node (lf 33537051025429) (lf 56630687948871) (lf 127008828350631) (lf 109961363914776)) (node (lf 15369281669) (lf 53331750412361) (lf 16577781975) (lf 1736788))) (node (node (lf 15944059559941) (lf 11363464594523139899412) (lf 9224371956933029675162) (lf 3440927)) (node (lf 117110136348821) (lf 140200686117039) (lf 9371950412022486253726) (lf 3506533)) (node (lf 86441664369572614550798358) (lf 12101532526851584983048) (lf 16712016103) (lf 123155772080156)) (node (lf 11879620745) (lf 6107619411) (lf 16980598971) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 11879686309) (lf 990909030104334484) (lf 1720444884832075838)) (node (lf 113811198828687) (lf 4362510361) (lf 139103053766869) (lf 3522881)) (node (lf 2214797333) (lf 1153027620231151792) (lf 1876069) (lf 3187075)) (node (lf 53328528744465) (lf 100344827939109294114897932) (lf 1648378493358686254) (lf 109963242962996))) (node (node (lf 10134560903) (lf 12819226791) (lf 9076798001593970114710) (lf 141304358772929)) (node (lf 12013756563) (lf 68723570810909) (lf 1826911) (lf 3391829)) (node (lf 32437673631771) (lf 125908377247941) (lf 1892455) (lf 86871082516496)) (node (lf 123708011454621) (lf 6375989319) (lf 2056419) (lf 139650862661696))) (node (node (lf 9731907719) (lf 1466419) (lf 123709622395033) (lf 3547567)) (node (lf 99516071190675) (lf 139100905971869) (lf 123710025195735) (lf 3375457)) (node (lf 85837127663781805736280084) (lf 113812943986823) (lf 8781695141208057757862) (lf 125354526933016)) (node (lf 1026919682631049348) (lf 53331750363153) (lf 140754200477928) (lf 1753174))) (node (node (lf 95117487743109) (lf 103366241173652) (lf 53332555816989) (lf 3326245)) (node (lf 1237015) (lf 864796144299262110) (lf 1585320401457348640) (lf 3457383)) (node (lf 7010483411371519295630) (lf 128106595147913) (lf 15638241481) (lf 136349911810076)) (node (lf 96768164659336) (lf 14295916691) (lf 2072701) (lf 139653412798566)))) (node (node (node (lf 9463472261) (lf 15906218149) (lf 1540282755446358038) (lf 141304358756543)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 139103322218709) (lf 3408201)) (node (lf 119307280507017) (lf 1613893) (lf 13134550210374361710628) (lf 3416479)) (node (lf 88521357631633) (lf 14027432077) (lf 131407076245678) (lf 1474612))) (node (node (lf 11208351879) (lf 16040583343) (lf 136904298930391) (lf 141303956119745)) (node (lf 46730922074131) (lf 106115557187741) (lf 53332690001999) (lf 3539285)) (node (lf 102815008792731) (lf 1026932878649892996) (lf 61029808365607) (lf 126453501706256)) (node (lf 1351717) (lf 14966989007) (lf 1859763) (lf 126457259802696))) (node (node (lf 84122371432581) (lf 12550840499) (lf 8265118743802991411352) (lf 3178773)) (node (lf 117110136283283) (lf 8523358271) (lf 140202699612375) (lf 3514795)) (node (lf 121506840682645) (lf 127008023109831) (lf 1908841) (lf 138548666662936)) (node (lf 1324114368627269638) (lf 941365585509941392) (lf 2056315) (lf 125359358771296))) (node (node (lf 918828891648401540) (lf 417815) (lf 53332555767885) (lf 3309867)) (node (lf 5838659603) (lf 1581121) (lf 123710025179297) (lf 3285391)) (node (lf 8191210140627843072142) (lf 8560262138234951729288) (lf 68726792429645) (lf 105563719991326)) (node (lf 127555161325704) (lf 1744981) (lf 14020088513050138345532) (lf 138555109113976)))) (node (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 119311441748167) (lf 9445881521099197104318)) (node (lf 7674638256168252833928) (lf 16845889723) (lf 139103053717709) (lf 3162443)) (node (lf 119307817394313) (lf 46734143692805) (lf 130307766132901) (lf 3359103)) (node (lf 106113677910169) (lf 15906611405) (lf 811091) (lf 116561118134336))) (node (node (lf 13356032135) (lf 12953460911) (lf 136903762043033) (lf 3187075)) (node (lf 46731190542357) (lf 106115557138605) (lf 53332689936415) (lf 3473751)) (node (lf 981871590655615122) (lf 47834058006599) (lf 131407277777123) (lf 85772107743256)) (node (lf 12148121765) (lf 16040714439) (lf 16712130791) (lf 139651399532616))) (node (node (lf 13490004101) (lf 33538661834773) (lf 14967087323) (lf 3277083)) (node (lf 99516071190661) (lf 8523341855) (lf 140202699514015) (lf 3375461)) (node (lf 8117414157133615939732) (lf 1035945575865442438) (lf 66527500738633) (lf 105563585773596)) (node (lf 126455515504774) (lf 1728595) (lf 8523833435) (lf 138553498501216))) (node (node (lf 17043571204103) (lf 4228276247) (lf 53332555702301) (lf 3522869)) (node (lf 118207768879251) (lf 141300197744829) (lf 9445746397716005191840) (lf 3359091)) (node (lf 35736342749213) (lf 1695949) (lf 139104127590605) (lf 123155906297886)) (node (lf 1532077) (lf 12544200348022960848916) (lf 139104127525053) (lf 1532077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10523fec3430829 0x9ca3ffc347096e 0x1842400c0e50386 0x201616f88038bb2) (w 0xfe2403c3e1082d 0x80a404c5f30b3a 0x1842171c2e305ce 0x15a41ba480b8b3a)) (q (w 0x2036317850286eb 0x106a407c7170dc1 0xb0413748118976 0x205639086b89027) (w 0x1c5240bc4c11009 0x206e36888198e2e 0x11f440ec4ef0be6 0x8e4048481f8aee))) (q (q (w 0x54c054813c9043 0x54e2f186008153 0x22411c3e107f5 0x1c7a412c0cf01be) (w 0x20a638988278e42 0x176426585f50c22 0x3f408080089057 0xf8407c8418905b)) (q (w 0x109c2d5842c905f 0x3a4195840c884f 0x20460798810885b 0x20c631986310f45) (w 0x20c43ef86370f59 0x20d60d081269067 0xb9617082e50405 0x1e7a41bc19f024d)))) (q (q (q (w 0x20e63d5879d088e 0x20ee22984510f65 0x20ec3ee844f0f75 0x1d1c226874c9077) (w 0x1c1241dc83b0eaa 0x181241ec71f0e42 0x102a41fc5e30c52 0x15c42ea484181c6)) (q (w 0x1ae439086ac9087 0x194437f85a4908b 0x1eb2423c6ad0dff 0x1eba424c62d0c4a) (w 0x212642487fb0c66 0x1dfa425c7110d41 0x49c426c1b3033e 0x21462f18604909f))) (q (q (w 0x1b3a41fc2c3107d 0x215638f88538e42 0x181242bc84507f9 0x216631385e3059a) (w 0x1dda427c84f0f45 0x49c42781b30342 0x1fe431487aa909f 0x1afa42dc8490fee)) (q (w 0x145a42ec6ef0dfa 0x1c5c357485f8b3e 0x1e92431c6d110c3 0x1492432c7ab0ada) (w 0x214c35c48678ade 0x192c36884f490a7 0x1ae420a48698d5e 0x214c20a486b8ca2))))) (q (q (q (q (w 0x1b5636b86d490db 0x4ce22d82950265 0x1ac214ac5d90c19 0x1674306445b8e16) (w 0xc96192840890df 0x21c63ce844f0f45 0x1842439c5e30c05 0x21de2ec887585ae)) (q (w 0x1d6a428c62710a1 0x6fc10148798352 0x21f62d6826e90f7 0x5c243fc2450405) (w 0xe8c3034881832a 0x1d8422787669107 0x221e0e2826c910b 0x22263cb80e30f8d))) (q (q (w 0xdf433b86cd0d4d 0x17042e8488b83f6 0x223e12c826e911b 0x174a448c0d70011) (w 0xd4c00448938ae2 0x225e0df8272912b 0xc4a44cc2c30c09 0x19e244dc19f05d2)) (q (w 0x102a33cc1fb0c92 0xb8c187489d87d6 0x228616181bf113f 0x80a451c2cf0c09) (w 0x215440248a58bce 0xe441bc48a789e2 0x83c10148a986ee 0x1b9437e86b29157)))) (q (q (q (w 0x22be28b83fd115b 0x1002458c2cf04dd 0x1b5c35a486990d2 0x22ce31285ce8d6b) (w 0x22d63c881b30f19 0x22de0d581950efd 0x1c1a45cc70b0e11 0x1c8437448bb90c2)) (q (w 0x22f62ef86108dd3 0x174233bc67703f5 0x125c42848bf8b7a 0x15a40ee81f49183) (w 0x228e24e88a29187 0x7da462c8bb0b95 0x105a463c245037e 0x8fc0fa48c99016))) (q (q (w 0x95c08582030076 0x4a2056c8c7015a 0x22465c1a901b6 0xc52466c10501fe) (w 0x1c62467c1a90592 0x3a444848d18e16 0x234e24085f49123 0x17d446ac4790f8d)) (q (w 0x8bc113830c91af 0x36606c812891b3 0x138246dc39b0b0d 0x5dc0b783bd08c6) (w 0x138622385d288c7 0x163c1be884b0de9 0x237638586bc9097 0x1c2c34c48df8e4a)))))) (q (q (q (q (q (w 0x178c30c46998da6 0x238e07c874091c3 0x19d4472c7030c81 0x85c0fb48e78002) (w 0x23ae2c388e98426 0x80a476c5ed0b75 0x1a8a477c2bd059a 0x23961be800111ca)) (q (w 0x23c632587150be9 0x13d4479c81b0be9 0x23de43d827091eb 0x1a5a47cc4b90829) (w 0x80a47dc6af0e2e 0x15fc29248fd84ae 0x23fe42a86108a4b 0x2ca323c6490c8d))) (q (q (w 0x1c3c34f464984b2 0x236a329c37d0ca6 0x149c0fb85290426 0x167c2894901838a) (w 0x192c35786e107f2 0x240e36b86c08dc3 0x34c44746858d0a 0x2004483c009120b)) (q (w 0x242e2eb86109213 0x173a486c5d90be5 0x24462a1890f8b7e 0x13ba489c5d90be9) (w 0xc743ce486d90da 0xf8420a49158f4a 0x246647984ee922f 0x1e7a48dc85309dd)))) (q (q (q (w 0x17ac101491d8506 0x1a7636b869c923f 0xb9232ec64f0cb9 0x66418a8313058a) (w 0x248e18e83f89243 0x1c62492c0bf0eb9 0x17cc200892788b6 0x149c2948575062e)) (q (w 0x17d42ce83fa9253 0x190c32080009257 0xfec42288f88c83 0x89c187464387c2) (w 0x19e437d492d845e 0xe261c485f28df7 0x1a1a14fc29f0b75 0x964004492f8c9e))) (q (q (w 0x24ce13788011263 0x1e5a49ac1db0405 0x193c33f4937850a 0x19fe125830c8c9f) (w 0x1d4a473c8e703f5 0xe6c19a4939926e 0x149c294801d1277 0x151c2a181c51202)) (q (w 0x24e42f7835107ee 0x24fe34c84f4927b 0x1e32147c28f0f51 0x1ea2147c28f0512) (w 0x250e3fa89418c5a 0x7ea4a2c25d1271 0x249c1fd46758cea 0x250e1448942928f))))) (q (q (q (q (w 0x2422351c6a306f9 0xc743f249498582 0x253615a82029297 0x24c24a5c94b0f71) (w 0x6fc10f826d00de 0x92c0d1830d05ca 0x62443483cf0e72 0x1ee44a4876d0f0a)) (q (w 0x235c2f982a70aea 0x193438f8719102e 0x100435686b10ca2 0x176449c863b1296) (w 0xfc27489430c16 0x17bc1a883f70ea6 0x1be49e891108f2 0x13a431d89490ed9))) (q (q (w 0x193630585ef007e 0x1ac616582bb0405 0x193449c471f9266 0x1d4c03780bf1222) (w 0x9bc0e189308c9b 0x1ac43af48d784e6 0x16cc14c88f69267 0x23de4a487728533)) (q (w 0x235c14489330c5a 0x17d249cc03f03b6 0x1abc38a83f90b3a 0x1a641b2464b8c96) (w 0x2d449c469989ea 0x1bc3268797017e 0x1be3a98911128a 0x19363fa86250fe5)))) (q (q (q (w 0x9ba357c2891091 0xa243d44715842a 0x24f614787529273 0x1d4a4a1c6330b9d) (w 0x150c4a1894b9272 0x1bf434d494f8b7e 0x30e06189248d37 0xff2057c0af04b5)) (q (w 0x1604293492591f6 0x18fc31e800092a3 0x1bc4a787f28c7b 0x1eb44a4877080df) (w 0x19ea31fc1910312 0x11ec277494f902a 0x252425c877112a7 0x18fc14487ad1092))) (q (q (w 0x13ba31fc2850f32 0x252623d88498312 0x194435c88f90d5d 0xcf42e7863f0d9e) (w 0x1d4c2a1803f0b7e 0x18fe03787d307c2 0x1f3a4aac1a30619 0x43c48d495780de)) (q (w 0xf8425c864311f2 0xfec05f88f692b3 0x1c8414286ad0f36 0x18b407a84190d72) (w 0x1d7a47bc3e1067a 0xfec05a80bf0e3e 0x106435c86510d5a 0xf8401f833d01ea))))))) (q (q (q (q (q (q (w 0x76c47b828f0512 0x1ae420c48f7807e 0x256e1fd86ad0ca2 0x11e44ab895911ed) (w 0x1d4c19e863f1222 0x1d7c49989088c7f 0x1ae432886cf1292 0x1e841f084b911f2)) (q (w 0x1abc14781db0512 0x16fc19e85cf0c66 0x19462f78543007e 0x1abe25c891b11f1) (w 0x18fa47bc3e111f1 0x1be3a9806f0ca2 0x244431982890f3d 0x24f231fc75300de))) (q (q (w 0x235a328c9110c66 0x2244484c1db11de 0x18fe01f863f0ca2 0x964207801d0011) (w 0x84413881f70b72 0x194644888d7037e 0x70c499c3ef0011 0x23f444882710b76)) (q (w 0xe0c38f84ab0ca2 0x10cc223835b06fe 0x76c46b85d30532 0x22442a385430b7e) (w 0x18fe31f84e9007e 0x1f1a328c2890ea5 0x26a037c06f0c7e 0xd5c3e7463f80e2)))) (q (q (q (w 0x106c42984f286af 0x214e19984108e3f 0x1d4c142806f0f2d 0x23f621985d280df) (w 0x2422058c0b107e9 0x1bc01f8797104a 0x11ec32149098fe6 0x112c2e9493d818e)) (q (w 0x255e21f85d29293 0x256603785430b7e 0x1ea2484c2831211 0x24244aec5cf0c66) (w 0x174a484c5430b7e 0x24243f9495f88a6 0x258622985d49213 0xfea4b1c19d024d))) (q (q (w 0x24624b2c515115a 0x16ea4b3c2af0302 0xa7405785ed0162 0x1e82057c46302e2) (w 0xf04057819f0506 0x10fc229835b0706 0x9742f784e9007e 0x1df2058c5d307ee)) (q (w 0x12bc25c80b112ae 0x1bc2a385430b7e 0x257c1ad44639212 0x2c44b4c3bd0bdb) (w 0x2c601f89570efa 0x89437dc6fb0b1d 0x82c154896b875a 0x17d4275860d1006))))) (q (q (q (q (w 0x1c4c36787250be6 0x1ae435e87210e16 0xaa623c85d911ee 0x16fc29784630162) (w 0x1bc2a38543067a 0x67c48e40b19212 0xd6c1c183c1015e 0x174c3bd843f08a6)) (q (w 0x974274803f1292 0xfc4ab85ec815f 0x150c2df80af077a 0x24242f7806f0a8e) (w 0x16fc4a440af8162 0x23b2058c06f0a86 0xa842dd425b84b6 0xa6c14f42a18546))) (q (q (w 0xfd412d82a102ea 0x12e4154425b81fa 0xa6c12d877c8537 0x4541ad83830782) (w 0x1f1c2e9843f08a6 0xcf42df852f0162 0x1bc2a38543007e 0x2bc12e89090bde)) (q (w 0xfc21189688163 0x150c2df80af0162 0x257c03740af80de 0xd5a058c5bf0a86) (w 0x1a44343828101f2 0x94440282df0e52 0xfc0e880b106b6 0x255c05784c11212)))) (q (q (q (w 0x1fd403785430b7e 0x2c61188096815f 0x24212dc05b0011 0x19409440918462) (w 0x257a14fc4530537 0x1a1420c42a18b7e 0xa0c3d442a38502 0x1e5c057862d0553)) (q (w 0x17d415388d6815f 0x23e435c87210e26 0xcf41f087f50bb2 0xfd623c803f104a) (w 0xd5a211c2bf1299 0x174c229835b07ea 0x1bc2df8543015e 0xd5e484803f12b2))) (q (q (w 0x7dc1fac25904b5 0x25041ab446384e2 0x16fc2a189490f8e 0x25243e3435780de) (w 0x85410884628a8f 0x18ec31182970406 0xbdc46b81db0532 0x114c1ad83bd06ae)) (q (w 0x256405788250ba6 0x15242a1803f0b7e 0x24242f7806f09d2 0x11442ea406f9222) (w 0x85622885d2815f 0x18dc3d782890eb2 0x1bc2a185bf0fc2 0x249c1fc43579222)))))) (q (q (q (q (q (w 0x1f6a231c31d0bf2 0x24441ab862b00de 0x150e1f5840c86af 0x18422a4c7210dbd) (w 0x17d22f6c4cb05b2 0x31c2438823124e 0x3e41514685855e 0x166c30a468785be)) (q (w 0x132c20d46158a72 0x167c29c48258686 0x90c21148ed8832 0x208a47bc3130622) (w 0x244605f8909890e 0x16b4301851f04d9 0x147e2ea85d10b4e 0xc4418a824905c5))) (q (q (w 0x223621b888c923b 0x180c2d9820f04d9 0x23c0ba49418426 0x253624383fa811f) (w 0x256609781311115 0x17424afc70b0e49 0x23ec1b549698886 0x25b631b888c91f7)) (q (w 0x9ca4b7c8d10dc5 0xfea107c315041e 0x80a4b8c807108a 0xff24b9c2b7058a) (w 0x251c2fa4975922a 0x25de2ec8947890e 0x222a4bcc3bf0b31 0x49a4bdc58b0b1a)))) (q (q (q (w 0xd0c4ad497d8062 0x132c402495b87c2 0xa042d1841c900b 0x14f22d1c6830d7e) (w 0x1b042d086d70de2 0x168a151c4190546 0x168e16f80f90996 0x17da341c13108b9)) (q (w 0x1b8a360c3ff124e 0x15d430146e38e16 0x1b1439086608de3 0xf9c0988683029e) (w 0x1a0e4af86ec8cc3 0x99a362c6fd0ddd 0x94c05c841d129e 0x17406c40b987d2))) (q (q (w 0x1bbe04089588ddb 0x4b403f808111cd 0x5f40b38169025e 0x20642283f880ff) (w 0x1f4c3fd84cb0f11 0x1b9637e86e4825f 0x1bf609380190245 0x239e2df85610ba5)) (q (w 0x15524a7c0db04e5 0x89c189495f807a 0xafc21182e512ff 0xc5412482e49303) (w 0x22411d49838622 0x108c4c082e50486 0x9ba4c0c983057e 0x2d430289858b66))))) (q (q (q (q (w 0x261e1fc83fd08d2 0x6dc2d986f10a35 0x1c22378c27304de 0x1c262e585f511a2) (w 0x205438248d18bb2 0x262e24388d09313 0x105a41ec83d0b95 0xf844c6c5cb1312)) (q (w 0x264609b82a4931f 0x200a46fc8df100d 0x6c139483d907a 0x22ec1fd49938032) (w 0xd0c3dc48bb8b96 0x152435c49958f9e 0xd0c18e84190a2e 0x8a445545498a0e))) (q (q (w 0x132c46f88049157 0xcc2a8480581f2 0x83e15f820e91bf 0x9bc13982571155) (w 0x26242e54997862a 0x2666071840c9313 0x263a4cdc9270be5 0x16dc136499d8996)) (q (w 0x9c24d0c527133f 0xfac4cc49a38b6e 0x269e116861a934b 0x24d4c2df1055) (w 0x3e43c246478c8e 0x26b616c882a9357 0x59a4d7c20105a1 0x199c1fe83f90292)))) (q (q (q (w 0x1af4390870b0d5a 0xf8418e84170d72 0x14ee283853a8293 0x199e1f088c51299) (w 0x172a35cc71504e1 0xc08546bd8e0e 0x24941b3470b800a 0xab424389ac8e2b)) (q (w 0x24961a187a68e43 0x1a3a27cc4f90251 0x141c29e468f8d22 0xb9418949b18686) (w 0x125c20549b3834a 0x26de116891e936b 0x26e616382b90405 0x10324b8c3e112e1))) (q (q (w 0x38409489bb803a 0x1a4433549bd8b56 0x17b62ec85ec8cd7 0x26fe3de82ad0ec1) (w 0xc424e0c0f90f11 0x18824cbc2c3132e 0x1e0a30fc61f0b4e 0xc743f3462181f2)) (q (w 0x96408549c38f7a 0x20861e18820938b 0x23f2048c0370121 0x10d44d248fd8b82) (w 0x271e06d8812934b 0x26c2461c0551185 0x3cc41249b18ab6 0xb36166894081e7)))))))) (q (q (q (q (q (q (q (w 0x259a412c1a31305 0x131433049418902 0x259e0d189808cc3 0x292000c6450001) (w 0x19cc0fd40a58caa 0x191634f837c83f7 0xdf232ac6a106f9 0x1a9c1be46738d4a)) (q (w 0xdf6354837c8d3f 0x11721c7c6ab071d 0x1b2422e46a18d8e 0x1a9636c850888bb) (w 0x1422353c6dd0a11 0x1c042d245098db6 0xe3e38b838e8b4b 0x1692350c7170d41))) (q (q (w 0x1b5c22e45a58e2e 0x198e348866288bb 0x7ea052c6910149 0x1c3c32241fb8e1e) (w 0x195638886548c8b 0x1a4a32cc7030cb1 0x1c0c35246918e06 0x19ce37b86728d27)) (q (w 0x1a7a000c6cd0001 0x1a2c337469f8d9a 0x19c634586708cdf 0x1522345c56d1201) (w 0x15d429545498ab6 0x86c30246a58bf2 0xb4413746a98b0a 0xb462d985eb0d72)))) (q (q (q (w 0x1aae0e2825904e1 0x238430e823705dd 0xf2c1c742ef8bc6 0x15dc244831b00d2) (w 0x1fa418e87be80d3 0xf2e0e18270871f 0x12263c0855f0ef1 0x1ae63e1855f0f61)) (q (w 0x1802363c5590fd5 0x24cc42046a98d52 0x10241cd86a88d93 0x59c37781688d9b) (w 0x26da041c1690106 0x187430f81678422 0x137417483130622 0x8d404b46d78b8a))) (q (q (w 0x8c13646d98452 0x1b7605f84008db7 0x1bbe23d80bf10d1 0x145a37bc93f06d5) (w 0x2d42cf8273036e 0x1612380c40107f2 0x203c3804703842e 0xe7c381470190c2)) (q (w 0x180c302826d0e07 0x2292387c5a70b5a 0x1c4630486050426 0x1c5e2e084330ba1) (w 0x80a3e1c5e30c39 0x22f2124c2490486 0x12d427748a58966 0x22f612b8990896b))))) (q (q (q (q (w 0x9641f981070165 0x13ba083c0d3026a 0x12cc452890190aa 0x11ac1fc493f88d6) (w 0x12ce25984ee9303 0x11ac25a498388d6 0x12ce23784b2896b 0xdca4dbc39d00f5)) (q (w 0xe7c302434f869e 0xc9624f83249393 0x196a4e5c0e90815 0xaca4e6c611104e) (w 0x18a443942b38d12 0x1914379857c8d13 0xb0c16087708afb 0x273e28385128c8b))) (q (q (w 0x1fcc3fa86290f51 0xe2e1c5851293a3 0x224e9c5750c01 0xf3c1b549d5804e) (w 0x10341cc84aa86d7 0x2766190836693af 0x19da37cc6f90b1d 0xe6419b467785ba)) (q (w 0x35c4edc40b081a 0x24044014005800a 0x27762ec89189203 0x16bc2a649df8982) (w 0x26061f1898093c3 0x278e1f584330815 0x108a4f2c62510e5 0x20944b388f7046e)))) (q (q (q (w 0x11e427748258346 0x279e1e684f492cf 0x9c24f4c48109dd 0xa9c32549eb8b66) (w 0xb0413949ed8e02 0x27c6412873893df 0x27ce454833b06ed 0xde61bc88a907b1)) (q (w 0x13bc454c86307f5 0x1b6e36d826e93eb 0x27924fbc2370b2d 0x215430649c99392) (w 0x22404d49e589de 0x26e078877c8113 0xdaa4fcc3b90b31 0x15dc289436b8096))) (q (q (w 0x1ad41fc431b8636 0xc8c40449fb8dce 0x202640c88610aee 0x27f61d683a90a71) (w 0x13ca2c8c6f50b21 0x135c21244bf897e 0x27fe10481bc89e7 0x172a384c59d0e11)) (q (w 0x13bc500c6d31172 0x152c1ab854c9407 0x17421abc5bd0c16 0x12a2502c5c1087e) (w 0x22c2254c4ad0702 0x254a256c5ad01b6 0x36c13748b1831a 0x282631885d0940f)))))) (q (q (q (q (q (w 0xbc6178820105e5 0x22ea179c62b117d 0x37c0944a0b87c2 0x83c1714a0d80ba) (w 0x18d44cb420f8c5e 0x147628e86a8941f 0x1af618e89ed0d79 0x1b062cd859f0d81)) (q (w 0x167437386b507fd 0xffe36085f70a26 0x17de22886370ba9 0xd72360c45105e5) (w 0xc446f4a118066 0x22fe31688be91bf 0x106c2cf827d0a79 0x167e40a86e9082a))) (q (q (w 0x284e3678815082d 0x13ba278c81b09e1 0xe6c2c2481b9426 0x176447887229427) (w 0x120415788f19006 0x285e2ce8918942b 0x201a50cc6330ba1 0x9ec3084a1b902a)) (q (w 0x9ee40a8827082e 0x1ab42fa826307f5 0x11e42ec827b0e26 0x14c004426387c2) (w 0x10a41de835c84f7 0x28762e083f30856 0x67450fc101024d 0x28044a94a21809a)))) (q (q (q (w 0x223e067888e92a7 0x2864161851f0e1d 0x280427a451f8c66 0x48c01781289403) (w 0x24642ce881a805f 0xc7404087fc9447 0x289607c89708103 0x153250dc0f91435)) (q (w 0x1af2037c54b00de 0xfac215454b8abe 0x1b7618e86dc8d7b 0x289e2de862d0b9d) (w 0x1c5a514c8ff09dd 0x8242be4a2b8c66 0x106c42e85388413 0x204e0738812945b))) (q (q (w 0x28be2b5843b0ba5 0xc32518c31d115d 0x1872519c1a30492 0xca42044a358c5a) (w 0x1ba447644418882 0x132c4b848ed902a 0x1a0e341860e946f 0x206a51cc31d0801)) (q (w 0x11b42588a3b87ce 0x28f607a841888db 0xc54188829d1155 0x1024012840a947f) (w 0x36602d80d89483 0x9cc137825913a9 0x2fc23d840093ab 0x22c625c88b09487))))) (q (q (q (q (w 0x5da522c6331131 0x206a523c61f0472 0x3e4524c4bb0302 0x293622288409497) (w 0x48a527c1c504e5 0x1940924a51833e 0x28fe51f827294a7 0x180a52ac3290819)) (q (w 0x295e2c085e3058e 0x10aa451c6311145 0x48a1dec429077a 0x10a252cc4510366) (w 0x48252dc5c10866 0x103252ec19d00c2 0x102a52fc40b0732 0x18b450249d793ae))) (q (q (w 0x298e0c184ee94c3 0x173a532c6370ba1 0x10a2533c62b0b7a 0x10cc534c425007a) (w 0x255a535c5c107d6 0x27dc30e49578b82 0x21da4fbc5bd0c32 0x15c42704a6d8972)) (q (w 0x29c6229889294df 0xc32539c05103e9 0x6cc27f4a7585ca 0x9442d24a778c6a) (w 0x9641f980b294f3 0x102a059c0ff019e 0x8bc1894a7b87de 0xfbc52a4a7d83e2)))) (q (q (q (w 0x2a06285852894ff 0x119e26885e908cd 0xee61db83b90c3d 0xe5420485b10c01) (w 0x68427345e98722 0x161e10d858689cf 0x174a541c3f114d1 0x16f42e94a858ace)) (q (w 0x14c1db8372950f 0x1092544c105084e 0xe0c22f842586ba 0x57a545ca5f0956) (w 0x7ca546c1a901b6 0x23141fc4a8f83ba 0x10d444e4a9188f2 0xfc4214489d81c6))) (q (q (w 0x2a4e06786aa8853 0x174253fc0d114fd 0x112c2e84a958c4a 0x144c23489d2952f) (w 0x2a6613085a493a7 0x54a54dc4970811 0x9c20a9c4970c4e 0x940924a9d81c6)) (q (w 0xe042724a9f803a 0x2a86032812689cb 0x4e41524aa3889e 0x101e2038528954b) (w 0x166245ec2eb1179 0x95c1364599845a 0x21fa554c1c5154f 0xb74445487f847e))))))) (q (q (q (q (q (q (w 0xb3c3af4aab85b6 0x20e41f087a0955b 0x2abe3d583610876 0x2ac623c85d913c9) (w 0x32605e80c90c8d 0x1922559c4790c95 0x50a324c3ef01ae 0xf4c1c24143853a)) (q (w 0x15743f5429d87a2 0xa5e14b820287a3 0x5e00f801703dd 0x274431784810fb5) (w 0x13ca00fc60b0f52 0x5c2279c5c507e2 0xabc46941438286 0x112409441718bb2))) (q (q (w 0xf0c2cb48d380ca 0xf842a442398472 0x26c442e841a8a93 0x11a44b84ab58686) (w 0x12041568918956f 0x2aee26084ee9573 0x266255ec3430a79 0x3a41e54abf8896)) (q (w 0x10b6224842c8797 0x2b0631184af1319 0x9c2437c86f082d 0x16143014ac38b72) (w 0x67c1884ac58936 0x7142b789a0958f 0x16ec2a2842e9343 0x2b2606f82728a8b)))) (q (q (q (w 0x2b2e31185b1085d 0x24a2566c43705e5 0x1aec51e4acf816a 0x16b454e4ad18b4a) (w 0x11e44114a9d9292 0x2b4e1e784f49047 0x234e0d980e311a5 0x2aa256ac19f14e9)) (q (w 0xefc1ad4ad7856a 0x14409043bf8a9a 0xa6e227829a95b3 0x48c090806508a9) (w 0x2b7624e860495b7 0x161256fc3b70a05 0x16c0944ae18426 0x296e1f58a5a95c7))) (q (q (w 0x2a5252bc62914ad 0x112453f4a958b7a 0x1be2df806e94ff 0x28d22f4c3930bd1) (w 0xb045464a358b7a 0xa862b282a0951b 0x2022168c5e305a1 0x1c50e48098906)) (q (w 0x27262f189c8943b 0x98a450c6291141 0x8fc53e42638972 0x1bbe0c486ee94fb) (w 0xf6a2a2c5c70a89 0x154a1edc3dd06fe 0x121eec54f0b52 0x18944e4400587de))))) (q (q (q (q (w 0xddc01289f28a9f 0x11ac23b837c8aa7 0x2b9654c83fc9393 0xa4c33a897b0d25) (w 0x200c306820b044a 0x169435087270be6 0x201c35d89031032 0xf8412a80f70146)) (q (w 0x89414986748147 0x17cc401860d0416 0x1aec48188190e4e 0x18f41a280fb0832) (w 0x19da32cc6570cb2 0x17cc401820b0526 0x1aec48188190e4e 0x17cc10586748cef))) (q (q (w 0xa4c16e86ff0e26 0x51c22e467584fe 0x169412f837d0196 0x19d430887230e4e) (w 0x105419f83430d4e 0x190400086470cee 0x51e32c80fb01ea 0xb740fd86f30af5)) (q (w 0x17cc401820b0526 0x1aec48188190e4e 0xf840518147100e 0x28e18c831f063a) (w 0x9fc32386a70dfd 0x200c1a2834301ee 0x20544138415082e 0x17d405183fa828f)))) (q (q (q (w 0xc7c0a387130d5a 0x1bea051c3e1063a 0xd0c14982dd0416 0x18342f985f5067e) (w 0x209c38d84151006 0xfe435686b5102a 0xfe2051c3e10146 0x51e1f0831d11f6)) (q (w 0x173a12fc62711c1 0x12743af445d8b4e 0x19661cd86088af7 0xcda33ac0f512b5) (w 0x297c290c0270a42 0x2233bc0e31332 0xd0c29c469380a2 0x1b2c26645398a0e))) (q (q (w 0xd0c20c44cd8caa 0x120c1c483f88d4f 0x32a1c4c81910c2 0x48a065c63d0cae) (w 0x4a231ec0ff019e 0x2a2a32bc4450366 0x1c2c0f7842303b6 0x2904092819f060a)) (q (w 0x16b402d80030252 0x70c13982c10586 0xf2c2dc842d01c6 0xa41d080788d97) (w 0x76c2b940798806 0x1e420783330846 0x6c418281ef03ee 0x9cc16082bf00b6)))))) (q (q (q (q (q (w 0x16e421680e30386 0xc4a03cc44b0796 0x62c500440390fe 0xe12216c481079e) (w 0x18e431184df09b6 0x136e38582c30806 0x21fc379c23303dd 0xcc426d46fb8846)) (q (w 0x1bec2d985ad0052 0xf2c38582e504ae 0xcc60e18273057e 0x1184211823102e9) (w 0x103c1d084ab08be 0xc1c0f783310042 0xb9412b85b90806 0xb0c16083cb0e16))) (q (q (w 0x4840e18273057e 0x1b2c21a844b00f2 0x103a03cc0e300b6 0x15cc0f942318956) (w 0x2401d803d0aaa 0x268c2d682590df6 0x103a198c2b504e2 0x20f43fa43cb866e)) (q (w 0x130425d87d489b7 0x1df425c878a8d97 0x136c3f946cb8d96 0xb4c36587f109b7) (w 0x1bee2e186390626 0x8dc2c986390625 0x1bec2dd85550532 0xb0c2ab81e90ae6)))) (q (q (q (w 0xad443f426984d2 0x1f4424089a88533 0x1e1c3fb876f0ff2 0xb4c17186cb09b6) (w 0x1434211853f0476 0xa64539855704d2 0x40401d8035007a 0xb0c15f82a7086a)) (q (w 0x45c19881150582 0x38c03c84490896 0x280c25d87ce822b 0x1e143b681810902) (w 0x1f942af87b884d3 0x1fc43f982690663 0x45400480fd04d3 0x112c16082c3086a))) (q (q (w 0x9a208ac0790892 0x4541f780090202 0x112c21a844900f2 0x7ba08ac2c10586) (w 0x714004803b10fe 0x1e408b81151526 0x7642114115856a 0x144090830503de)) (q (w 0x38c54981c50012 0x15ca29fc11500f2 0x7bc0fb855583ba 0x240288121060a) (w 0x1e4071827104b2 0xf2a2afc44b0892 0x138e271838108be 0x112c21a844904d1))))) (q (q (q (q (w 0x67c29f82c10586 0x9a607181150242 0x5041c084610795 0x8c21e5c3ef0c92) (w 0x164c1ee4231866e 0x28041e7873888c3 0x1bee3f887b907a2 0x1ce23bec2c10ed9)) (q (w 0x118437d877d0316 0x1df237dc2c30c72 0xd6c31c86fb003e 0xb94189823106fe) (w 0xfbc32483cb0276 0x78c03080510012 0x21fc134811f03d6 0x45429f855f0846))) (q (q (w 0xafc16182b50582 0x112403c82f701c6 0x2200fc44b086a 0x9bc12c811594e6) (w 0x2208fc23f01c6 0x38c137825903b2 0x8c62c986228277 0x206a134c4af0d96)) (q (w 0x280c3f8435b81f2 0x1b2c17182688797 0x8dc4af42698796 0x8de090830d0216) (w 0x181c27182310c71 0x103c19b839b06fe 0x5e4181826908d2 0x7ac2b98ad5046e)))) (q (q (q (w 0x8fc09d811f0aae 0x112c21a844900f2 0x16dc2d985ad149e 0x6fc13782590b72) (w 0x80c071801f04e6 0x9cc0df826f04ae 0xc5209dc0e3003e 0x12043fb423790fe)) (q (w 0x11a444c84db0ede 0x47c36585570796 0xc3c49682d305c6 0x6a40cf887f0406) (w 0x16cc03c823702f2 0x9cc0df826f04ae 0x10d422580e3003e 0xb7c464401f8276))) (q (q (w 0x20f208fc0f90996 0x7ba09dc4cb05be 0x7c3ed426983b2 0xc0e07e8008803f) (w 0x2a5c42185ab0ced 0xc1418481f503de 0xcdc53887f08797 0x16b42dc8a5f081a)) (q (w 0x136e0718a4f04de 0x7ac09483cb0fe1 0x7c26d80e303ca 0x1e408a43cb80f2) (w 0xc140f38128822b 0x454032800489c7 0x7c27181c503ea 0xd7c1bc411581c6))))))))) (q (q (q (q (q (q (q (q (w 0x3fc0ed89d70706 0x2410183ef000a 0x4940d8803b06f3 0xf2c08a81e30252) (w 0xb0c15f80e3038a 0x7c26d82c1056a 0x9a410143cb80f2 0x964004805110fe)) (q (w 0xad41e5827104d3 0x1e407184db057e 0xad413443cb803e 0x38c1398271057e) (w 0xad41bc426980f2 0x6fc0e280790586 0x4a40d888cb03ca 0x9a40f181250076))) (q (q (w 0x27120f2c01f01c6 0x79413789d5134a 0x4a4092819f0076 0x9a400f80e303c6) (w 0x280c25d878483c7 0x2b42ab81e58f9e 0x5e442084690fb6 0x494082802f033e)) (q (w 0x7c2dc800900a2 0x38c03c826f04b2 0x162411d40ad8796 0x12bc30e86ca8477) (w 0x1f4a1bcc5b10b56 0xde44c687650902 0x794234884107be 0xb0c16087db020a)))) (q (q (q (w 0x67c0bc85570796 0x3bc094830905fa 0x2b408a81eb024a 0x7c071826903c6) (w 0x11a407f81e486f3 0x67c1bc86c90012 0x7ac094812502f2 0x78c05681150aae)) (q (w 0x7c3ed83cb04d2 0x1d6a00fc0e300f2 0x1cb203cc72f0316 0x1e603c8181030a) (w 0x13fa056c3cf0f71 0x1894470411595be 0x3dc07d80ca83c7 0x10c454d41e581ea))) (q (q (w 0x23e176808e84d3 0x57c11a8219052d 0x5760b9888102ba 0x8d606b86ab0009) (w 0xa5e3aa84350fa1 0xa5c219844b0e95 0x159c2b687e2852f 0x1d4c22587c686f3)) (q (w 0x15c44ca87ea8797 0x1940fb44db8ace 0x10dc50444e38ae2 0x12c423589f48a7f) (w 0x157e2838a3088d7 0x19262de85bf0fdd 0x28401683a911c9 0x201c27580150646))))) (q (q (q (q (w 0x1b541fd83f9082a 0x1c94393886111ba 0x28625c83e10e46 0xea61e3833f06c9) (w 0x24c233bc18d13d1 0x1962364c26d1326 0x15dc44543998732 0x1bee2d986008cb3)) (q (w 0x87610e821b02c1 0x10523b2c93507b9 0x15423e9c4c9067e 0x171e2e381dd06b2) (w 0x220625b84b10d45 0x2ec464c31911c9 0xf8448483f9018a 0x2662470c345067e))) (q (q (w 0xbc13789d50b72 0x1a441a5492d81c6 0x3e44c7434b8d46 0x75e11181d68d23) (w 0x28e2ec84b90145 0x257e09380a70251 0x28ba4c6c46912b5 0xfac21249998b82)) (q (w 0x7a212c5c114d6 0x3d420d48d391a6 0xee01d897c93d3 0x32c23984850d45) (w 0xfac13440cb8c82 0x125c1f58a4084d3 0x28be01e835e92fb 0x6f2132c2650801)))) (q (q (q (w 0x96413640138026 0x22ce2de88b29463 0x1ff2545c2251115 0x202e40a88271016) (w 0x2b7e06680fd14b9 0x48a573c5ad04d9 0x249c4914ae981ba 0xe601c835c924f)) (q (w 0x27a2575c31d07f9 0x27fc28949e98972 0x162c30649ff8a2e 0x12044244aed897a) (w 0x2bbe23b84f49093 0x2bc61d583af06c9 0x2af21c4c3e10711 0x36c56d4abd83a2))) (q (q (w 0x36c0778ada95e7 0x11f44f34af5931e 0x2bde07d864093cf 0x2a8257cc43d14a5) (w 0x6a45744afb887a 0x217e18e885e95d3 0xe2e191838b07f1 0x183a556c2c31559)) (q (w 0x4dc0b74afd85ae 0x17641c4837c82df 0x239257fc4c30992 0xc52580c31f067e) (w 0x2392581c2c30c6a 0x2c160628473090a 0xdf2583c31906f9 0x184c30883b10bbe)))))) (q (q (q (q (q (w 0x178414986109613 0xd0c34f85088bc3 0x12743b04509867e 0x15ec3d14b0b8f66) (w 0x2c1e58383f88af7 0x1f7a470c5db11c1 0x2c363f08791107e 0x2c0618c83451601)) (q (w 0x1f82587c1a10eb5 0x189c3d14b118c6a 0x2c443d74b138c52 0x2ec5824b119626) (w 0x170c2c9825e960b 0x20fc42887a711de 0x6cc107831084bf 0x2c5642681209627))) (q (q (w 0x2c4c189822d0845 0x1d0258bc62f0366 0x2c66426874d034a 0x2c6e0d481b30ecd) (w 0x83c58bcb170c3d 0x21c407786a6841f 0x21c258ec1290242 0x484091804306d2)) (q (w 0x7ee0fd82b2963f 0x1e8a159c2c10621 0x8742c24b0d961a 0x8760b086070746) (w 0x13f430083d30b09 0xf4e31385e310b2 0x87616785e30439 0xaca42cc0db032a)))) (q (q (q (w 0x66e0cd862f05d2 0x18bc18982990621 0x1d043a68b1905d2 0x1dc214cc7450eb2) (w 0x66e3c487df0336 0x1eb2159c62f0fb5 0x4b4052419b8336 0x4b61468752814b)) (q (w 0x19e258cc2870e85 0x17d411085790bba 0x9cc15384230bf2 0x3f408080090386) (w 0x20643c2819f15b6 0x172c191870706fa 0xf8420983f71522 0x2d43f984e90b92))) (q (q (w 0x282c09684b1096e 0x1e141748b169523 0x282a58bc2b30fb6 0x2a4458b8b21816a) (w 0x1e5a548c12d095e 0xa1c3cc4b17850e 0x2a465488b169647 0x1ef2592c8611245)) (q (w 0x1e32593c7df0536 0x23144914b29850e 0x2a4654887a89657 0x1efa3cdc2870f35) (w 0xf8405a829b1656 0x2a443fa4b2b9416 0x2cb60d987da9523 0xacc596820f0fb5))))) (q (q (q (q (w 0x6cc1074b2d816a 0xafc171420f8c5e 0x2cc61898315165f 0x91421182e30621) (w 0x282a598cb31047e 0x21143534b2d965a 0x12bc5968b169667 0x2cb60968a910976)) (q (w 0x2cb43f081b31655 0x1ea454884bb025a 0x293c05f877c9523 0x22ec05a87e50ea6) (w 0x2cc23beca9107c2 0x1df458c48bb8c5e 0xc5412282e28efb 0xa343be4b198622))) (q (q (w 0x1e14080825a8efb 0x8cc25d8adb03de 0x188c31782b30612 0x16b42d982e30c3a) (w 0x21fc13882bf0846 0x2a4c56b81c5149e 0xfdc25784130fca 0x2b0212dc0b50b92)) (q (w 0x3bc08085ad1042 0x4dc0b98175054a 0x92c122887f123e 0xba40d4830d047e) (w 0x1df412d8b1682e7 0x29f4211425b9522 0xa9c352461d838a 0x1a960e28a4f1346)))) (q (q (q (w 0x96e505825b0fe9 0x2ca23bec28d0e89 0x21841fc83170d4a 0x172c383881907c2) (w 0x96c3d687a5016a 0xc3212dca0b1522 0x21fa352c2e510fe 0x9cc13788a104ae)) (q (w 0xae443f48218586 0x1dd40cf889b1632 0x208414388a18c52 0x12ec12d812d016a) (w 0xb8c2014a919416 0x2c6416382b91583 0x15040f74b2b8c52 0x9140df88c70b2e))) (q (q (w 0x1c3c2c2861903fa 0x6cc08c84a70706 0x1a2406d8b19073e 0x178c161883f1042) (w 0x22d459545418c52 0x21e2596c2870c33 0x2cd65958879833e 0x2b5c52b887f113d)) (q (w 0x150631482c30a82 0x12bc1fb8a91165a 0x2244fc12d04b6 0x9cc12c81010386) (w 0xb0c590826f15b6 0x13a42e4841307ee 0x104c365879b033e 0x2b5c2f38ac494af))))))) (q (q (q (q (q (q (w 0x8fc166887f0e22 0x1e6c548c2c31606 0x295c58887e10366 0x96e12d812d113e) (w 0x1ea23cdc2ed0405 0x95c177425b84b6 0x50c0bb489f8b5a 0x96a046c101011a)) (q (w 0x158c54041438516 0x295e0d5829a84b7 0x145a1a2c3450831 0xbb43e14a818a0e) (w 0x23bc2d6889f0f87 0x2b160e28a4f04e2 0x1d0a523c2ed148d 0x30e061873f018e))) (q (q (w 0x181c03880730b09 0xbb4118407382c2 0x3ec1a242318b86 0x22dc5878766868b) (w 0x6540ce872c916f 0x1d6c0d3872e9607 0xa343ab4b039606 0x20fc145877c961f)) (q (w 0x11e42348b0f0efb 0xa2c3d64b118286 0x40400488010582 0x1dc40ca8adb01fa) (w 0x2d42e484130f12 0x1d7c52788589643 0x216641f8aad0eee 0x293c10e4b2d8516)))) (q (q (q (w 0x2cb4590421d859e 0x11a41fb80b51622 0x11ec23c84bb09d2 0x24400b4b218286) (w 0xbb404781750456 0xa4358815500da 0x2402d81c31002 0x65456d80fd0202)) (q (w 0x5e3c4877101b6 0x20fc3af80db10b1 0x2c4400b828b0053 0xfdc59083fd062e) (w 0x12bc2e483e10826 0x11e425d84e908d2 0x172c383886108f6 0x6bc59840178286))) (q (q (w 0xa2c3a2408f8c5e 0x2c620aac1af0123 0xa2c3a282c10c5e 0x556146874d02aa) (w 0x5560aa828d0e7d 0x50c0aa8487161d 0x5c0a184690efa 0xa2c014819a82ab)) (q (w 0x116423484cd0906 0x5d60aa80170286 0x1dfc3d182c102e5 0xb043178a3e82e7) (w 0x2c7a0cdc0db151a 0x205434e841901de 0x66c2e587050e1a 0x11a41f080db02e6))))) (q (q (q (q (w 0x22ec3af4173916e 0xa2c45b81730ece 0x5d41d583af095e 0x5ce0aa80170286) (w 0x1dda0bac28b1619 0x8ae0d981a10516 0x23ba107c20f0f59 0x189c3028777148e)) (q (w 0x3bc10785e3107e 0x83e1f089890832 0x291a176c8bb0f59 0x1ddc00488ef0202) (w 0x178c41f86270c0a 0x83c06780df05da 0xebc0ba822b0516 0x5cc2438485099a))) (q (q (w 0x50c22c8469095e 0x1e8a0b9c155002e 0x5c3ed41758516 0x8ae145875e841f) (w 0xbb624381b30356 0x245412dc1c504b5 0x66c3d443ab862e 0x83c176828b08d2)) (q (w 0x8aa1d7c14302aa 0x121c17683af1176 0x8ae10781550286 0xf4a176c2290771) (w 0x6dc2a4879d10e2 0x97c56282710f4a 0xbb40f743af8c4e 0x7641ca82ed870a)))) (q (q (q (w 0x2a400484fd08ce 0x37c13581190236 0xbbc2d583af019e 0x227c30082bd11de) (w 0x1eb42f1862710a2 0x11a4257828b0366 0x2a607c81630286 0x36c0cd821d0f59)) (q (w 0x1dc441f875e8233 0x466234828b0232 0x2423381d905d9 0x9ac08e85ab027a) (w 0xebc17780cf01be 0x13fc1ca82bd11de 0x1804428889f0a02 0x22ec3d685e30c4e))) (q (q (w 0x2a408c81450516 0x58c107822b01f2 0x11a4257815502e6 0x1d0a00bc0170286) (w 0x2b02054c017051a 0x18bc58c82b7058a 0x4f6145878c8233 0x121c3ae81ab0232)) (q (w 0x50c23c87910152 0x228409e4143802e 0x2a40a187990976 0x1e3209ec0170f22) (w 0x4f4274828b0c32 0x5c05481430f32 0x21e40ca8776802f 0x21c4550879c8153)))))) (q (q (q (q (q (w 0x1fd41438016827b 0x16cc0e28072802f 0x1ce167826f04e6 0x1b54277817915b5) (w 0x172c505870d016a 0x13a42e4841307ee 0x2c8a0a1c98f01de 0x2cd443c877115e6)) (q (w 0xfdc4c780ef01f2 0x11e427485c90826 0x5c096814308f6 0x1d7c0548af282ab) (w 0x5c0a1812c8153 0x2ca4348802882c7 0x11a423d84790f5a 0x5540968163002e))) (q (q (w 0x76404580408053 0xa614580288117 0xa620aac017131d 0x5c14687430d22) (w 0x3bc4c741638052 0x2d445d8ada82e7 0x172420983f71416 0xeac492419b909a)) (q (w 0x20541fc8415041f 0xf84383870510c2 0x4f42e5821d86c2 0x66c3d187770342) (w 0x66e4c780ef01f2 0x1d9a115c1b31175 0x1f7c2438b1b15ea 0x104c1fb883f0456)))) (q (q (q (w 0x22115c4690b92 0x5740058051026a 0x2d43af81e50242 0xeac3d683fd090e) (w 0x10541a187a704be 0x1c1c3828861102a 0x1354077846907c2 0xd8407c87770342)) (q (w 0x1ddc0d0813d0b96 0x1e8c0aa80ef01f2 0xa40b1819b0456 0x23843c74135802e) (w 0x205414d85f5082a 0x1c1c38280b51032 0xf842e58a0b118a 0x1d7458c82a7090e))) (q (q (w 0x186408c862f0f32 0x4d445a878d0f22 0x5e014801702c6 0xa606980e50011) (w 0x176c35040d38e7e 0x5e145801681cb 0x29208cc3d906e5 0xa1c00b40a584a6)) (q (w 0x16cc44140178fea 0x9bc03981bf00ee 0x1ce400827302c2 0x57c09ac1370d49) (w 0xe841258076826f 0xb9409b815b061a 0x18d45484077826a 0x4de07c899c826b))))) (q (q (q (q (w 0x2c0437f85350695 0xb41d880f704fe 0x209c1fe84150c1a 0x120c2388861102a) (w 0x282c4c787070e0a 0xf842ec883d0b96 0x261444c402d802e 0x15d44b241558586)) (q (w 0x20b43bf415b88d2 0x20b458a415d95b6 0x70c0df8ad503ce 0x1db20afc78504e6) (w 0x57c15382c11316 0x57e00b84b90996 0x5740b0c1350fe5 0x104c1fb82730386))) (q (q (w 0x12e4265884d0b92 0x2c1a0aec15f002e 0xd140b1cb050c8e 0x1c1c3828861102a) (w 0x2c9c06280bb0b96 0x57c0ae82c30c8a 0x132426183e1016a 0x5c25c84cb109a)) (q (w 0x106428486fe82bb 0xc7432380f704aa 0xff44278885063e 0x205401580510202) (w 0x243ad886115fe 0x37c38387050906 0x172c50580db019e 0xf842ec866702be)))) (q (q (q (w 0x5c26184cb0972 0x21fc0fb415d82ba 0x57e0e28ad70ade 0x66e00b84b90fb5) (w 0x12e4265884d02c1 0x4b40cd815d002e 0x144080812082bb 0x31405d816282c3)) (q (w 0x2402d8b1c82c7 0x25d41d58a930f4e 0x20541a2816307fa 0xf84383870510c2) (w 0x58e3d1829b0f3a 0x5763cb815d0f51 0xc540cdc24505c9 0x21fc4d9422b958e))) (q (q (w 0x95616382b904a7 0x21e212fc6350456 0x172c23d87051436 0x4dc426427f8286) (w 0x574096801704fe 0x3bc579876c826f 0x13a40a1898f08f6 0x9fe2e4841307ee)) (q (w 0xade13981e70619 0x221423883431095 0xa9c160898b11a2 0xa541d88225056e) (w 0x209c0908123082a 0x1c140778389102a 0x172c4c782d30e0e 0x5c1f085d9107a)))))))) (q (q (q (q (q (q (q (w 0x4b40ae813704fe 0xfdc0b98ada857b 0xada162c5c90826 0x3bc4e0812105ca) (w 0x4d44c78273037e 0xb0c3f942b7858a 0x57409b82bd056e 0x9fc3ed42b7825a)) (q (w 0x1ef407b8b0084ff 0x11cc0288127089e 0x105407787710012 0x1c14430881507fa) (w 0x172c4c78a0b0e0e 0x9fe13f813507c2 0xaf60ec805103dd 0xb413f42c590fe))) (q (q (w 0x2d406d80cf01be 0x5740968137056e 0x3bc07c80a8805b 0x1e8c0a1898f08f6) (w 0x2a62e4841307ee 0x2a40d086910eed 0x4de016815d025a 0x1a7c1a182250df1)) (q (w 0x11c420a87d3052a 0x8741c48815104e 0x20f42e587070e0a 0xa6c3ce83e10bb2) (w 0x4b400b815d0152 0x4820a1c02d026e 0x5ce46b805102e6 0x11cc0b087d302c5)))) (q (q (q (w 0x1c1410e8777102a 0x5c1f085cb0d22 0x50c3d68173155a 0x13a409b829b0f3a) (w 0x4b40ae802d0152 0x10541b0820e802f 0x218440a813d07fa 0x263c383870501de)) (q (w 0x5c05a83e10b96 0xb409b80a909d2 0x5e3cb815d025a 0x191a016c31f1191) (w 0x7ca054c0b70182 0x2205bc1dd0ac6 0x141c1c540c182c2 0x5a09bc80f10c2))) (q (q (w 0x295a00bc2870516 0x8fc4b9413d81b6 0x5760f581288287 0x58e353885d1361) (w 0x5ce2b383bf0aa1 0x83e2a889790a99 0x299a10ec44d1085 0x15b42e9427f8ada)) (q (w 0x61e0c3881a856f 0xa4c112820b03f5 0x200c14a85f50be6 0x22a20fdc5d908f2) (w 0x8961f088b108f6 0xbb62ec82ad128d 0x25c2177c02d07f9 0x2b7218fc4b908f2))))) (q (q (q (q (w 0x218417743738c62 0xe262298aa085df 0xe862cd85051251 0x25421d5c567121d) (w 0x249c48941c18382 0x1fc21d7c2ad090e 0x52c0fd43b9802e 0x206439385f510ee)) (q (w 0x201c40d86bb1206 0xf8425c847912e2 0x225c03b414b8bb2 0x22f203bc2c11002) (w 0x27820fdc203123e 0x170c2b482310b26 0x64c569423183b6 0x3e425d8186877f))) (q (q (w 0x203c1c58b08830f 0x1b442cd864710c2 0x2843578611018a 0x894458893f0972) (w 0x63423d83e105ae 0xf8459989228143 0x1de06d80768717 0x80a1e9c2cf129d)) (q (w 0x15a4547444d92a2 0x119e0d9813488b3 0x120e2b483550aa5 0x23bc554899f0899) (w 0x11360f981f7044e 0x12160e280650ade 0x9c447785ad0f85 0x249c2fa44cd84e6)))) (q (q (q (w 0x9c401789308a03 0x11440d580db01b2 0x4a401783f48a13 0x40441a43f584e2) (w 0x242a8c0510a6b 0x22dc1fa80cf01be 0x1ea21fac4e90eb6 0xa9c57385d10c6e)) (q (w 0xfd41d784870a02 0x11441f085d9100a 0xfd63dc86c10fea 0x209c08f85350f11) (w 0x243568051102a 0x2d406780df07fa 0xfd43f9453587c2 0x15243f543f58a12))) (q (q (w 0x2407e87788a13 0x1fd407788050a12 0x15243f6460d8b7e 0x174c2df860d0f7a) (w 0x4a401780ef03d6 0x1b040d580db0246 0x18360e181b708a2 0xa9c31b82e5158d)) (q (w 0x121c28087a90f0a 0xebe3b685d9075e 0x1846091802f0605 0xf8440283af0f71) (w 0x68430843af8fea 0x159c419890e8c23 0x15240a487ed02fe 0x1e244e0812f05be)))))) (q (q (q (q (q (w 0x1fec3b885350c22 0x18341d787bd1386 0xfd40db81bf0386 0x104c27484510d82) (w 0x1962097c50f0772 0x8842ed85dd0af2 0xa9c358850108c6 0x1f6a0a4c0db04e6)) (q (w 0xa9c1f0850108f2 0x21da1d7c0db04e6 0x11e425c85f51052 0xb041d787b30f3a) (w 0x176406d8273054e 0x28e23c80a2875f 0x64c48c43f58fb6 0x241452e82a70e66))) (q (q (w 0x1dc07780090f3a 0x11e425c814b02c2 0xfd43bc87b3032a 0x176440283af0386) (w 0xd5a1d7c0db025e 0xea21abc5670b26 0x11e455981490d2e 0xa9c1f0831d0fb6)) (q (w 0x5263dc80db04e6 0x80c3fa83570fd5 0x1404153826f04ae 0x145c2cd85050a0e) (w 0x11e449186b30dca 0x36c1f0831d0fb6 0x5240db81bf0f72 0x52609783b9075e)))) (q (q (q (w 0x7da1abc3f50f71 0x3c1b384db0d26 0x80c0de82110016 0x222c1be82210cde) (w 0x17742bc85770a2e 0x1404231859b0bb6 0x9c4153825704b2 0x1b941dc841304e6)) (q (w 0xea41f089230d66 0xc7423c89ed0d2e 0x1442b38a8e8017 0x1bfc28380090fd6) (w 0x1404153826d049e 0x1faa110c9230d5a 0x4740f9800903ba 0xd0c26d86490ba6))) (q (q (w 0x19bc0de800f06ce 0xc6c28b837d0af2 0x8842cd85db0a26 0x104c00580cf01be) (w 0x248c35986e50772 0x27b434b83a907c2 0x1ea2005c31d08f2 0xab42b3800f944e)) (q (w 0x14043fa876d0fd6 0x6dc28b859b0a0e 0x248c35986e50016 0xf8418e87db08f2) (w 0x159c513400b8772 0xd5c00587b8837b 0x1a4a005c12f0292 0x95c503412f80b6))))) (q (q (q (q (w 0x1fca0a4c6b10406 0x236c293400b8016 0x1f942b685290443 0x36c13989a30596) (w 0xebe0e287e486af 0xd5e00583b906ae 0x14a4293821b11b5 0x7142b68a4f1346)) (q (w 0x213a1fac7e50437 0x201417687810202 0x1da400487e900a2 0x24ec293446387c2) (w 0x8542d4852909b7 0x114436084630ada 0x1872231c3f709d2 0x7dc4cf884d060e))) (q (q (w 0xbb402889290f46 0x17643b38009090e 0x22c211879c8a03 0xcf44cf82ed00a2) (w 0x1d84004877901de 0x28c0a586431252 0x1764402850108f2 0x141429e408b87c2)) (q (w 0x1f640e8868b0686 0x1ab405b81f30dd2 0x1d9c004894d00a2 0x14062b683e10f66) (w 0x2dc0f98abd0fdd 0x26229ac00900a2 0x14b419a89b70722 0x8442fc824d0aea)))) (q (q (q (w 0x240ec8037054e 0x1a2c0fb81f3133e 0x289c2e9811d0236 0x15b406f80cf0b7a) (w 0xdc29a87be806f 0x1ad4374871b0742 0x140423c83fb0d5a 0x118c3f2856d0116)) (q (w 0xfd405a80cf01be 0x2c1ab83e107ee 0xde00583af0772 0x22e06d86b104e5) (w 0x15b410a85a90d15 0x14f4282868a8133 0x11ec1fd86ad0dd2 0x1fb41a180990fbe))) (q (q (w 0x2d406f8009016e 0x89c04587710436 0x4bc0fb81f303a2 0x1f9c2b681c51526) (w 0xf8400580370f7a 0xcec1bd400b8772 0x4f4465863a806f 0xfc0ef409980ca)) (q (w 0x7cc13882270aa6 0x114c032857109c6 0x2de53885bf0b5a 0x27cc1bf83b5006d) (w 0x4f64028782806f 0xc5c45785070c92 0xf840d084fb06f6 0x16f431d85bf08a6))))))) (q (q (q (q (q (q (w 0xbb43f443578616 0xf841ab87690f4a 0xdea176c30b0b7a 0x1f7c45784fb062e) (w 0x1fec3f682250a0e 0xbb43b887ad0fce 0x294c093830b016a 0xd7c01f803d03ea)) (q (w 0x6dc0e189f3006e 0x17543458099016e 0x114c2d485bd0b7e 0x2c2b88a7100ca) (w 0xee41f0841307ee 0x2662288a088017 0x145c28983a90411 0x203c09b869b1302))) (q (q (w 0x1ff435d86bf10c2 0xf8418e87eb0a0e 0x4de3ed87b90972 0x144c257886b0dbd) (w 0x18041bf857513ee 0x1332176c6250d52 0x20543bf8917095e 0x248c1c586ad01f2)) (q (w 0xd0c31282ed08d2 0x1f643f0831d0a0e 0x9c42d983e10f66 0x11ec17687728617) (w 0x822176c3e108d2 0x145c28984b10792 0x1b9448b87ff06ca 0x1ab435988150d36)))) (q (q (q (w 0x141c1a182ed1246 0x17bc1f0831d0fd6 0x4dc18587b905db 0x16cc1e985ef0ace) (w 0xc5e13885ad0132 0x76c0f9805102e5 0xc2c17687be86af 0x173c3128357026e)) (q (w 0x16b42d98099062e 0x9cc4d1827111de 0xc2e1e985ef0826 0xe5428184e709f9) (w 0x1aa4300837f0702 0x242a88782862f 0x1e14021883486af 0xd0c353836701de))) (q (q (w 0x1de21c0c3e1063a 0xd5c1c080090aa2 0x209c34d87f5023e 0xfec35686b3102a) (w 0x169c2df831708d2 0x18c422886c10132 0x8da1abc3e10826 0x18cc136811b04ae)) (q (w 0x2211bc2c31432 0x4740f9838183ba 0x4dc1d0c5670ba6 0xea606f80cf0bde) (w 0x17bc1d485bf026d 0x12bc0f187f4826f 0xd0c29c89170b12 0x1ab440a86e90fd6))))) (q (q (q (q (w 0xea61f0831d07fa 0x27dc3bc83830119 0x1b4427784af0976 0x178c1fd811b10c2) (w 0x11ec0c68a950c4a 0x1e743d987bf0012 0x2d41f083a90ec2 0x33c1e982370742)) (q (w 0xbb43f0423781be 0x169c2de85bf0f7e 0x37c1ab8137046e 0xf4c18580b5019e) (w 0x8b453941378fca 0x76c2db854d02e6 0x5261678149140e 0x5ce37888ad130d))) (q (q (w 0x248c578800d0195 0x1a7435a891706ce 0x3ec36f86e7102a 0x157c2a4851701ee) (w 0xc741f085070686 0x6dc08687eb001b 0x8de4fd85168197 0x2c09b80cb0f71)) (q (w 0x6fc0a442ed8772 0x2643ed41498ace 0x22c443189228617 0xf843b687a908f6) (w 0x17bc185864d06af 0x5242b385cf0c66 0x3ec050430b8826 0x89425c881b0176)))) (q (q (q (w 0x1e743df847b031a 0x52418587610f66 0x159c2e786330c4a 0xf84209809905da) (w 0x2861dc800b026e 0x1ee41dc85bf0195 0xee400581370142 0x17ec29340a18fca)) (q (w 0x1132065c2731346 0x2a4c09780fb838a 0x2c1dc80a10ada 0x4de23d876c8143) (w 0x1f6c32683e10d5e 0x36c0bc86310bde 0xd7c01e8a53024e 0x70c4f98037067a))) (q (q (w 0xa8407d85d5016e 0x2842b8806508a6 0xee420983f70016 0x28614487508017) (w 0x176456842ed8f4e 0xc2e28387f30ea6 0x9c412782ed132a 0x28f43a943678826)) (q (w 0xd0c1fe86ad102a 0x1e721d0c3e1063a 0xebe3a383a98512 0xd9c05a82ed0742) (w 0x1fb2176c3e10c6e 0x20143bc413d827a 0x4f418583430f7a 0xd9c15f887f1366)))))) (q (q (q (q (w 0x9cc138824f04ae 0xe843dc413d87c2 0x4f405a830b8fd6 0x1f9400583b905da) (w 0x18dc005894a827b 0xee409e8567121e 0xbb614487a6827b 0x16cc27b82fd1469)) (q (w 0xbcc13982711176 0x444025873686cf 0x22ec07a8179036a 0x20bc14c43f58ea2) (w 0x20541fa8343147a 0xff435b86ad0cba 0xf8417b8367016a 0x1ee418e894b09d2))) (q (q (w 0xa243d742998fea 0x243c53386370eb2 0x219214cc2990ace 0x24443b4808f0512) (w 0xde435386bb10c2 0x1fa43a78a6701ea 0x4f414c87b50fce 0x2c1dc801707c2)) (q (w 0x1f6c05187f2811f 0x1ecc07a814a827b 0x4f609e87470f7a 0x1f6c3f584790715) (w 0xa663f9875301ea 0x115c3fa88bf075e 0x1f9409e83f70826 0x23c22b85d30ace)))) (q (q (w 0x2c1dc841307ee 0x16fc005830a811f 0x23c2d68271016a 0xa2448a413d8772) (w 0x21843b483fd0582 0x1a9c33a86bb090e 0x1f9c3a787e301ea 0x4f405a83e10f6a)) (q (w 0x16b42df8ae704e2 0x23e00583b9011e 0x1422006c00d0ea1 0x252a09ec00d01ea) (w 0x159c487830b8c6e 0x6dc00583b9027a 0x4f63f287b9011e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(2,8412688192242479177875),(5,6678410462606289182772),(6,38218388062598143158309574460387393560),(7,140204444549184),(9,1315079681447600149),(11,66527433515093),(15,1008923427472842905),(20,99516339626118),(22,27203967239142594794635270),(23,972865490711117959),(27,574473094970082798192624205956),(28,1035941177416278159),(29,972869339471618183),(52,126035128835749417312296977),(55,9187550532977523703905),(57,76472675504793973989548180),(59,7121258451956042801305),(60,711654512695975969),(63,5801001898111737049873366395265028),(64,255046176938135870873455444041),(65,47521807583999111658370392702410997777),(68,62870636662092569238446220),(69,815247201072816281),(70,4503234736435614099234905578946695),(71,5111731781231104520973722250289204),(72,105563317805080),(76,1139547611433017497),(77,963857187447447575),(80,126454038577217),(81,4686035998007800537161),(82,1072080858955935917306779172883),(84,1842018978516606982),(86,109957673000977),(87,1153058409375604889),(88,53199193175658590463164552),(89,968373436022988947),(91,75264044941181911750181017),(92,1906761925468508367274303178326035),(96,5903674260050381258884),(97,810733705034899477),(100,1842018980395655174),(101,77682819007702241287372948),(105,6678405983748827086872),(108,972865490979594373),(114,126035128804232467466305562),(121,103367843513964111937658905),(125,1139538264442970248),(131,968373436358566035),(138,9445746396616225054880),(140,4543794603582152346310806611296392),(143,1720563082667417631),(150,1245305),(151,10268852361),(153,1270082716897075218),(154,1139534413736353952),(155,85768417288277),(157,4686036011203080937503),(158,5111731788787591946401149220462644),(161,106115557105821),(163,257522056942897136030431387656),(164,42041886295825596437115584222183268505),(165,38388006895679902000250902),(169,1148557009039925461),(170,9445872497404247711892),(173,4807478276998608022239750069190676),(174,8597155606588611043476),(175,1031434828539928712),(176,720663361822556295),(177,31133566489237843035340822),(179,1148555909729329329),(183,57430876234641815261855886),(184,14020097521897922011165),(185,42540427780267195930884305626088489028),(186,123158188204128),(195,3579082729299630366751),(205,106115691323551),(222,140204444541121),(224,1139538264443338925),(235,1324119320187691014),(241,9408979025203304448222),(242,3209967671400791711748),(253,77075957791451526288629917),(260,4575283472122610548773),(263,76775866388575340004229286),(266,1121531562716569753),(269,1135044010664435860),(270,140754200305865),(272,76170886956420411942076580),(274,38386973832974677137661972),(277,9445602263832204664985),(280,9408879931165074907295),(282,972894630923640979),(283,257522057164280582913217036324),(284,16040902799),(285,7010555477762455486575),(292,106115355779217),(297,9445746381770804527263),(298,9445872500153026846879),(301,127008962543797),(303,9335065917326802280601),(305,4686035998007800537141),(306,102762089250996398223433765),(308,1139534415213011140),(317,905307647540011140),(319,140204444524769),(327,12886376473),(330,1720444885033402462),(331,977398225181523992),(332,623991301299285447423120023625),(333,1013420427815624852),(334,123709689569481),(335,1121506818872516756),(336,136904701452441),(337,257522661221316976362240917526),(340,1572917),(345,141304358510688),(347,136905708314840),(350,792729752691744903),(354,7121280978200852373639),(358,1153060604975915181),(360,9408969986663605567636),(369,140200686117036),(370,106115691282591),(374,126456722931737),(375,8457987659622517219395348409237510),(376,139650863194270),(377,140204444491992),(385,716156463525970052),(389,141303956119704),(395,42540448223629861612066570441663889561),(397,107599010100150317097787465),(399,38388006895679902000005140),(402,9335025395928628043977),(408,125357748330601),(418,1540278906820042759),(421,30830929165428868883472390),(423,65289669037080275546341511),(427,475416127878478907715820888137),(429,29319919527919614859411487),(437,99135754568056224505602065),(441,9335178538108174434461),(442,8523332621290513662088),(446,224306412503116),(448,127004801384580),(452,1121506818872516758),(453,31133566511758590756855830),(455,9371972920119111884869),(460,1153060606586691772),(464,45942981629546489631547412),(468,109964048269337),(469,17181909223),(476,136346421878869),(478,9076770979996205965462),(479,12986944727637813633041),(485,136903760969752),(488,126451958227017),(489,1139510222534189209),(493,123159329702032),(494,1071984270166769830),(506,381158624759328063467340190168964064157716),(511,63140865368410444705342629295335899156),(513,1153027620231135392),(515,70126147164367078200475797),(529,106115557138606),(530,616563660990074482535658275016),(531,999917878962077846),(532,9076798003793396162710),(534,37783396443450691880722449),(544,8449622216635707965641),(556,1040442025848144007),(557,3449173),(558,140754334720232),(560,9408884439712303276198),(563,1139534413736353945),(565,29319808824936074953621524),(566,4612122917624860639254),(577,571997214891512034340801413255),(578,1139536613296480409),(580,8412616104406569263134),(596,1135030266232471708),(598,1139546507558756505),(601,12987079838376621506589),(602,12986944727088862855199),(607,12986944721041146249247),(621,574473397570472579475550011524),(624,1121531562716471497),(626,9371954918370355814558),(632,14056855885013754445856),(633,1148538315999994054),(636,77681785940487368946647176),(654,633901773896644844117984641221),(655,1139547609419489461),(656,1049450876786745509),(658,9335097462319832735940),(668,108202919607636520111628361),(669,13208364209916567396390),(671,1139547611433017559),(672,77078356052849585382924441),(673,972895731307806868),(674,619042261483807790925434208406),(675,1121531562715979860),(676,31133566489239492302766102),(677,54708505568571483967103049),(679,1148557009912176828),(680,1013428674085724295),(682,9150634524630863634567),(701,9335047902374241239068),(702,4575283472122610548780),(707,138554371571901),(712,1765480330611507246),(716,139654017433777),(719,15237479035876493942854),(721,15643410979491829563423),(722,1878068121400131634),(739,1044962122311327879),(752,1720444882952626235),(756,9445872495206566863053),(758,14093884498192089227295),(763,1121523865665151129),(778,7748766872050519959116362566647870),(783,1153061708313116862),(784,1035914782559625239),(798,7969961813278951940243),(799,62870636653085369849487502),(800,218254266122244),(801,38386973855493776128655380),(804,136905774579814),(805,15385147558010427047996),(807,3547445),(808,1245249),(809,147890354372684),(810,216060075294796),(811,8301994206003069091976),(814,3547417),(816,2474681780119004701627357191184404),(817,3547421),(821,3547423),(823,3350821),(824,3350823),(825,220458121805900),(827,12987070831177568362525),(828,224854020571180),(831,869299194304921745),(833,1616862093402554430),(834,4612235505416387600413),(835,38386604875566957466009631),(836,1148557009039663292),(837,9298280535366078734472),(839,3547457),(841,84122438541444),(844,257520848017045989606124191776),(845,3481929),(847,222657145061452),(849,217709342736460),(851,12618036865013211799574),(852,9445872513899271258316),(853,125906229297299),(856,103915996954781),(858,3514709),(860,8412670170691841892436),(862,9076770979996407218326),(864,140204444491929),(866,3481959),(867,126451958227045),(868,846776246754943110),(869,1144031963700273247),(870,5192923331761314540496532849467602),(874,3514721),(875,9445881501854723211423),(876,7047444454062500708488),(877,103366241173637),(878,102762421323924269040902169),(880,126034501659974905484714052),(881,3449189),(882,3481957),(884,3383655),(886,7969898751339095335045),(887,3579051200253008257049),(889,1076457079710187656),(891,257520848017045989605989679112),(893,1153060608667254963),(894,972865490711134341),(895,1860053722890649650),(896,1032498818955718821412696924228),(897,130307430523045),(900,4612231011163079073852),(901,117658348609669),(903,9445872512250003554485),(904,9445872497403912134830),(906,257517220870620737397615394824),(907,140754200223957),(911,29319919505397767626555414),(912,38388006850642804872568861),(946,8781695141206178611372),(973,1148522920823586975),(1022,12618036868861838114889),(1024,103366241001605),(1026,572025877991956511),(1027,1540282755446382614),(1028,1878069770868924493),(1029,124826276812127629019258942),(1030,77077323026176458423279776),(1031,3416421),(1032,12618009843414641926169),(1033,959372835650158749),(1034,3383639),(1035,1720444885033295903),(1036,3416445),(1037,29319919527919614859411478),(1038,37783433354953239219109920),(1039,37783433323428041827393568),(1040,1148557006153883796),(1041,12544348973408069525524),(1042,1153027619626934417),(1043,3383679),(1044,3137917),(1045,38388006873161902319960095),(1046,87421443301508),(1047,1540278907021344799),(1048,1157564209166024768),(1049,1157562001754161216),(1050,8302007698110253547656),(1051,7969862721992052097160),(1052,8006751685094735937600),(1053,977347096280104984),(1054,4686036011203080994878),(1055,1148557007965921461),(1056,8117540287063797440665),(1057,140754200232137),(1058,2810197),(1059,1535794549719973938),(1060,12987070831177568067609),(1061,4095636601008770613294),(1063,65287639638491247896166430),(1064,1148557008301686972),(1065,8449599696438547349637),(1066,3137889),(1067,1544781406935744532),(1069,1157494381789249600),(1070,2941271),(1071,107598235323379625314820132),(1072,3416405),(1075,1062975421309067460),(1076,29319845709414273399390228),(1078,29319919527919614859722784),(1079,115465033918161135642271766),(1081,1153061709319864508),(1082,1720444884831944769),(1083,1720444885033271361),(1085,102266729513125),(1086,135802303979668),(1087,12953534641),(1088,1783478785128718412),(1091,125906699329714),(1092,84122639433780),(1093,3320765255823988736044),(1094,140754200305879),(1095,103366240968851),(1096,117110136283270),(1097,136905708208329),(1098,968384434159108228),(1100,9445872513898734166197),(1101,9445881489758954447001),(1102,990910129817165977),(1105,9335178538108174377117),(1106,1720444883154198590),(1107,314474552489441286233616810015),(1109,105015844151461),(1110,2924885),(1111,257522057164249056065618214932),(1113,140204713124072),(1114,6641553030194527731764),(1116,3449209),(1117,1148541612991094944),(1119,140204444418241),(1120,1148557008301629628),(1121,127007083331719),(1123,1044941228570157192),(1125,7969862734086948462728),(1126,118207768879236),(1127,9445872482559699689625),(1128,4686036011203080978492),(1129,959377234502000793),(1130,116556621946973),(1132,869298093920936096),(1134,3449175),(1135,9076843046387410083975),(1137,711652309846917143),(1138,3320765255821304053764),(1139,136904701681880),(1140,130307698565256),(1141,1135037413796184200),(1142,124825649627337670324174870),(1143,139100905971886),(1144,4686035996358868451388),(1145,1589839396126556220),(1146,37783433305410893599178784),(1147,9445602264933125587089),(1148,12618144956902162448454),(1149,12581147876616525348872),(1150,136904768676053),(1151,1589840495638200382),(1152,38388006895683750760792096),(1153,3514711),(1154,103366241001619),(1155,846776246285156484),(1156,12544348967910376710164),(1157,1720513054888411198),(1158,1711437685778645084),(1161,1711437685778513980),(1163,1540282755446382662),(1164,37783433305411993916112928),(1165,1544788004811014176),(1166,9445881489759759761553),(1168,1153027619291390109),(1169,12544240884268099321929),(1172,4706086072895540145821421006397460),(1173,114860497212360430753120276),(1174,7969952809929397239961),(1175,3547447),(1177,117112149426308),(1178,127006076666023),(1179,1474585),(1180,1572889),(1181,1067469673342738564),(1182,38386973832974677473402909),(1184,37783433305411991298629661),(1185,1139547611433074881),(1186,1245237),(1188,1121531562716471449),(1189,1573016),(1190,12544348966810663755796),(1193,36573843403010710727557149),(1194,7121298999746992791697),(1195,136904768675993),(1196,23576857594774246954082331),(1197,31133234447846165530722324),(1198,1139547611433074752),(1199,972865490711109768),(1200,1153058409375408281),(1201,7969709596305985249416),(1203,12987070831177568526368),(1204,1153058410315129045),(1205,4095636596059961507884),(1206,136904298913985),(1207,3121509),(1208,3468402264857574031380),(1209,106115557081245),(1211,38388006841633956014825492),(1213,38387490413869084560539692),(1214,9335065929974877429893),(1215,9445602264932722991264),(1217,12987079838376621940768),(1218,138001327235220),(1222,66796951954847347794690068),(1224,75564874335441879278280861),(1225,103366240837765),(1226,117661166788679),(1227,9445872482560035258516),(1228,136904567349449),(1229,1535796200598241372),(1231,124807187701924),(1232,1062975419631239349),(1233,124806717800596),(1234,968391031027835033),(1235,77380661420849018577494191),(1236,4686035995259021262879),(1237,10603913239),(1238,38388006873161902521286687),(1239,9298023808193663434908),(1240,13208332683068834390054),(1241,9445746381770133438623),(1242,9335065929974743187604),(1243,887303695062114436),(1244,139101174472878),(1245,7969952822021810364549),(1246,9113664467040757555333),(1247,9298059818841827450941),(1250,7896021713497137275014),(1251,869294245831483545),(1252,1837521980522930254),(1253,8117540287063797440645),(1254,1265581322467524670),(1255,13134568226422474448964),(1256,141295700901952),(1257,7221171720673890716718013046562884),(1258,887312492832915590),(1259,623989487689483388551901184148),(1260,99135754586070623149162501),(1261,68916741670855888258367620),(1262,38388006895683750760775712),(1263,38388006895682649101434911),(1265,1121517267924459668),(1266,38387896273767753061204000),(1267,12987070831176427241489),(1268,12618144956902162350105),(1269,138000857333908),(1271,869294244891959444),(1272,1153027619626934288),(1273,574473094970082794893887996036),(1274,29319919527918515347783700),(1275,77380661420850670529659086),(1276,139654017458350),(1278,13208337187768711651407),(1279,881501563393400308432514744324),(1280,4464580493531446640672),(1281,4464580493531580956704),(1282,140754200223897),(1286,7969898762884168753285),(1287,9335065917328211574932),(1288,1035941177416278153),(1289,130307430326444),(1290,38388006895683748747452445),(1291,37782510954696409440813088),(1292,1139547611432943809),(1294,75264118746180302954217619),(1295,7969714103204348756103),(1296,972864940955279495),(1297,309514329740872988338164072470),(1298,3468402264857574105108),(1299,140204444549313),(1300,38387896215219308503482400),(1301,1139547609352544449),(1302,272378244514564324466885181462),(1303,1035945575865442455),(1304,103366241058963),(1305,7121298999747663880337),(1306,9408965514402811355326),(1307,38386789365533937760387092),(1308,12544240884268099248148),(1309,29319919527921814218211350),(1310,1540278906820018201),(1311,77378373745324965554774164),(1312,990910679573217413),(1313,12544222866020157857817),(1314,9335178538107838931125),(1316,29319845718422569682706454),(1317,3579082729299630088221),(1318,8302025742199402438809),(1319,125906699329684),(1320,7969862721992052097172),(1322,8449581680390569533588),(1324,9187491964736656031892),(1325,1121518367436087446),(1326,716156463458975889),(1327,972894631594926228),(1328,1148554808607121561),(1329,12986944728738600050713),(1330,1121531562246734017),(1332,9076798002144061571207),(1333,1121518367436087431),(1334,14093884498192760496193),(1335,136905708183753),(1336,136905708085401),(1337,1044931881714524295),(1338,7121289985950399856799),(1339,76472860125378542650794137),(1340,1878068121400131637),(1341,990910679572709523),(1342,9445777906967457857696),(1343,1031441426146336915),(1344,13134550211474074664996),(1345,9076798003793396162695),(1346,136905708331224),(1347,140204444549336),(1348,534855084371945943980223701127),(1349,33551012259561783922475052),(1350,8117436686676624883865),(1353,125906229338259),(1354,140204713124056),(1355,1153058410315030681),(1356,126035018141776923609833493),(1357,9335065929974743187652),(1358,9187523500931043066009),(1359,972885831676248197),(1361,1013420427815624854),(1362,75564874335441879278280851),(1363,103366643851428),(1364,125906699378869),(1365,4685878361574743728172),(1366,1139514621720789020),(1367,8006792257076216881216),(1368,38388006954232195318456352),(1369,15385147560759206117436),(1370,31133566520765789206003734),(1371,8153884266779054882836),(1372,37783433305411992103944221),(1373,12987079838376688615455),(1375,9187437930889862357145),(1377,116010624778388),(1380,846776246755074181),(1381,631423777755100336306609701014),(1382,140204444491991),(1383,4706086072895540253909463344054357),(1386,7121289985950399848601),(1387,125907034923189),(1388,720660063086346375),(1389,614085967227608350223638904980),(1391,716158662683549841),(1392,130307430383793),(1393,972865490711117957),(1394,8458606640825314068308624958464037),(1395,135802303979684),(1396,7969952812676565639318),(1397,12544240880419607224340),(1398,14093884496543895789647),(1399,12986944723789992796192),(1403,1787976882365546500),(1404,968384431072133268),(1405,968384431541919894),(1406,1720444884832075841),(1409,725163654659670032),(1413,9335047906772287815708),(1417,633902377437019264621860823188),(1419,1474681),(1420,1153061705292939424),(1426,15385039471619370270793),(1429,140204712665248),(1431,1148524020670898357),(1432,1153061705292882080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722820,get4 s2722820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f43b582c105d9 0xa021b3c0b5017e 0x2aac338860f03ae 0x130c2bc857706fa) (w 0x28f4403851b067e 0x205441386e5068a 0x1ab435985a1125e 0xd9c1fe88af0d6e)) (q (w 0x3d42a486490bb2 0x16fc0db83e1001a 0x3d42a4400d863a 0x6dc00687570fda) (w 0x159c14c400d8b7e 0x23c1dc800d0ba6 0xfdc209813d08ae 0x22fc1d4400d8016))) (q (q (w 0x1ecc07a814b0f7e 0xee400687470f7a 0xfdc209813d08ae 0x4d2006c7e50016) (w 0x1e0c14487a7034a 0x1ab440a8827023e 0x5cc167876a811f 0xbb208fc0b5017e)) (q (w 0x197404787ef07ea 0x1d4408f83fd0d6e 0x18c41d5831d07c2 0x47e0058752811f) (w 0x2d42ba86fb04e1 0x218440783fd0a26 0xe2c35d81b708d2 0x47c07a8a3d0a92)))) (q (q (q (w 0x18c404785070686 0xc7400583b907c2 0x4f62df8a84811f 0x2a41d689c90fb5) (w 0x1b141fe83650a72 0x1afc0ea88610d36 0x28f41c581630d76 0x1fac1a1875301ea)) (q (w 0xc740478457027a 0xee41f0841307ee 0x2612006c00d0016 0x1ee2047c8a3059e) (w 0x23c3b4400d801a 0x1f92047c0b5017e 0x9449d400d801a 0x173a012c5290a4e))) (q (q (w 0x86c01285a90616 0x2a61fb81c50ada 0x16a42d6802504e1 0x115c31880a882c7) (w 0x7140b185d30b9e 0x104c1fb800d0ada 0xa8a006c00b0772 0x24e2054c34903aa)) (q (w 0x2c3a9821d0c6e 0x11620b9c3b9001a 0xcec1ba41d780aa 0x8b42cc89f906fe) (w 0x774461835507ba 0x1c3c2e7421b80aa 0x9cc12b887a845b 0xa8e358829984de))))) (q (q (q (q (w 0x3d43ed814b0fe5 0x1e8a0a5c11f02e6 0xa2408f42ed8512 0x86e10d80088617) (w 0x15c4007814b0fe9 0x52e1dc800d0616 0x29140db80b502b5 0x2b9c43e85070c06)) (q (w 0x173c16187d90b4e 0x1f5c41887a30756 0x2ab443e895c82b7 0xc2e2b880b5017e) (w 0xd26319845d1489 0x3d44b884690f52 0xc2e2b884b90616 0x1ebc42d82c30459))) (q (q (w 0x22cc144815b0616 0x5cc08f814b0bde 0x342b8801707c2 0xc9c2c3411f8772) (w 0xdc4345415b8a4e 0x8b6318821c82e7 0x34c3a282250e99 0x1b2435582c3016a)) (q (w 0x34e0e287590012 0x96413682c305d9 0x1d7a176c1c50012 0x11ec1a48aad120e) (w 0xb0c518430b88d2 0x2ab4483872c8693 0x221aac189031e 0x206c25c87af0692)))) (q (q (q (w 0xa2418580f506aa 0x18c11680d305da 0x3ec459805500be 0x15c408f81c50296) (w 0x2c1dc83e1001a 0x274c1fc400b8f2e 0x248c4228344801b 0x1c9c30a405f87c2)) (q (w 0x105435f89030d8a 0x18e1a384c90b16 0x15b40e281630b9d 0x47e3858a9e81a7) (w 0xe7c0a5c45f094d 0x293c4cf8024845b 0x1f6c36087f4804b 0xc2e229884285db))) (q (q (w 0xb0c410811b1631 0x123424d8384868b 0xc442c082e48693 0xd560d282550c06) (w 0x152435d886115c9 0x141c18e83e10d4e 0xff4130851686cf 0x986430880f0b4a)) (q (w 0xd7a1b8c2830015 0xd7e1bb837b076a 0xd1e26483471459 0x14a21bac5a50dd5) (w 0x1a0c29d43798b52 0x2061f080808753 0x7dc0f9822703bd 0x24066875e83bf)))))) (q (q (q (q (q (w 0xabc4bb40cd8d0a 0x364094875f016a 0x40407e800900b6 0x1ebc40287770342) (w 0xf8431b84510c56 0x2c1b883b90fb6 0x1440668122875b 0x1ddc42781a100b6)) (q (w 0x18ac3d785d9100a 0xeb43ed863708a2 0x33600583710772 0x2c1d6c2850ea9) (w 0x1d121d7c0cd002e 0x9741d78637051e 0xa3e06683710016 0x2c14782850e99))) (q (q (w 0x20cc3fb40cd819a 0x3361b88017019a 0x1ea2147c2630015 0x98c3fa43af86e2) (w 0xebc31680cd0016 0x144a066c7f30772 0xc741b3838b0be2 0x1a9c35d880f0a0e)) (q (w 0x20a4536426387c2 0x20143c343f59226 0x1056268838487fb 0x1902226c56d0b9d) (w 0x8dc07b88810376 0x141c13180810636 0x1acc372805f063a 0x17e1f084791246)))) (q (q (q (w 0x1faa11bc9731631 0x10c38a44598756 0x6cc52c8127016a 0xf843a9845d88a2) (w 0x98c0778343063a 0x1ee2131c7db08b2 0x20ec1dc80cd1086 0x334005801704c6)) (q (w 0x8da131c3b9075e 0x33422c42378352 0x17c00544598772 0xc4a02fc26308b2) (w 0x8de11b82e7047e 0x1d4c131c30b0f71 0xee4066805f05cf 0x1ed202fc00b050a))) (q (q (w 0x1f9222cc74f0616 0x17dc3ed445f8ada 0x17c22f875308c7 0x17521d7c3b9075e) (w 0x20ec22c845f8ada 0xa3e14783ae88b3 0x1fd202fc05f0fc9 0xebe2b685cf0b7a)) (q (w 0xa3c1dc80cd00be 0x17e3f9800b050a 0x80a066c1a9046d 0x100a11bc2470482) (w 0xb1c15c828f85ca 0x2ada201c19f0456 0x8fc388449b818e 0x2892261c8cf0592))))) (q (q (q (q (w 0x177c01644c98976 0xee431982a8899b 0x1f6202fc00b00be 0x13461d585d508a2) (w 0x2c2c28785a7062d 0xc2c22c85d10f66 0x203c00644e39076 0xd9c35d85d710c2)) (q (w 0x141c18e83e10d4e 0x9842eb800c86cf 0x1f62006c861101e 0x1d62130c6c10756) (w 0x16240f144e785da 0x1bac48b8539095e 0x141c18e800d0d76 0x361a185bd07c2))) (q (q (w 0x16f4360844d0fad 0x13de41d85d083c7 0x13ee22680990fad 0x27242d284cd07f1) (w 0x185403180c90a6e 0x94434382df03aa 0x1b1435d88610972 0x23e448187270d7e)) (q (w 0x32605e834307c2 0x1ea2280c4030f51 0x3244b884690986 0x12e4280878501f2) (w 0x24f43b6805f0016 0x1e92064c3430016 0x1e2a280c7e9019a 0x3407c87af0806)))) (q (q (q (w 0x31c264450586ce 0x100c3b4878108f6 0xebc28287a50a02 0x1fac005805f0192) (w 0xb9c3a9805f0756 0x3e451b40c980be 0x100c06384690ef2 0x1e743df84e3062e)) (q (w 0x143c2d387470f66 0x116427b8843152a 0xebe2e484131076 0x1aec23980a505dd) (w 0x256c05480630d86 0x18e07c82df105e 0x11342d383550e82 0x1cfc06183a10e9e))) (q (q (w 0xd0c005825d07c2 0x29602f83ab0ea2 0xdcc18a85e710fd 0x1d3a054c2c9035e) (w 0x2943ac827f001a 0x1d143a687510152 0x17c06483af0756 0x11743bf400d8016)) (q (w 0xd9c18e80ef01f2 0xc5a052c34307c2 0x169c06380f9131a 0x13ec3b4878108a2) (w 0x100c20980a50fae 0x31c031877e814b 0x15b42fb87670806 0x2c02f83e1014a))))))) (q (q (q (q (q (q (w 0x343d483430c16 0x2c02f80c9075e 0x29605487da80c7 0x169c2ea856d062d) (w 0x1e8c2bd809908a2 0x104c0318145014a 0x182c006805f0192 0xc5c265849a80c7)) (q (w 0x169c31087830ed6 0x114412f80a90ada 0x1f6426881b30132 0x104c30580630f4e) (w 0x32402f83ab0016 0x78c2734063801a 0x1fba04cc3af0a0a 0x34031809904c2))) (q (q (w 0x17c00583ab0192 0x17e0cd8310801b 0xc52031c1991242 0x69412a805f80be) (w 0x17e0d2805e8133 0x3600582850019 0x1c3a052c2290e21 0x30e31980a98586)) (q (w 0x21cc188821305c5 0x32616481a9119e 0x1ea400685571285 0x78e2df87ea8337) (w 0x340f1855b05cd 0x1332109c19b0c66 0xfe41d38a79017a 0xe140ea85310c86)))) (q (q (q (w 0x1294249868708d2 0x1db43c288610986 0x94449e84030d76 0xd0c3cb87f511f2) (w 0x114c3f280d304c6 0xfdc0f185d50ea6 0x16f4006855707c2 0x2f610986330336)) (q (w 0x17543a984510fb5 0x18cc0068557017a 0xa140618796801b 0x2f60cd800d0a1e) (w 0x32061c2c3110d 0x2a43c9400d850a 0x30c3cb40a98c66 0x2f400685ad0152))) (q (q (w 0x265a006c7a90336 0x292a054c1a901b6 0x341dc40bd88f6 0x3600687f08187) (w 0x1c2c076849d0985 0x3b614d8aa312be 0x320cdc0cf0435 0x21fc0fa41e3850e)) (q (w 0x86e2c9854c8427 0x1c440c2846906b5 0x8a6125823f0e62 0x8a446780bd0eb9) (w 0x8a6201877507c2 0x1e4445a844f01d9 0x1943ba84cb0452 0xfdc3a1878f0806))))) (q (q (q (q (w 0x24d40f840ed8826 0x2b5c0e281c110fe 0x2f43b641c18a16 0x1f6c05ec3e10f0a) (w 0x1d4c23384030152 0x84a076c1e301da 0x24d43a1878f00ca 0x3b416382b90586)) (q (w 0x3b60f180c30aae 0x119c20180bd0fb1 0x3b43a887950152 0x8b443940bd83c6) (w 0x2a43fa883f0a82 0x2a61fb879708ce 0x1e5424286c70fc5 0x1940fa40ed8f6e))) (q (q (w 0xb0c43f89350f1e 0x3b405482c70572 0x155c0f180bd0ea6 0xcc2054c00d0186) (w 0x2f614387970382 0x3b61b083d10aae 0x2a20f1c2870f29 0x2a600680c301da)) (q (w 0x155c36d819b04dd 0x24d410940ed8662 0x231c07682570337 0x2c5c0e0833100ca) (w 0x18a400683f70ea6 0x3b606185570152 0x1943f1815f03c5 0x7063a887b70d8e)))) (q (q (q (w 0x1d4c0f1c0650f71 0xae449a81f50427 0x70407682c7060e 0x2a400680c30aae) (w 0xd8405e83d08153 0x30c2ab800d0152 0x2f6032819a8153 0x1ee43f28485162d)) (q (w 0x3400b85590ea6 0x157400b40c38152 0x2a605480c3001a 0x36054828d0019) (w 0x86a012c1c50049 0x2a62e18203126a 0x120a061c3270a49 0x343d4405580aa))) (q (q (w 0x3b6175879a801b 0x66e30083950d51 0x14fa0e0c021136d 0x10c44be421b8b82) (w 0x8b621984248453 0x2f20fdc6b103f5 0x18bc58940bd8ad2 0x1e003808c84ab)) (q (w 0x322046c19f0455 0xf9c23540c98c52 0x1ce16780728457 0x2412041c17d0105) (w 0x85c509425f859e 0x181c2dc840f0a46 0x9cc251826f0b66 0x175210bc2cf01ce)))))) (q (q (q (q (q (w 0x16ac204839b0a3a 0x169c24b86010886 0x14e2130c63112d2 0xe0c00342638ab6) (w 0x1de0d48076800f 0xd1204cc6350131 0xa24006427f8c52 0x1f941ab87da85cf)) (q (w 0xbbe2ab837085d7 0xc9e3cb82830019 0x3417788b30fe9 0x12b4112876c868b) (w 0x1ee4006875314e2 0x175431887da86ab 0xd1417383551076 0xb9e00682ef064e))) (q (q (w 0x1e5a1a2c63108ad 0x4741a243558506 0x34c0b180cb0ba6 0x1db2065c0fb038a) (w 0x15f428c81b707a6 0x195437a858f03f2 0xd8c2cd84eb08ee 0x229443a8613067e)) (q (w 0x17bc25c822511f2 0x1acc3728827063a 0xb5c2ad88610da2 0x2bac3568815001a) (w 0xa243a987db07c2 0x3417788b30fea 0x32c3f2800d06e2 0xbbc1fb841306c2)))) (q (q (q (w 0x156c050411d801a 0x2860068371001a 0xeac05082890e9d 0x32c08e8631015e) (w 0xb9c1b082ef064e 0x28620983f7001a 0x4762f2848d062d 0x7e63018ae10629)) (q (w 0x1d3a050c0a10fe1 0x1944006408f811e 0xdc51789f2844b 0x121409280b70386) (w 0x1ee422982a100ca 0x2d41fb841305de 0x89400683270142 0x2de2ad800a806f))) (q (q (w 0x1fac1e984ad0291 0x32c3fa82f705d6 0x22cc1fb841306c2 0xc9c1128037001a) (w 0x52405b87e48293 0x104c1b080cb04ba 0xbbc193803707ee 0x2fc3b540b7801a)) (q (w 0x156c1b840cb8ea2 0x169c45180cb011e 0x3405080af0b9e 0xeac10e83f701a6) (w 0xdc19380b70c62 0xde3f8800d05de 0x3601b828b0019 0x1042047c6c70fc9))))) (q (q (q (q (w 0xec454540238046 0xc4405283148143 0x123c24f8384814b 0x2de31983aa815f) (w 0x1382065c391066d 0xf9c20b40d38aca 0x89604380968293 0x2a6a173c6350149)) (q (w 0xfb420442eb866e 0x34400442ef891e 0xc9e0df826c862f 0xd1639d804b0f75) (w 0x7fe0fe81ff05e9 0x1d021abc44b1431 0x210a1adc0f901ea 0x29041754367888e))) (q (q (w 0x112419242eb892e 0x11140d9880c864b 0x111420a8a7686e7 0x54e0a9857f092e) (w 0x140c08e85e90709 0x47624b84450366 0x896004804d0449 0x45622281b30229)) (q (w 0x125c1b981530335 0xf9c47241538bc6 0xe461e887b886e7 0x22640e285b304d9) (w 0x29c07543a18586 0x125c08a811c81d7 0xe9e22585d4823b 0x168a175c5b105d5)))) (q (q (q (w 0x17a417543af8d8a 0x13d20cdc4970336 0x23fa175c3c908fe 0xec618784ef05a6) (w 0xf4619484490811 0xc5a1e9c44914a9 0x15bc1bd431781c2 0xdee194844900ca)) (q (w 0x1ea4207c01f0f2d 0xa2c14384e9082b 0x109607b8af6882f 0x164220ac2870829) (w 0x98c4d886550446 0x30e2da80c28447 0x3ea20bc4170259 0x30c19240fb8ade))) (q (q (w 0xbbc1bb83b5070a 0xca4224806506f6 0x105c20a874c8187 0x4540a9811c85df) (w 0x104c3d484970c6a 0xa2c146875305de 0x54e02489d8823b 0x1d343c8801f02e9)) (q (w 0x1ea200fc417050e 0xa1c0bac79708ce 0xe82177c28b003e 0xbbc3a180910c6a) (w 0x474143801f092e 0x92c4aa401f851a 0x48c02b83028123 0x67451083170252)))))))) (q (q (q (q (q (q (q (w 0x90405881ee80af 0x69c03681c30116 0x10fc54a406d80c2 0x120415789188163) (w 0x1ae1c6806a823b 0x69e16e81d30751 0xde01b83fd0fed 0x273a0e9c22f12fd)) (q (w 0xed41c2422f863a 0xc9614387f085df 0x18d450282f702ea 0xafc15a825282eb) (w 0x1584294405f80be 0xe8600e88ea871b 0x15ca1d4c4230531 0x7bc0f9887f15ae))) (q (q (w 0x27f41a0836487fb 0x105e52f8336882b 0x17141e083c31595 0xed41ae43c382ee) (w 0x87631b821c88b3 0x1c5a208c4990821 0x59c188445d8c5a 0x10220b3c61f0626)) (q (w 0xba404844098932 0x11ce22988be88d7 0x1042179c44305e5 0x134c5344411888a) (w 0x11fe2678a6888ef 0x9ba241c0e10819 0x1484206448581c6 0x123e139848d94be)))) (q (q (q (w 0x2184407885f07f1 0x112c20b8abe8927 0x34e2df80d2882f 0x126e1e4847d09e9) (w 0x25a011c0270045 0x1c7a013c09f0776 0x18a1ddc4b7078e 0xe12031c9210286)) (q (w 0xe320a1c4a10922 0xcac241438d8a16 0x120e1f483728657 0x102a208c0dd0821) (w 0x1fca1f7c3ef01ae 0x74499449184c2 0x104401781290816 0x14b200ec1ab0932))) (q (q (w 0x70603d81c10746 0xe8e1bf83830955 0x27ca208c4b913b9 0x1b54373449d81ba) (w 0x14a41cd83a08943 0x25c20e3c1c70a4e 0x43c40d439b8972 0x10ec2e08892821f)) (q (w 0x11e447984ea8743 0x13cc541835c8947 0x1240238640894b 0xcb6196835e808f) (w 0x280a1afc4c1114d 0x40c41b44ad895e 0x9ee02e827a8987 0x13aa264c37f09c9))))) (q (q (q (q (w 0x1ea25ec4bd078e 0x41457d42198432 0x133e07089ba899b 0x22268c05b1199) (w 0x29e5358a5b014e 0x278a270c4c114c5 0xfac2198a41014e 0x12fe1e384be814f)) (q (w 0x11ae046846b0c71 0x2b6a08ec5d90239 0xe7419a44e3833e 0x36c3a340218042) (w 0x27ca19ac78f0ec2 0xd4603283510ad2 0xef4215836f1421 0x924170816e86df))) (q (q (w 0x63455c416f832e 0x11e1f48046832f 0x1d2a010c0210a55 0x392170c749001a) (w 0x2a21cec3e308e2 0x2812054c5af0bd6 0x83403543e98c66 0x83615f832680d7)) (q (w 0x11fa0b0c19f02c1 0x110c204432787e2 0xf0e26f83c287e3 0x105a1a3c58b068d) (w 0xcfc1dd440981c6 0xeee18e8492867f 0x2c5a20bc28b0f51 0x257c02a8009141a)))) (q (q (q (w 0x194227829b011e 0xe4202ac3310366 0x21fc21181f103b6 0x2c5c0e28ad7004a) (w 0x2c5a238c0550aae 0x154238806502be 0x5c1fb812d082e 0x96c0e284da80ab)) (q (w 0x120441544718a16 0x124e0fe89ae88ff 0x79226dc3c915dd 0x21841fc80150506) (w 0x259c4fa881b0da2 0x145200ac47907c2 0x37c57141e5840a 0x13ac4bd896a840b))) (q (q (w 0x1cca14ac83d052a 0x35453d43f98316 0xbc60b582f081ab 0x137e1f088570d4d) (w 0x11061f6848b0881 0x71456b887f03e1 0x7d446389348917 0xa40df81d689cb)) (q (w 0x18ea0ebc2a303f6 0x6c56142a38b7a 0xb2267c0e3099e 0x10041fd83e307ca) (w 0x257c01e8008805b 0x136a1f1c1270dda 0x1a621f2c8090da2 0x17ca1a0c3c70682)))))) (q (q (q (q (q (w 0xe1e23e84eb070e 0xf0a1fdc43d0985 0xe21e1c10305d2 0x2fc3a940398782) (w 0xedc00340bf8eda 0x27404b839707aa 0x1ea003c085009a 0x90c36c809d072e)) (q (w 0x18cc188407b83fa 0x108c3cb41fd8586 0xe5e56b87968487 0xe121dbc2c30f2d) (w 0x9ca193c32708ee 0x1f2a1e0c99f080e 0xb443cb440788f6 0x11de22987b885a3))) (q (q (w 0x285223ec4730f71 0x1e143b684c105be 0x18dc3ed819f0352 0x1fd418586330fe6) (w 0x77a273c7b908fa 0x205c0db87850202 0x1c4c327882704ce 0x94415781710e3a)) (q (w 0x1bb41f1849c89d7 0xe2405a84eb0eda 0x15c410982a1053e 0x18dc3ed810d0a1e) (w 0x1fd418586330fe6 0x1ee4273847708fa 0x3bc18f87c68543 0xa7c1c480b501ba)))) (q (q (q (w 0xf8e0298a1e863f 0x3f4004805d0659 0xb7c3c283e30712 0x12e418f876d142a) (w 0x239c2b589990f9e 0x1fcc27382a10fca 0xc2c31b86330fb6 0x11f43fa87b908ee)) (q (w 0xa861f1830280bb 0x1f6a18fc0cf053d 0x1f3c23f832d843a 0x283418f8009099a) (w 0xcb218fc2df0f2e 0xbc3e780b50736 0x1f1c0048487099a 0xcb6506892d111e))) (q (q (w 0xa9c160831f0ed9 0x36c017431f8f2e 0x223c19680090eda 0x3bc3cb8a0d063e) (w 0xf8c093831f8f0a 0x1fcc23e87f500a6 0x11dc02e87970a3e 0xa8418f432d8f72)) (q (w 0xcb400480cf0246 0x1fcc23e87f5141a 0x11dc02e87970a3e 0xac42fa431f8f72) (w 0xb7c26085d90106 0x19ac240835f079a 0x205c39188190e52 0xcb61d087ce8107))))) (q (q (q (q (w 0x1e143b680831356 0x67c0d487db0e72 0xc7c0bc81b30362 0x1743cb851f0fe6) (w 0x11f43fa87b908ee 0x12e4087897080bb 0xf8407a84790107 0x268440f87e4821f)) (q (w 0xa9c15885751116 0xb6c2c58919103a 0x11b451489e505ba 0x3d42ec81890902) (w 0x204c3b642db8972 0x1f3c53785ad05b6 0x1fd406987eb0742 0x111c28f87f3117e))) (q (q (w 0x206c2ce8a2881a7 0x43c3f942db8972 0x34c3fa87c7001a 0x8742b887db144e) (w 0xcb402e87530f72 0x1d4c49b80d38f72 0x343e3410f80ba 0x126427f421d803e)) (q (w 0x43c192431f835e 0x18f42668008864b 0xbc004432d941a 0x15446987c68713) (w 0x6cc227832d0f9e 0x1ee4192812d0f2e 0xc0a1cdc10f0fe2 0x1ce21e6c4e302c2)))) (q (q (q (w 0x5e40c282e30cfe 0x12ec402881b0fea 0x1fcc23c87851356 0xf321f1c3e1043a) (w 0x10621e6c2730386 0x19c440834b084a 0x2054368814d13ce 0x218425b802b0cc6)) (q (w 0x8ac00486b70d5a 0x2d406f882313ea 0xa940958139079a 0x18e439c80a90316) (w 0x234172846b0eda 0xad412b83e300ee 0x1f9404780bd0ab2 0x434109815f118e))) (q (q (w 0xfdc19287970f72 0x1fcc1cd87db08f2 0x5c2ab83e1043a 0x4b408787f10f9e) (w 0x1fc2033c10f0fe2 0x234c0878077825a 0x1e5c3dc80670f8e 0x67c1964067864a)) (q (w 0xc943cb812d087a 0x43c3f880670f72 0x4ae21e832c8153 0x4b209cc9d50a85) (w 0x43c3f887b90256 0x53603383250f2e 0x8ae06780ff15f1 0x70c4f983530012))))))) (q (q (q (q (q (q (w 0x10f4469815f03ee 0x1fc414687530426 0x1e5c03387b9021e 0x12bc4a9432d864a) (w 0x10f41a98105084e 0x1fd42e2861a8697 0xbf43f9823313be 0xa9c16183090846)) (q (w 0x70c13989eb03de 0x8ac1a5800901be 0x234c3b687c708f6 0x5e43ed87f10352) (w 0x1fc43cb8785025a 0x8cc14682128467 0x1fc43dc832d0aae 0x19c1cd8325021e))) (q (q (w 0xd2a054c14d0152 0x1db43e38009011e 0x6a4469822b06a2 0x1fc40bc87db087a) (w 0x2aa455381c3025a 0x1ee4054830510fe 0xc943cb810f0fe2 0x19e0a680670736)) (q (w 0x1a2441f870304e5 0x1940af40a98586 0x1f5402a87cc825b 0xa540b2839c829b) (w 0x20f42f084ef070e 0x1c1441385d90982 0x2434105870d0daa 0x11e42e587071032)))) (q (q (q (w 0x7260e48ac882cb 0x82e23c84810ec5 0x84e5248181142d 0x142c12d817308e1) (w 0x246c20d41738ac2 0x96e0ed84608467 0xa9c16189df0fe5 0x4760c5811c852b)) (q (w 0xb0e00688230fe5 0x7c20a4c4b10291 0x27ba192c1db047e 0xf02196c79701ce) (w 0x149c1c6832f0b0e 0xa24007434b8a16 0x7141a5400f8ace 0x3e00787f48697))) (q (q (w 0x159c28581c702e5 0x36c56f80c082e7 0x1e143b68b0300da 0x3140a7406d8e72) (w 0x197c07b84250266 0x22041b186730832 0xbac2fa84b70962 0x634156867709ea)) (q (w 0x205436983bf00da 0x1ad422d86630e36 0x1f9449186b70d5a 0x1ee4154879702e6) (w 0x61c1b8813d08a6 0xf8423c87a90ea6 0x1b60de85ef07ee 0x1b407bc5470ea5))))) (q (q (q (q (w 0x3da036c5670b7e 0x1f3a07bc5670b7e 0x43c0de87f50146 0x4ce07b80b70fe6) (w 0x4cc3a9856708c5 0x16fc10a87528267 0x1fd20e3c7db0ace 0xaa61fa806d80da)) (q (w 0xbae0e380f708f2 0x3dc036c0a300d9 0x200448280c086c7 0xcd43bc89bf032a) (w 0xbac15382ad06c6 0x114c0c382830f2e 0x71c23c85ef027a 0x1e72060c0f707c2))) (q (q (w 0x114c09980c100da 0x1f3c0e380f7027a 0x30600687ce80db 0x3dc03682eb8fe6) (w 0xfd417c801480db 0x1caa00ac4790972 0x21b40fa8193046e 0x96c257833d06da)) (q (w 0x75c10081db0462 0x1d042b3813d08ae 0x1fd41f08479030e 0x1d142748145002a) (w 0xfdc17087570266 0x1b43a581c701ee 0x1b4099874506aa 0x1cfc15682a8828b)))) (q (q (q (w 0x1d2c3ab8479028a 0x71c036874505c2 0x1b607b83f70266 0x1b42b389570ea5) (w 0x3de082800880db 0x4ce3ed83cb14c9 0x51624b819b0a05 0xe2209cc1390f2d)) (q (w 0x36c160863d1326 0x28a20c9c1a91196 0x66e26082df0302 0x71e48e8b2f11ed) (w 0x2aca0ebc26f0f2d 0x76e23c8701054e 0x2b0a04dc0f50135 0x8e4e580e90046))) (q (q (w 0x1ea4118c28900d9 0x1e5c1a5813c846f 0x3a406b838084b7 0x108c4cf83a9041e) (w 0x18dc1d540d7864a 0x1ba107c7db046e 0xb942c481bf133e 0xa9c55580910c1e)) (q (w 0x260c2f985f50af2 0x1ce441386d10e36 0x1e1435688610d6a 0x1b741f280ad078e) (w 0x1db40c486ef0336 0x83c03685d908f2 0x6f43fa856706c2 0x2dc3f9831d0f2e)))))) (q (q (q (q (q (w 0x2dc0b987c70fca 0x21fa037c797027a 0x664172830d1322 0x130455887f28123) (w 0x162404887850306 0x16bc2db83dd041a 0x240ee85c706b2 0x1bc16089051002)) (q (w 0x1b408684570f8e 0xd8410784e9027a 0x6f43fa80b70ace 0x237c272406f8f2e) (w 0x24100823f0b6e 0x39c48283a904de 0x6f406b81c30582 0x1f3a048c5bf0ace))) (q (q (w 0x1be09e806f0866 0xb6c4f282dd1095 0x1204236833f103e 0x14bc2ec876d0312) (w 0x3c25c809101ea 0x434037841308ae 0x83c274813d00da 0x1fcc3f2879706c2)) (q (w 0x115c2b380b704b6 0x1b4086806f0826 0xd8410784e9027a 0x246056873880df) (w 0x2b6258846f1475 0x1be036806f1271 0x1bc08782311071 0x1f3a05bc13d0b92)))) (q (q (q (w 0x4f400687b90876 0x3a06bc0b700de 0x35c3f984790106 0x1724557820f016e) (w 0x1e7421d87a101ea 0x1bc0878231027a 0x3e036828500da 0x1b600689090fe5)) (q (w 0x9b2037c2c10f2d 0x2472041c1cb057e 0x40c52840b78c5a 0x11e40b288d081af) (w 0x5961a68a88827b 0x18fc04b803308b1 0x1e5a01cc03900e2 0x36c3cb409781ce))) (q (q (w 0xe0c26b84a481b7 0x5ce12c879681cf 0x6f635b871d1255 0x1e5a100c2cb0f2d) (w 0x271c3cb41bf837e 0x83e1368796841b 0x1e5a118c2710f2d 0xafc3cb4237856a)) (q (w 0x38e071879684b3 0x1e5a12dc2730f2d 0x37c3cb40cf819e 0x3a6074879681bf) (w 0x1e5a0e1c1c30f2d 0xaec3cb425784ae 0x7160e2879684db 0x1e5a0e5c1cb0f2d))))) (q (q (q (q (w 0x9740e741cd839a 0x9ae1358796839f 0x1e5a137c2cf0f2d 0x231c3cb42719082) (w 0xaa64d2879684e7 0x1e5a15ac2cd0f2d 0x23dc3cb42bb91de 0xb064cf8796857f)) (q (w 0x1e5a165c9a30f2d 0x1c043cb4107820e 0xb3e4e28796859b 0x1e5a16ec6ab0f2d) (w 0x20fc3cb4005800a 0xc96412879685f3 0x1e5a19ac9f10f2d 0x293c3cb434b941a))) (q (q (w 0xd564ea8796869b 0x1e5a1acca3f0f2d 0x29143cb43639132 0xdc6526879686db) (w 0x1e5a059c0b30f2d 0x22743cb4381951a 0xe265498796870f 0x1e5a1c6c87d0f2d)) (q (w 0x18f43cb439b953a 0xea62a58796873b 0x1e5a11ac2350f2d 0x2b9c3cb43ab9122) (w 0x95612a8796879b 0x1e5a0afc15f0f2d 0x24143cb41fb83f6 0xf8e45d879687bb)))) (q (q (q (w 0x1e5a1facb310f2d 0x283c3cb4135826a 0x1ce03987968833 0x1e5a0aac1550f2d) (w 0x119c3cb44239042 0x9fe13f8796884b 0x1e5a045c08b0f2d 0x85c3cb416382c6)) (q (w 0xa6614c8796842f 0x1e5a012c0250f2d 0x12143cb425f84be 0x3ee07d87968877) (w 0x1e5a02fc05f0f2d 0x97407543fd87fa 0x976204879681d7 0x1e5a1f7c3ef0f2d))) (q (q (w 0x11c43cb4409891e 0xa60148796888f 0x1e5a102c2050f2d 0x27ac3cb44598916) (w 0x118e561879688c3 0x1e5a233cac90f2d 0x4ac3cb446b899e 0x7f60fe87968257)) (q (w 0x1e5a1e0c3c10f2d 0x223c3cb41c98392 0x8ae115879688df 0x1e5a096c12d0f2d) (w 0xa543cb40d381a6 0x2a60548796852b 0x1e5a0c9c1930f2d 0x76c3cb41c7838e))))))))) (q (q (q (q (q (q (q (q (w 0x8e011879683b7 0x1fe2041c0830f2d 0x1d2a01bc7d1006e 0x22b436e4471851a) (w 0x18142ba8469045e 0x16e40eb44778c06 0x17ac12b85ba88ff 0x122e1658528890b)) (q (w 0x1fe200ec4450039 0x12ec26587dd10a2 0x12042788170891f 0x273c4b783fe82e3) (w 0x1276070885287ff 0x19a0cbc59d032d 0xc9c00444a586c2 0x133614687f0864f))) (q (q (w 0x792267c0670f51 0x343f941e5840e 0x13962d68230840f 0x17420c0c1811575) (w 0x16ac24644e789ca 0x38c54b83a709ce 0x12363728a80874f 0xf4a275c0db0251)) (q (w 0xe5417743d381ba 0xca42b7886706ee 0x9ec1f685b50892 0xe1213dc37b14fe) (w 0x110424a829d069e 0x2402983d10652 0x112413d832b14fe 0x49c04a81f4853b)))) (q (q (q (w 0xe4c01e803f07b2 0x30c1bd83770746 0x2414e80530ade 0xf44224832b14fe) (w 0xf6194827b07a6 0x238a04ac3ed0709 0x12e4437409b8136 0xd92061c827102a)) (q (w 0x81a0fac3190792 0x54103427b8e42 0x218413283ba802b 0x7fe0ff830e84cb) (w 0x102c1da80eb084d 0xfac218831f09fa 0x7c3a584d30452 0x45414282610eaa))) (q (q (w 0x1d52075c635092e 0x3ac17081158436 0x3043e3429d850e 0x3ac14e817582ea) (w 0x7c3e740eb850a 0xb8614282e0853b 0xbbe14382610759 0xb8414382850229)) (q (w 0x6cc173411585de 0xa1607581150692 0x8920bac1750229 0x25412489b501a2) (w 0x12742f483d70432 0x5d422281450a06 0xa1415c82c91372 0x3ac08a81b30692))))) (q (q (q (q (w 0x109404ac4a50c6a 0x155c01286b881a3 0x44424789cc81d7 0x26c3aa8787068a) (w 0x11c43e8401f803e 0x2d43fa82d3003e 0x6d41308155061e 0x129409a887f02f2)) (q (w 0x175c1db88c101a2 0x25424b83630bce 0x7e3e380990c6a 0x10c41cc83ef064d) (w 0x16c400f82690452 0x1f1c24b83630b4e 0x7e04a83b70c6a 0x1de4b680d100ed))) (q (q (w 0x2560b983b703ad 0xcc204cc1c304b5 0x7a012c557004a 0x1a00fc0770182) (w 0x70c2334077833a 0x156c24686b28137 0x1faa060ca39063a 0x28c10340d1801e)) (q (w 0x4562ad822e8147 0x158c1cb893508b1 0x5162b18273026b 0x55610584070ee1) (w 0x5d621c81b315c5 0x6d61bf8383094d 0x1f6a10cc6f30c35 0x5d63e780df02ea)))) (q (q (q (w 0x6cc21c839d0011 0x8a6037825a844b 0x1f3c0ba82250fb5 0x896028812682eb) (w 0x3ec19d81650231 0x132402983530006 0xe7c3444053884e 0x89207dc3b705f2)) (q (w 0x4143ed81b30872 0x1dca08cc7cf02ea 0x5963df873d085a 0x8c20bac0db0451) (w 0x722112c0cf02e6 0x4f43df41c984b2 0x66c3fa42298ef2 0x1e12117c76d0f0a))) (q (q (w 0x9864e8876d0302 0x1ea04ac0cf0129 0x13400382f5010e 0x10a2026c1b10006) (w 0x44c0da83850296 0x9fc17c80fb0192 0x171420784231656 0x48405580f680f7)) (q (w 0x79c12b85eb054a 0x6fc171830d10fe 0x1bc0d481750132 0x1bcc311408781b6) (w 0x11842108243060e 0x16c571809905c6 0x41400481c90386 0x2ae1fa85c501fe)))))) (q (q (q (q (q (w 0x10bc2c9859506b9 0x280a064c5c50c46 0x9a625784dd00f2 0x11940a083c30709) (w 0x160c1d282690192 0x8dc12182ff00ea 0xfcc27483db04b2 0x4ac19880090166)) (q (w 0x79c171830c80eb 0xce403a825b037e 0x16c030800905ba 0x12a4055812100a2) (w 0x1ec3f980870416 0x13a4207812b07ea 0x12142a2850c80eb 0x2ae2f582570b8a))) (q (q (w 0x107c2e382390081 0x171431180ab0b6a 0x135c09f40418bd6 0x7a402040ab89ba) (w 0x2ac12b820f03c2 0xe5c12b85eb054a 0x20a020c30d10fe 0xfc2b9842f0b72)) (q (w 0x6fc13981ef03ba 0x172417186170602 0xc1c15e403f8b8a 0xfc020824304d6) (w 0x240828051024e 0xfd403a80df019e 0x172a01fc0870256 0x13d436988b9004a)))) (q (q (q (w 0x23c25640258122 0x22540af8351084e 0xcc2020c4e9081e 0x9645008391026a) (w 0x5e4012c091004a 0x106089804080eb 0xbf40df81c904b6 0x10f4115817905c6)) (q (w 0xfc0d8807500ca 0x1ec3f980870416 0x102041c4e9081e 0x10f4115817901be) (w 0xc1410c404180ca 0x26423082430612 0x2be408280090386 0x8ac03280830082))) (q (q (w 0x82c01f81b100ea 0x103c03d87f3010e 0x4643e785c509d2 0x1f3449187be807f) (w 0x10646887090fd2 0x1d614a84c10761 0x1de43ad842d0e5d 0x1d62ec80750912)) (q (w 0x1ec203dc3f90ec1 0xd641c040838452 0x55406d806f0352 0x21e23484e90c72) (w 0x2b62039c0db00e5 0xedc04c8009020a 0x4dc3e340ab812a 0x9cc2aa81ee8167))))) (q (q (q (q (w 0x3260288ad5037e 0x21c23480730165 0x33e2e484e9081e 0x6a4274840f0165) (w 0x26407b8af88167 0x2444a805281ef 0x33a029c0df0226 0x6c402940b38166)) (q (w 0x4ac03283fb01ee 0x2541db840f087a 0x13a4207802480a7 0x2cc0bc81b1019f) (w 0x33a07bc4e900a6 0x982067c0db00f2 0xcc42e5870d0daa 0xc3418a804d072e))) (q (q (w 0x17bc17b80cf0496 0x2406d84e9076e 0x1a026c09501be 0x8410f40078496) (w 0x3240df85810582 0xe3a010c3b715aa 0x1f1c200802d097a 0x1c3443086d500f6)) (q (w 0xcc401285cb0e0e 0x1c010887f072e 0x36c004802b009a 0x3dc05580b501be) (w 0x13a4207809500a6 0x1e02003c0b30b92 0x1f1c1d487e9027a 0xe5c04683310106)))) (q (q (q (w 0x18e4059887f046e 0x103c00387f30b92 0x1d40b2402189d2 0xc540bc81a90362) (w 0x218402082a7011a 0x103c19885cb0e0e 0x6c4012402d89d2 0x13a4207831502f2)) (q (w 0xe4446887f4804b 0x941538259026a 0x18e40598021005a 0x1c3f985c909d2) (w 0x861b084ce800f 0x1f3c17b803f000e 0x1bf434940078232 0x67c08184c3073a))) (q (q (w 0x1db436881810f0a 0xc740c9855703b6 0x1f943fa843f12ae 0x1f3c3f880d30f8e) (w 0x464274840f000e 0x10fc2e082b6804b 0x2340e98242805b 0xff40cd8787033e)) (q (w 0x4bc3b785d9028a 0x5d401687f90c72 0x17bc0128389038a 0x46400384a509d2) (w 0xfa43f840258f9e 0x1f3c00380250fe6 0x1dbc0d48072804b 0x103c1f487c908f6))))))) (q (q (q (q (q (q (w 0x64a01fc46909d2 0xfc0438155087e 0x103c00387cf004a 0x22aa012c11909d2) (w 0x83418a831104ae 0x21a201fc1a902ea 0x1fc2020c31d079e 0x1c3e7802514c2)) (q (w 0xcc23f842a800f 0xafa012c105024a 0xce1db819f0c72 0xa9c003818b0821) (w 0x1bc3b784810ff2 0x1cea026c3b70fee 0x964172804d0066 0x16cc0eb403389d2))) (q (q (w 0x5c0108330809b 0x292a010c2f70f8e 0x1f743b7878708f2 0xc3a029c3e1040e) (w 0x1ce1718203134e 0x1fc412b862d037e 0x96c026838d03ae 0x103c1a6802080eb)) (q (w 0x1d603a800704aa 0x1ee3e084bb0ef5 0x1f1a041c21d000d 0x81c04187f106ae) (w 0x20e1c680070fe6 0x1db42ec8481045d 0x1d4043c7f50fb6 0x173453940838106)))) (q (q (q (w 0x21fc00488d9005e 0xfc0d480990532 0x18e40eb825708de 0xfe041803f00ea) (w 0xfc00682170f8d 0x1dea006c0070106 0x1540a680eb0276 0xdc3e4403f8826)) (q (w 0xfe0038413007e 0xbc09182cf03ad 0x340d980070826 0x113c228803e8107) (w 0x1fcc03a8083088a 0x3600681b30832 0x2443f81731549 0x2640b082e515aa))) (q (q (w 0x3412d804d037e 0x4a400d8008801b 0x103c3e0401b805e 0x1f843bf8805007f) (w 0x6cc14d404d800e 0x104c02a803680eb 0x8d42358692806f 0x1f1a041c657088a)) (q (w 0x1543f8408d806e 0x1c31b80830f8e 0x94c01b408380ea 0xde003823704b2) (w 0x17dc228815d09cd 0x8d43e340958366 0x104c0f389b30216 0x29f4121409984b2))))) (q (q (q (q (w 0x42c11a808c8157 0xc4c17280070826 0x48c04c80ab03da 0x964003802f0252) (w 0x20c04a80370366 0x23201bc00d00ea 0xdc222887f1366 0x3411b8259000e)) (q (w 0x6cc1f18083012a 0x47c15e8008806f 0xcc40e282dd0916 0x1c20980170aae) (w 0x67c182824300a6 0x1154006806f07ea 0xfdc0038413006e 0x289c2ab800a80eb))) (q (q (w 0x5a03ac00700ea 0x21fc44d8053011e 0x1bc003812d017a 0x1d4239823704b2) (w 0x288a029c037001a 0x1dec105807581f2 0xa9c00387c100f6 0x103c1db87f300de)) (q (w 0xdc44d831302f2 0x34029825905c6 0x1d9c0be873480a7 0x21fa03cc0790efe) (w 0x14e0068053046e 0x23c43b98a4b0f15 0xf8420984790d96 0x1dfc24389a880f7)))) (q (q (q (w 0x1ee03d87e10ece 0xedc3f9806f010d 0x14c041c037001a 0x1f72043c093066a) (w 0x96414740338066 0x2360cf800d046e 0xa9c208840f0415 0x1c1db87f300de)) (q (w 0x1e2c2408074811f 0x104c365808f0ee6 0x1fcc03782a7000e 0xedc3f9804d076e) (w 0x21c046807900a6 0x136006806f006e 0x1bc153807b007d 0xb7c30583b70fe6))) (q (q (w 0xdc00680070efe 0xfc15987e0807f 0x42a01fc04d006e 0x840e282dd057a) (w 0x1c209840f15b6 0x18b41848307006e 0x86006804d0486 0x12ec07c84810425)) (q (w 0x18b401087870ede 0x1fcc03782a7000e 0xfc006804d076e 0x1d943e240218106) (w 0x106c2c4833d0a66 0x1c4c40a80c3100e 0x3bc46885f50aae 0x104c20784e30416)))))) (q (q (q (q (q (w 0x8dc12c806f054e 0x12e42ec8021006e 0x341db87f30b92 0x814181403f800e) (w 0x34026830914a2 0x7da029c02102c2 0x3f408b80090386 0x24425187c680eb)) (q (w 0x14c2e6807514ba 0xcc2078161053e 0x182c2ec84b9007e 0xedc3f982a7000e) (w 0x1341848307006e 0x1fd2019c021001a 0x2c3e3403f8c5a 0x14c03a80798aae))) (q (q (w 0x584006804d060e 0x104c207802109c6 0x13401f8037000e 0x861a582a0801b) (w 0xdc3ed80330019 0x1c02a8888801b 0x1e42fb4033801a 0x1fc400680e3000e)) (q (w 0x222400640338066 0xfe1058642806f 0x36c05a87db040e 0xcc01b800d01c6) (w 0x136003805d0686 0x67c08d88bf0d95 0xfd400680070826 0xb0c35688150ffa)))) (q (q (q (w 0xf8402e800d016a 0x1341768007006e 0x1fd2026c04d0fea 0x13431687db007e) (w 0x36c05a805d0686 0x81c019800d01c6 0x5a019c007006e 0x14bc00387bb0722)) (q (w 0x5e0198037094a 0x5c019855d0fe1 0xcc00380370772 0xe442238330802f) (w 0x3407180df06c2 0x2c3f880670aae 0x3440068889000e 0x59c51a4007802e))) (q (q (w 0x1e040cf800d8c5a 0x11343fe89b1095e 0x1ab413e88150dd2 0xf84063894d12b6) (w 0x11f406885bd0c5a 0x26c43c04017800e 0x5c13e82e9089a 0x256c35686e901f2)) (q (w 0x1c0638487129a 0x3442de862d07c2 0x3343b6401788fa 0x1fd200bc0170c5a) (w 0xce00b805d0146 0x1e1200bc0170fe9 0x211a01bc017100a 0x1f94063806d0a0e))))) (q (q (q (q (w 0xdc03183e10eda 0x5c2ec800704a2 0x1fac2fb856d0c6e 0x5e01987db001e) (w 0x1f3c21f88bf0fe9 0x2d406b4033802e 0x116c40b8a390f0a 0x17d432587190e46)) (q (w 0xde23c831d0bb2 0x40c2618a1d0d25 0x205c3c281a901b2 0xabc132876d0e46) (w 0x11e43f5855b006e 0x1f3c21f800f000e 0xc740198361002e 0x3fc50e403380ba))) (q (q (w 0x1f6a01bc43f001e 0x5c3e7803312da 0xcc01687e48067 0x1fca00bc0170f9e) (w 0x81c3e7803387d2 0xdbc2614017802e 0x170421f800f0206 0x1363668600807f)) (q (w 0x7fa029c11f066d 0x18e2ff8585048a 0xae44dc81cf0589 0xc5c0318603058e) (w 0x127c029840d01c2 0x1c201845f009a 0x169c319844b0066 0x1fcc1ab85bd0b56)))) (q (q (q (w 0x1f1c3f9863306ce 0x5c3e34033802e 0xfac01f88fc809b 0x1db40488170807f) (w 0x1c0bc81a90362 0x17644a0800680a7 0x18e01987850982 0x3540c2846906bd)) (q (w 0x18400487390122 0x374094802f01b2 0x130402980630eda 0xd84026844b0f0a) (w 0x22017c03300ba 0x14e07e810115c6 0x1342258ae901ba 0x132031c02f033e))) (q (q (w 0x4743b6403f807e 0x1c02b80630e72 0x12e4026844b0066 0xbe017803f0f9e) (w 0x276a00ec0dd0039 0xd842d5863708be 0x112c0d989bd00ba 0x1f6c08680170266)) (q (w 0x26c200bc04d005e 0xdcc37f403f875e 0x2a0405c867b0642 0x198202bc50704ce) (w 0xa440be897b08ea 0x7bc125887f0e72 0x162c02b81b70372 0x1b94362831b04c6)))))))) (q (q (q (q (q (q (q (w 0x1741b089950bb2 0x1db415782510aae 0x2d40038033003a 0x1440d9803b0056) (w 0x15443c284cb1356 0x1f3c2258017062e 0x1f94283804d12da 0xbc3ed85f70ada)) (q (w 0x92c39c402b81a2 0x6ec0dc81ef00fe 0x19a433e8267036e 0x1f9426582df0056) (w 0x15b402887851356 0x2d418b803b0aa2 0x743b682af002e 0x6cc2fb87cf04a2))) (q (q (w 0xcc01787db12da 0x1fd4026844b000e 0x5e026844b117e 0x1fc2015c287000d) (w 0x1d4a015c02b002e 0x3c116402f800e 0xee2e280e68067 0x69a026c00f13ed)) (q (w 0xd0c01f40578b1a 0x4542f88a98807f 0x137c00585070716 0x1a9c35d880f1502) (w 0xc74103855b07c2 0x1762ad84768017 0x2a031c1f50445 0x5c3d3406781ea)))) (q (q (q (w 0xffa036c00f0ea2 0x22203ac487063a 0x15b447e40798482 0x5fc4ac814e80f7) (w 0x20e19982a880ff 0x12043c1c50735 0x15b4043400585ba 0x7ac1128008810f)) (q (w 0x822044c05100b6 0x141c08a8a81082a 0x80c0df81f6811b 0x452018c1d90062) (w 0x1aa047c697101e 0x54409880110ca6 0xc40f84011829e 0x7ec0df808a8063))) (q (q (w 0xa1c146802e80d7 0x91411f81fa805f 0x22e1748199061a 0x7ba017c02f082d) (w 0x6ac275409383a2 0x2662278065012b 0x113c0d080211069 0x22e037808a8043)) (q (w 0x9c10f839507a9 0x49a013c071013e 0x95c1074071825e 0x136c25f869e813f) (w 0x1c3a740ab896a 0x9409c40b38f4a 0x10d41c380e30bfa 0x13c02c80088173))))) (q (q (q (q (w 0x10d40718a5e809f 0x23c1b5405987d6 0x1132047c7390aea 0x23543f940bd8c66) (w 0xa0c01587aa8187 0x134409140c7928a 0x31c00b87a88193 0x12f2063c283128a)) (q (w 0x1002066caed10aa 0x68c36b40cf91f6 0x34e316844c81a3 0x35600481050779) (w 0x1dc0bb824701d9 0x21b203bc19d010a 0x35e0c68481032e 0x366262813101c9))) (q (q (w 0x1d62042c08502dd 0x1e7a06ec7af002e 0x1d4a070c749002e 0x3963d48017802e) (w 0x39e18582a314dd 0x16ac1f88a410195 0x6bc31b850312d2 0x18dc22f84990886)) (q (w 0x34a065c7a90886 0x74411d40d38b7a 0x141c1a18ab5145a 0x1ba434d806281d7) (w 0x31a031c4b1096e 0x139406a40c7850e 0xf407181c5000a 0x31c04183eb086a)))) (q (q (q (w 0x31c3f98387015e 0x28142e080b8800b 0xa743f9403d818e 0x31c0434005800a) (w 0x1d4c00287f10107 0x29ba043c28d000b 0x15b40e2832906f2 0x21c3f840af818e)) (q (w 0xedc1e68942810f 0x7142b68939018e 0x31c00280870fe6 0x21e1608526800b) (w 0x1ea405cc28b0fe1 0x1d4c063800701ab 0xf9c23a80d881db 0x3de063832c81b3))) (q (q (w 0x161a076c4cd01d9 0xde407cc527065e 0x15b415b83cd0b52 0x3b400285ef038a) (w 0xb2c07c40fd818e 0x31c00285ef0916 0xc1c11b803081f3 0x1ea406987f48063)) (q (w 0x3b403d87ce81a7 0x3b4041875280f7 0x1022080c2890107 0x42e063809700de) (w 0x12e40c484810465 0x34c4ca876d01ea 0x40400780050fd6 0x2bc03d80830826)))))) (q (q (q (q (q (w 0x3f41e080f9012e 0x31c07681c50ada 0xc60638030800b 0x3b407e84430fb5) (w 0x16c0ef4005800a 0x1c3d0405b8012 0x2402003c0c70e96 0x12e416b8015031a)) (q (w 0x21a00ac20708f2 0x7140fb821111d2 0xb04567407b818e 0xbaa041c0c704b6) (w 0x15b43a987c712ae 0x18ea043c0ed000a 0x1d4c4b08453150e 0x13a41b0856b021e))) (q (q (w 0x2be04385ef01da 0x1db403b84af01ad 0x7cc113806b049a 0x1e1441681f700f6) (w 0x61c00180510c76 0x265402d85cf07c2 0xb411281630f9e 0x30c27481c50ada)) (q (w 0x21c07282f70bde 0x3b400787eb0ea6 0x31c00287c7015e 0x31c136809e8007) (w 0xd8414484ce805b 0xa2405e87a880b7 0x81c3e785c10fe6 0x882035c0050f8e)))) (q (q (q (w 0x96c165848b0402 0x143e380b5017e 0xa240014077818e 0x2440e0807880f7) (w 0x77c00c8785078a 0xc2416589df11ea 0x1bc12c82430062 0x17640418929054e)) (q (w 0x34c0b185cf00ee 0x43400781c50ada 0x1ac23c85ef00b6 0x1ea400287c70006) (w 0x6606380ed00f6 0x42417280390855 0xa451982490b72 0x1bc12d802d041e))) (q (q (w 0x424042402d818e 0x7341728009061a 0x31c03783dd0396 0x20c2e6802c8063) (w 0x17643e785c10062 0xcd405b87f50146 0x1ce43b6878500de 0x5e40c781890306)) (q (w 0x11e403d87a90032 0x1f1c02d87b900d6 0x3b400780050006 0x6b40e34003818e) (w 0xad41724019818e 0x66431981fd1242 0x31c107402d818e 0xe606382308063))))) (q (q (q (q (w 0x96a02dc0c703ad 0x31c04b406b818e 0x1e606380de80ef 0x95a03dc0c701d1) (w 0x31c1db4083818e 0x25e063826e810b 0x222204fc0c704e1 0x31c15440af818e)) (q (w 0x2f606382ba816f 0xb32069c0c7020d 0x31c16840d7818e 0x3a606382f881bf) (w 0xd5207cc0c70669 0x31c1b640fd818e 0x41e06383868203 0xe72086c0c70719))) (q (q (w 0x31c1e64113818e 0x45e0638162822b 0x17a08cc0c704bd 0x31c10b405f818e) (w 0x476063843a8237 0xfba08fc0c704b9 0x31c4ff4121818e 0x4ae06383aa824f)) (q (w 0x2a2096c0c708c5 0x31c1b840a9818e 0x4c606381da825f 0x36a099c0c70649) (w 0x31c07140db818e 0x8e063802281c7 0xa2037c0c700dd 0x31c0e24029818e)))) (q (q (q (w 0x3ee06380fa826b 0x70a012c0c70049 0x31c0df4137818e 0x4ee06383a68273) (w 0x26a044c0c70111 0x31c04c409b818e 0x25606380948133 0x82045c0c70115)) (q (w 0x31c0094021818e 0x2ce06380b28027 0xde202cc0c700b1 0x16a408b811502b6) (w 0x4d4002856d042a 0x1f6c04385ef0172 0x1d4c01587a90006 0xe00187da810f))) (q (q (w 0x1332063c289010d 0x21c06387a912da 0x15b408b40c78006 0x18dc1b0844d026a) (w 0x1543f887a9099e 0x1f3c14480050f8e 0xe0438003018e 0x252002c06f00b5)) (q (w 0x10e406d81ab0192 0xba40d2800c80ab 0x4dc01c400d89aa 0x564086405b80f6) (w 0x2b8a03dc123077a 0x3fc07e800902b2 0xfac0a1807b020a 0x10d405b810701c6))))))) (q (q (q (q (w 0x21e336812680f7 0x13bc368859d1649 0x144404340959452 0x203c1dd86e10002) (w 0x1b4406280bb008a 0xf3c1df80410dee 0x618e818d08f6 0x106037819914e9)) (q (w 0x1aa022c02b0ea5 0xa60148009026e 0x126a002c0770009 0x19e2035c31b0942) (w 0x290a03bc2b10556 0x120419185771336 0x2362ad808c810f 0xdf438d80770be9))) (q (q (w 0x1b44259808c80ef 0xf24374869b0dca 0x23635686b310c2 0x18ec3e78a051295) (w 0x1d4a05bc0ed0c16 0x3b43e78289007a 0x9201ec0b70f52 0x962e0843f01b6)) (q (w 0x194205dc0030fc9 0x25c08c8029004a 0x1ea407680b70f9e 0xa60818962804b) (w 0x1e1426082d90129 0x11ec04487390052 0x255c2ad818d0002 0x1ee43e3876d087e)))) (q (q (q (w 0xf405d83a10ea6 0x1fac01280ed0f9e 0x1bba014c0ed001e 0xc7423d86dd011a) (w 0x1ee43f587c70eda 0xe842f780bb0322 0xf4014800f0f9e 0x1ea401280ed016e)) (q (w 0xe8c01940258fb6 0x9e429e4029814e 0x1ba408486bd067a 0x24044eb86cf0256) (w 0xa425784d91092 0x12040c4819b0f0a 0x23f4219810b0eda 0x1fcc2ec83a107d6))) (w 0x156c3ed802b0ea6 0x1fac3f28507021e 0xa6001800f0b82 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,257522057127355562970195402769),(1,229),(2,117110941827229),(3,117653516058648),(5,3800484190580992712726),(6,1148554809278210207),(7,2040039),(8,3166854196591030182928780618606971572860387344),(9,160531650748437),(10,572010484829167681),(11,16711688216),(12,1153061705292685457),(13,7969736621752241520786),(14,123709353599129),(15,16980385985),(16,1013420427748515976),(17,120960776315013),(18,123158188253270),(19,37222440829417028666069541997725753480),(20,76171514123194873689940095),(21,1581209),(22,1139547607875707037),(23,121),(24,12617924772),(27,1121514518138265747),(28,11946721428),(29,9408875425917187055816),(31,38387195256955056484040735),(32,869291496649777309),(34,1581080),(35,14647106653327596920841),(38,9445881521099935301838),(39,9799082121),(41,7969714103204348878996),(42,123709487816857),(43,4686022491058282995759),(44,118211795853465),(45,14295646341),(46,42540427933773874762235299084995108889),(47,140752589430943),(49,4739470522095361367175363448578151929250127942),(51,3800484190580992712729),(52,126035128835749417312296977),(53,309516445619338758067617079328),(54,136896043286552),(55,12953559197),(56,972865490711134354),(57,633902378359595161836838142124),(58,20771378191899166632367094494142898196),(59,8681180832248368391040753234984989),(60,10268876933),(61,118211795460249),(63,386576056526353756644992003909695610003476),(64,31133566520768538924982345),(65,1532083),(66,16980123837),(67,309521885785522513702205759513),(68,15637618825),(69,140200685854877),(71,39381300299633720313209705232584966169),(72,109960827248721),(73,96768030212135),(76,123708548292761),(77,12617719941),(79,990910679573217433),(80,33551012250551835888664620),(81,572010484829167689),(82,9445872497404247769248),(84,1148557008502792340),(85,122416726180704993461665823),(86,3579078225696647258134),(87,10268876884),(88,1148557009912258713),(89,125351036977176),(92,2031681),(93,100),(94,16980091054),(95,85772108210197),(96,31133566511757490439618580),(97,138552692973661),(101,9187491975734926483520),(102,38387896242242555535286345),(103,257519336601517054287587475464),(104,9445881501854723203217),(105,118208171581587),(106,2031808),(107,126037453139026699012972612),(108,15385147557460805148701),(109,10537345173),(110,1144051203006005272),(111,1148555906574942356),(112,1121512861085466648),(113,14295441557),(114,16710631448),(115,76171514123193773372997785),(116,140204712886465),(117,258643845425593787427439751767098294607894),(118,248),(121,103367843513964111937658905),(123,117110941712541),(124,140750441668624),(125,140204712763585),(128,1139548161390117057),(131,120960709206169),(135,16711688264),(137,972895727750684819),(140,16979828883),(141,16980287645),(142,117110606282905),(143,75264044945690460454854788),(144,120960776315027),(147,107605171312670936087953412),(150,14161313940),(151,1013430876733325465),(152,126035128849273411945013316),(153,140750441668753),(155,1351813),(156,1417381),(157,9445854480808057307289),(163,257522056942897136030431387656),(164,1540284404982276118),(165,8265145769249046364316),(169,99135754586070623149301765),(218,1008927826794635420),(222,15938549880221713530900),(241,10268778568),(242,13134550210374361554989),(252,633901773896604295776607633568),(259,8322211925),(269,139104932864215),(273,7261414630130764430353781572075593),(281,29319919527919614054105110),(317,4685864854623413854237),(331,977398225181523992),(365,38386973855493774584840214),(373,14362312789),(374,136899466346592),(376,1144019871287484567),(377,140204444491989),(397,107599010100150317097787465),(415,3579060206902842753046),(416,257522661590296898781246423072),(419,38387232159456451411697686),(429,86871619854359),(437,99135754568056224505602065),(442,1616859343012642866),(446,224306412503116),(464,16711868617),(465,1135030266232430748),(485,136903760969752),(498,37782658542155949306093600),(558,1148554808607285441),(566,4612122917624860639254),(577,3210107310480587538436),(584,136904298897532),(585,1135012671898640540),(601,12987079838376621506589),(614,2031641),(615,589888),(624,12987079838376688607257),(636,77681785940487368946647176),(679,1148557009912176828),(719,15237479035876493942854),(722,1878068121400131634),(758,14093884498192089227295),(808,1245249),(814,3547417),(817,3547421),(823,3350821),(839,3547457),(845,3481929),(849,217709342736460),(851,12618036865013211799574),(858,3514709),(864,140204444491929),(866,3481959),(878,102762421323924269040902169),(881,3449189),(882,3481957),(884,3383655),(901,117658348609669),(1029,124826276812127629019258942),(1031,3416421),(1032,12618009843414641926169),(1034,3383639),(1039,37783433323428041827393568),(1043,3383679),(1046,87421443301508),(1070,2941271),(1072,3416405),(1083,1720444885033271361),(1094,140754200305879),(1097,136905708208329),(1113,140204713124072),(1119,140204444418241),(1134,3449175),(1142,124825649627337670324174870),(1152,38388006895683750760792096),(1153,3514711),(1157,1720513054888411198),(1161,1711437685778513980),(1169,12544240884268099321929),(1180,1572889),(1185,1139547611433074881),(1188,1121531562716471449),(1195,136904768675993),(1204,1153058410315129045),(1206,136904298913985),(1226,117661166788679),(1237,10603913239),(1238,38388006873161902521286687),(1240,13208332683068834390054),(1261,68916741670855888258367620),(1266,38387896273767753061204000),(1268,12618144956902162350105),(1297,309514329740872988338164072470),(1299,140204444549313),(1301,1139547609352544449),(1313,12544222866020157857817),(1335,136905708183753),(1336,136905708085401),(1344,13134550211474074664996),(1354,140204713124056),(1370,31133566520765789206003734),(1382,140204444491991),(1406,1720444884832075841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1040278139004d 0x68c125806f01a6 0x12cc35a8076804f 0x1db40c48a43010e) (w 0x1ce43c28057004e 0x1a5c368836b09c2 0x30c18e80cd0262 0x17642ad80290f8e)) (q (w 0x1d4c3ed87e50fd6 0xac007810f0fe6 0x3b401280030742 0x18240d6808e804f) (w 0xac3a98085014a 0xa600187e5063a 0x92c0d6804f0139 0x13b403e8739078a))) (q (q (w 0x1a5c368816906d6 0xa423480d70cca 0x60c26080f105be 0x21401681190f0a) (w 0x1fac01587530c66 0x43c3f2831d001e 0x6dc01840298006 0x11ec02e80c10b66)) (q (w 0x1f1c014876d017e 0x1d4c3ed87e50fd6 0x214015800f021e 0x250c2ab80030c66) (w 0x3b42e080271456 0x3aa012c7cf004a 0x494077803505e2 0x1ee42ab81e9017a)))) (q (q (q (w 0x252408e801b00a2 0x16e4096800914de 0x27c09080230b56 0xc00787eb0fca) (w 0x202c0f181248037 0x13bc16d86cf01de 0xb5c0c6801b08d2 0x1d4c057876d0796)) (q (w 0x1fcc08d87eb0f52 0xbac00784b90c16 0x24e4012841301aa 0x9420982eb0f8e) (w 0x39c31d813a8037 0x35430587530796 0x24e41fb801b0bde 0x1ea400a87c68037))) (q (q (w 0x28200ac0250036 0x279411982930562 0x2b4511881f1202 0x176425c81890902) (w 0x9e2dc89da8037 0xa600a84cd0089 0x11a4393890b0201 0x27a413c82331206)) (q (w 0x1db44ca8ab50312 0x2ec3f9811b0fd6 0xd8400784b90826 0x1f1c00b80f5021e) (w 0xa408780250146 0x54c241402d802a 0x203c34d85a50636 0x1435d86bf049e))))) (q (q (q (q (w 0x1db44f4834703aa 0x2654283855b156a 0x104c3f287eb0036 0x176407a83610972) (w 0x5c087800f0006 0x43c051802d0f8e 0x1f6c01280150052 0x5e0298122802b)) (q (w 0x684081811300e1 0x19bc009401b8872 0xc6c0f2807f06fa 0x4e15685071502) (w 0x9607184f9020d 0x2bf41d984c70025 0x209c37182fb10ee 0x1c4c38c868f0cc6))) (q (q (w 0x121c18e89130e3a 0xab402b80250f8e 0x1e143b6817f05b2 0x223400d80550112) (w 0x10dc2e9896d0f52 0x86c3f985d90b82 0x1f3c1d087b90ab6 0x3c3f580bb002a)) (q (w 0x1ea4328802f0fe2 0x1f3c01787f112da 0x38c00b4013802a 0x26c200bc1a1088a) (w 0x2c13e827706ea 0x107200dc3e10a0e 0xf7c4d58893132a 0x11a446e812f0b56)))) (q (q (q (w 0x132c2f689ad0e4a 0x5c3b68785055a 0x4c2098491003a 0x3b4221800f0fd6) (w 0x1a8a00bc651002a 0x1694088831b008e 0x9d432d86df01b2 0xfc0bd859f0d76)) (q (w 0x17c3c284cb01e6 0x16c1a389db016a 0x16ac2d685d90eda 0x25a43f980cb01ea) (w 0x7c1b0855b0686 0x1ea426780e50c6e 0x4c00a8443002e 0x3b400787eb0a0e))) (q (q (w 0x1e1200bc0030176 0x1943b6802104f6 0x5c3e380130132 0x6c3dc4015802a) (w 0x3b400787eb002a 0x1f1c10385d90176 0x563288013002e 0x54267806701c9)) (q (w 0x3c3f580170f8e 0x4e05d801301da 0xc08e809b004d 0x41c01d84aa802b) (w 0x5e14b805900f6 0x51a00dc85d0445 0x112c092401d8ab6 0x8600987f4803f)))))) (q (q (q (q (q (w 0x13200fc0e3003d 0x18142a781b50296 0x1f1a012c6250bc6 0x1f3a013c0b9003e) (w 0x1b042e4800f002e 0x112c54a85bd14de 0x188c1d18596802f 0x8e06f84930046)) (q (w 0x11b4035801b0d4d 0x47c1ef87b9067e 0x141c20980ef0e16 0x8a00dc0030026) (w 0x654416816b02da 0x6c05d402381c6 0x1f6c0bc89490aae 0x1b042258a950046))) (q (q (w 0x1fac17b800f0b7a 0x2a5409487f3002e 0x38c2258a6f002a 0x2e401085bd001e) (w 0x5e01387c7002b 0x5605c8015003d 0x6e2de8a710f71 0x1e1200fc0b90042)) (q (w 0x1ce4331819d0022 0x3041568075037a 0x1db41f280010682 0x5e405c82ed0186) (w 0x155c00f8013063a 0x2d406d80bb12ae 0x843e780b10fe6 0x1c409287eb0172)))) (q (q (q (w 0x3c3e7843f006e 0x2e401085bd14e2 0x202000c027002a 0x1ab4359855b00c6) (w 0x1ee449187eb132a 0x81c1f084790176 0x9c00084130fb6 0x16f453886c1001e)) (q (w 0x600980b90042 0xbec11e80930501 0xb54098868d0d02 0x1f941768785063a) (w 0x1ee400180130172 0xa9c01c8179049e 0x1e404d81370252 0x40c2ab87f30012))) (q (q (w 0x2c421f8037020a 0x842de8a7112ae 0x5c00080ef0172 0x4600d80b88013) (w 0xc3f2800b0fd5 0x5c00487cf0022 0x84007800101de 0x743f540018172)) (q (w 0x11e43dc80030fca 0x1f6c3f980910f8e 0x255c4a488b30f9e 0x402180610112) (w 0x16f400786c114e2 0xa243a980b90042 0x2b3403387ce8003 0x3c01087eb0fb6))))) (q (q (q (q (w 0x426740098176 0x5600087a88023 0x3dc2d9813900e5 0x88a00bc00500de) (w 0x1b3c18d84ed078e 0x205440780d90d8a 0x12ec40886bb0d7e 0x167c1d982228037)) (q (w 0xd0c2ad86e911da 0x1a5c1b5401d8026 0x49c055866c803f 0x541b0810e8047) (w 0x1014054402781da 0x5407688bf01d2 0x20c00b40298006 0x5431685bd000a))) (q (q (w 0x52400e400581da 0x1a5c34a8069102a 0x1ce4048804b06d2 0x6c3c2401781ea) (w 0x62424080170266 0xa43f980050eda 0x141c22e87cf132a 0x1f1c3a987eb0fb6)) (q (w 0xac007810f0176 0x289c2ab862d004e 0x4c00a80ed0042 0x940ab81f8800b) (w 0x178c07d80e90152 0x54010862d010a 0x33a00bc00301da 0x3e405f80910096)))) (q (q (q (w 0x155c316808b01a2 0x9c45f8457144e 0x5c061802b0ea6 0x43c18e83f70fb6) (w 0x1407680bb002a 0x7c39c401b8042 0x18b4037801901ae 0xac3a98a270aae)) (q (w 0xfdc3ed80170186 0x2ec00a810f063a 0x66010800501da 0x1b4408880490045) (w 0x1acc430865d0dca 0x1db405f86dd0d6e 0x1e140c180f10032 0x30c18e85070036))) (q (q (w 0x2ec3a987eb0fb6 0x155c015800f021e 0x5c00a80ed144e 0x16010800507ee) (w 0xbcc1ad800b01c1 0x2cc003806d001a 0x25b4015800101ba 0x440768015000a)) (q (w 0x1f1a000c0130006 0x8400280ed05e6 0x1427480088007 0xc000801101da) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h56 h58 h59 h64 h91 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u27 := (R (R (R Z4061 u56 56) u91 91) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2722820 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1066 85),(R (R Z2143 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨Z308,(R (R u27 Z1367 27) u59 59),Z2345,Z3574⟩,⟨Z543,Z1641,Z2485,Z3835⟩,⟨Z781,(R u101 Z1891 101),Z2797,Z3973⟩⟩,⟨⟨(R u65 Z68 65),Z1129,Z2203,Z3262⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),Z2373,Z3663⟩,⟨(R Z612 u92 92),Z1728,Z2583,Z3881⟩,⟨Z810,(R u101 Z1940 101),(R u57 Z2927 57),Z4069⟩⟩,⟨⟨Z139,(R u84 Z1214 84),Z2260,Z3321⟩,⟨Z474,Z1538,Z2392,Z3722⟩,⟨(R Z668 u69 69),Z1771,Z2627,Z3919⟩,⟨(R u84 Z922 84),(R u101 Z1997 101),(R u121 Z3028 121),Z4115⟩⟩,⟨⟨(R u84 Z184 84),Z1296,(R u101 Z2311 101),Z3451⟩,⟨Z500,Z1582,Z2429,Z3776⟩,⟨Z723,Z1818,Z2675,Z3949⟩,⟨(R u84 Z1016 84),(R u57 Z2067 57),(R u57 Z3118 57),Z4140⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1083 21),(R Z2164 u122 122),(R Z3210 u122 122)⟩,⟨Z334,(R u28 (R u27 Z1400 27) 28),Z2349,Z3598⟩,⟨Z556,Z1648,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3860⟩,⟨Z790,(R u37 Z1911 37),Z2806,Z3979⟩⟩,⟨⟨Z87,(R u85 Z1157 85),Z2219,Z3294⟩,⟨(R u65 Z437 65),Z1507,Z2378,Z3670⟩,⟨(R Z617 u92 92),Z1752,(R Z2591 u122 122),Z3886⟩,⟨Z815,(R u37 Z1959 37),(R u121 Z2936 121),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z156,Z1222,Z2264,Z3328⟩,⟨Z479,Z1542,Z2399,Z3739⟩,⟨Z678,Z1785,Z2639,Z3929⟩,⟨Z926,Z2022,Z3052,Z4121⟩⟩,⟨⟨Z262,Z1319,Z2329,Z3464⟩,⟨Z505,Z1589,Z2435,Z3784⟩,⟨Z749,(R Z1843 u44 44),(R u84 Z2683 84),Z3953⟩,⟨(R u84 Z1028 84),(R u57 Z2080 57),(R u121 Z3143 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u85 Z1104 85),(R Z2169 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z349 u69 69),Z1447,Z2362,Z3620⟩,⟨(R Z587 u44 44),(R Z1655 u92 92),Z2548,Z3868⟩,⟨Z796,(R u101 Z1932 101),(R (R Z2830 u53 53) u56 56),Z4041⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),Z2250,Z3302⟩,⟨(R u65 Z450 65),Z1520,Z2383,Z3710⟩,⟨Z622,Z1756,Z2598,Z3901⟩,⟨Z820,(R u37 Z1970 37),(R u121 Z2940 121),Z4103⟩⟩,⟨⟨(R u84 Z175 84),(R u57 (R u27 Z1239 27) 57),Z2268,Z3341⟩,⟨Z489,Z1550,Z2411,Z3759⟩,⟨Z697,Z1799,Z2644,Z3933⟩,⟨Z936,Z2042,(R (R Z3101 u92 92) u122 122),Z4130⟩⟩,⟨⟨Z287,(R (R Z1338 u92 92) u122 122),Z2335,Z3506⟩,⟨(R u27 Z518 27),(R Z1602 u91 91),(R Z2459 u64 64),Z3791⟩,⟨Z772,Z1859,(R u84 Z2693 84),Z3959⟩,⟨(R (R u84 Z1037 84) u92 92),(R u121 Z2102 121),Z3166,(R (R Z4162 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1110 85),(R (R Z2194 u44 44) u59 59),Z3258⟩,⟨Z401,(R u85 Z1482 85),Z2368,Z3654⟩,⟨Z602,Z1723,(R Z2566 u58 58),Z3876⟩,⟨Z806,(R u101 Z1936 101),(R (R Z2856 u117 117) u120 120),Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),Z2256,(R Z3311 u120 120)⟩,⟨Z465,Z1530,Z2388,Z3716⟩,⟨Z656,(R Z1762 u97 97),(R Z2615 u59 59),(R (R Z3914 u56 56) u120 120)⟩,⟨Z901,(R u101 Z1987 101),(R u121 Z2944 121),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1271 121),(R u37 Z2278 37),Z3415⟩,⟨Z496,Z1563,Z2421,Z3769⟩,⟨Z713,Z1811,Z2649,Z3939⟩,⟨(R u84 Z968 84),(R Z2061 u120 120),(R u57 Z3106 57),Z4134⟩⟩,⟨⟨(R Z297 u69 69),(R u28 (R u27 Z1346 27) 28),Z2341,Z3525⟩,⟨(R u27 Z531 27),(R u28 Z1618 28),Z2477,Z3824⟩,⟨Z777,Z1869,Z2771,Z3969⟩,⟨(R u21 Z1044 21),(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2154,(R Z3206 u122 122)⟩,⟨Z309,(R u28 (R u27 Z1395 27) 28),Z2346,Z3577⟩,⟨Z545,Z1642,Z2487,Z3854⟩,⟨Z784,(R u101 Z1895 101),(R (R Z2801 u117 117) u120 120),Z3974⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),Z2214,Z3263⟩,⟨(R u1 Z411 1),(R u85 Z1493 85),Z2374,Z3665⟩,⟨(R Z614 u92 92),Z1729,Z2586,Z3882⟩,⟨Z811,(R u101 Z1941 101),(R u57 Z2928 57),Z4070⟩⟩,⟨⟨Z141,Z1216,Z2261,Z3322⟩,⟨Z475,Z1539,Z2394,Z3724⟩,⟨(R Z669 u69 69),Z1773,Z2630,Z3923⟩,⟨(R u84 Z923 84),(R u101 Z2000 101),(R u121 Z3036 121),Z4116⟩⟩,⟨⟨(R u84 Z186 84),(R u28 Z1300 28),(R u101 Z2317 101),Z3458⟩,⟨Z501,Z1583,Z2430,Z3778⟩,⟨Z724,Z1824,(R u84 Z2677 84),Z3950⟩,⟨(R u84 Z1018 84),(R u57 Z2070 57),(R u121 Z3132 121),Z4141⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1085 21),(R Z2166 u122 122),Z3211⟩,⟨Z343,(R u28 (R u27 Z1401 27) 28),Z2356,Z3613⟩,⟨(R Z564 u91 91),Z1652,(R u121 Z2516 121),Z3861⟩,⟨Z792,(R u37 Z1913 37),Z2823,Z3980⟩⟩,⟨⟨Z88,(R u85 Z1158 85),Z2220,Z3296⟩,⟨(R u65 Z443 65),Z1510,Z2379,Z3672⟩,⟨Z618,Z1753,(R Z2592 u122 122),Z3895⟩,⟨Z816,(R u37 Z1960 37),(R u121 Z2937 121),Z4076⟩⟩,⟨⟨Z159,(R u84 Z1225 84),Z2265,Z3331⟩,⟨Z480,Z1543,Z2401,Z3752⟩,⟨Z683,(R Z1788 u33 33),Z2641,Z3930⟩,⟨Z927,Z2024,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4122⟩⟩,⟨⟨(R Z270 u5 5),Z1331,Z2330,Z3467⟩,⟨Z506,Z1595,(R (R Z2456 u44 44) u64 64),Z3786⟩,⟨Z756,(R Z1844 u44 44),Z2687,Z3954⟩,⟨(R u84 Z1031 84),(R u121 Z2093 121),(R u121 Z3144 121),(R (R Z4150 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1106 85),Z2170,(R (R Z3236 u59 59) u64 64)⟩,⟨Z353,(R u21 Z1449 21),Z2365,Z3645⟩,⟨Z592,(R Z1657 u92 92),(R Z2562 u58 58),Z3873⟩,⟨Z797,(R u101 Z1933 101),Z2850,Z4042⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),Z2252,Z3303⟩,⟨Z455,Z1521,Z2385,Z3712⟩,⟨(R Z644 u5 5),Z1758,Z2600,Z3906⟩,⟨Z822,(R u37 Z1972 37),(R u121 Z2941 121),Z4105⟩⟩,⟨⟨Z176,(R u57 Z1245 57),Z2269,Z3372⟩,⟨Z491,Z1553,Z2413,Z3760⟩,⟨Z698,Z1800,Z2645,(R (R Z3936 u56 56) u120 120)⟩,⟨(R u27 Z954 27),Z2048,(R (R Z3102 u92 92) u122 122),Z4131⟩⟩,⟨⟨Z288,(R (R Z1340 u92 92) u122 122),Z2336,Z3517⟩,⟨Z519,(R Z1604 u91 91),(R (R Z2460 u44 44) u64 64),Z3810⟩,⟨Z773,Z1866,(R Z2694 u120 120),Z3960⟩,⟨(R (R u84 Z1039 84) u92 92),(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64),(R (R Z4163 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3259⟩,⟨Z403,(R u85 Z1484 85),Z2369,Z3656⟩,⟨Z604,Z1724,(R Z2567 u58 58),Z3878⟩,⟨Z807,(R u101 Z1937 101),(R u57 Z2923 57),Z4049⟩⟩,⟨⟨(R u65 Z128 65),Z1180,Z2257,(R Z3314 u120 120)⟩,⟨Z466,Z1532,Z2389,Z3718⟩,⟨Z657,(R Z1763 u97 97),(R Z2616 u59 59),Z3915⟩,⟨Z903,(R u101 Z1988 101),(R (R u121 Z2945 121) u122 122),Z4111⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1282 u81 81) u91 91),(R u37 Z2296 37),Z3432⟩,⟨Z497,(R u27 Z1566 27),Z2424,Z3773⟩,⟨Z718,(R Z1813 u97 97),Z2650,Z3940⟩,⟨(R u84 Z969 84),(R Z2062 u120 120),(R u57 Z3111 57),(R (R Z4137 u56 56) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R u28 (R u27 Z1347 27) 28),Z2342,Z3563⟩,⟨(R u27 Z532 27),(R Z1630 u64 64),Z2481,Z3825⟩,⟨Z778,Z1870,(R (R Z2776 u53 53) u56 56),Z3970⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2140 u44 44) u58 58),Z3199,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),Z2156,(R Z3207 u122 122)⟩,⟨Z331,(R u28 (R u27 Z1397 27) 28),Z2347,Z3578⟩,⟨Z547,Z1646,Z2488,Z3858⟩,⟨Z786,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2802 u117 117) u120 120),(R (R Z3977 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1144 21),Z2217,Z3291⟩,⟨Z429,Z1496,Z2375,Z3666⟩,⟨(R Z615 u92 92),Z1749,(R Z2588 u122 122),Z3883⟩,⟨Z813,Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4071⟩⟩,⟨⟨Z148,(R u84 Z1219 84),Z2262,Z3325⟩,⟨Z477,Z1540,Z2395,Z3733⟩,⟨Z671,Z1774,Z2632,Z3925⟩,⟨(R u84 Z924 84),Z2011,(R u121 Z3037 121),Z4117⟩⟩,⟨⟨(R u84 Z187 84),Z1305,(R u101 Z2322 101),Z3462⟩,⟨Z502,Z1587,Z2432,Z3780⟩,⟨Z727,(R Z1839 u44 44),Z2681,Z3951⟩,⟨(R u84 Z1019 84),(R u57 Z2074 57),(R u121 Z3137 121),(R (R Z4144 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1086 21),(R Z2167 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨Z344,(R u28 (R u27 Z1404 27) 28),Z2358,Z3615⟩,⟨Z565,(R Z1653 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3863⟩,⟨Z793,(R u37 Z1915 37),Z2824,Z4035⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2221,Z3297⟩,⟨(R u65 Z446 65),Z1516,Z2381,Z3707⟩,⟨Z619,Z1754,(R Z2593 u122 122),Z3896⟩,⟨Z817,(R u37 Z1961 37),(R u121 Z2938 121),Z4077⟩⟩,⟨⟨Z172,(R Z1232 u120 120),Z2266,Z3333⟩,⟨Z486,Z1544,Z2406,Z3756⟩,⟨Z693,Z1796,Z2642,Z3931⟩,⟨Z929,Z2026,Z3095,Z4123⟩⟩,⟨⟨Z284,(R (R Z1336 u92 92) u122 122),Z2332,Z3495⟩,⟨Z510,Z1599,(R Z2457 u44 44),Z3787⟩,⟨Z757,Z1853,(R u84 Z2688 84),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u84 Z1034 84),(R u121 Z2096 121),(R Z3155 u117 117),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨Z399,(R u21 Z1467 21),Z2366,Z3652⟩,⟨Z598,(R Z1658 u92 92),(R Z2563 u58 58),Z3874⟩,⟨Z804,(R u101 Z1934 101),Z2852,Z4043⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1169 85),Z2253,Z3306⟩,⟨Z459,Z1527,Z2386,Z3713⟩,⟨Z645,(R Z1760 u97 97),Z2606,Z3909⟩,⟨Z823,(R u101 Z1985 101),(R u121 Z2942 121),Z4106⟩⟩,⟨⟨(R u84 Z177 84),(R u57 (R u27 Z1251 27) 57),Z2270,Z3410⟩,⟨Z492,(R u27 Z1559 27),Z2418,Z3762⟩,⟨Z705,Z1801,Z2646,Z3937⟩,⟨(R u27 Z956 27),(R Z2058 u120 120),(R (R Z3104 u92 92) u122 122),Z4132⟩⟩,⟨⟨(R Z294 u69 69),(R u28 (R u27 Z1343 27) 28),Z2339,Z3521⟩,⟨(R u27 Z522 27),(R Z1605 u91 91),(R (R Z2461 u44 44) u64 64),Z3820⟩,⟨Z774,Z1867,Z2753,Z3964⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2112 u97 97),(R (R Z3181 u58 58) u64 64),(R (R Z4164 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R Z2196 u59 59),Z3260⟩,⟨Z404,(R u85 Z1487 85),Z2371,Z3658⟩,⟨Z606,Z1726,Z2579,Z3879⟩,⟨Z808,(R u101 Z1938 101),(R u57 Z2924 57),Z4067⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2258,Z3317⟩,⟨Z469,Z1533,Z2390,Z3719⟩,⟨(R Z665 u69 69),Z1765,(R Z2618 u59 59),Z3917⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1995 101),(R u121 Z3026 121),Z4112⟩⟩,⟨⟨Z182,Z1288,Z2299,Z3439⟩,⟨Z498,(R u27 Z1571 27),Z2427,Z3774⟩,⟨Z719,(R Z1814 u97 97),Z2655,Z3944⟩,⟨(R u84 Z972 84),(R Z2063 u120 120),(R u57 Z3112 57),Z4138⟩⟩,⟨⟨Z300,(R u28 (R u27 Z1349 27) 28),Z2343,Z3568⟩,⟨Z539,Z1635,Z2482,Z3830⟩,⟨Z779,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2777 u53 53) u56 56),Z3971⟩,⟨(R u85 Z1060 85),(R (R Z2141 u44 44) u58 58),Z3200,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),Z2158,(R Z3209 u122 122)⟩,⟨Z332,(R u28 (R u27 Z1398 27) 28),Z2348,Z3579⟩,⟨Z551,Z1647,(R u57 Z2490 57),Z3859⟩,⟨Z787,(R u37 Z1908 37),(R (R Z2803 u117 117) u120 120),Z3978⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2218,Z3293⟩,⟨(R u65 Z434 65),Z1500,Z2377,Z3668⟩,⟨(R Z616 u92 92),Z1750,(R Z2589 u122 122),Z3885⟩,⟨Z814,Z1958,(R u121 Z2935 121),Z4072⟩⟩,⟨⟨Z150,(R u84 Z1220 84),Z2263,Z3327⟩,⟨Z478,Z1541,Z2398,Z3735⟩,⟨Z677,Z1782,Z2636,Z3928⟩,⟨(R u84 Z925 84),Z2016,(R u121 Z3039 121),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨Z258,(R Z1313 u58 58),Z2325,Z3463⟩,⟨Z504,Z1588,Z2434,Z3782⟩,⟨Z747,(R Z1842 u44 44),(R u84 Z2682 84),Z3952⟩,⟨(R u84 Z1027 84),(R u57 Z2076 57),(R u121 Z3138 121),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1103 85),(R Z2168 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨Z346,(R u28 Z1406 28),Z2361,Z3619⟩,⟨(R u28 Z577 28),(R Z1654 u92 92),Z2541,Z3866⟩,⟨Z795,Z1931,(R (R Z2829 u53 53) u56 56),Z4038⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),Z2222,Z3300⟩,⟨(R u65 Z449 65),Z1519,Z2382,Z3708⟩,⟨Z621,Z1755,Z2594,Z3897⟩,⟨Z819,(R u37 Z1969 37),(R u121 Z2939 121),Z4078⟩⟩,⟨⟨(R u84 Z173 84),Z1235,Z2267,Z3339⟩,⟨Z488,Z1545,Z2409,Z3758⟩,⟨Z694,Z1798,Z2643,Z3932⟩,⟨(R Z934 u81 81),Z2029,(R (R Z3100 u92 92) u122 122),(R (R Z4129 u56 56) u120 120)⟩⟩,⟨⟨Z285,(R (R Z1337 u92 92) u122 122),Z2333,Z3496⟩,⟨Z512,(R Z1600 u91 91),(R (R Z2458 u44 44) u64 64),Z3789⟩,⟨Z771,Z1854,(R u84 Z2689 84),Z3958⟩,⟨(R (R u84 Z1036 84) u92 92),(R u121 Z2100 121),Z3158,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3247⟩,⟨Z400,(R u85 Z1475 85),Z2367,Z3653⟩,⟨Z600,Z1712,(R Z2565 u58 58),Z3875⟩,⟨Z805,(R u101 Z1935 101),(R (R Z2855 u117 117) u120 120),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),Z2255,Z3309⟩,⟨Z463,Z1529,Z2387,Z3715⟩,⟨Z647,(R Z1761 u97 97),Z2607,Z3911⟩,⟨Z883,(R u101 Z1986 101),(R u121 Z2943 121),Z4107⟩⟩,⟨⟨Z178,(R u121 Z1268 121),Z2271,Z3412⟩,⟨Z495,(R u27 Z1560 27),Z2420,Z3763⟩,⟨Z710,Z1808,Z2647,Z3938⟩,⟨(R (R Z959 u17 17) u20 20),(R Z2060 u120 120),Z3105,Z4133⟩⟩,⟨⟨(R Z296 u69 69),(R u28 (R u27 Z1344 27) 28),Z2340,Z3524⟩,⟨(R u27 Z528 27),Z1606,Z2468,Z3823⟩,⟨Z775,Z1868,Z2770,Z3966⟩,⟨(R (R u84 Z1041 84) u92 92),Z2117,(R Z3183 u58 58),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1128,Z2198,Z3261⟩,⟨Z405,(R u85 Z1488 85),Z2372,Z3661⟩,⟨Z609,Z1727,Z2580,Z3880⟩,⟨Z809,(R u101 Z1939 101),(R u57 Z2926 57),Z4068⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1213 84),Z2259,Z3318⟩,⟨Z472,Z1537,Z2391,Z3721⟩,⟨(R Z666 u69 69),Z1770,Z2621,Z3918⟩,⟨(R u84 Z920 84),(R u101 Z1996 101),(R u121 Z3027 121),Z4113⟩⟩,⟨⟨(R u84 Z183 84),Z1294,(R u101 Z2304 101),Z3446⟩,⟨Z499,(R u27 Z1572 27),Z2428,Z3775⟩,⟨Z720,(R Z1817 u97 97),Z2661,Z3946⟩,⟨(R (R Z988 u81 81) u91 91),Z2064,(R u57 Z3117 57),Z4139⟩⟩,⟨⟨Z305,(R u27 Z1353 27),Z2344,Z3570⟩,⟨Z542,Z1636,Z2484,Z3833⟩,⟨Z780,(R u101 Z1889 101),Z2796,Z3972⟩,⟨(R u85 Z1062 85),(R Z2142 u58 58),Z3204,(R u85 Z1062 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
