import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 319523) (lf 15435915366) (lf 319523) (lf 319523)) (lf 127007083520135) (lf 66527500755045)) (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 11879686309) (lf 100949364644900102929432590) (lf 69826438291535)) (node (node (lf 86321931657349) (lf 15301640227) (lf 86321931657349) (lf 86321931657349)) (lf 417815) (lf 122610110881943) (lf 1720444884832075870)) (node (node (lf 86322065875085) (lf 14228676692) (lf 86322065875085) (lf 86322065875085)) (lf 140200686117051) (lf 105785658228184424664121374) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 139654083887216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135754491495030974873608) (lf 136904835915945)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 62127843418185) (lf 1974385)) (node (node (lf 47830836371463) (lf 12080971828) (lf 47830836371463) (lf 47830836371463)) (lf 8120705049) (lf 136903762043081) (lf 141304358969537)) (node (node (lf 122606352326811) (lf 16912449603) (lf 122606352326811) (lf 122606352326811)) (lf 141300197728433) (lf 140202699514015) (lf 3408201))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 128104447402121) (lf 12175328519692063703106) (lf 1925227)) (node (node (lf 26940249612297) (lf 10603749406) (lf 26940249612297) (lf 26940249612297)) (lf 62126769446957) (lf 132506252353741) (lf 811059)) (node (node (lf 2214797333) (lf 105565196386356) (lf 2214797333) (lf 2214797333)) (lf 33538661785629) (lf 778331) (lf 9482770506747171569856)) (node (node (lf 35736342749201) (lf 123159530176596) (lf 35736342749201) (lf 35736342749201)) (lf 46734412161093) (lf 9445746397715736690848) (lf 3473749))) (node (node (node (lf 13356032135) (lf 138548129792016) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 14027432133) (lf 110016824868412175078228012)) (node (node (lf 46731190509587) (lf 12080021539) (lf 46731190509587) (lf 46731190509587)) (lf 7084346957107568115856) (lf 5839151123) (lf 17249018089)) (node (node (lf 32437673631771) (lf 13087801408) (lf 32437673631771) (lf 32437673631771)) (lf 103915996946589) (lf 8389238813) (lf 3408153)) (node (node (lf 106113677910169) (lf 139652339056726) (lf 106113677910169) (lf 106113677910169)) (lf 8412670170696942895236) (lf 61029808365607) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 138553901154406) (lf 1368227) (lf 1368227)) (lf 127008023044231) (lf 66527500755017)) (node (node (lf 110512261177481) (lf 136349643374616) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 14027448463) (lf 110621361578709332567638062)) (node (node (lf 117108257235077) (lf 876579) (lf 117108257235077) (lf 117108257235077)) (lf 4228276247) (lf 999917878962077846) (lf 14093884496544365527102)) (node (node (lf 720662262378037388) (lf 15033983072) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200551866527) (lf 123710025162959) (lf 3473723))) (node (node (node (lf 78582687194285503361908741) (lf 3539321) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6912598055) (lf 114912455614661) (lf 132506789388457)) (node (node (lf 25840603766799) (lf 126454307012636) (lf 25840603766799) (lf 25840603766799)) (lf 11879702671) (lf 62127843385361) (lf 13577312604388730732592)) (node (node (lf 118207768879251) (lf 13423149128) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124558541550665754) (lf 136904298930389) (lf 141304224751857)) (node (node (lf 7010483411371519295630) (lf 116561655005256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1153027620231151776) (lf 9371950412022486253726) (lf 3539273))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 1925325) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 117658348077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 123709085524113) (lf 2040037)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 95507501207548606221221916) (lf 8389402715) (lf 3227907)) (node (node (lf 35736342732817) (lf 15772319828) (lf 35736342732817) (lf 35736342732817)) (lf 55530236715013) (lf 1876069) (lf 3424599))) (node (node (node (lf 40133852209159) (lf 10200834072) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 13758931085) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 548899) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 5704818709) (lf 8523849851)) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401632412) (lf 53332690001999) (lf 3522847)) (node (node (lf 88521223381137) (lf 15772418144) (lf 88521223381137) (lf 88521223381137)) (lf 56630151028807) (lf 13208337187768711561254) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 16643981419) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1646665) (lf 66528037642313)) (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 16040845519) (lf 140203907735759)) (node (node (lf 7822122132367603810436) (lf 16107044899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 434201) (lf 122060220711062) (lf 1153061708313116862)) (node (node (lf 1302559) (lf 15436636262) (lf 1302559) (lf 1302559)) (lf 1581121) (lf 123710025097375) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 96217938927759) (lf 136349911810076) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 118208171532435) (lf 15302197348) (lf 118208171532435) (lf 118208171532435)) (lf 104466222637210) (lf 136903762026649) (lf 141304224686273)) (node (node (lf 8191210140627843072142) (lf 126457259802696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1597507) (lf 6510223393) (lf 3260747))) (node (node (node (lf 10134560903) (lf 105562780467216) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 1794243) (lf 68727060930661)) (node (node (lf 82814444134824463330082835) (lf 10604077086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390276241) (lf 8855378520966094717072) (lf 2072789)) (node (node (lf 720660063086346376) (lf 126455917625396) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916399665309) (lf 6510256205) (lf 3350935)) (node (node (lf 53330676293657) (lf 139652204838996) (lf 53330676293657) (lf 53330676293657)) (lf 97926681115943859833552900) (lf 13134568226422339960868) (lf 3277149))) (node (node (node (lf 84122371432583) (lf 105563317338136) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 46732801122309) (lf 13422362659) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 1761367) (lf 8523833403)) (node (node (lf 837756402579759250) (lf 15772155968) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523358271) (lf 69825498701855) (lf 3326247)) (node (node (lf 123708011454621) (lf 139653010145376) (lf 123708011454621) (lf 123708011454621)) (lf 56630687883271) (lf 131407143297191) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 17046683755) (lf 125906229469349) (lf 125906229469349)) (lf 57729796874309) (lf 136905372803303)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1712209) (lf 140203773255855)) (node (node (lf 47830836387863) (lf 16912449571) (lf 47830836387863) (lf 47830836387863)) (lf 991257) (lf 119311441764505) (lf 141304359002337)) (node (node (lf 86441664369572614550765582) (lf 16107044931) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691421873) (lf 140202699612319) (lf 3162439))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 7969930299079227113608) (lf 9150666052579048063176)) (node (node (lf 113811198828687) (lf 10940039198) (lf 113811198828687) (lf 113811198828687)) (lf 8781505959783715618958) (lf 123709085573265) (lf 1007715)) (node (node (lf 963853893275631750) (lf 16107503728) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860061) (lf 136903761928345) (lf 141303956119745)) (node (node (lf 18144022470673) (lf 136352864600136) (lf 18144022470673) (lf 18144022470673)) (lf 811075) (lf 1153045214564909264) (lf 3178833))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (lf 385059) (lf 5436448837) (lf 68727060930605)) (node (node (lf 84672462880915) (lf 138549069316126) (lf 84672462880915) (lf 84672462880915)) (lf 106114751733905) (lf 5839167571) (lf 1745077)) (node (node (lf 972865490711134344) (lf 136351522422836) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472885) (lf 8389402653) (lf 3457287)) (node (node (lf 88521357631633) (lf 15772336214) (lf 88521357631633) (lf 88521357631633)) (lf 125907571875973) (lf 57731273482279) (lf 3408225))) (node (node (node (lf 110512261111943) (lf 116558433779736) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 7449731143) (lf 62129856897103)) (node (node (lf 99516071190675) (lf 14362001443) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 1540278906820018198) (lf 1711436586065690684)) (node (node (lf 981886983952621714) (lf 139650862661696) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705567) (lf 52232641437727) (lf 3326251)) (node (node (lf 123708011454609) (lf 131956697071716) (lf 123708011454609) (lf 123708011454609)) (lf 118211393167559) (lf 127558852591782) (lf 3457383))))) (node (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 417827) (lf 15772467302) (lf 417827) (lf 417827)) (lf 127008023109831) (lf 57731273498697)) (node (node (lf 110512261111941) (lf 10201423896) (lf 110512261111941) (lf 110512261111941)) (lf 12685025453) (lf 14027448519) (lf 69826438291503)) (node (node (lf 99516339658901) (lf 15302156388) (lf 99516339658901) (lf 99516339658901)) (lf 516135) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 103914386186389) (lf 14362001475) (lf 103914386186389) (lf 103914386186389)) (lf 106115691307167) (lf 123710025195735) (lf 3473719))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 138555109113976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12101532526851584983048) (lf 128108608430249)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449600047) (lf 62128917192781) (lf 13577312605488510992464)) (node (node (lf 5838725143) (lf 12886278208) (lf 5838725143) (lf 5838725143)) (lf 1531963) (lf 119311441666201) (lf 141304358904033)) (node (node (lf 87421577519247) (lf 16913031292) (lf 87421577519247) (lf 87421577519247)) (lf 141300197630113) (lf 9371954918371161194702) (lf 3424585))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (lf 97318121808009) (lf 1695949) (lf 893035)) (node (node (lf 97316511015049) (lf 13087522846) (lf 97316511015049) (lf 97316511015049)) (lf 62126769446929) (lf 123709085556881) (lf 679987)) (node (node (lf 10330320810210796666888) (lf 12080144436) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570810925) (lf 14967070875) (lf 9482761497348356702400)) (node (node (lf 53328528793617) (lf 125358553464916) (lf 53328528793617) (lf 53328528793617)) (lf 55530505183301) (lf 1153045214162190496) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 139647641436176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 15906513101) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 12080930868) (lf 46732801122323) (lf 46732801122323)) (lf 8855234388183685070992) (lf 1744981) (lf 17249018073)) (node (node (lf 50029859676187) (lf 109964048269376) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971869) (lf 12839492371139302883356) (lf 3326235)) (node (node (lf 123705863954585) (lf 125359358771296) (lf 123705863954585) (lf 123705863954585)) (lf 8412670172895966150788) (lf 56631493189671) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 66528037642341)) (node (node (lf 110512261243017) (lf 138548666662936) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 14966972615) (lf 110621361574202983892762670)) (node (node (lf 117110136316053) (lf 1925155) (lf 117110136316053) (lf 117110136316053)) (lf 4228177943) (lf 122060287959190) (lf 140754603065566)) (node (node (lf 846764701413228692) (lf 15301640259) (lf 846764701413228692) (lf 846764701413228692)) (lf 140200551768223) (lf 140202833862871) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 6912532487) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 43432789811215) (lf 10469859356) (lf 43432789811215) (lf 43432789811215)) (lf 16040468655) (lf 62128917192721) (lf 132507192074417)) (node (node (lf 87421443301511) (lf 14228455508) (lf 87421443301511) (lf 87421443301511)) (lf 12819341499) (lf 123709622493337) (lf 141304224751841)) (node (node (lf 8191075032088930599054) (lf 117661166649416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9445602264933595480224) (lf 1843297) (lf 3162443))) (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 1695939) (lf 1941739)) (node (node (lf 7674638256168252850312) (lf 123155906297886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 132505178546321) (lf 2040021)) (node (node (lf 88520954929289) (lf 117659824472116) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187765) (lf 8389353557) (lf 3252619)) (node (node (lf 53328528777233) (lf 131955623329876) (lf 53328528777233) (lf 53328528777233)) (lf 55531042086981) (lf 13134568226422340206660) (lf 3473751))) (node (node (node (lf 40133315338245) (lf 10939990040) (lf 40133315338245) (lf 40133315338245)) (lf 1532067) (lf 15906480269) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 1597475) (lf 29139004465157) (lf 29139004465157)) (lf 483379) (lf 1531270608053633044) (lf 8389615707)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (lf 9298010295745849426076) (lf 69825498701911) (lf 3326241)) (node (node (lf 106113677893785) (lf 131956428636256) (lf 106113677893785) (lf 106113677893785)) (lf 56630687899719) (lf 13208364209916567142438) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 16644923512) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 14966972559) (lf 140203907735727)) (node (node (lf 7822230220957683957892) (lf 16107462768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 991285) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 86440483642843358226989070) (lf 1925187) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 35738356260913) (lf 140202833862815) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 114912455598217) (lf 136905372803241)) (node (node (lf 113810124972175) (lf 138548935098396) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 118208171532423) (lf 15436415078) (lf 118208171532423) (lf 118208171532423)) (lf 1548349) (lf 136904298930377) (lf 141304224555201)) (node (node (lf 8191210140077751713934) (lf 13422649416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 565315) (lf 1585320401457250336) (lf 3293515))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 1925339) (lf 62129722662989)) (node (node (lf 10134659219) (lf 15771877406) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 8855446076609906966672) (lf 2072757)) (node (node (lf 7969714099905612644488) (lf 12080472116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 8389402709) (lf 3391749)) (node (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (lf 117111747322053) (lf 1062977070777794724) (lf 3211615))) (node (node (node (lf 92918464454791) (lf 10201096216) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 6376005711) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 13423108168) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094074917) (lf 52232641470535) (lf 2072701)) (node (node (lf 981871590655615122) (lf 131954281152576) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956079) (lf 69825364451415) (lf 3162411)) (node (node (lf 106113677861009) (lf 126459138850916) (lf 106113677861009) (lf 106113677861009)) (lf 98530627489893313900199942) (lf 130857454854342) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130181) (lf 17047576702) (lf 125905424130181) (lf 125905424130181)) (lf 57729796874249) (lf 132506789404873)) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 53331750412361) (lf 8855513644349823500462)) (node (node (lf 5838675991) (lf 16912769148) (lf 5838675991) (lf 5838675991)) (lf 4362510361) (lf 123709622509769) (lf 141304359002305)) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 141300197744829) (lf 140202699579599) (lf 3211591))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 128104447402149) (lf 8560262138234951729288) (lf 9150666052579048063144)) (node (node (lf 927837190414786694) (lf 11275583518) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 132505178595473) (lf 1007699)) (node (node (lf 963857191877664902) (lf 16644374648) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723839311925) (lf 9150593986187843240136) (lf 141303419248833)) (node (node (lf 35736342749213) (lf 138551887888456) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 1013431976446263456) (lf 3375445))) (node (node (node (lf 13355835527) (lf 117657408552976) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 663629) (lf 68726792429645)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 6107603027) (lf 1135043460841767092)) (node (node (lf 972865490711117960) (lf 138550545711156) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557073053) (lf 8389304397) (lf 3424531)) (node (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (lf 125908377247941) (lf 61029942616103) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 5302181903) (lf 62129856897071)) (node (node (lf 117108257235091) (lf 14362632278) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (lf 8523341871) (lf 69825364418591) (lf 3440941)) (node (node (lf 8264866511433774596240) (lf 136354743648356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 127007486189767) (lf 130857387475110) (lf 3506535))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 811043) (lf 131956831289446) (lf 811043) (lf 811043)) (lf 118211393151111) (lf 66528037642343)) (node (node (lf 92919001391241) (lf 15771828248) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 14966989007) (lf 69826438094895)) (node (node (lf 117108525703317) (lf 15435874339) (lf 117108525703317) (lf 117108525703317)) (lf 516119) (lf 122609976533143) (lf 1720444884831944766)) (node (node (lf 103914386186381) (lf 14362894422) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117039) (lf 140202833862875) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 139654620758136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12101532530700077023240) (lf 136905372803301)) (node (node (lf 1171471) (lf 123155772080156) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 62128917192777) (lf 13577312605488510992432)) (node (node (lf 5838659591) (lf 1376323) (lf 5838659591) (lf 5838659591)) (lf 4228358203) (lf 136903762043033) (lf 141304358904001)) (node (node (lf 105014032031895) (lf 17046683715) (lf 105014032031895) (lf 105014032031895)) (lf 869299194305052832) (lf 8265145767599913156766) (lf 3457353))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (lf 128104984289445) (lf 1679555) (lf 909419)) (node (node (lf 97317584773257) (lf 109961766567966) (lf 97317584773257) (lf 97317584773257)) (lf 106114751783081) (lf 132505178579089) (lf 1666398938913718322)) (node (node (lf 88520954929301) (lf 13087703092) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 14899962010) (lf 3162371)) (node (node (lf 53330676293663) (lf 126458065109076) (lf 53330676293663) (lf 53330676293663)) (lf 55531042054213) (lf 6913040483) (lf 3359063))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 14027432077) (lf 132507057823949)) (node (node (lf 46731190542357) (lf 12885426211) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320592) (lf 5704933445) (lf 16712016089)) (node (node (lf 10404369013426366930962) (lf 116561118134336) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 1826911) (lf 3408159)) (node (node (lf 106113677910161) (lf 126458870415456) (lf 106113677910161) (lf 106113677910161)) (lf 1630279) (lf 13208364209916567371846) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 16107044971) (lf 55528894341157) (lf 55528894341157)) (lf 8486430125394151096454) (lf 62129454227529)) (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 16040714439) (lf 140203907735783)) (node (node (lf 99516339626117) (lf 1335403) (lf 99516339626117) (lf 99516339626117)) (lf 1396149972701069334) (lf 118761685827734) (lf 140754603065534)) (node (node (lf 846764701413228684) (lf 15302418532) (lf 846764701413228684) (lf 846764701413228684)) (lf 864796144299262110) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 10847144907794593103878) (lf 114912455614601) (lf 136904835899561)) (node (node (lf 87420906365063) (lf 15771861020) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 101553310987325458780586000) (lf 132506789224625)) (node (node (lf 118208171548823) (lf 14362673238) (lf 118208171548823) (lf 118208171548823)) (lf 12685107355) (lf 136903762026697) (lf 141304224751809)) (node (node (lf 8191210140627843104918) (lf 123158724870216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153027620231053472) (lf 6510338129) (lf 3195211))) (node (node (node (lf 79187223900077411688054791) (lf 11275468816) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1044931881915957412) (lf 1794255) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 125354929586206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 132506252353681) (lf 2039989)) (node (node (lf 119307280507017) (lf 123157382692916) (lf 119307280507017) (lf 119307280507017)) (lf 106115557187741) (lf 6107602973) (lf 3293443)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (lf 55531042021381) (lf 13134568226422340206628) (lf 3490135))) (node (node (node (lf 40133852209157) (lf 11275534360) (lf 40133852209157) (lf 40133852209157)) (lf 1925307) (lf 1062963875027648652) (lf 139104127393965)) (node (node (lf 46731190509573) (lf 1335363) (lf 46731190509573) (lf 46731190509573)) (lf 417811) (lf 14564368533) (lf 8389615675)) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (lf 1564735) (lf 53332690001951) (lf 3326245)) (node (node (lf 123705863938201) (lf 136354475212896) (lf 123705863938201) (lf 123705863938201)) (lf 47833655336967) (lf 131407277777095) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 16912449643) (lf 125905692598437) (lf 125905692598437)) (lf 57729259987013) (lf 136904835916005)) (node (node (lf 86321394720901) (lf 11275567132) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 16040714383) (lf 140203773452495)) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (lf 532505) (lf 119311441764553) (lf 141304359002361)) (node (node (lf 86441664234464075638292494) (lf 1597547) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 4362575921) (lf 140202699612375) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (lf 783718705347707014) (lf 128107132035209) (lf 132506789159081)) (node (node (lf 96217938911367) (lf 139648446742556) (lf 96217938911367) (lf 96217938911367)) (lf 16040583343) (lf 114912858284177) (lf 9445818464106941382832)) (node (node (lf 711652314142883974) (lf 1376363) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723839311931) (lf 123709622395033) (lf 141303956250849)) (node (node (lf 1318945) (lf 15772221512) (lf 1318945) (lf 1318945)) (lf 581699) (lf 141302345490649) (lf 3342667))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 62129722662957)) (node (node (lf 10403094675) (lf 131951999451166) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 8855446076609906933904) (lf 1876181)) (node (node (lf 972865490711134356) (lf 15772057652) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557138605) (lf 6510256157) (lf 3547567)) (node (node (lf 87045020344130017658339344) (lf 125358687682646) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125908377215173) (lf 1892455) (lf 3318163))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 7449747535) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 14227767331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4094074901) (lf 1540282755446358086) (lf 8389615725)) (node (node (lf 981886983952629915) (lf 136352327729216) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956063) (lf 52232909938719) (lf 3244331)) (node (node (lf 123705863905425) (lf 15301697636) (lf 123705863905425) (lf 123705863905425)) (lf 98531217785703672605851654) (lf 130857454854310) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 136355548954736) (lf 125906229502117) (lf 125906229502117)) (lf 12101532530700077023300) (lf 132506789404841)) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 62127843434569) (lf 9372026984762365821102)) (node (node (lf 5838659603) (lf 17046683683) (lf 5838659603) (lf 5838659603)) (lf 8120705077) (lf 136904298930391) (lf 141304358969585)) (node (node (lf 88521357615255) (lf 16643981379) (lf 88521357615255) (lf 88521357615255)) (lf 106115691323553) (lf 122609976598687) (lf 3227975))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 97318121824393) (lf 8560262142083443769480) (lf 8855486620552901755048)) (node (node (lf 927837191354310790) (lf 98966650126366) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446959) (lf 123709085556937) (lf 1007667)) (node (node (lf 963857191810515078) (lf 16912810108) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311917) (lf 9150562459341049888920) (lf 9482770506747171700960)) (node (node (lf 53328528793629) (lf 139651399532616) (lf 53328528793629) (lf 53328528793629)) (lf 1630403) (lf 1153045214564909216) (lf 3391829))) (node (node (node (lf 11208417415) (lf 15771762704) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 7315497029) (lf 68726792429613)) (node (node (lf 15944596496403) (lf 1376291) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 5704933395) (lf 2039929)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 5704884253) (lf 3178773)) (node (node (lf 123705863954589) (lf 136353804124246) (lf 123705863954589) (lf 123705863954589)) (lf 7822338331541218279556) (lf 57731273252903) (lf 3473761))) (node (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 7449862223) (lf 69826572574799)) (node (node (lf 99516339626131) (lf 15033172003) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 12617996332616565440534) (lf 2089087)) (node (node (lf 88521223397525) (lf 13423370312) (lf 88521223397525) (lf 88521223397525)) (lf 8523341855) (lf 69825364353055) (lf 3473717)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 127008023060679) (lf 1908841) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351843) (lf 136354877866086) (lf 1351843) (lf 1351843)) (lf 127007486173319) (lf 62129454243913)) (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 16040730831) (lf 110620845065368920025317422)) (node (node (lf 99516071190661) (lf 15436374118) (lf 99516071190661) (lf 99516071190661)) (lf 319511) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 6936696433977169445004) (lf 15033172035) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200686117023) (lf 123710025195679) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 12101532530700077006856) (lf 132506789388489)) (node (node (lf 17043571204103) (lf 125354795368476) (lf 17043571204103) (lf 17043571204103)) (lf 12819243183) (lf 53331750363153) (lf 13577312605488242360368)) (node (node (lf 87421443301523) (lf 1597608) (lf 87421443301523) (lf 87421443301523)) (lf 8254906427) (lf 123709622493385) (lf 141304358772929)) (node (node (lf 122606218076311) (lf 17047249022) (lf 122606218076311) (lf 122606218076311)) (lf 1153027620231151792) (lf 9371954918371161129118) (lf 3490121))) (node (node (node (lf 4764852231) (lf 3539327) (lf 4764852231) (lf 4764852231)) (lf 128104447385737) (lf 1794253) (lf 876643)) (node (node (lf 6493974569610265067656) (lf 116558836432926) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 132506252353737) (lf 2072825)) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (lf 68723570745373) (lf 6510305365) (lf 3187075)) (node (node (lf 53328528777241) (lf 14227955796) (lf 53328528777241) (lf 53328528777241)) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3408215))) (node (node (node (lf 40133315338247) (lf 86871619387416) (lf 40133315338247) (lf 40133315338247)) (lf 1532079) (lf 15906480325) (lf 132507057823917)) (node (node (lf 46730922074117) (lf 12886237248) (lf 46730922074117) (lf 46730922074117)) (lf 434227) (lf 5704933397) (lf 140754200363224)) (node (node (lf 87421711769747) (lf 117660629778496) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401697964) (lf 69825498701915) (lf 3440927)) (node (node (lf 123708011454623) (lf 15033262176) (lf 123708011454623) (lf 123708011454623)) (lf 47834058006599) (lf 13208364209916567371814) (lf 3375461)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 16108052592) (lf 55528894275589) (lf 55528894275589)) (lf 8486466157489704943750) (lf 66527500738633)) (node (node (lf 7379454313395251101828) (lf 86871887822876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992653) (lf 13893165199) (lf 132507192058031)) (node (node (lf 117108525670533) (lf 1925283) (lf 117108525670533) (lf 117108525670533)) (lf 532533) (lf 999917878962077846) (lf 140754602934462)) (node (node (lf 846764701413179532) (lf 15435874371) (lf 846764701413179532) (lf 846764701413179532)) (lf 1144019321196232862) (lf 140202833862863) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 128107668906183) (lf 128108474212521)) (node (node (lf 96216999387271) (lf 131951865233436) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 118207768879239) (lf 15033761888) (lf 118207768879239) (lf 118207768879239)) (lf 12819325083) (lf 119311307448473) (lf 141304224686305)) (node (node (lf 8191210140627843104910) (lf 125357748158536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1153027620096835744) (lf 6510338081) (lf 3244363))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 1925327) (lf 1941613)) (node (node (lf 1204243) (lf 126454441230366) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 8855446076609906966728) (lf 2072805)) (node (node (lf 119307280490633) (lf 125356405981236) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472891) (lf 8389353501) (lf 3326211)) (node (node (lf 53328528744465) (lf 138552693194836) (lf 53328528744465) (lf 53328528744465)) (lf 97926090784102505085681668) (lf 13134550210374361710628) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 98966247473176) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430754) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 46732801187861) (lf 1597603) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 118761551593620) (lf 8523833435)) (node (node (lf 102815008776339) (lf 12885778496) (lf 102815008776339) (lf 102815008776339)) (lf 4362592287) (lf 69825498701903) (lf 3227943)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 56630687948871) (lf 128108608413863) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 16913358972) (lf 99517145063557) (lf 99517145063557)) (lf 40136939708425) (lf 128108608659625)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 2080579607) (lf 16644333688) (lf 2080579607) (lf 2080579607)) (lf 991297) (lf 136903762043093) (lf 141304359002353)) (node (node (lf 86441664369572614550798358) (lf 1925315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11806208975238779502624) (lf 122610245099679) (lf 3293509))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (lf 1035923583015338118) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 113810124955783) (lf 10603487262) (lf 113810124955783) (lf 113810124955783)) (lf 16040452239) (lf 132506252353743) (lf 9445818463007429755056)) (node (node (lf 963857191877664914) (lf 1925288) (lf 963857191877664914) (lf 963857191877664914)) (lf 68723570860085) (lf 136904298930329) (lf 141303956250817)) (node (node (lf 18144022470681) (lf 131954818023496) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 141302345490641) (lf 3359055))) (node (node (node (lf 10134610055) (lf 109960827043856) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 1679437) (lf 68727060930637)) (node (node (lf 10403111059) (lf 136350046027806) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 8855446076609772716176) (lf 1876149)) (node (node (lf 972861642219094152) (lf 131953475846196) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557138589) (lf 8389402701) (lf 3383707)) (node (node (lf 88521357631641) (lf 126458199326806) (lf 88521357631641) (lf 88521357631641)) (lf 117111478853765) (lf 61029942616163) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 109961363914776) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 6375989319) (lf 69826572574823)) (node (node (lf 86321931657363) (lf 14228414548) (lf 86321931657363) (lf 86321931657363)) (lf 3557072917) (lf 1540282755446358038) (lf 8389500989)) (node (node (lf 981886983818403986) (lf 138551351017536) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341883) (lf 69825364418639) (lf 3309867)) (node (node (lf 123708011454617) (lf 15772450916) (lf 123708011454617) (lf 123708011454617)) (lf 98531217821735768159698950) (lf 1071984270166769830) (lf 3424615)))) (node (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 138554572243056) (lf 125906229436549) (lf 125906229436549)) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 62128917192783) (lf 9372022478413690945710)) (node (node (lf 2080563207) (lf 17046986878) (lf 2080563207) (lf 2080563207)) (lf 8120606745) (lf 123709622509721) (lf 141304358969569)) (node (node (lf 105014166282395) (lf 16644595832) (lf 105014166282395) (lf 105014166282395)) (lf 141300197744817) (lf 140202699579551) (lf 3375433))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289447) (lf 8560262142083443753096) (lf 9150666052578913616040)) (node (node (lf 1187857) (lf 105563719991326) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 132505178579145) (lf 811091)) (node (node (lf 1253401) (lf 17047027838) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 1794139) (lf 9482770506747171700928)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 1613893) (lf 1153045214564843680) (lf 3424597))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 893005) (lf 110016824881924623630434348)) (node (node (lf 46730922074131) (lf 1376419) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 6107619411) (lf 25233924200)) (node (node (lf 17044376608787) (lf 12885450816) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472861) (lf 8389304349) (lf 3326229)) (node (node (lf 88521357598865) (lf 138552827412566) (lf 88521357598865) (lf 88521357598865)) (lf 8412634141899923931268) (lf 61029808365639) (lf 3490145))) (node (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 7449731087) (lf 69826572574767)) (node (node (lf 117108525670547) (lf 15033720928) (lf 117108525670547) (lf 117108525670547)) (lf 103366241058964) (lf 122610110881991) (lf 69827243663455)) (node (node (lf 103914654638235) (lf 14227767363) (lf 103914654638235) (lf 103914654638235)) (lf 106115691405471) (lf 105784551419033653416149022) (lf 3522869)) (node (node (lf 303139) (lf 139653278580836) (lf 303139) (lf 303139)) (lf 118210990497927) (lf 62129454243941) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d2514c3eb09e9 0x1a515c3ef0ad2 0xbfa516c11d024a 0x1c12517c10d042e) (w 0x28ce1be8a318dd2 0x61a51ac4d909ed 0x9ba0c3c2890516 0x1c1251bc381070a)) (q (w 0x1c9c2e14a398d76 0x1fa641987e89477 0x11a40504a3d901a 0x29062cd8506947f) (w 0x1e7c521c83d0f89 0x291e2b88a32948b 0x2ea524c8331061 0x19dc3814a4b856e))) (q (q (w 0x5f406a8170949b 0x63c1968178949f 0x161c22a4a518312 0x1b0c27b4a538b22) (w 0x295e41e883a94ab 0x4ac00d4a59905e 0x48c27c4a5b824e 0x203252fc4d914bb)) (q (w 0x198c4a74a619492 0x288a531c95712b6 0x299e3668a658da6 0x29a6396872b12d1) (w 0x29a44f7873912ed 0x29ae0f1815894d3 0x29b61bf838304dd 0x1792537c1e102b1)))) (q (q (q (w 0x14e44d44a718b8a 0x14bc4e64a738a62 0x26b253aca731372 0x26e253bc5390a6e) (w 0x29e653b89ed0a6a 0x222443b853310f9 0x14bc4a44a7b94f2 0x20f440e4a7d928e)) (q (w 0x20f43dd4a7f9076 0x79c4ba4a818f8a 0x1b12541c9ed11ae 0x25da3abc757102a) (w 0x25e240ac7210e2a 0x2a1640a8a270e5a 0x232a543c82d0f59 0x564544c1f703c2))) (q (q (w 0x24ac295892e9517 0x2a3e41e87d6951b 0x2a4e2d98a919076 0x2a5616782130495) (w 0x13d4540ca8109d5 0x1c9c2de4a9789b2 0x2a6e38f86e69533 0x274a54ec6050d4d)) (q (w 0x26aa54fc9ad0a46 0x2a7e54f851f0a6a 0x22fa545ca8b12d1 0x56454581f703c6) (w 0x167c1c3870e9517 0x289438d89748b3f 0x1f2a550ca851446 0x1b9a551c7f91026))))) (q (q (q (q (w 0x231445d8aa58c6e 0x20cc3de4aa791ae 0x25d4316896a9553 0x2a3c3e24aab9246) (w 0x1f7e3f087de951f 0x1c02556c3fd0a19 0x208c3df4aaf8dd2 0x2ac62c6850a8f7f)) (q (w 0x13d4559c6bb0e01 0x2ade5498704956b 0x2ae64b1853512d1 0x2aee4de853513e1) (w 0x1c12287c3ff0a1d 0x143a55ec6e906e2 0x7ac4474abf8b16 0x2b0e41e882e9583))) (q (q (w 0x1b9a562c1d70351 0x42c4504ac78c62 0xb3c1374ac9912e 0x251c29c89589597) (w 0x272451b89d0959b 0xf4c2774acf91ee 0x2b4e16d83ae95a3 0x170a56ac1d70355)) (q (w 0x14d44524ad7898e 0x42c4904ad9913e 0x42c4a34adb9256 0x20f44054add9352) (w 0x256a570c7f315bf 0x2b963668ae38d8e 0x2b9e4ac810b1399 0x1b1c574c6d11399)))) (q (q (q (w 0x2bb6368894895d7 0x42c4e54aef8da6 0x1f543d94af192ae 0x2bce12d84410eee) (w 0x2bd636986c712b1 0x248257bc6cd128d 0x11fc55a4af98d9a 0xb6c1d3447b88f6)) (q (w 0x2ad61ff801a88ff 0xeb257dc21305fd 0x1de257ec1e1070e 0x5623bcc25b0ea2) (w 0x2bfe450896503d6 0x2b2408181051291 0x2c0633b87069593 0x2c0e21d84610879))) (q (q (w 0x6a582c28104dd 0x1bea4cfc917133e 0x14e44ee4b078cd2 0x14944d54b098a46) (w 0x1f02584cb091372 0x21fa585c7ed1026 0x1f0a586c8870c16 0x154c4454b0f8fc2)) (q (w 0x25340fb89409623 0x2ad61de8ab49627 0x2c564e081f712c9 0x2c5e4e981f712cd) (w 0x86458cc2db04a9 0x7b40f589689637 0x7b40eb88ca963b 0x81c1048250963f)))))) (q (q (q (q (q (w 0x2c8e41188209643 0x1fca592c28704dd 0x2ca63f38b27907a 0x542595c6ef0e09) (w 0x198c3584b2d83c2 0x1dde3bb825a965f 0x2a7456fcadf1075 0x1c0a598c6770e0e)) (q (w 0x8cc1294b3395be 0x119c3574b358c46 0xb3c1098254966f 0x2cee16d83ac9673) (w 0x6a59eca3909ed 0x56a59fc12f0252 0x6a5a0c1eb0206 0x4a4461c8b91186))) (q (q (w 0x23225a1c12d025e 0x2d0c47d898514b6 0x23dc52d88c69687 0xa343584b459302) (w 0x94a5a3c63504aa 0xeba5a4c63505b6 0x20d25a5c1eb06be 0x296437c4b4d9046)) (q (w 0x1cdc32889ca969f 0x1be42a989651386 0x40407b801a96a3 0x259439089d096a7) (w 0x2d5e080815a96ab 0x200a5acc5430b45 0x1a1c5adc441150e 0x1f2641187c896bb)))) (q (q (q (w 0x2d8627a8b5f9082 0x1d225b1c8230f45 0x1c3ba8b659036 0xa1c146825496cf) (w 0x2d943d746718ce2 0x1eba5b2c441000e 0x1ae42e64b699036 0x2db62b584f496d7)) (q (w 0x1ef63de88330f41 0x15125b7c07d04a9 0xd941374b7182d6 0x15c455b435386a6) (w 0x1d443a74ab786ea 0x1d4618788708e9f 0x21e25b9c6bf0b95 0x1b1c3658b119622))) (q (q (w 0x2dde3f087cc96eb 0x13fc3734b798f0a 0xf144b14b7b8e16 0x136427a4b7d92d6) (w 0x1ad414386ae96ff 0x1b2c18889489703 0x2e043394b838d9a 0x154c5c14b818d5e)) (q (w 0x196437c4b8396ea 0x1e9e3f087a6970b 0xebc1d6835b14d9 0xd341d44b8783b6) (w 0x2e26167826f14da 0x2e225c5c4ab0b65 0x39444b4b8983b6 0x1d2c3a48006971b))))) (q (q (q (q (w 0xab415283a68e97 0x2e463648930971f 0x1ac435a84630ce5 0x26bc32889b69727) (w 0x251c1e2894e972b 0x2e663aa8786972f 0x6325cdc23104dd 0x1d543bf4b9d82d2)) (q (w 0x1dfe5b3825a8eab 0x10725b3c3151281 0x1dd412d4b9f894a 0x2e8635c85ca8eeb) (w 0x9ba5d1c7af0881 0xd441374ba58696 0x25c444c8ba786c2 0x2eae10482349753))) (q (q (w 0x1f74408c8131021 0xf14306841c975b 0x2ec62cc8b70975f 0x251a5d9c7e90f41) (w 0xc444a04bb58622 0x204c3d24bb7862a 0x2e360748b8c8f4b 0x63a3dec7bd09d5)) (q (w 0x1af43824bb9812a 0x1d8655487609777 0x1d163a38745000d 0xe923a3c31115c9) (w 0x2dd25dec2bb0666 0x1b344a54b758e8e 0x1b344ae4bbf8622 0x1b345db4bc18622)))) (q (q (q (w 0x2dd65c18b749787 0x231a5c1c4d916d9 0x15942854bc58ae2 0x59c0c54bc7822a) (w 0x26e04d818e9793 0x13ec547ca8f0b65 0x2f3608a81b09797 0x133a5e7c16701b1)) (q (w 0x7a406380cb0132 0x2f4e2528bca97a3 0x17425eac6c71279 0x3225ebc7e10fde) (w 0x4540a840c980f6 0x31c23284ce97b3 0x2140654bdb8196 0x2f7e187897697bb))) (q (q (w 0x23625f0c30f1509 0xdb41be83ad1712 0x206c3a48a2d061a 0x3c44bb84410f5e) (w 0xc3c45985470aa2 0x1eec3c2855509d6 0x1f143e6883d0fc2 0x122c3858a271706)) (q (w 0x26ec20583c508de 0x24f411886e70a72 0xef41f28209044e 0x2dd42f885ef00c2) (w 0x285c50a89a11232 0x2b9417386c913fa 0x1b2c4e789df09b2 0x7ac4bb47498d8e))))))) (q (q (q (q (q (q (w 0x1ebe2aa830f1166 0x1d22516c5390dcd 0x273c5728b750f5e 0x1b9a3a4c6c70d96) (w 0x2dd42f787490a4a 0x142c09688d88e93 0x2f7a5f1c5650ae2 0x12945f2ca1f0e6e)) (q (w 0x55403f8b3e97cf 0x15544598b5302b6 0x208c3ed85b3036a 0x2f9c50f8baf0f46) (w 0xc3c4bb893d0e6e 0xef41f2820917c6 0x273c36489fd00c2 0x1b1c4dd86e30d96))) (q (q (w 0x2b945ba83fd17c2 0xc3c40a4b3f8e92 0x236403f8a5a97c3 0x454186837d127a) (w 0x22cc5a9815502b6 0x1f343f087850aaa 0x2f845138b830f5e 0x1d243718b3f13be)) (q (w 0x1b1c36589cf05ce 0xf94104822715ca 0x1d265ba8061077a 0x1e165a981d702a9) (w 0x22823d7c5530e91 0x56c5a987cd8ab2 0x55406a81aa8fc3 0x6c52d848b091e)))) (q (q (q (w 0x1f84045807f0816 0xc32247c3bd03c2 0xdf409188471732 0x24ac24788c71466) (w 0x27442b5830f12ca 0x82411387af137e 0x1b2c3a48b7500c2 0x1092247c2e70dc6)) (q (w 0x18342528aff00ca 0xc344e58345022a 0x1e7c3c3873716a2 0x20f43c88965105e) (w 0xdf441d8847061e 0xb9c37185711466 0x1ba436486cb1386 0x183425284248f0f))) (q (q (w 0x20cc4e580650f42 0x2594418873714de 0x22841a2830f16a2 0x1e1c463812d0f0a) (w 0x27444e189a90dd2 0xef41f28209044e 0x1b8c36586c900c2 0x2dd424783fd0aa6)) (q (w 0xd0c37c448f8e92 0x2a1c3e947858cb2 0x25406447878882 0xd9e19683668193) (w 0x56a157c2af0175 0x20c629c87e18116 0x296e1868b7909f1 0x1c84543c6cb12c9))))) (q (q (q (q (w 0x123e18787af091e 0x154c3d7c6cb1291 0x123c3a486cd15ff 0x2cfe0ef80ca891f) (w 0x2e925a8c5531291 0xb745ee4b7986aa 0x2f76187895c974b 0x154c4a4830f12c9)) (q (w 0x1f362a987cc97c3 0xd6c3e64be3869a 0x2f8e2278be304de 0xea41978b89071d) (w 0x2d4c0f5818b075e 0x1c2c5f08be30f9a 0x14e4205844f0916 0x1b3436586e70a4a))) (q (q (w 0x1841de8209046a 0x1d245ba85f10bde 0x2b7c3524235891e 0x1b2c495448f8e02) (w 0x1d2411a82310aa6 0x1d2629b86e6846b 0x122c2054b5393e2 0x1b9c5bd85390e16)) (q (w 0x2d4e0308b53077a 0x14cc53d83111299 0x1c2c245840b0822 0x1b743738b7b0d9a) (w 0x17c42f78061077a 0x2f044464b75846a 0x17c411a8b5316ea 0x1b345ee45ef8bde)))) (q (q (q (w 0x8d44f8873912f2 0x1b344a64b538bde 0x1c845bac969061e 0x17bc5a9871f046a) (w 0x2d4e41e87e68bdf 0x1c125bdc1d71061 0x296a5c4c57b06ea 0x1ac252dc37d0246)) (q (w 0x1a925e0c6b508c6 0x1ae43844b339666 0x1afc2f24bdd8bca 0xb2c5bc4be189f2) (w 0x28da5f1c3ad0752 0x2f9e1d483af05aa 0x1c0205cc0b9035d 0x58c5794be98cee))) (q (q (w 0x2d4c41d416382c2 0x2fae56f86a69077 0x10e421d84c70c75 0x2fbe5f5870097db) (w 0x50a5f6c51b17d9 0x208c42041438ec2 0x185630a85f88ec3 0x9ba5f8c097031d)) (q (w 0x50c2754bf38d2e 0x1faa0a1c1b701ca 0x6de2e886f9169a 0xbfa5a6c5830a0d) (w 0x28925fac3af0502 0x285c5bc4bf78af6 0x157c4a44bf986b2 0x9ba5fdc8970d96)))))) (q (q (q (q (q (w 0x1c3a5fec34d06b6 0xa140c74bff8b26 0x1fca142c1f1075e 0x19442f386f91586) (w 0x2a8c27c47f38b8a 0xeba600c5eb1587 0x82c17f4c0383e2 0x301e246869c980b)) (q (w 0x2bca604cbb30845 0x17a2605c6810d06 0x29142114c0d8d7e 0x303e411880e948b) (w 0x30462f387f70d4a 0x3042609c05302b1 0x30462e286770ca2 0xc3260ac57b1465))) (q (q (w 0x21043c187090d7a 0x1fdc3fc88231026 0x305e51e86a48f07 0x170a60cc2cd0759) (w 0x1e0c2f34c1b897a 0x1fae41187ea8f07 0x1fda60ecb0b0b95 0x1ba45f747618ec2)) (q (w 0x255452988bc97df 0xb5c5364a53928a 0x1fe260fc3a9075e 0x12dc2e047f99026) (w 0x12dc2c485c09843 0x30960408b569847 0x1dfa613c0a902c5 0x5840af80a70152)))) (q (q (q (w 0x29e0dc81970332 0x170a0b0c6510df1 0x19440db477f8932 0x15ec46c41b7878a) (w 0x1f0a614c9df144e 0x1fb23e1c65117ae 0xb40aa47ed9026 0x18643734bd782b2)) (q (w 0x1e8a616c7351857 0xa941d647a3981e 0xd545bc8a6d185f 0xebc16a8a6c9863) (w 0x2c415c4c338752 0x2de46188a6d0596 0x2072618cc3306aa 0x1b7c27d8c359486))) (q (q (w 0x29fc36f4c3787d6 0x1b7c61a84f69873 0xcc261ec4d91877 0x2d7c51a4c3f82d2) (w 0x310e61c8a309883 0x3116016802f05fd 0x2712602c0db1809 0x1f12623c9cb0cee)) (q (w 0x13e42e787c596a6 0x2d4e2e283eb078a 0x3052582c2a71609 0x3106091857b1882) (w 0x1b7a624c0550bf1 0x15ec61e4c4b986a 0x313e2548426989b 0x28dc1d682ab0e19))))) (q (q (q (q (w 0x314e23185c298a3 0x315631384c70d69 0x14223a7c74f000d 0x184c2fc4c578b06) (w 0xccc1b683a88c27 0x316e133836898b3 0x208262ec5c50bcd 0x162c2854821981e)) (q (w 0x317e40f86de981f 0x2e00580090279 0x31864228b7709f9 0x1a92631c7bd0845) (w 0x19d43894c658cee 0x1e3e3c8878e98cf 0x12a43544c69872e 0x31b601a818e98d7))) (q (q (w 0x31be1f585c50bd1 0x2192638cb5f09ed 0x31d61ab8c738abe 0x300224bc0b3092d) (w 0x4da600c67707d6 0xeb209bc13b0022 0x44209dc1e714da 0x1c1a088c0110012)) (q (w 0x1f0c2754c778ec2 0x1fde41187f68f87 0x9ba63cc5650b79 0xdaa63dc35d069e) (w 0x6da63ec25d04ce 0x1e443b44c7f8dd2 0x1e465a78a308ed3 0x2e22563c533158d)))) (q (q (q (w 0x2da43ca4b898dd2 0x48c46c4b698882 0xd5416b83ae9903 0x9bc1c4870e9907) (w 0x26ec1e289fc990b 0xd41458222990f 0x292e24a8a4a8517 0xaba51fc037147d)) (q (w 0x81c14542af80b2 0x1a7e326869e8517 0x1a6a207c3bd081d 0xef4206469b8c9a) (w 0x102e1de840a881b 0xf721f1c3bb07c5 0xeec1ef43dd8776 0xf861dd83e087bf))) (q (q (w 0x1a7211bc209046d 0x192c337469d8c9a 0x19ce32586728cdf 0x882111c2070445) (w 0x81c1124221840e 0x2c161038b04844b 0x2b1a603c64d180d 0x190c3304ac78e6a)) (q (w 0x197e321865e8cc3 0xf42116c2010459 0xed41f943d18766 0xfde1da83f687e7) (w 0x8421fac3b507e9 0x1914344421183fe 0xf3e1d983ce8d13 0x1a1a345c6450d15)))))))) (q (q (q (q (q (q (q (w 0x191c2e346878c8a 0x2afe28d8abe8b8f 0x2ea259ac0791669 0x7a40644ba991ce) (w 0x31be3018c6e8193 0x19c2169c2d3168d 0x79461946718c96 0x30462ff8c10968f)) (q (w 0x11ea619c60d18fd 0x18340db447b8aee 0x30063038c00836f 0x30c2605c6451815) (w 0x17fc3f94c3183ca 0x31fe3668bfa8fe7 0xa2003c74d000d 0x1d6402640298ea6))) (q (q (w 0x3463ad80d0809b 0x9fa12dc77304b5 0x1e24194427f8ef6 0x1d363d584408653) (w 0x11023a9c7ad0881 0x1ecc22047598f62 0x11063da84408eb7 0x171a240c7b70901)) (q (w 0x205c36245c78fca 0x1b1640c86c48ee7 0xa2240c83d0901 0x20cc3b940299066) (w 0x136409804c8ee7 0x1e62068c82301a1 0x20ac12d477b9056 0x1d36415874c84b7)))) (q (q (q (w 0x1dba3a9c82d0ea5 0x206c3ca476f9036 0x1e5640d879c8f13 0x1e5a3acc8050eb1) (w 0x1f5400347978faa 0x1d6e3ea875a800f 0x1d8a3b6c78d0ed9 0x1e343b847638f1a)) (q (w 0x1d7e3c6875e8ee3 0x6a3b5c78d0ed5 0x112c00d478d932e 0xeee1dd801a8897) (w 0x6a3ccc8eb0035 0xec400d479d932a 0xef61de801a8763 0x6a222c4450035))) (q (q (w 0x249c00d445188a2 0x1eb64c6801a8f57 0x6a3d8c97d0035 0x258400d47b39302) (w 0x1ede4d1801a8f6b 0x6a3eac9a70035 0x261400d47e59336 0x204e4c8801a900b)) (q (w 0x6a40bc8750035 0x251400d48199312 0x208e42a801a9037 0x115200dc89d0035) (w 0x23bc22a40198032 0x3e00784549057 0x20aa00ac01508a9 0x243c3c64455921e))))) (q (q (q (q (w 0x1e660fe87988f1b 0xec23cec90d0f39 0x8142e343b191da 0x1eae46f87aa8b8f) (w 0x1ec23d6c9030f59 0x23dc3d947b191e6 0x1ed647387b48f67 0x1f523dbc91b0f6d)) (q (w 0x244c3f247d5923e 0x201647d88048fcb 0x205a409c9071025 0x23fc40c481790d6) (w 0x206e471881a9033 0x6a411c84b1045 0x71455b401b9126 0x20b63048c369057))) (q (q (w 0x2b92142c35b0509 0x180c5a9483398fe 0x5400c899e907b 0x52425ca13001e) (w 0x89242ac5850b1e 0x2cd443ac2510502 0x1eaa44ec2330c46 0x31aa475c0fb0212)) (q (w 0x10f2477c2c30ca2 0x2542493c4c70c6a 0xe324a2c94707d6 0x2586385870f056a) (w 0x13ec27083ed0e95 0x15d43ad497d89ee 0x19dc4a845758af2 0xf144de498192ae)))) (q (q (q (w 0x182c4a7498593fe 0x183c4ff498992ae 0x183c462498d937a 0x18444d74991919a) (w 0x183c4d449958c16 0x182c50f49979386 0x182c502499b93fa 0xcfc44b49a38c02)) (q (w 0x183c4a7433b8676 0x183c4dd49a7928e 0x309c0cc4ab793fa 0x2ae0cc80ab032e) (w 0x12a436f88210d51 0x1a3438641998c22 0x2d4e1c283ac9043 0x309e15382b3018d))) (q (q (w 0x63a61bc793079d 0x2d92145c2ff0516 0x109a5b2c4dd09b6 0xb2c1374c6b894a) (w 0x159c59542d585aa 0x322632986a298ff 0x322e33a85650e15 0x323632186450d49)) (q (w 0x3625b8c59716e1 0x323e07e81670262 0x245c50982d510bd 0x1d6c3ff86609923) (w 0x167e38d859e8cc3 0x1c1a3ffc2810445 0x2902649c37d0ae2 0x1e8c2134c9587f2)))))) (q (q (q (q (q (w 0x16742cb884a8f47 0x171433b85e4992f 0x5400c87b49933 0x25c0634c9b801e) (w 0x1c1264fc0ad193b 0x1734480437986f2 0x143a650c1ff040a 0x1da40cb450f8266)) (q (w 0x329632885ca9947 0xecc1dc898b1342 0x192437c8a14994f 0x1ba40b04ca98c86) (w 0xd263c583489957 0xde234803707bd 0x4c60988133133d 0xa6e14d829d0e05))) (q (q (w 0x190c3a687fd0cbd 0x12bc3a687b888d3 0x1e2e1fe8506895f 0x3172656c7170e15) (w 0x209214cc29d0532 0x11f42f24caf8fda 0xd5c4594cb188ee 0x11641e74cb386b2)) (q (w 0x32d634686b4879f 0x158a65bc5c50b95 0x1d2c3e880df01ba 0x257a06ecba30eb2) (w 0x37e4d089990e62 0x172a2b1c6d31429 0x1b644e7475988be 0x32e61fe85f28fa3)))) (q (q (q (w 0x32ee32e82750df1 0x10925d0cba10df1 0xf41dd4cbd8936 0x6400a87ac807b) (w 0x14545564cbf801e 0x330e2b88c429983 0x209a3e8c6d30fa1 0x246c5fc4cc58f4e)) (q (w 0x81c01e4bf986b2 0x326e4b88c9a807b 0x331e32186470b95 0xef2664c6f10e05) (w 0x1e545d14ccb8032 0x1a342fa4ccd87ee 0x3c00a8804999f 0x1c3a668c9d90032))) (q (q (w 0x1c32669c725146e 0x335639282d7146e 0x1c2a66bc8070d0d 0x15c45134cd98d1a) (w 0x159c5d14cdb91b2 0x123438945678ade 0x2f8c15a8b7899bb 0x30c60f28b471862)) (q (w 0xb5e16b82cd04dd 0x337e326870b1435 0x2de451b86970e21 0xd5c4494ce186aa) (w 0x33961ab82fe99c7 0x332a673c7e90b95 0x1f92665c3f907fe 0x33a65078019002a))))) (q (q (q (q (w 0x2c0e58183e30875 0x33ae21e8031086d 0x1a6a676c3e3086d 0x33be387870b056a) (w 0x2e02678c0510871 0x2b40634cf38d22 0x33de243869c99eb 0x172a108c76d0421)) (q (w 0x16ca3b6c3c30cb6 0x12c1f94cb19962 0x11d423885e499f3 0x10744bd44759962) (w 0x1b7a658c3b50766 0x33f63ed8cfb9646 0x1bf42f985ef0be9 0x33fe246840c8bdf))) (q (q (w 0x141420545ed8bda 0x5e2282c05f0916 0x1cdc3734d0181ae 0x129c2d94d038c62) (w 0x10d42e14d05839e 0x157c44a4d078dce 0x3dc495893d1a13 0x341c3d588eb0e56)) (q (w 0x2f5c0aa815900ee 0x157c5ea48eb8a6e 0x22540ad81091256 0x4ac3d58c250102) (w 0x23ae29b88eb024e 0x1644683c4b10b81 0x343618789229a17 0x1dcc41f4d0f8706)))) (q (q (q (w 0x3460af80d09a23 0x57e17786c718f9 0x123e33b86e9091d 0x1944247870d127d) (w 0xaac0af835f127a 0x17f4563893905c6 0xea41d682830576 0x18ac498861f1266)) (q (w 0x57e2b287390dce 0x163c689c69b0e19 0x24f4328848f127e 0x15940af82cb18f6) (w 0x2b1c49c88df126e 0xeb415d85fd0752 0x18ac498861f1266 0x1ce42de87390dce))) (q (q (w 0x29240b0415f8a6a 0x57c6864d15907e 0x5841ca86a482bf 0x57c57c43958ca2) (w 0x34361878af882bf 0x2254365855f1255 0x2d3c3814d1797aa 0x194449f86770dd2)) (q (w 0x2d2c5fe893d070a 0xdb446f89371a2e 0xebc199862b1262 0x24cc56389390576) (w 0x248c39c86e70c3e 0x13242e14b4f8a6a 0xb8c1d74d178a6a 0x170a171c2610656))))))) (q (q (q (q (q (q (w 0x4f268cc7390a6a 0x1ce438588550b16 0x56c0ac80d3071e 0x12c425e84350d36) (w 0x2b1c49b82e31a32 0x345c29a86e70c3e 0x1ba459942e38e72 0x2c08944358ca2)) (q (w 0x2f52599c15b02b2 0xe1449f8677086a 0x24cc4988b4f05c6 0x1b9c2fe861f0c56) (w 0xdb468689230e72 0x2b1c49c88eb02be 0xc4c490415f8a6a 0x57c49d86d305c7))) (q (q (w 0x3e403b87aa8c57 0x56a475c15502b2 0x23ac5a7c081020e 0x2b6c0818d0891d7) (w 0xd545fa4bd59242 0x24fa5fac727146e 0x24b44958bf51882 0x1dc3d581290db2)) (q (w 0xc5c4918bd502b6 0xc4c4908b4f11d6 0x237c49b862b127a 0x22ec0af893b0a6a) (w 0x18142fa89328c57 0x24e42b28c3d0bfa 0xaac16b82a50e22 0xea41d68b790696)))) (q (q (q (w 0x24f4620893f0e4e 0x248436c892b0da6 0x4a41898923125a 0x20403b87ab062e) (w 0x24dc0aa815b022a 0x57c49d853511be 0xc4c5ea862b1176 0xb8a5eac15f1276)) (q (w 0x248c39983a906b2 0x18ac5ea893d062e 0x1eaa315c15f1276 0x2d3c47581270256) (w 0x24ec31583131242 0x24ea0afc53502be 0x18ae18b830f15f2 0x57c475c1f71246))) (q (q (w 0x2be630486de82bf 0x24ea312c6251271 0x1b4c49083130d8e 0x3436422870697ab) (w 0x24ea68bc3171275 0x1e8c4774d198d96 0x31e451a47a38952 0x136427587bb1486)) (q (w 0x4046844d1b878a 0x346c496812f0f56 0x56406d80d3022a 0x18fc29b873902b6) (w 0x24f4315892311d6 0x57c494893117aa 0x1d2436f893a8c7f 0x1fa449f881f0e4e))))) (q (q (q (q (w 0x248c0b08ba10dd2 0x1b9a68ec3c50ca2 0x225268fc5370e72 0x24842af82ff0206) (w 0xccc2e8820b05e6 0x348e3f48c5e9a43 0x33ec41a8d1d1a42 0xf1431f8d1f1276)) (q (w 0x18ac491815f1252 0x24f449c89310ca2 0xc4c68c463f97aa 0x2a340ad8adb19f7) (w 0x23ac2d5863f1256 0x346636a892a8c7f 0xc4c4908b411a11 0x2f5449e862b1246))) (q (q (w 0x225408182e29a3b 0x34965ea893d0abe 0x1c9c5fa8ce10751 0x349e1ab8d0899c3) (w 0x4ac3d5821f05fe 0x24fc62088bb024e 0x24cc189892119c2 0x207452184f907d6)) (q (w 0x30f426c85650dbe 0x54428f8115125a 0x1b2449d8d2502b6 0x237c49b863f1a32) (w 0x2f5449e815f1252 0x18fe315892311d6 0x17f43088d1f1275 0x57c49489390c7e)))) (q (q (q (w 0x4ea31fc62b1246 0x22ea670cb79059a 0x338460f4d199882 0x310449088bb1906) (w 0x1cec46f89370626 0xeb43338a3699c3 0x1a3466a4d298d62 0x347c189893a9a57)) (q (w 0x2de44908cd50d56 0x23ac16b83810752 0x18ac49182cd0e76 0x1c2a696c93711be) (w 0x162c28385ed8bda 0x34c0898b330012 0x347c365815b02b2 0x2484189893b0a6e))) (q (q (w 0xebc1c28b7917fa 0x24dc6968afd075a 0x1cec475815f11be 0x2cce31589230c7e) (w 0x237c49b8bfd1a11 0x34be620892c9a13 0x22ec08087ab025e 0x24f46848d0f18fa)) (q (w 0xeb4599893f17aa 0x248c31f873b075e 0x56c0ac80d30c56 0x24ac366892111d6) (w 0x2a32684c5370d96 0x343e2d5851f1a5e 0x343c0ad8d1d15b5 0x2484641813b1176)))))) (q (q (q (q (q (w 0x24f446f89370626 0x18fc39d88eb17aa 0x2ccc49f862b1246 0x343c684893a9a1f) (w 0x347c35685c29a13 0x343e491873b0d5b 0x18ac6878d1d1275 0x343e4758d090c7e)) (q (w 0x2b6c18986ad1275 0x1cec475815b1a1e 0x18fc31589231a12 0x2b6e670892c8d5b) (w 0x14dc28f8a8d1276 0x18fc599893f0d5a 0x23ac5ea893d0b56 0xb8a31fc62b1246))) (q (q (w 0x1ab62af889506ae 0xdfc58282ff05c5 0x24dc35683a9075e 0x13c061808e951b) (w 0x1742027c39f0362 0x8744988651078a 0x82c02783a514da 0x237c49b8c4505fe)) (q (w 0x16d435682e31252 0x207c49c87e9151a 0x53449d86df19c2 0x248c4758537029e) (w 0x2f5449e863f0c56 0x34940aa404f82be 0x109a0a6c8eb009e 0x13ac3e087a50efe)))) (q (q (q (w 0x1ce426c8b91078a 0x53449d892900ca 0x23ac0af815501b6 0x13c31f862b1246) (w 0x24c42548624829b 0x1dcc3d285c5084a 0xfac27c87c70f96 0xbd417b8c32843b)) (q (w 0x30b449889391a36 0xb9c10e89330d92 0x23ac68f86cd1242 0x1ba4032862b1246) (w 0x57c4948bd5127a 0x213408a804f09b2 0x14409387ab00f6 0x30f203dc63f029a))) (q (q (w 0x23ac03d893b18f2 0x13e0a68115009e 0xc4c4908d271889 0x1eac02787391276) (w 0x24f40a68051024e 0x18fc315892317aa 0x1ee1e28422809f 0x2f5449e804f1a31)) (q (w 0x53602a840c809f 0x876285850d0b12 0x3a17ac4c10b85 0x308c17a840d169a) (w 0x87402881290f56 0x189628f89370c7a 0x1fa45248d2102c1 0x4b45584a8d8ca2))))) (q (q (q (q (w 0x20fc5194ab18a3e 0x1ba46168939151a 0xf1428f8bd5127a 0x57c49486c91262) (w 0x13c4968ab11176 0x18fc475815f0c4a 0x248c39c86c91a3e 0x1896027892d0c56)) (q (w 0x1892546c51f0b79 0x23ac39c8a8d0aca 0x13c496862b1246 0xdf455888ba8c4b) (w 0x1cec2de4a8d9886 0x10941f285069667 0x24a428f863f00ca 0x12642dd4b9182be))) (q (q (w 0x1e9c54685651722 0x189449d86df104e 0x23ac027892d0a3e 0x2cca027cbd5127a) (w 0x3c04746258a3e 0x2a3626684c1002a 0x174a5c8c0531891 0xbc018800f0cca)) (q (w 0x6433286b69893 0x312404787ab05be 0x18942c18a8d1722 0x1cec49b851f1846) (w 0x24e4499893115b6 0x24ec30886090c1e 0x24a402785fd1a3e 0x18ac49188eb02be)))) (q (q (q (w 0x13e5ea893d0c7e 0x34b4047c68d1a51 0x183c49c89331262 0x347c49d86110c12) (w 0x24a446f89370bfa 0x248c39388eb02be 0x2de417146258c56 0x24dc1d683af070a)) (q (w 0x1b5c49042e391be 0x1996364893b0626 0x19445f381991099 0xaec69689390d5a) (w 0x23ac46f893705c6 0x248c3938bd5127a 0x24a4027893f0c56 0xb8e332893102be))) (q (q (w 0xbdc356c7e90ba1 0x48c2138d1b0f42 0xe1c42688bb0952 0x237c49b83a917ce) (w 0x213632883c50e4e 0x2ff468d80ef1129 0x1c3445d86970246 0x1c9c46f893717fe)) (q (w 0x48c0778d1a951b 0xe1c5fe88bb112a 0x18f44268a8d070a 0x24a446f89371272) (w 0x297a426c9310e4e 0x2bf41f588bb148a 0x21346168d2d1266 0x14dc68f86cd1242))))))))) (q (q (q (q (q (q (q (q (w 0x24c41e282e31276 0x24f40af89290cca 0x18fc03288eb17aa 0x189431589230e4e) (w 0x141a0afc04f127e 0x162c2de42e38906 0x57c49686258a3e 0x23ac027893f0e4e)) (q (w 0x17ea027c62b1246 0x1b64490415f80a6 0x24ec027892b0626 0x82c3aa82fa8c57) (w 0x24ac365862a8c7f 0xc1c2f4404f809e 0x2c9c27a84fb0d7e 0x290c27b462b9486))) (q (q (w 0x213667e85b28ccb 0x24e245dc56d1875 0x1c32475c9310c16 0x184436f4a8d8e36) (w 0x1844252884c95b7 0x308e5218a34909b 0x24ec36385531279 0x24ac027892f0626)) (q (w 0x12ac3544c4999f6 0xd6c6288bfc99c3 0x61c36b822298a3 0x311417f87ab01ae) (w 0x2d041ab815500a2 0x345a0c3c10303d6 0x24840c389230d9a 0xfac5e541879892)))) (q (q (q (w 0x1032491c4a50ada 0x33ee286850b0916 0x342633c83e90bc9 0x343e6418a370751) (w 0x24ca68bc1231469 0x1432499c9290c12 0x1b4c49e4d1980aa 0x22542aa892a9a37)) (q (w 0x61e027892f030e 0x34760aa805102b5 0xfac5148c8b0bc9 0x248436c81869917) (w 0x1c9457e4d219892 0x6c452587129a4b 0x349e2b8884c9497 0x1c3a606cc0d1451))) (q (q (w 0x13fc0d84d298e42 0x7841c383a89a5b 0x308e0918c229a5f 0x346c2a986d91255) (w 0x2482027c04f125e 0x173a027c04f1892 0x17d217bc4eb05ee 0x3432495c5f3046a)) (q (w 0x3126514867716ee 0xbde55487e905ed 0x1992686c81d0dbd 0x16cc41587d70d76) (w 0x20ae248869a8ccb 0x2482698c3eb09f5 0x13c43686cd0622 0x34cc18c893a9a67))))) (q (q (q (q (w 0x1c02699c04f10da 0x11ec2404d358cfa 0x295c521867d07ce 0x120655185e488f7) (w 0x2b7c3514d3789f6 0x34e633b8be915bf 0xea438882ab17f9 0x34ee5c381db070e)) (q (w 0x2f8269ec06f189d 0x1ada5f0ca43164e 0x182c6214d3f898e 0x350e3b087029a83) (w 0x13aa60ecc1d09d5 0x17fc2e64d4596e6 0x131c2e04d478b8a 0x46c27c4d498a36))) (q (q (w 0x107c03788529a97 0xecc1da8499099a 0x182c6918ca69a9b 0xcbc5824d4f9316) (w 0x16f26a8c3af0752 0x2d5a6a9c1f70e72 0x1b344a14d5580fe 0x21cc6acc3111aaf)) (q (w 0x357636389a09ab7 0x257c6afc30f1aad 0x358e2a989a09ac3 0xc544af4d65930e) (w 0x35a618889429acf 0x25fa6aec5531ab9 0x2a944924d6b8d96 0x266431989249adb)))) (q (q (q (w 0xed42fe841d094a 0x25fa6b7c7a50766 0x26843658d718aa6 0x257a6bac6c71ae7) (w 0x35d44c34d77861e 0x356443985371af3 0x257c18789429af7 0x1b342a18d531afb)) (q (w 0x21cc6bd8d75130e 0x15ec6304d599ab2 0xedc1da81231712 0xedc1da8d4a98c3) (w 0x354e29b8d529aff 0x6c26c0c6930e21 0x2e2a6c1c711056e 0x41c1d84d858386))) (q (q (w 0x362618989429b0f 0x36364d08d8b8da6 0xc4c4a186d91ae1 0xc4c4ce4d719b1a) (w 0x2c6c4cc4d8d9ab2 0x184403289251316 0x107420f85fd0c1e 0x226a58dc3b3076a)) (q (w 0x5ac4d08d8f8abe 0x290c52f88c10da6 0x25fc4bd8b1b0f3e 0x147c29585351306) (w 0xed42df85bd0932 0x353a58dc1f70a86 0x1cec39989990dae 0x261c6c689431636)))))) (q (q (q (q (q (w 0x353e6ac899d1ae2 0x35c6263851b0b71 0x21cc6ac83191339 0x18445cf4d4f9a9e) (w 0x25ea5cfc3b3076a 0xed452e4d8d898e 0xc5c4af4a5d876e 0x35644ce8d4f1b23)) (q (w 0x356610c82fe9a9f 0x2942651cca30f9d 0xec40b9800f013a 0x78c0b94a519326) (w 0x22c4924d9383da 0xed465184fc9b2b 0xed427c4ca3876e 0x33142114d97876e))) (q (q (w 0x366611c85f4998b 0x366e00c800f0761 0x1942114d9d896e 0xcb41ab81769b3f) (w 0x32be65785ce9b43 0x368e0f581e102e5 0x34ea6d2c35f0df5 0x226c46085650e36)) (q (w 0x297427a89a1134a 0x260c2a98b6d0aaa 0xed429a8523130e 0x290c1db899311da) (w 0x1cec2df4da7903a 0x107c30884991332 0x15940a880650846 0x13e427a81f7022a)))) (q (q (q (w 0xedc1da89830a76 0x207452186dd0766 0x36a64bd88270f4e 0x266444d82db1695) (w 0x2e7c2aa89a101be 0x36a428f89870aa6 0x13ac06d8da712f6 0xe441d983b712fe)) (q (w 0x209c3d3881f1552 0xb6c57e40df924a 0x26944cc88c10e4a 0x25ec5b68b9f14ba) (w 0x146429789871306 0xed449280df0a56 0x1e9c40e8a43076e 0x7840aa40df904e))) (q (q (w 0x56c06b8da2973f 0x22c0ab4da782ae 0x369e0458da69b53 0x361a6cec4c11b39) (w 0x354417f4d8781aa 0x363e1ab8d8e9aa3 0x14d46d5c553130d 0x32bc36f4da79b4e)) (q (w 0x82c6d3897b0c1e 0xee41d98d8f05fe 0x1b5c4c586d912fe 0x1b4c4d04caf9b0e) (w 0x13c1898943195e 0x33b2027cd911a9e 0x35346c64caf99d6 0x33b618c887299d7))))) (q (q (q (q (w 0x1b1c4ce404f809e 0x122c2864d4d809e 0x7dc0aa4d878a16 0x2c926c7c5371b1b) (w 0x23b41d483af054e 0xc444394b259326 0x77c04281509b4f 0x1fc6d1815a9b5b)) (q (w 0x34861878d2112be 0x26726d7c6371249 0x1d5a6d8c04f0d96 0x35346b24db385ce) (w 0x250a6b2cdb112fe 0x1b244c54d219a42 0x264c6ce4db18c06 0x36d6197870e9b3b))) (q (q (w 0x3546dbc1ed02a9 0x14dc0bc81751a02 0x36e40f185bc9b73 0x36e638f85371b6a) (w 0x35ae44d855f1ad5 0x126400c84bd1961 0x13ac06d85c314a2 0x35ac0f686cb12fe)) (q (w 0x1f1c3e58aa90f4a 0x162c460898314ba 0x1c7c6dc85930b1e 0x26841d983b71326) (w 0x35c0aa4a518a6e 0x34826b5c53701aa 0x35ac1d881010d9a 0x35f2690c1ed0a6e)))) (q (q (q (w 0x35406b86cd1b1e 0xec2690cd2102e6 0x257c6c780d517ae 0x13d45bb8845157a) (w 0x16340f181a71306 0xedc1da85651a42 0x354c4af41a78a6e 0x29444d281a71abe)) (q (w 0x347c6b041a79342 0x17920d3c1a70bfa 0x19dc5268a518ec2 0x1f9a690c3b9076a) (w 0x1b2465389431b66 0x357e1dc83b70d9a 0xed433b8a5117d1 0x69a528c6e90772))) (q (q (w 0x3534027899d1a9e 0x1ba46af41a79aca 0xb9c3624d4d9342 0x353e37483b9076e) (w 0x21ca6afca811afd 0x267436681a71ad2 0x17c285404f809e 0x181c4cc41a78a0e)) (q (w 0x35a628b81a69acb 0x26840d3851d1b55 0x35a66b4897f0d8e 0x55c0ac817d0225) (w 0x149436680750d96 0x249418a8873025e 0x5626b5c0090022 0x4bc2928da31a32))))))) (q (q (q (q (q (q (w 0x35ac4af8d5b0022 0x34826adcd690a86 0x356c0274d2186e2 0x35a620485f89ab7) (w 0x16f26b5c05d0a19 0x67c2de4d7d83ba 0xe320cfc71f0e1e 0x1c3c2de869703e2)) (q (w 0x36d40cf81710e16 0x67e38f804f0022 0x7c4651836f12bd 0x65a1c6c123036a) (w 0x257a0cbc36f0382 0x130c42981970752 0x1f3c3b4838d0b86 0x48c196832f09fa))) (q (q (w 0x2154460817902e6 0xed42b285430b26 0x440ae83b71326 0x260c027819f0e3e) (w 0x28f435141979ab6 0x1c546b9419f8b96 0x65e0cb8d788383 0x1c563638d6312fd)) (q (w 0x261c51ec7391ac1 0x1b1c6a64ca39aea 0x23026a6c6e70bfa 0x297c44d85651afa) (w 0x261c5bb855f16fe 0x25fc4d085531a9e 0x1b3436586c71286 0xed40cb89a51946)))) (q (q (q (w 0x13aa0cbcd5b1306 0x328e1d983b701d2 0x329a6a7cd5d130d 0x262c306841d1766) (w 0x65a653c3b3076a 0x181c69041979af6 0x26844cc895f0dd2 0x1cac39a8739134a)) (q (w 0x328c6ab4d218e3e 0x25fc6bf87c71552 0x261c29b88730a52 0x121426080149abb) (w 0x35862de85c30a86 0x10726b9c1e71acd 0x358424c8d659aca 0x1f2c3d28d730b86))) (q (q (w 0xedc4c983b51a96 0x181c5284d738766 0x15942c98999134a 0x21cc0f185bd1ac2) (w 0x344a528c9931ae6 0x5e42d48267065e 0x170c6b08543090a 0x26922d4c0110b7a)) (q (w 0x257c1978c610e1e 0x7b40fb854302e2 0x5ca630c8c11b26 0x5742b28543071a) (w 0x33ac6b241739182 0x1e940b985b90932 0x31844398d4b0f96 0x1b1c4d08a510b52))))) (q (q (q (q (w 0xedc4c983b51a42 0x35744c380110766 0x1b9a0b9c983131e 0x260c4c38d5d147a) (w 0x5cc4bd8daf1ab6 0x5ce0278d5b032e 0x5cc6b6852d0e29 0xb740568b3e871b)) (q (w 0x129c25288531332 0x322a2d4c0750932 0x36c420e879f164e 0x230443989a50b52) (w 0xed452e8d7f16da 0x16a61dc83b3076e 0x214c4cc82dd0d69 0x126425384a50cea))) (q (q (w 0xecc1da841d0bca 0x1fe46b78db10772 0x24942d487cb0f4a 0x260c027838d12f6) (w 0x5cc0cb898f1ab6 0x257c2b58abc871b 0x2d7c38e8737134a 0x1ca44d289a116da)) (q (w 0x16a61db83b50e3a 0xdc44d0872d12bd 0x19dc5f487070dd2 0x26945b68b5f0ad6) (w 0xed42d489990382 0x263c0b9838d076e 0x5ce6ad8983032e 0x65e3d388270dbd)))) (q (q (q (w 0x14420e0c07504a5 0x33b44ce438d880a 0xc5c4ce440582e6 0x1c5653683a48b53) (w 0x358a394c6d91b11 0x2492528c99d1b16 0x1ca44bf4abd80ea 0x1ca60b9899d14a2)) (q (w 0x357a2d4c1730b51 0x29461d983b701ca 0x32c430786cf1315 0x16f424c853512f6) (w 0x1e940fb87330b7e 0x13ac54b87c10aca 0x21cc1d983b7076a 0x354254bc89b14a2))) (q (q (w 0x36c077894306b2 0x264c39981f7152e 0x364444d8a5110e6 0x5cc4ce86d112fe) (w 0x17e2528c729130e 0xea254bc4010466 0xd7c37d8b25065e 0x7b42d4895f0e66)) (q (w 0x2946394898714a2 0x33b2592c7331b21 0x29460b9899d14a2 0x2c9459fcc530df5) (w 0x364c0bc8015065a 0x264c2a1858d0b12 0x16f2592c51f0022 0x36445afc73303ee)))))) (q (q (q (q (q (w 0x260c202851f164a 0x5cc4ce804f14a2 0x1dca202c729130e 0x365c4c14a5185ce) (w 0x3682592c115025e 0xe1c39383a91636 0x250c36286e9134a 0x365c46083130602)) (q (w 0x1eec5878a4314ba 0xee41d983b709d6 0x147c4c181f70022 0x2ff2362c52b12fe) (w 0x28dc1d483ad058a 0x157c393889b050a 0x4ac4608c41134a 0x25fc36280db02a2))) (q (q (w 0x23b428f852b1306 0x2af449281f71326 0x25fc0858d88850b 0x36c3e38aa909d6) (w 0xa140ac815b164a 0x7dc1d983b7157a 0x26842d4895f19da 0x13c3948987080a)) (q (w 0x3562027c173133a 0xd5c0c5417386ae 0x250c44d828583e2 0x13ac65180db01ca) (w 0x3964bf83b3076e 0x2b4a202cadb1331 0xc4c5ea894306b2 0x10142d4c73303ee)))) (q (q (q (w 0x101606f853512f6 0x23e4c988ed011d 0x23044a18c8314d9 0x23c4d28c410626) (w 0x263c39d82db075a 0x18244cc898b124a 0x23b42fe86110c1e 0x268436f81f71326)) (q (w 0x147c4c180df080a 0x14ac4bf853512f6 0x23e18c88731b22 0x25fa06fc0151b39) (w 0x269446086d91882 0x160c2c285871306 0x16f426084b701be 0x3642202c9930b86))) (q (q (w 0x3e406c46c58e76 0x82c12847298252 0x23b630086de9183 0x16a40fb84051341) (w 0xc5c18c895f10e6 0x21ca202c08f0d8a 0xc5c18c895f03ee 0x1b1600a8d9a8b53)) (q (w 0x261e12682ad0759 0x37e25b899301bd 0x56a362c9930d89 0xc642d488731b2a) (w 0x263e2c185449317 0x262c52ec10b19d9 0x157c4d0498b811e 0x21cc081889b0da6))))) (q (q (q (q (w 0x226e4c5897f0632 0x23c0c385a90fc1 0x61e676889b1316 0x214c44dc1f502b5) (w 0x32c421184a900ca 0xed436f88270f4e 0x23c4bd86110766 0x21cc0c384051332)) (q (w 0x16a40ac48538632 0xec4592842300ca 0x41c07c8a430f4a 0x13ac43987bb0f82) (w 0x36c52e897f0632 0x61c4bd861110a6 0xedc1da84051332 0x23e6c4808f0766))) (q (q (w 0x35da0c3c7391aed 0x250c0c385c303ee 0x23c4ce8da70d9a 0xcf619e8b84830f) (w 0x23c4ce81871aad 0x35343198998830f 0x16dc2c289a50dce 0x16a631986e6880b)) (q (w 0x13c2a248538e6a 0x23c4ce8187080a 0x1c2c4d24405924a 0x121c4cc8a3d1a9a) (w 0x101436280df090a 0x37e0c3808f133a 0x1b9c363862d194d 0x25ec24c808f133a)))) (q (q (q (w 0x37c2608999097a 0x267451e8925030e 0x3946b340df811e 0x352c3e38aa9009e) (w 0x14744c183b5076e 0x37c294853710e6 0x353c027c08f133a 0x1c1a047c6cb12fe)) (q (w 0x26406640df9526 0x61e67387c681cb 0x141a202c4b30d69 0x40c0c546c5881a) (w 0x8cc128487383d6 0x13e0278daa924b 0x268402786d912fd 0x362c047899d1b12))) (q (q (w 0x10fa027c08f133a 0x1dc0ac408f898e 0x260e24c85be80ef 0x1dca4c5c0db02a1) (w 0x22c21f42f185e2 0x269619586fa9333 0x14d451ec08b02b1 0x2a4e0f6815094bb)) (q (w 0xcc255ec58b0e15 0x5b4198416f82de 0x110c25b8cf29637 0x643d94b258e46) (w 0x2db64e48015001e 0x1eca1c4c389187d 0x1eca5c2c0f9020e 0x1a725eac0f70202)))))))) (q (q (q (q (q (q (q (w 0xb145654c538556 0x8c416482529597 0xddc1bd8af298c3 0xd8e1b188989947) (w 0x329e3288d230b95 0x342224bc4b5092d 0x1cc437d4cb18c0e 0x3c43a74ce786be)) (q (w 0x6440b4ceb81c6 0x33b6442800f002a 0x52679c32f02ed 0x2812684c4b1097a) (w 0x9ba502c6090c22 0x3c6744d138656 0xac1254ce9941e 0xb4125402b806a))) (q (q (w 0x33cc0d540358072 0x22c297815a99e7 0x129c0e185b29a43 0x20f626c883c9a9b) (w 0x13ea6a7c63711b9 0x188446e4d5787ca 0x2b0e56185e89ab7 0x17a26adcd5b1209)) (q (w 0x3576102820107d6 0x348e3288d231941 0x7fc6afc3c50b9d 0x131c3594d61840a) (w 0x2ace55984f69ac7 0x21a26b2c1e10751 0x72c5c54d678632 0x35be08382fe9adb)))) (q (q (q (w 0x2fa263bcc770bcd 0x1f1c6a54d738aca 0x7dc1d64d758ee6 0x80c26c87729aef) (w 0x15ac3804d79840a 0xc5c48a4d7b8dd2 0x183c4804d7d8d9a 0x1b5c4804d7f8dae)) (q (w 0x207c3f488f51ac2 0x1b3448a86df0db2 0x35fe36689151afe 0x7dc448855511f9) (w 0x1b645a78b4111ea 0x4bc09487990102 0x35fc4788523155a 0x24546b38d7d11ca))) (q (q (w 0x1b6447a47998d9a 0x1c943468b929acf 0x1c560f087149b13 0x362448e8c41116e) (w 0x318436c8b7911ea 0x242c0fe82db0dae 0x1e6447c86d31232 0xc64434808b1672)) (q (w 0x23946bf88f10c46 0x1b3448a88dd1afa 0x24043058d228f33 0x1b4c48c87991222) (w 0x1e6636b86cd122a 0x320c5bc8a371831 0x23b448048b79a1e 0x24543cc89050dae))))) (q (q (q (q (w 0x136c3b948ed8d9a 0xfcc3cd87530dd6 0x13c436c88f5078a 0x242447480050406) (w 0x1fa42e78ca10cb6 0x1b4c48c81ff103e 0x2c9c2f485e708f2 0x180410288ed103a)) (q (w 0x1e6448286d71202 0x1610086cd122a 0x1ba43758b5b0d11 0x196c48488e904b2) (w 0x207c3f48ca10ca2 0x179c23c86d31232 0x23b440e8b270bd2 0x1b5c4808601040a))) (q (q (w 0x1b3448a8799120a 0x35e46b342058402 0x207c00288f9040a 0xc4c48a400591da) (w 0x1447086cb040b 0x1234205425991ea 0x187412944db8bea 0xc4c470465b85b6)) (q (w 0x19444884689800a 0x18b431989011942 0xc4443447998bfa 0x1016348840491d3) (w 0x2452348c79911b9 0x35746ad46898d12 0x23b618788e48f33 0x2426002831111c1)))) (q (q (q (w 0x23f248acd4f11e1 0x96468f88fd8aa6 0x1418788e084b3 0x2d6c12c88e496b7) (w 0x306634685ee84b3 0x1e62348c7e90d21 0x9642fe86910fea 0x23841028259122a)) (q (w 0x24244344205800a 0x14d456b4205840a 0x1a4629a808e84b3 0x11ae23582930cdd) (w 0x14ea3ccc5350fc1 0x1f860aa81510116 0x24564788d611201 0x81448c86c70d11))) (q (q (w 0x328624285c2840b 0x246230cc6191831 0x23d428e88fd91fa 0x18cc36586e70d8e) (w 0x239439b820511f2 0x245260cc8dd16b6 0x23d42fe862d0c6e 0x18346b049158d96)) (q (w 0x1b2c47a8c191222 0x1b24290890111e2 0x343e10288f90dce 0x348e396873911f9) (w 0x1b2c47a89151a1e 0x2d6c472877d0fda 0x348c47a477d91ba 0x1447088ed0d96)))))) (q (q (q (q (q (w 0x314412483ae91db 0x30cc06d891d02b6 0x242c0fe820305f6 0x23c42af889103d6) (w 0x23b436489010c6e 0x7fc3be8c191222 0x23e429286c71232 0x23d400288e1040a)) (q (w 0x7fe5ad88e50d96 0x2b2c60883811239 0xccc1d783a90576 0x157c44881eb03fe) (w 0x7f41008621120a 0x240436588f51216 0x306448888ed0d92 0x2d6c47286c71232))) (q (q (w 0x1447088e911ba 0x1b1c68f88fc800b 0x1b2c47a890910d2 0x2d6c4724005800a) (w 0x1fc0ad4005800a 0x7fe0948aac83fb 0xda100c35f160d 0xde0c784ef0daa)) (q (w 0x171a002c0050d11 0x1c5c41042038772 0xee60858b84840b 0x8020ffc52303fd) (w 0x180462e42018e62 0x1a2630e8c608b8f 0x32623bec35710e5 0x183447748218bfe)))) (q (q (q (w 0x21ce0088cfa90d3 0x2272448c44f1649 0x190c330489d8012 0x22de39288b68cc3) (w 0x329a46ec2c5130d 0x18343d148e18c16 0x11ee2bb847a8f47 0x1352332c56b0cc9)) (q (w 0x227226ac4d70886 0x15ac62444d780f2 0x11ee24e847a913b 0x239621d803b1605) (w 0x23a649d8079133d 0x23b62a385510881 0x322a477c2f109d5 0x63a478c7f50f8e))) (q (q (w 0x1bea47ac6fb08d6 0x33ac47648f988ce 0x93247ec00509d6 0xfac2f249018c5a) (w 0x33da484c5c5120b 0x27dc65f490b8556 0x245638d8da49223 0x1f5248cc4630cdd)) (q (w 0x44a48ec12f0252 0x16024c3c0110012 0x13e22c0c7530fa6 0x194c2e54b0787d6) (w 0x5da592c6bf0786 0x2d6e0d881b303ae 0x143a2875d01e5 0x4a407c81548e8b))))) (q (q (q (q (w 0x14ac0fb815a970b 0x15c42b689e09833 0x23242b588da9867 0x15b44264c339866) (w 0x27e430789b69893 0x1a5c3894995932a 0x666328819898a3 0xdf459e4c61941e)) (q (w 0x310a59ec1230af6 0x582645c57b06fa 0x49c40c4b6b96d6 0x19345f94c998256) (w 0xb5442b4bf38bf6 0x215e25284ab136a 0x5400780191045 0x32842de4ca790ba))) (q (q (w 0x47409287449943 0xe1c5ff4cbf8236 0x1a9c13b866097ff 0xe2c05c46618d46) (w 0xacc1478d128173 0x6b456a81890316 0x174030850895ab 0x14402a850899f7)) (q (w 0x2fae5f587069a1f 0x173422e865515e5 0x2d3222ec0050b9e 0x15ec5594d1387fa) (w 0x28f469941198232 0x15dc5794d238a6a 0x16ca6a7c0050ae6 0x14053445b88b6)))) (q (q (q (w 0x58e0028162814f 0x2d92605c0051815 0x143a74b65800a 0x1d2e002874a8e9f) (w 0x1dda003c005000d 0x140554777800a 0x1de600287788157 0x96a3bac0050ee9)) (q (w 0x144be425b800a 0x2bce0028af292fb 0x328a06ec00501b9 0x146754ca3800a) (w 0x222428c89dc800b 0x145c298887a99d7 0x3dc4cf451799d6 0x188431689f299d7))) (q (q (w 0x26fc29288789ab7 0x3dc080899e9abb 0x359e00387769ac3 0xafe25782bf15e5) (w 0x12be36e85171ab9 0x357631b808b04a9 0x21826bcc0850495 0x11026bec9bb094e)) (q (w 0x31da6bfc4eb000a 0x31de2e286770bfe 0x5626c5c4a517d5 0x5440c4d9180ea) (w 0x364e4f48019001e 0x365633484bf0d5d 0x10726cbc74f0881 0x300a6cdc49b07ce))))))) (q (q (q (q (q (q (w 0x7bc1d54c0397fa 0x94c017824c8757 0x7dc28f85c29b3b 0x2e6e1048b9a9b43) (w 0x30242e54da38bee 0x4bc68781529813 0x1c0423986a29a1f 0x204440e8a570cfa)) (q (w 0xf9c27a4da7904a 0x8cc6b44dab8aee 0x36be1e08d969ad3 0x4246d8c52f09dd) (w 0xb421c4db387ae 0x24da6dac3d709de 0xc446764db98c42 0x114c22784490a6e))) (q (q (w 0x19346dc892a9b77 0x36f46dd89e89b7b 0x1b9a6ddc6cd12aa 0x36ee1cf8dbb1b72) (w 0x36ec6dec3131425 0x37065d585fa9b7f 0x370e50782db126d 0x18446e14dc58c16)) (q (w 0x154c37d8a169b8f 0xb7c5074dc98c96 0x15420542df90ba 0x372e18c8cec90bb) (w 0x37366df86d912a9 0x91632682451b31 0x19342fa80610be5 0x17c0ac8dca9b33)))) (q (q (q (w 0x114c227844900aa 0x374611f89369b9f 0x36643268dcf0bf6 0x157c50b4dcf9426) (w 0x54408186d3115a 0x102402a805f0a7a 0x373c6e885fb085e 0x27244aa864d1b32)) (q (w 0x27a44c1841c9b9f 0x1b7c41385530f4e 0x1b4c4888a17078a 0x26d420584ff0dae) (w 0x114c2278449085e 0x10724c1c3e50bfa 0x154c3d389e90efe 0x1b4c50b86df104e))) (q (q (w 0x114c36b8911078a 0xf944da844f0892 0x1dfc31189368eff 0x2eaa6e9c5fd1426) (w 0x19346e985fb047e 0x352c6764dd384d2 0x20744568a431682 0x276426c86df0abe)) (q (w 0xf943bf823d1972 0x374c2fa85f31756 0xe7c1ce82690c9a 0x1b4c50b8dcd1392) (w 0x255436b89111b8a 0x113c22484531b7e 0x329a3bfcdbb1426 0xaec16c82db18c2))))) (q (q (q (q (w 0x2d06229844f0892 0x19342fa89830bf5 0x352c08188849307 0x13642af8a43115a) (w 0x32e436f89d9103a 0xbfc2f989b507ca 0x2eac11c823f1682 0x9a4326877f1306)) (q (w 0x37143698a171392 0x37346e786d71222 0x25541cc839d073e 0x113c22484531b7e) (w 0xfd211fcdbb1426 0x22b21facba30f2a 0x260e081877f8abe 0x37025a0c1231879))) (q (q (w 0x5440ad82450a06 0x9a4326810705fe 0x20f44da4245988a 0x311629885391392) (w 0x30f42b2856b19bd 0x20f44da85351b26 0x284c229844f0892 0x85c49b4c45988a)) (q (w 0x27da630c10705fe 0xe646e44cb98dae 0x147c4e48d93073e 0x114c22784490a32) (w 0x40c3bf89c89b77 0xe1c2d2477f8216 0x114c2278a1b19be 0x31141218bd899bf)))) (q (q (q (w 0x1dfc17f820b0446 0x27244888a130c02 0x276436c86d70d9a 0x113c22482631b76) (w 0x8fc5018c6108a6 0xe643698a17073a 0x90c1114bd9873e 0x98c3bf82ff02b6)) (q (w 0x2f643698a1718c2 0x2f6636b839d0732 0x2f64622c31312a9 0x564069815a98c3) (w 0x36fe12489369b77 0x98c16c80a10319 0x24dc1cc839d0892 0x4ac0bc86cb0226))) (q (q (w 0x5640ad8dbb0f1a 0xe74229826d1b7e 0x318450986e717b2 0x1b1c50b4263873e) (w 0x27246de855f0733 0x1fc456815b0212 0x2554131839d1aaa 0x337a131c93717b2)) (q (w 0x364c4ec84d9113a 0x14dc29289c9136a 0x113c22485310a72 0x283c6de836d08a6) (w 0x280c1cf893705b6 0x98c5ec8955047e 0x98e3028dc2847f 0x372a1cec6e91499)))))) (q (q (q (q (q (w 0x11242278453047e 0x2f6618f8954913b 0x255221ac6770869 0x284c630c6cd0622) (w 0x114c11f8ced113a 0x2bca11fc449089e 0x1c84386489d8cb2 0x36fe094815499bf)) (q (w 0x2046e0c1091831 0x37263698a169b87 0x31126e5c64d0e19 0x364c2a989c90db2) (w 0x284c2298449089e 0x372c393864d19be 0x37246224dcb847e 0x337c5098dcb1b9b))) (q (q (w 0x284a6e5c23f0c9a 0x373650b8dcd0d8e 0x110413c83250ef1 0x1db42e681611962) (w 0x1fa45248b270a82 0x1944406880b053e 0x1a9c2e28c11086a 0x18b4254891117de)) (q (w 0x2a9437389b50bfa 0x1904229844f0892 0x373e37486771326 0x9e4192854115e5) (w 0x584658829f0b9a 0x171460886510eda 0x181c37489930c82 0x295c38186c91222)))) (q (q (q (w 0x202c3f48a49164e 0x12a45f786a7101a 0x114c22784490c0e 0x27223b6c6e90cee) (w 0x14b46c98dd38aa6 0x373c3b689b50a66 0x373e229844f0892 0x46446981e70b7d)) (q (w 0x14d428d8ced13b2 0x159424c84ab13d2 0x295c4088be9153a 0x1b7c40e88251486) (w 0x19dc229844f0892 0x4666e78a130dd2 0x126425585b913d1 0x20445f48a9d0aca))) (q (q (w 0x19dc40e882514ae 0x98c08c86df0dd2 0x372c50d8dcf1426 0xb6465382db141e) (w 0x24dc2248453089e 0x2b6a08ccdcd0576 0x12a454e880f1646 0x373c5098119136a)) (q (w 0x113c16c8ca70576 0x373433b844908a6 0x286c49b82db141e 0xec5a141199b96) (w 0x56421f856b0ae2 0x22c418853917de 0x134c4da84ab0c6e 0x329c39c876d1b26))))) (q (q (q (w 0x19dc2248453089e 0xec3c64263941e 0x36ec0ac843f00be 0x22c3cc8535087a) (w 0x12a44fb89b50c5e 0x319454e86510932 0x1cf436f88251022 0x113c65382631426)) (q (w 0x1bcc33b844908a6 0x284a131ca1b141e 0x17fc30289f70d92 0xb6415d82630edb) (w 0x372c49b82db141e 0x98e08c83a31b9a 0x364c591c6cb1ba5 0x114c22784490e72))) (q (q (w 0x27dc36b8bd8994f 0x20944088c650ca2 0x1db46538a130dbe 0x98c6768a1b141e) (w 0xb6c6e58dcd0232 0x113c22482bb126e 0x187c373411988a6 0x280a131c1191406)) (q (w 0x1b9a3b6c1191b72 0x102c4f487390a3a 0x1db42f98d991256 0x464501844f0c9a) (w 0xedb 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1823994134176776196),(5,117658348609669),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,126033025614159698469126149),(21,792726454290980997),(26,792726454291046533),(27,65289853472988666008936596),(30,108312969494662),(38,128450951049373550557331463),(39,67),(59,7969898751338826875015),(61,99135754586077220420763656),(71,72846340934460285912645768),(77,6936754982421794029701),(83,389300641935207681905832873525591345864708),(85,3189150858733424164177580376726053472253952017),(92,77077212287142677800280218),(100,7674552683927042113669),(104,1042370297902406326266942881811),(110,20605184092936967036127233118293770244),(111,38387453493361538668937248),(114,62871706577752443885592712),(136,954848893111279751),(140,129205569724519),(152,9150553421901131186296),(155,117658348617879),(157,633896030576466281221019943071),(161,210474592166713568188476604424),(166,1035941177416278153),(175,1071983718195863687),(176,14020088513050473963580),(177,2150128559605231334346751075393563),(183,855787295844065427),(185,8449478080004202143892),(195,12654952880505891864644),(203,22079807592),(204,37783396483985287550468113),(207,279807698323500494243930701892),(211,122060287959175),(219,309521886228262385869476298788),(224,8560081976655523029127),(254,7969754636150751002757),(255,1040449724912705683),(256,1139543210634780829),(257,222108194734179),(258,1148557009375518910),(264,1842000837849948164),(270,69521536635570077278847113),(272,810742502202318980),(273,1026915284316102788),(274,1026919682631049348),(278,1324114368627269638),(282,1121523314164293729),(283,126455515504774),(287,129205569839281),(290,39050758145171390387171249776718037125),(300,9445818456958035034265),(301,1751958533056086060),(305,77380439992349647716229297),(319,126941195826498353548787724),(322,8301904127413720400020),(325,68915708509049480019157140),(332,13208337187768912715823),(333,1720444884831576111),(343,113260906021007),(351,1248986025796747394734326425294449235749904430),(361,77380144857947019029061768),(362,8633945523490613641361),(363,8892384591956164354210),(367,1058452027183333392),(369,999917878962168015),(376,126035018141776923609833493),(378,9445818456959042035872),(379,1032473428562000832011971362869),(404,128150638163960843855085594),(413,810733703222796349),(414,14020088513050473668653),(420,117268165960611931365933084),(425,9335106447525364908189),(433,9334917296341484306460),(435,9298023808193998979227),(444,14093884496543291498527),(452,1148521271623147677),(454,999917328668999815),(458,7708226811039982178460666096820289),(460,16712032380),(462,14093884498193834369086),(469,77378373754336014173970577),(472,80273342496835),(476,815235655193903188),(477,887298196832829572),(478,896305396087570564),(487,11953868506667541897220),(488,11953940565911115702276),(494,954875284611965060),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(505,12027664488512367419398),(506,2150187984958800258232302042628102),(507,12027736550504854511622),(514,77380661380308926490812592),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(538,314474553079782138637319651376),(544,15053020595190753755202),(546,923326993851793540),(549,932334193106534532),(552,986377388634980484),(554,119860593524899),(557,1585320401457225760),(558,3969686470582679748221268326546125840978395172),(564,307042983687519092713074475052),(565,131957302001805),(570,886471457437845056170932953120),(573,15237582624165011775561),(575,9445818439365111021737),(576,12654961887705280823366),(583,314474553079800153585719427120),(587,71939277553794800009076881),(599,1121515609998917656),(618,1080987069898621072),(619,8523422693281852891271),(621,70126220897290830721892486),(642,122608969900183),(647,8191327264457543114887),(651,977398225181523992),(689,12147720299),(691,119688342092277903713206338),(698,122407650373614628820762655),(704,2555846082366163931527589801771038),(719,1148557007630377119),(724,1153058409979510953),(739,13208413752811003355174),(758,77380661344274631443931270),(759,1148554810150944999),(777,1085494519158849702),(778,1121523316177813670),(780,140204444623079),(786,9445881507353757745305),(789,15237479035876493942854),(799,15975623494759893843988),(813,8892371081156141301896),(815,13429788193594314162220),(816,500916249433740747871160036878566971506754),(818,314466089639706037113791438870),(823,1080994217999302828),(824,76171182140357687318487176),(825,1135037413527748780),(835,13503521126143398363182),(836,1085494515534733448),(837,13503584176538181550126),(840,72846340934452039239540872),(845,1080995317645164718),(846,1144046262788145326),(847,1144045712428351662),(854,15385071003414905258020),(866,69521425955105635424600198),(906,579414275993122874328551252121),(916,968373436022988947),(930,163423802254450952530827460612),(931,16711122969),(932,1153058409375604889),(933,1787965337157812228),(934,14352044320389790793794),(935,1842008532686258180),(936,105563317248024),(937,14499618272979467206722),(938,3547445),(939,1860053722890649650),(940,13134550210374361784388),(941,14942340130748496445506),(943,3350805),(944,3137895),(945,3350811),(948,3547423),(949,3350817),(950,1121525513254871217),(951,3252519),(952,3350823),(953,1878068121400131634),(954,1783483730447679532),(955,1819512527466643500),(956,1842030525603495980),(957,3187015),(958,869294244422172825),(959,1058445428503257213),(961,2576138397908276708165766120521750),(962,14020088513050473570349),(963,12950091770787864870978),(964,3252549),(965,1040453574210543817),(966,129202415255684),(967,3547457),(968,38388007008281438160666684),(970,3252551),(971,3318085),(972,8301940149613870915732),(974,80273342496875),(977,309519165702320285048851537928),(978,3481929),(979,3514697),(981,92368775725188),(982,1026900988382969956),(983,136901277941812),(984,900800198816596040),(985,954843394345042004),(986,864771401797632064),(987,1134987379439861884),(990,1481731012152557588),(991,3449173),(993,2535581006341135234069834351542292),(994,2924887),(996,3449175),(998,116558702551137),(1000,12147720276),(1002,1143994578694602878),(1007,3514721),(1008,5030592243528567645568295047970964),(1010,1080944183911415920),(1012,3416421),(1013,3449189),(1014,3481957),(1017,309521886228302928163606331430),(1019,3449191),(1020,3481959),(1023,1026918033095172228),(1026,963850593599782998),(1032,3481969),(1033,1035908187637710950),(1034,1157565308677881920),(1035,684627416702812184),(1036,1008886589873487968),(1037,810728206269186100),(1040,13208440776058035019846),(1041,657604719426961424),(1045,1080995317645303982),(1046,4464575988282216226838),(1048,9187383865151929393300),(1049,16711385140),(1053,3137893),(1054,31133566489239492302766102),(1061,1117012568181407864),(1062,4464621025928227135520),(1065,1121528813467664553),(1066,9408893443614701092999),(1067,495234353247934537439352987729),(1070,963883583378350217),(1076,111225787599526599590420497),(1081,8486475169636828758163),(1082,574473093641759578005508784260),(1096,77078319244940828349309135),(1101,8302007694811383079048),(1102,20771479616327491572077834781940203566),(1115,77077913385024565716205728),(1117,36573843403006862235525142),(1120,1044928033423687717),(1121,711649014467035166),(1134,77379812613877415105822880),(1136,4612231016111485501508),(1138,574473094970082794893888102536),(1140,9150490364358582894712),(1141,1080989266169765993),(1142,15053020599039514230850),(1143,8458606640825314068308624958464037),(1144,8438116297492067398187389888905289),(1146,633901773527669405504108732564),(1148,1153060606586691772),(1150,56494339996462971996124668918069895174),(1152,9187509969790390550692),(1154,108202919607636519910301769),(1156,108202919607636520111628361),(1157,1144046262788169905),(1160,1026940575633997924),(1162,1148557009039663261),(1164,1080994217999343788),(1166,9371914347487110922366),(1169,279805582297411222430007156758),(1170,8560329674634894049415),(1171,72846082639502610793832584),(1173,1121527164670107745),(1177,1035937876733272169),(1186,8486403092793753395252),(1200,9445881505702947012766),(1214,983027757818548728225922727940),(1216,8855473082259450224692),(1217,8670784950298683088981),(1218,9371972920119111884869),(1219,954862087519248519),(1220,8855464075059792781364),(1221,720660063086247957),(1222,9371972920119112179817),(1223,123709756727450),(1224,8412616104406569263134),(1226,1080989268317249641),(1227,8412670170691841892436),(1228,70125667467947571225632921),(1229,9298240002412830990441),(1231,1116972980930379896),(1233,1080990362527146085),(1234,1153060608667017403),(1235,8412616116501197168692),(1282,1080990362527146057),(1300,12618036868861838114889),(1301,12618036870511105556559),(1302,1153058409375408281),(1303,846776247090651269),(1304,1720444885033271358),(1305,1720444885033271327),(1306,1540282755446382614),(1307,9408893426020367302818),(1308,1720444882952806462),(1309,9408852906269245710496),(1310,7969898756287098986646),(1311,108313439240333),(1312,1148536666665377990),(1313,3383639),(1314,12654934849062871531528),(1315,1720444885033295903),(1316,3416445),(1317,631416522429015963489000358022),(1318,14093884496544566927422),(1319,837758051981418645),(1320,1878068121400131637),(1321,8302039248048467902494),(1322,1540282755446104086),(1323,3383679),(1324,3137917),(1325,38386604875566957466009631),(1326,8301940149613870915734),(1327,1540278907021344799),(1328,3121521),(1329,8744567407048492089396),(1330,136351589564536),(1331,12147720312),(1332,1157562001754161216),(1333,8302007698110253547656),(1334,8633945526239057166495),(1335,7969862721992052097160),(1336,13208364209916567396422),(1337,1121515614495211592),(1338,977365239832674376),(1339,1121515614495309896),(1340,977365239832772680),(1341,977347096280104984),(1342,8006697660041149349940),(1343,3137913),(1344,1544781406935744532),(1345,9150310206077084893214),(1346,1157562001888608320),(1347,136902083248192),(1348,869283249036984350),(1349,65287639638491247896166430),(1350,1148557009173881022),(1351,1544788004810915872),(1352,3137889),(1353,8301741982433502462088),(1354,7121258459103539544200),(1355,1044962120633229447),(1356,9408852909568317464736),(1357,1148554809748234456),(1358,111225640025578959729721392),(1359,977365238222078024),(1360,1157494381789249600),(1361,2941271),(1362,1153058408301666473),(1363,9445705830128274702366),(1364,3416405),(1365,1049444274347475008),(1366,1040450275608436886),(1367,1720444885033402462),(1368,123709487833241),(1369,115465033918161135642271766),(1370,7933005284632488460420),(1371,9298185943824139755625),(1372,8006751703237483102272),(1373,9371923354684687646792),(1374,1153061708313141463),(1375,9408852905719019782279),(1376,7121168378863580069916),(1377,257522661627167870579594543126),(1378,57429843203460139597349006),(1379,136905372737737),(1380,689132662241525788),(1381,8633945523490613698722),(1382,8006697660043565269044),(1383,7822288786995836600404),(1384,972894631259349140),(1385,9445818439364976648352),(1386,38884421972781735581290032291088875668),(1387,9445818456959042003104),(1388,8006589573650897764380),(1389,206716307120201),(1390,7379386762146062336052),(1391,14130714927699797540944),(1392,3023207),(1393,136901278269492),(1394,16711122996),(1395,9150274193224595308596),(1396,139104864895060),(1397,16979525716),(1398,139100301197364),(1399,16979230772),(1400,8855126288044705611828),(1401,262470492037476332793191841836),(1402,16979525684),(1403,136902620020788),(1404,206716307038281),(1405,846776247359185044),(1406,9445881489758954447001),(1407,1121495271651156020),(1408,14093884491596093440062),(1409,574473094970082794893887996036),(1410,1053947328648847525),(1411,12618036865013211799574),(1412,977365239832690760),(1413,2924885),(1414,8855464059666629992472),(1415,3514709),(1416,1135023664531251224),(1417,6641553030194527731764),(1418,7822144650911939199040),(1419,7895931627206777421888),(1420,8892375584755768656008),(1421,855787295844049043),(1422,725165861937872960),(1423,725165861937872926),(1424,127554691555464),(1425,136904969265249),(1426,107598567378292547061915721),(1427,3383655),(1428,2941285),(1429,1720444882952871998),(1430,7121159368915345899656),(1431,77380587593335931865440432),(1432,314473344153958015459305963568),(1433,8892344075504450019488),(1434,1040442026653720711),(1435,77380144857964063808397509),(1436,8560158544446727987336),(1437,9445818439365110866080),(1438,1720563082667417631),(1439,77380587521266241387331744),(1440,4464580491881843695647),(1441,689133764974657566),(1442,7822108621017824526366),(1443,77379886400860856299806865),(1444,8892235973167320187016),(1445,9445872482559699689625),(1446,1013430327178879174),(1447,7969898762884168753285),(1448,954862085438447668),(1449,9445881489758954578080),(1450,9482747966750613733440),(1451,7969714102104837128325),(1452,9371954918370892693659),(1453,4503234731298638596562915014361230),(1454,2271904730338006202848682145497134),(1455,9335065933273479258265),(1456,1724930340168548422),(1457,3449161),(1458,262468981064678267941168398340),(1459,105565196288025),(1460,11990861078954968186946),(1461,7708197100478707265419444872511524),(1462,981901280825409620),(1463,8560081976655388745861),(1464,120410952949917),(1465,13134568226422340083780),(1466,136904231616608),(1467,3514711),(1468,8633945525140149616802),(1469,75263048623324056102576276),(1470,8412616123095850721344),(1471,1540282755446382662),(1472,5192920853161189796119410466488524),(1473,12618144956902162473030),(1474,7969961813278951940243),(1475,77379886400854259230040221),(1476,14093884498192089227295),(1477,12987016787982039646225),(1478,810733700538114069),(1479,1153027620096827559),(1480,127558852092039),(1481,5192920853161189796119410466226348),(1482,8855464086055177527368),(1483,8412616116498780954676),(1484,3547447),(1485,8634116660276118233255),(1486,6936818032816711508108),(1487,7969862721992052097172),(1488,940942028867007175288410374204),(1489,14610298737421724516418),(1490,72845455238512379174199438),(1491,8633927506343123763357),(1492,7084401004151520624668),(1493,95668787273862),(1494,3023201),(1495,99136086627470547662479430),(1496,140202430685341),(1497,2924873),(1498,109963242962969),(1499,12886376473),(1500,6936696433976766767237),(1501,1720444882952634419),(1502,869299192425062449),(1503,136903559659545),(1504,9445818464106941358256),(1505,16711680025),(1506,7822131125819473125460),(1507,118761684983831),(1508,6936696435076882399379),(1509,29319919505397767626555414),(1510,8191210140627843006487),(1511,716158662482231443),(1512,39881383643390443131807643919503704200),(1513,279803768798001336046537932822),(1514,7822126636516986896468),(1515,972865490711134341),(1517,4868332964281059952614886513688712),(1518,7748766872050519959116362566647870),(1519,138551351017525),(1520,124825649627337670324174870),(1521,633896029395861152452834492561),(1522,9482761497890326970421),(1523,633902377769060657947357741201),(1524,14093884496544566927454),(1525,314470926191642825358326612016),(1526,41210733388109899868707539066578862216),(1527,314474553079809160784370073648),(1528,6936754982421794029713),(1529,77077544288009656045191330),(1530,5172593872878760172897590335242388),(1531,9372062948129113825311),(1532,869298644079460476),(1533,1121495273731760180),(1534,8633945525139679756445),(1535,1153061707440464031),(1536,314470925933311840535187865622),(1537,633896030576466281221154160797),(1538,103366240018453),(1539,1144046262788087982),(1540,267426484283635815526437519368),(1541,314470321470415540720478142508),(1542,7261949420530040974526888299511846),(1543,1148541614534877334),(1544,38388006967746293204910118),(1545,7969745628951496278151),(1546,1720444885033213983),(1547,13171484235866900856880),(1548,8301994206003069091976),(1549,9445746394416463552672),(1550,267426484283635822124312592404),(1551,633898146528692006745246269599),(1552,77380144799411771631329440),(1553,1860038328989687839),(1554,7969898751339095335045),(1555,7047444454062500708488),(1556,9372081014208897974367),(1557,1153058409979633880),(1558,1121528813870391512),(1559,9445602264932722991264),(1560,77379886400857008009109649),(1561,1144031963700273247),(1562,3088727),(1563,14315051745353585434628),(1564,25703686248),(1565,4464580491881843671062),(1566,4464580491881843695638),(1567,855787295844065437),(1568,572025877991956511),(1569,4686036011203080994878),(1570,15772057721),(1571,8855473099851636269140),(1572,36574175444400188403482655),(1573,23019331688),(1574,38387859353252509715259414),(1575,99136086640974748669059080),(1576,1148544913472209071),(1577,1144046262788145329),(1578,77380144857962415681773744),(1579,8302021240249378193558),(1580,1153027618216861757),(1581,9298023808193663434908),(1582,13208364209916567396390),(1583,27918278760),(1584,16712032281),(1585,257517220870620737397615394824),(1586,111225861386506744800010288),(1587,140202632265839),(1588,15975173135897138167840),(1589,99136086640987943144554504),(1590,6936718953624775065733),(1591,13208332683068834390054),(1592,1724930340168548374),(1593,702645113142812696),(1594,58337644480900823717158936),(1595,38387564200851427920691238),(1596,1153045214161797215),(1597,9335106449725394895010),(1598,1135011022027219100),(1599,1720444883154198590),(1600,1134993975838171159),(1601,9445818439364506919072),(1602,633902377769191254640641196191),(1603,9298185943824139460677),(1604,111225344864159682825683021),(1605,4686036011203080937503),(1606,1657386792460812336),(1607,968373436358566035),(1608,9150454357554480742416),(1609,1720444884026662943),(1610,1148536666665377993),(1611,9150589481488032718968),(1612,8264857501485405077600),(1613,981897982156210240),(1614,53199119357155448965939336),(1615,435807185773826451725500874887),(1616,1153045214162182304),(1617,314468809833471633322033012780),(1618,107599010140684363213062212),(1620,208924121587772),(1621,14020097521898996146236),(1622,1148557009375576286),(1623,574473094970082798742581878982),(1624,13208377720165357969481),(1625,869298644079050780),(1626,77380661380308928101482672),(1627,13134568226422474448964),(1628,15772065892),(1629,14020088513049668231213),(1630,99135754568059523376398344),(1631,26296571781038489540403204),(1632,1040449725718405270),(1633,38388007003775639711367199),(1634,13909313446075121041416),(1635,1603340298196131908),(1636,1720444884026376251),(1637,579421832775745762476176982148),(1638,2150187984959095415146879673450502),(1639,1148550411701772454),(1640,981902380337037398),(1641,77077913385040509440196770),(1642,77077913403061505019486370),(1643,14905473675745324285998),(1644,1153061708514517214),(1645,9372080983420290474079),(1646,1148539964663324862),(1647,1148554810150625470),(1648,111225344855152483302244369),(1649,869298644079370268),(1650,869294244891959444),(1651,1139543212715155613),(1652,1080983771162443888),(1653,74959193782878819228614776),(1654,981897982155882520),(1655,9445881515601102094542),(1656,65289669010057028514799751),(1657,4503234731599910820776388678795406),(1658,53198639737299335484866695),(1659,1144046262788169902),(1660,12027664488512367419431),(1661,999917878961823879),(1662,23690420328),(1663,1076486768202145926),(1664,981886983952621719),(1665,1121528812863561921),(1666,12986944728737324933137),(1667,77379554490087314904653984),(1668,8634089656273023344775),(1669,77379554463060768935116959),(1670,27649843304),(1671,67103352950413652806238343),(1672,1724945734069534770),(1673,8523409192380991725769),(1674,14130768977492731273276),(1675,1540282755446382623),(1676,972895727079465095),(1677,12148080764),(1678,972865490711117959),(1679,1121523865665151129),(1680,7859218291844841676948),(1681,1013420427815624854),(1682,9408924951216752156825),(1683,38387859393790403114434591),(1684,1148554809076883646),(1685,77077913385045457242562722),(1686,537330964155319238861564067982),(1687,9445881489759759753369),(1688,12618036868861838041110),(1689,168),(1690,14093884496544566853711),(1691,272378244514564324466885181462),(1692,314473646385435442613838397520),(1693,633902377769191265085330546845),(1694,99136086640974748669124625),(1695,77380144848956865694474416),(1696,38388007003780587782389822),(1697,1616862093402554430),(1698,881516070650823149021578166292),(1699,13134590746619634556964),(1700,77380144799411771564171424),(1701,1540278906820018201),(1702,12986944728737324982289),(1703,2576128491667288936085707345477676),(1704,633896029395852145253445492884),(1705,1121520017173127321),(1706,7969754636151019479173),(1707,1540340480276619286),(1708,1031427680908943508),(1709,1121524411662123108),(1710,9187383869000824160409),(1711,107598235323386772274618404),(1712,9150292209824074612856),(1713,72846562344937564032016560),(1714,9445602264933595340953),(1715,262463237744553761983627837444),(1716,1044962121572753543),(1717,972895730300936327),(1718,12987016787982039621649),(1719,846776246755074181),(1720,9445818456959444771017),(1721,14094316844858177626215),(1722,36875853451942889156657177),(1723,9445746381771072995481),(1724,6494015113553259995281),(1725,14093884498193632993367),(1726,9298059812248247607377),(1727,462801633109047799366691630839095225655302),(1728,9445881516150320775343),(1729,633902377326325282232486584470),(1730,12987016787982039638033),(1731,118761685901462),(1732,42374254129622143326086140134291800236),(1733,2576145827361938038853907807453232),(1734,8302007716801951219860),(1735,9187491964736656031892),(1736,7969754636150751019143),(1737,1008926177124515936),(1738,77380587593335931865243849),(1739,262470492037476332790507159556),(1740,129208187412615),(1741,99135754568063921825587268),(1742,1044931881915957381),(1743,12101681162681919782980),(1744,9445746393866908999833),(1745,589330189420618157237992784041),(1746,1153060608667033757),(1747,113945944521174806136946767),(1748,7969898756286629200020),(1749,12618144951404268740681),(1750,6235715653377287422097),(1751,17614096571487847391846150224063021060),(1752,959377234703098004),(1753,117111478493317),(1754,7969952820925856006277),(1755,8302007697010741919892),(1756,136904970150119),(1757,972865490711109768),(1758,16644923445),(1759,7969961801733610045587),(1760,8301994206003068993669),(1761,8301994210403799998597),(1762,8670839006686471856229),(1763,8670839006686471856201),(1764,15772065916),(1768,129208254079143),(1769,129206844366945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a439c853304c5 0x19343b6861f1256 0xb7a131c1191406 0x9b44878857094e) (w 0xc6450942df936a 0x112467682630edb 0x364a42bc453089e 0x1b7a5eccd1f1256)) (q (w 0x1b5c6224ca79b8a 0x2f62653cca713ee 0x19346538a131b72 0x280c229844f0892) (w 0x36f2653c8570232 0x1124227845317b2 0x46450188570c9a 0x2f6627087728893))) (q (q (w 0x13da6e2c10102a1 0x18846de4dcb823a 0x4645018449126e 0x1c4c39385a48893) (w 0x64459e8a1b0e1a 0x13c4229844f0c9a 0x15945e684f88b4b 0xabc4e48b7f09b2)) (q (w 0xf945d582d90db2 0x9a42fa85f31b32 0x234c0f0844912aa 0x295c326844f0b4a) (w 0x280c653881d1486 0x2f3642b823f0232 0x366607c81070f19 0x4402f805b16b5)))) (q (q (q (w 0x3e4093815496b7 0x17d26e6cb4f077a 0x373e08c8a030c9a 0x280c1fe8bcd13b1) (w 0x34b40ac4bcd8232 0x2eac16c823d0176 0x373c5e6840b025a 0x78411f844f04d2)) (q (w 0x3e40bb4bcd90ae 0x2ec06181510206 0x9b413481ad0362 0x78411f8453089e) (w 0x2e141de40bb90ae 0x4b405d84ff17ae 0x2ee42b81e1121e 0x2ec205842f1b99))) (q (q (w 0x784227890f179a 0x11244aa40bb90ae 0x295c2d240bb8176 0x2764653881d1486) (w 0x2ee05d88d3047e 0x2f5c1d085050b79 0x7dc5c283bd048a 0x2ec1fe890f0a3e)) (q (w 0x11244aa81191406 0xf1465c40c390ae 0x30c4f482df083a 0x1e9c224895507ca) (w 0x284c6e38ca7104e 0x2ec1fe89b504c6 0x272205dc1191406 0x11244aa80bb0db2))))) (q (q (q (q (w 0x15945ad88d28177 0x20745218b7f14be 0x8fc229826d194e 0x10244ec83e510ae) (w 0x30e08c8a030176 0x5442d281e111a5 0x20740858a4314ae 0x8fc2248ca712aa)) (q (w 0x276402f805510ae 0x46450180bb0812 0x17ca05dc0c31392 0x2fe2061c5fb1ba2) (w 0x193406141778abe 0x2ee05d81191406 0x55a061c05d1825 0x255208cc12901f6))) (q (q (w 0xef211fc6cd061e 0x7a40a9810101ee 0x91618b8a1282a7 0x98e05d831712e1) (w 0x25c4131823f1425 0x9f42e640bb8176 0x4b40a8426384f2 0x9e63268abc84db)) (q (w 0x62a11fc23f12e1 0x10d213ec18d0066 0x85c12842df8bfe 0x69c362442f80fe) (w 0x11261f58c0c886b 0x25c2229c5530731 0x152c1e74245848a 0x13fe0968508879f)))) (q (q (q (w 0x11222d2c0611ad5 0x1032224ca43164e 0x19ec57946c580c2 0x243e37486f890af) (w 0x27a45adc4531391 0x14c63738d1f0a62 0x22125e6c7e70b95 0x27a2298c53118c2)) (q (w 0xc6c442853708a6 0x1b3436589551392 0x114e373853112e2 0x27a43968b23142d) (w 0x8fe11f84530e72 0x18cc49b44539b72 0x2412298c23f141e 0x1f243fb8a290d7e))) (q (q (w 0x25c62b58d7b1082 0x1c0a50bc6cb16b5 0x2c8e33b86e91a2a 0xfac1e2862b1799) (w 0x1b2c2b289d91392 0x17f42278cef04f2 0x171431b89b50d42 0x285c4f484531406)) (q (w 0x18b44fb83990ca2 0x2bca13cc531047e 0xa7c65d84a1064a 0x1a9435181610a82) (w 0x31746588be9073a 0x2c9c52b880d106e 0x172c3f387e90fda 0x1ba436589c9078a)))))) (q (q (q (q (q (w 0x194413c8a1b0cee 0x27dc4da85c50732 0x264c320862d0c6e 0x114c501823f0bfa) (w 0xe4c52642798a62 0x202c42181610d4a 0x1fd459387f91492 0xc9637486770ca2)) (q (w 0xe4e2e58bb30839 0x8fc49b86e104f1 0x9e60828154847f 0xe6632a865315e5) (w 0x2412229cb6117d1 0x114c42086bf0fee 0x114e1f5867717d2 0x1db2298c3c509d5))) (q (q (w 0x1c02315c885047e 0x1ff2329c56f0d02 0xcdc37c476d84b6 0x1ba45f447fd8dda) (w 0x17141e288e0910b 0xd5c0bb88ac920b 0x328c6a78d34926f 0x22b42a786570cb2)) (q (w 0xccc1ab8a0f0df2 0xdec1d683a50e76 0x264c320836d06ee 0x18ac0fb86e90176) (w 0x14d420585fa93ef 0x19346cc8bab02aa 0x18ac0fb844f04d2 0x54402a815e942f)))) (q (q (q (w 0x193429589c91306 0x18aa0afc62b03ee 0x9042f9477f8efe 0x57c50b840b0bf6) (w 0x544278844f0c9a 0x7dc3bf81550a6a 0xf1c3a7415f8c56 0x2c1c2118125023a)) (q (w 0x11040af8a0307d6 0x26d44e484d90ab6 0x54429a852b00ca 0x7dc4c9864102aa) (w 0x13ba0afc77f0c56 0x1ccc6d240318062 0x56403a8d988483 0x912227c62b02aa))) (q (q (w 0x24dc4e44245847e 0x1fc10b8c1905fe 0x57c093812b0f1a 0x28c4381847d0ae6) (w 0x1e9c60a89f711a6 0x209c5248a4314ae 0x1dfc36f881f103a 0x8fc509862b04d2)) (q (w 0x1e320afcdc90dd2 0x2e140978d9903fa 0x57c4ec851f089e 0x34cc315824503ee) (w 0x27a411f8a13188a 0x1b642af89c882bf 0x1c9c1d78357115a 0x2ec1228dc903ee))))) (q (q (q (q (w 0x57c50d89e90c56 0x57e11f8a13188a 0x32e2122c23f1b79 0x9a611f8a130c1e) (w 0x2ec325864d1ac5 0x2ee0af85fd13d2 0x2ec507860b1971 0x8fc5098269136a)) (q (w 0x9144aa40bb82be 0x40c3f040bb8176 0x2fa435c85e682bf 0x4543f042458cee) (w 0x3712134cc3d0206 0x1b646e9444f80fe 0xc4c05d89551b92 0x55a05dc23f1426))) (q (q (w 0x148c6d4423f8212 0x18ae2918a3c88fb 0x13e213cc1eb04f1 0x4943a7464187ea) (w 0x193638c870e8c97 0x1102387c3cb0eb1 0x1dfe3a787598a96 0x232a1b1c35906c5)) (q (w 0x1aa23c6c1db03e2 0x156c22048ad84ea 0x10da469c5730aee 0xa2a49bc61b098e) (w 0x365a4aac10306ae 0xeba4c1c3c707ce 0x222a4c9c3590e66 0x25524dac86f0da6)))) (q (q (q (w 0x15746cb495583d6 0x2ae24e4c0ed0a9a 0x16fc2de8499084e 0x11e435149d992d2) (w 0x7dc4c949e988e2 0xde637883789327 0x80a4fbc6ef0881 0x280e1f383eb0eb6)) (q (w 0x2e8a507c2030ead 0x27ba509c55b0a96 0x286e4a68a178da6 0x260a2b1c56312a5) (w 0x223a1e0c3c107da 0x1cbc4ab4b5b83c6 0x19dc507472f929a 0x3844e446ff8dfe))) (q (q (w 0x7dc5fa83a881c3 0x1b3c4a749c98176 0x28de05d8a36941f 0x29b2137c0bb04dd) (w 0x2ec5c34a6d8176 0x2e1e05d8b9296c3 0x2e9a1a9c0bb06a5 0x2ec5bc4b938176)) (q (w 0x2e9e05d8bfc96f3 0x307a5c0c0bb1701 0x2ec5824bab8176 0x2d1e05d8b46960b) (w 0x31ea09dc0bb0275 0x2ec6424bb38176 0x2f8e05d8be2979b 0x2f9a007c0bb001d))))))) (q (q (q (q (q (q (w 0x2ec16a4be78176 0x5605d801485ab 0x215200cc0bb0031 0x2ec66a48558176) (w 0x2ff605d8cd297f3 0x30c25fac0bb17e9 0x2ec16b4c0d8176 0x22de05d88b685af)) (q (w 0x332a609c0bb1a55 0x2ec6a84c1f8176 0x311605d8d3a9863 0x3422565c0bb1595) (w 0x2ec56a4c618176 0x1c5605d871495ab 0x300a63dc0bb1b11 0x2ec6d14c038176))) (q (q (w 0x2ee05d8b9a990b 0x1a2a5cdc2eb0ead 0x2a240a8429d853a 0x32e609387b6994f) (w 0x27241d682ab16f1 0x2e6a65dc72703ee 0x79c43346ed8dda 0x22925cdca8910fa)) (q (w 0x1c42665c1eb03ee 0x2c1a388cbf51976 0x56c0a88ab9022a 0x1942128ab897eb) (w 0xe9265dc15102aa 0x3c40d4cd38576 0x25a44aa88a499ab 0xd224aac87d129a)))) (q (q (q (w 0xd5c1d4425b84b6 0x6400a88128693 0x188c21b4d09801e 0x1c9c1c383489a2b) (w 0xd2c565434983ba 0xe1c39383ad0752 0x2234433887d1736 0x22ca695c86b10e2)) (q (w 0xd2646c89ef0692 0x34b6393872513d5 0x2b4a1a4c34912ed 0x223269ac35703e2) (w 0x89c62e4d3b8632 0x358e18989569aa3 0x26ea6b5c31312b5 0x25026c4c9ef0f32))) (q (q (w 0xc4c4ae4d998626 0xb6c641813a9b47 0xd5451b4da58e76 0x36f61d683af1b73) (w 0x2de46e2ca370751 0x36f66de82c5059e 0xeb41d7835b146d 0x23fc69689eb05b6)) (q (w 0x3726189881a9b8f 0x1e3445281e7111d 0x278c0b988a48f1b 0x6400a8cd482e7) (w 0xebc1678a369b9b 0x7dc3884dcf8752 0x30fc56547118e4e 0xe1c6e8c1eb074a))))) (q (q (q (q (w 0x85433385d29ba7 0xc6443846678c52 0xf7403f82549bab 0x376618c89b49baf) (w 0xe926edc3130de6 0x377e5368ddd9596 0x2bf46e7834f1595 0x1c6c47188bd03c2)) (q (w 0x3c00c87aa9bc3 0x379656583ac9bc7 0xd741a78de7946e 0x2c4c6f4c71b1b9e) (w 0x7dc6f44deb91c6 0x2b060f08ac09bdb 0x6c461835f1a5d 0x37a400b800d0026))) (q (q (w 0x952461c71b1582 0x6c2697c715042a 0x33ce09580b719e6 0x21ba6f7c1ed0f31) (w 0x249a6f8c321063a 0x13e2493c5350116 0x17142e74df387da 0x360e1c58d829beb)) (q (w 0x2e3443280ef10dd 0x31461c58c509bef 0x37ca5e6cd831799 0x2d6c4524d83824a) (w 0xd4c37d4b1f963e 0x34fe31a8d3e96b7 0x1b4c6f9c3191115 0x25da6fdc5531bf3)))) (q (q (q (w 0x28bc1ab8dfd862e 0x1f84093812b0f6e 0x236449e88b303ae 0x1b4c06d86dd09e2) (w 0x15b42d584e31bf6 0xaa6ffc5550aa6 0x2e40d782a9055e 0x2e4c0c280950716)) (q (w 0x1fc10b8a2f007e 0x49c09587b7001a 0x22cc08181d70fc2 0x37ec36988d9127a) (w 0x138c6ff84eb077e 0x159436e84d909e2 0x15542a9856d0b56 0xae36f881f1552))) (q (q (w 0x61639381f11b79 0x7c4154c31710e1 0xd5c3938dce9bf7 0x37ec435831710e2) (w 0x37ee699831910fa 0x37ee6fd831910c9 0x1b4c6fd855f1be5 0x1b4c1a44dfb8056)) (q (w 0x36266c4893c8693 0x16042ad83170691 0xd26015804f0a82 0x232c4b483571ba5) (w 0x30c26e9c92f11fe 0x40c3be83570e4e 0x13e408a8cba9bff 0x20744138a430f4e)))))) (q (q (q (q (q (w 0x374c6ff86df1977 0x374e58f84d90206 0x226439388931b79 0x2c7c6e98895114a) (w 0x374e3f0892e912b 0x11cc23b83171129 0xd266fd802b0692 0x7dc0f18317117d)) (q (w 0x1edc00b871088e7 0x1fc03a86d312ee 0x312c27c811502a2 0x36f2388cd1b09b2) (w 0x25dc3db87270026 0x1c4407c81070da6 0x286c23983171a36 0x157c2ae858108ee))) (q (q (w 0xac2a085650692 0x2c721a4cdfb009e 0x351c3204473862e 0x14ec3f48a430822) (w 0x10468e881f103a 0x194440c820b0dbe 0x5cc6e380d705fe 0x1b74278877d06ae)) (q (w 0x229408186d313de 0x5cc18b896882e7 0x374c4f7800b0ab6 0x229408184730da6) (w 0x1b7426c84f109c6 0x15e40c8804f0a82 0x286a0b9c123125e 0x37ec01581730abe)))) (q (q (q (w 0x2ec5f941738692 0x22621a8c35106c2 0x7dc0f68473862e 0x19442e845798abe) (w 0xbfc4b5820b0b03 0x40c1a886419ab2 0xd4627c83e511ce 0xd44388c6d716f9)) (q (w 0x1fa45218b0712da 0x1b7c4b9881f103a 0x22564b184d90e46 0x1c441a88cd912e5) (w 0x1fa452183eb12da 0x136440f881d1976 0x22542df849912c6 0x1b7c6ff81030f32))) (q (q (w 0xac6998123062e 0xd240b985650af2 0x1c9c6de402b9bf6 0xac44984730693) (w 0x37ec2af8d330af2 0x1b4c4bb402b82e6 0x11ce18b81f706a3 0xd222bcc6d31165)) (q (w 0xd442dfc6d31236 0xac68d8473062e 0x62a015cdfb02e6 0xc64437417381ae) (w 0x379a44ac02b08e7 0x1c9c6e7834d06b6 0x312e18b89409437 0x7b447189211436))))) (q (q (q (q (w 0x253444a855f112e 0x312a65dc02b0aa6 0x256c490856d1bc2 0xac4a688951976) (w 0x371e05880c69a37 0x16ac18b8deb1281 0x225465d895b1a36 0x382015c02b1242)) (q (w 0x1e9c275841d07da 0x136440f88271552 0x3dc0808818912b 0x2b040eb88be9977) (w 0x37860b4826e9a37 0xd4c0c7818b012e 0x379e00284ea86a7 0x37ee0ee81f1117d))) (q (q (w 0x2262700c1f11435 0x258a701c1f703da 0xaa55ccab9147a 0x1944356402b8626) (w 0x82c36f8a21103e 0xbfc39d89ff130a 0xd5c3cc8c311ab2 0x368c0f681030efa)) (q (w 0x154c4f8893f12f2 0xc64446855f116a 0x2572356c3170056 0x1ab451383130da6) (w 0x1b4c513402b8056 0xc4c2a989b48d5b 0x12343854da38632 0x22cc0af8d6a9c0b)))) (q (q (q (w 0x45409188c31582 0x1b7427884e3187a 0x34cc2aa85530b56 0x57a461c02b1b46) (w 0x366268dc8991a36 0x230c2a989770da6 0x25445158ba29187 0x17241e684d70e96)) (q (w 0x5400d43cd89b2 0x230a515c00f0032 0xac61e48c3862e 0x21bc5a08d2a9b47) (w 0x230c0158d330632 0x381e08a8c3c9a57 0xd242df855f1125 0x22922dfc1f71bfe))) (q (q (w 0x27bc2af8ccb04d2 0x13c427186d30b7e 0x59c3da42698dba 0x54456a801d00ea) (w 0x157c06d8899197e 0x1b4c388897709d6 0x13c26c881f1552 0x78c2c9811511ce)) (q (w 0x16fe2088123117e 0x1b7a65fc16715a9 0x22fc0f18ab90b7e 0x25a46d181150246) (w 0x230c6958d3304d2 0x157c44b42698056 0x37ac50d895b0b7f 0x2c4c4a088e3129a)))))))) (q (q (q (q (q (q (q (w 0x230c6958d3304d2 0x230e0b3881a84d3 0x54456a807f00ea 0x14d45354ad591c6) (w 0x34ae36b8c8694d7 0x368e26386350d69 0x10ec21c862f1231 0x9a248cc08b0a6a)) (q (w 0x1c2a134c313062e 0x31441374deb8d36 0x378e00a8de29bff 0x1ab269dc2691a75) (w 0x9a44ae89f10aa6 0x2aec51e89bc8d5b 0x109c36b89849577 0x329c43180650952))) (q (q (w 0x218e46d84111b5a 0x218c081855f1169 0x288456d88270f4e 0x2aec09188db1b4a) (w 0x1b4c5138c3d022a 0x257435685ab03ee 0x24fc69d891f0056 0xc5c189826912f2)) (q (w 0x82c32785cc8057 0x1ab62a98dd884d3 0x21fc10584e90b01 0x31d406d8d5905fe) (w 0x219c5cd8da5110e 0x207c3f4887d10d6 0x34cc18c88638dbe 0x3754015857b0d5a)))) (q (q (q (w 0x6bc02b81ac930b 0x2cd442e824a835f 0x19d411985fb080e 0x2aee0b48dde880f) (w 0xd5c14282ff0426 0x2aec53681ae850b 0x1c0c2038880835f 0x84c1678ca3073a)) (q (w 0x3f440b81af04e2 0xd5c4438a2f050a 0x21ac43388651b4a 0x13c43c6831910fa) (w 0x15ec2b286ad1a66 0x1ba42ad85770ae6 0xecc2af881d14ae 0x2aa426c898509d6))) (q (q (w 0x375401586df103e 0x101e55d818a850b 0x101a142c28508e5 0x37e23c6c3a5059e) (w 0x284a142c473050a 0x345c43149858e96 0x1b7c40e8a430632 0x31360918c4c90c7)) (q (w 0xa1435688631bf1 0x177c1fa46ad9a66 0x47418483c10eae 0x1c041d9804908f2) (w 0x290c52b84eb09ea 0x20742ad854b1552 0x310c36f8c3d103e 0xc2601584d90dd2))))) (q (q (q (q (w 0x375414286ad1bf2 0x3264465428588e6 0x66441145df9ba6 0x4ac3d687b10fca) (w 0xb641218ca7024e 0x35646d287150576 0x1e6417f82170426 0x1cec69a41999512)) (q (w 0x160444788d50d5b 0x233446283c50abe 0x85c2ef87990332 0x138c17f8d590416) (w 0x1fa454486dd09e2 0x1bb20ccc6df103e 0x353c1ce82038406 0x22bc32886591946))) (q (q (w 0xa5c44788a51b4a 0xd5c5bc855f0df2 0x2a2426c81990666 0x1d6c40e8a571492) (w 0x1ba436f881f0ab6 0x15ec02785770ae6 0x338a0ccc02b0ad6 0x81c13282ff02ee)) (q (w 0x12a444a41778332 0xb6445986df10c2 0x369438a8407143e 0x1b4c4dd8c29190e) (w 0x84c10b85df0f32 0x138c17f8d59040e 0x13c37e86dd09e2 0x15ac2bd8a890aee)))) (q (q (q (w 0x3820ccc1770056 0x1b7c40e8a431b06 0x6641ac8cb31b12 0x13c26c80db02ee) (w 0x15ac2bd8a890aee 0x280c3ab40e18056 0x1d3c08e82ed09f2 0x2a2c56c83c7078a)) (q (w 0x10403a812b09d6 0x223c55488d31486 0x207c40e855b0036 0x1b7c08180f9020e) (w 0x1364374855f02ee 0x15cc2bd856b009e 0x13aa0bbc0e10056 0x1b7c40f8aa91a56))) (q (q (w 0x6641ac89ef0f32 0x15ac2bd8a8909b2 0x6660bb80e10056 0x5dc015856b142d) (w 0x1bfc20986608bbf 0x1d3c08e82ed09f2 0x110427583c7078a 0x2aa452188110eb6)) (q (w 0x2074412855d1376 0x2a2c36f8535103e 0x10403a812b143e 0x30a445987b71b4a) (w 0x1bf426c84f10da6 0x2a242bb8573009e 0x384015856b0af6 0x41c07c810302ee)))))) (q (q (q (q (q (w 0x246a070c5df0332 0x34cc0bb80e10da6 0x2ec2fa40e1850a 0x1c0c30e81690cea) (w 0x2264651896d0316 0x157c4b9865d0b8a 0x2df432085d10b9e 0x3564105821312d6)) (q (w 0x5de374804f05fe 0x1946a78bf50405 0x25cc4ec86510cb2 0x78c2b286fd0e7e) (w 0x15ac4b4857b117e 0x15cc3ad8a430de6 0x5420ccc04f0aee 0x32fa101c0750256))) (q (q (w 0x1a240cc455d824e 0x1fc5fa896d0e22 0xa5c101855d0f6a 0x157c37c88991752) (w 0x13643cc81770666 0x15dc2b985650dba 0x25a445f81e311ce 0x207c2ad8a490fd2)) (q (w 0x207452b8a430dd2 0x15ec36f88270f4e 0x22620bbc02b0ad6 0x5dc08181998abe) (w 0xa1469980e106a2 0x225c04d840681c3 0x238c093881b0abe 0x2b5444b409b8406)))) (q (q (q (w 0x1d2c1e384eb01da 0x54403f881b019e 0x13c26c8d830136 0x1dca04dcaa90406) (w 0xbb432880ed9406 0x1cec1f6874f12ae 0x206c09d84f9003a 0x2b542ae82c5022a)) (q (w 0x1be444b8ba706b6 0x2e8c04d83330abe 0x2924469855b1486 0x1ba436f881f103a) (w 0x15cc2b2804f09b2 0x80c4a088e30aee 0x1e644a3857b117a 0xa145898d33129a))) (q (q (w 0x26e070802b0ad6 0xebc0bbc2cf14d9 0x2b2c09d45df9aca 0x177c1ae834f0c83) (w 0x3b427c46598e66 0xf143a7811d05da 0x2a2c29a8947078e 0x206c02080750256)) (q (w 0x225c275810101ee 0x2aa4469855b1486 0x36c40f881d0abe 0x256c374809b0dbe) (w 0x2c4c4a088bd0cb2 0x15cc07088e3129a 0xac26c856b0af6 0x26e142804f1a66))))) (q (q (q (q (w 0x155440e8c231581 0x313454440e18dbe 0x26c142802b01c2 0x4540af857881c3) (w 0x16ac2a98c3d0aaa 0x3b636e84f109c6 0x57e17f82430749 0x15e63ad8c4f19ad)) (q (w 0x21242a584e907d6 0x57c1ab855f15b2 0x19404284790546 0x5440aa84f5155e) (w 0x156c5218a570f4e 0xdb440e8827022a 0x310c18486df187a 0x3b4027802b09b2))) (q (q (w 0x34cc142809b01c2 0x544536815e8ddb 0x84c10381151902 0x57e3698c3d05fe) (w 0x287c4308d2b189d 0x5446d28dad00ca 0x209c08a8c810f4e 0x1e6448d86df187a)) (q (w 0x57c1ac89ef1b12 0x26c07080ed0dda 0x285a0afcd33050a 0x4741e040ed81da) (w 0x1d40ac85351376 0x13c45987b70a9a 0x290c27584f5022a 0x30f440f881d1552)))) (q (q (q (w 0x3b436984d90dbe 0x8bc03a824a81db 0x41c18480ec8783 0x57c06d810301f2) (w 0x26c1428d3301c2 0x4540918d1a81c3 0x138c4b48c3d0aaa 0x22fa076c6dd09e2)) (q (w 0x34cc07681e31682 0x57e070809b050a 0x109c42884a90d0d 0x2141f582a3100e) (w 0x36ac557875b00ca 0x152c274815109ea 0x156c5218a570f4e 0x30f440e8827022a))) (q (q (w 0x136462183090dbe 0x3b43cc8963009e 0x34cc142802b0136 0x3841a880e102be) (w 0x13ac208871086a3 0x207c08a8aa91572 0x36c26c86df187a 0x57c07685ab06a2)) (q (w 0x26c1428d3301c2 0x7ac2aa889681c3 0x1f82076c9411626 0x1b7427884e31c0e) (w 0x196409188bc82bf 0x13a42bc435192b6 0x2abc2ad82a30a96 0x295c0278c430612))))))) (q (q (q (q (q (q (w 0xac6d588270f4e 0x207452184f507d6 0xd4404d84d90dbe 0x5440328085109e) (w 0x25044718c3d022a 0x3b40af8799128e 0x38469982850136 0x94c314822482bf)) (q (w 0xf3450743518496 0x1d40ac853b023a 0x290c40d84eb0082 0x45408080f71552) (w 0x151c44b881f103a 0x155436f8c3d0aa2 0x136427884e3129a 0xa14076804f0dba))) (q (q (w 0x36c184895b1a66 0xf36070809b02be 0xf3432c8c4d1179 0x57c06d830912b6) (w 0x384471894101da 0xac69982850136 0x26e1e38dae8057 0x1572070c7710459)) (q (w 0x22c53540ed802e 0x98e131839682bf 0x3732142c6b90e09 0xaa184c5870b22) (w 0x2c7c0a8402b862e 0x2d821e3c0db01de 0x205a1e6c73b05b6 0x19fc35244e9863e)))) (q (q (q (w 0x38c07889848a9b 0x291427a457989d6 0x1b3c43f459187d6 0x3674112824c8ddb) (w 0xae189802a8dff 0x28341998cd31919 0x79c3698da51952 0xdb41b889e712de)) (q (w 0x1c0438188d10ad6 0x290c52b8811167a 0x207c40e88251492 0x1914324890d0dbe) (w 0xac4a9802b126a 0x1cfe0818dee8e23 0x154c455818513cd 0x25bc2b1890d0abe))) (q (q (w 0x28644a98935062e 0x207a2b1c02b0e22 0x136432486df14a2 0xae01585630c8e) (w 0x31ba2b1c2c5174d 0x17e2323cb071546 0xcc226dc62109b6 0x14cc552471181ae)) (q (w 0x17140c38b069093 0x14dc0aa41878ca2 0x2eb4353485183da 0x223e310895090c7) (w 0x28f244ac71f1091 0x157c57248ab8a72 0x234e5308160918b 0xb2442f8a1d10d2))))) (q (q (q (q (w 0x191c5034985858e 0x92c4ecc2270462 0x1fc1998b93130a 0x4ac4cf8217145e) (w 0x280e08a8917024e 0x280c507c3151111 0x13644dc855f1162 0xac62088d70dd2)) (q (w 0x285e39f8a0e9407 0x22c2501ca030056 0xac5018a3d8abe 0x49c095899e9407) (w 0xd5c57d840694c3 0xb3c02e824a880f 0x16042b2820b035e 0x14452187ed146a))) (q (q (w 0x13ac09c87bb0f82 0x298420380db01a6 0x245c26c8357145e 0x29ae08a84f10056) (w 0x310446b83c5147a 0x16d421c4aa38056 0x29b40d783a90b6e 0x23a402e805f152a)) (q (w 0x28bc06983bf0272 0xd5c39f840714d6 0x245c6d28a1d09e2 0x2a8c4dc8a3d0056) (w 0x25d45418da5143a 0x245c2a989ed1406 0x4e60158c4111ae 0x267a501c68f0be9)))) (q (q (q (w 0x80c0a8807f179e 0x7745078a6b8206 0x2a0e0158c4111ae 0x2a0c551c55313d9) (w 0xac51e81390056 0x97467b85fa9507 0x281c0d785bb0466 0x28d458383e50aca)) (q (w 0x13ac3dd8a4309f2 0x138c4dc853d078a 0x40c06d84d909e2 0x76c20380fd133e) (w 0xd5c517802b122e 0x28fc21c4ab98d5a 0x16dc2da82d900b6 0xea41d281a9031a))) (q (q (w 0x76c5368abb035e 0xe743b08c5c80b7 0x89c1b68a070cee 0xb3c54a83a5166a) (w 0x287455c88e900b6 0x46c2a989ed0d5a 0x3f4081899f1112 0xd5c0ed8a2f080e)) (q (w 0x310446b86fd122e 0xac54189750272 0x18e202dc02b147a 0x89c217824b0592) (w 0x2e4c6288a070c8e 0x298410b8a2f00fe 0x26e408a85c9122e 0x12e4261884a8273)))))) (q (q (q (q (q (w 0x164c09c8a0e885f 0x4e60158a2509b2 0x92c25cc7a51b3d 0x2c1c10582270f96) (w 0x281c1f5883d0c8e 0x1a4c1648b870c3a 0x172401584d90e46 0x21442f4761878a)) (q (w 0x82c408824b10d2 0x5844c281b7106e 0x11dc3b8875891d3 0x28d46c18b07045a) (w 0x2e64521830d09f2 0x1ae42e587f10fce 0x1af61e284d90d7a 0x156c35e89d911d1))) (q (q (w 0xa5c3b08a1d0ca2 0x13641998b9306c2 0x1d66379802b122e 0x336411c85050bed) (w 0x1c8c346861d170e 0x82c41e8a070b92 0x141601589b9022a 0x9bc352832f18cd)) (q (w 0xe523b8c297057a 0x201c3b886bd0d16 0x28d423b85650aea 0x203441b818b09f2) (w 0x1fa43f6855b1486 0x287432885810fce 0x82c109883d0a0a 0x7b41b7875905fe)))) (q (q (q (w 0x4e409b88d70206 0x13c448b804f09b2 0xf1408a8a250de6 0x9ba09bc02b1372) (w 0x2f8440541398712 0x25d450b81368713 0x245c02d8a25030a 0x5b413741378056)) (q (w 0xbfc10980d90ec2 0xdbc3d18759143a 0x235c4cf885f0246 0x19403f8075010a) (w 0x40c0f6815114d6 0x245c0c289750de6 0x26e450783c50056 0x245c512818512ea))) (q (q (w 0x25d409b8a170056 0x289448b804f030a 0x2f3a02dc02b00b6 0x16c551413781fa) (w 0x2d3c530405b8056 0x16ac4448a7b03c6 0x16c51e416d9372 0x5b40af405b8056)) (q (w 0x31a20b6c13f1372 0x38447641858586 0x2c0433e867f061a 0x2992070c7071776) (w 0x267a02dc02b00b6 0xe56101815100fe 0x27ea282c073193d 0x16e015805b0dae))))) (q (q (q (q (w 0x15d6311840111c9 0x17ba35ec1ef0749 0x22923acc6210d2e 0x1dc62a987618abe) (w 0x1e8e03f80750f6d 0x1fc64178a570739 0x16a474cc41119d 0x1ba46ba405b8d9a)) (q (w 0x222a4c2ca1f110e 0x1dcc5bb86e91a96 0x261441087f50ff6 0x23a450449858b8a) (w 0x2766113825091d3 0x1a9214dc29b0a99 0xc5443b4a0f84e6 0x34446644a1792c6))) (q (q (w 0x141251fc6f105d6 0x8a42f3450585a2 0x195c44e467b8cf6 0x29963958848913b) (w 0x12a40ad81f5109d 0x30741c9806501b6 0x25444a285c51812 0x2e5c4a7894709b2)) (q (w 0xe4e01589590a6e 0x80c535c1271035 0x2a0e29b8d5510a2 0x206c10580751249) (w 0x2a0c06d80f70f86 0x22f444b8b1f1aaa 0x1c7c4ae8c410abe 0x19441c986210dce)))) (q (q (q (w 0x253429b885312ae 0x253c015895909b2 0x16c4378553172e 0x255c0c389508727) (w 0x16fa0c3c6330c42 0x2b2c53683a9069a 0x250439c81e7059e 0x22f44718255062a)) (q (w 0xa241d749259882 0x892541c1e70276 0x8e414084db0012 0xc544a087391506) (w 0x2494105883d12a2 0x253c4a388e309e2 0x257462088bd0236 0x25145228b068473))) (q (q (w 0x225a492c94712a2 0x8f45b048c5918a 0x24944628b9109b6 0x19418a89410e72) (w 0x257462088bd0472 0x46c0c388e309e2 0x251c4a78b970726 0x136402d802b12b2)) (q (w 0x191c10589d88473 0x313a323c4d9107a 0x213c407806f16c6 0x1be15d82d90d4a) (w 0x300c1058b8d0f85 0xc544a0806f04aa 0x17bc4ab86750ca2 0x191c4a886190eb2))))))))) (q (q (q (q (q (q (q (q (w 0xe4c08d818711c6 0x13644a3894f172e 0x25644a682390e3e 0x225a037c02b00b6) (w 0x2ffc60188bd0286 0x136c11e83151282 0x19449287591722 0x13c411c871f00de)) (q (w 0xe4c08d818711c6 0x25644a3894f172e 0x16c4a684d90056 0x50e39c8bb680df) (w 0x154c02d806f12b5 0x2564364805b12b6 0x225a037c05b0056 0x206c0c3c55f0202))) (q (q (w 0x57c4188dbb0256 0x257462088bd03c6 0x94a11cc08b112a 0x154c4a6423d90ea) (w 0x256456682390727 0x104402d895b0056 0x50c424423980de 0x21bc037802b12b2)) (q (w 0x256c1c9805b0472 0x1ae422e406f80b6 0x11ec3cf8d9a8287 0x225c1af89408473) (w 0x2564363806e8727 0x206a02dc05b0056 0x1be0f68c251b76 0x28722f7c53710a5)))) (q (q (q (w 0x7dc56b480f85b6 0x16142c7884a90eb 0x321c6cf8646912b 0x1f2c3d283eb13fa) (w 0x191e26c89bb160e 0x280a492c5391549 0x23ba4ecc3ad055a 0x2c1c41e87c71552)) (q (w 0x20f62e283c509b2 0x1dfa477c30f00b5 0x13ac4f483ed01c6 0x290c3df881109f2) (w 0x83c4178835106e 0x156c1e281b702c2 0x1dfa501c4d90ca2 0x203427c89e907da))) (q (q (w 0x3c43f387e91486 0x1ae460e85cb01c6 0x13641e2855b1406 0xaf42a640e38ca2) (w 0x15360958cb881e3 0x10ec21f8483081d 0x280e1f588208eff 0x29162bb83ef1a6d)) (q (w 0x1eda541c31b1115 0xf642e94a9580be 0x15722e9c62f0436 0x245c0aa83950b6a) (w 0xfb46cb439583ba 0x3a41ca88888abb 0x1dcc3fa4ab981b6 0x2b366aa87b69583))))) (q (q (q (q (w 0x2f2a56bcd4318b9 0x15b443083e50956 0x23640da81e91606 0x13c45bd88310016) (w 0x22c29c8637022a 0x23940808a9495b3 0x14e431b8ad901a6 0x2a045144ad98116)) (q (w 0x113a57dc4d9078a 0xa9411b4b3d83ae 0x2d0612a8251054b 0x2c7e4528b1f1aa9) (w 0x157c3da80f71131 0x1e14651870296f7 0x15cc417855b108a 0xfac5f08b770aee))) (q (q (w 0x136433b8b0708a6 0x6940c54b8d8dd2 0x92a5c8c78d034b 0x38c11889fb0436) (w 0x2e4419983a1174e 0x22c40808b8d140e 0x245c027805b0abe 0x45439d8a1d03ee)) (q (w 0x310446b8a6100fe 0x38e0158727144a 0x38c53d8d551479 0x235c0fb813f14c2) (w 0x27b43938a251882 0xc2c38140e38056 0x1eec5938a570bd6 0x15cc08e809b09d6)))) (q (q (q (w 0x114c1f58b8d0aee 0x17ae37484d90cee 0x6be16783a1035d 0x185c4fd83c50f85) (w 0x6bc12581c10416 0x16d42f58a070466 0x267c020807514de 0x113c55c839501ee)) (q (w 0x29744dc855f1162 0x289462088d701c6 0x1cec39381f7143a 0x136448b89ed12ea) (w 0x38e027802b00b6 0x49c3da8d550331 0x310445f81e30256 0x1ce429b871f12f2))) (q (q (w 0x157c3718b1e872b 0x232c09581271032 0x25a439089f11882 0xe5647780e3072a) (w 0x1fc03a8b7b02a9 0x310445f8a8b03c6 0x1ce429b871f12f2 0xf1c25c87c08f77)) (q (w 0x49404d85eb0af2 0x2e342bb8573023a 0x13c26c845307d6 0x38a25ccc410dd2) (w 0x32ea2f5c8ef0dc6 0x17ac5378b9f00ea 0x3104465855f114a 0x1eec4b4872113e2)))))) (q (q (q (q (q (w 0x38e47780e3072a 0x16c1cac3111111 0x2aec0c645eb8056 0x17aa371c2cf0742) (w 0xbbc5db45eb81c6 0x156c2a58af28f77 0x1ce45db88708f87 0x23bc02d82ef0bd6)) (q (w 0xc4443e45eb81c6 0x38c02d85eb1573 0x38c5348a2281c7 0x288a071c8ef0056) (w 0x17ae01580e30aa6 0x25da58fc12311ad 0x38c4778b7b8aa6 0x2eb62a980e29753))) (q (q (w 0x31ac20e804311f9 0x2aa426c8c870472 0x10443e587a50f8e 0x16c11cc6c9094a) (w 0x1b2456c4be1943e 0x15544598be11376 0x13c2718115146a 0x17ac5d48737143e)) (q (w 0x2eb4550856b1116 0x2b66071802b11de 0xfac51486b90901 0x19dc2b5848188a6) (w 0x16cc03581d497c3 0x2aa43d287d918d6 0x143a784eb0f82 0x151c47689830ed6)))) (q (q (q (w 0x13c26c85550aa2 0x47409183e7094a 0x8e451a84f51b06 0x8e62b5804f09b2) (w 0x7ac3e0c5551165 0x8e44dd88ab1307 0x2a8450f888b15b2 0x23bc02d802b175a)) (q (w 0x17ac5d4873701c6 0x172a071c05b0622 0x17141e2883d0dea 0x136458387c70fd2) (w 0x20f618789748bd7 0x235a56cc02b00b6 0x22c45b08ba99882 0x28f25d6c9170abe))) (q (q (w 0x29ec43a4bf59436 0x21d64dc888913da 0x2b2c458834d0bbd 0x31045d6855f11ae) (w 0x28925d6c1f7122e 0x245c0fb8bad17ea 0x38c5118ad91112 0xac5118aa30056)) (q (w 0x2b66188805a9547 0x2a8e02d83111545 0x17bc5db875100b5 0x2eb602d82ef1546) (w 0xf1a5dbc6210dcd 0xf1e60e8c0900ca 0x17ac2e281150246 0x25b45be865107d6))))) (q (q (q (q (w 0x1b9c310862d1556 0x25cc424853712c6 0xac26c88ef10e2 0x16ac55180e300b6) (w 0x1eec02d8bdf175a 0x19dc4844aab80b6 0x2eb636489ae9213 0x23bc555855312d1)) (q (w 0x2aac47789769557 0x158e2b18b609557 0x23a44548bf58bbe 0x22a2474c9070abe) (w 0x23a45058a1b0abe 0x2794440890703ee 0x29b41a68c3e91d3 0x286e5b082cf1596))) (q (q (w 0x21ac6398c4110ce 0x22347008c7297ff 0x188468f886b17fe 0x302615a8b8697ff) (w 0xeb41d7835b174e 0xb6c3b08391163a 0x2fd2611c8ff0b92 0x31043b888cb1512)) (q (w 0x2e9c6e7477191fe 0x1d841c88b1d1513 0x21f43b889f10eb2 0x1d664748bff11fe) (w 0x56406d806518c5 0x1dc629b81f71b1e 0x223460e8e011bed 0x136444389850ca2)))) (q (q (q (w 0x21ac1f583c50b8a 0x23a41e68c7291d3 0x21ac173812310ce 0xf1417784d90ee2) (w 0x1d642f5811507d6 0xf1e1e283c691d3 0x19444f586331845 0x23a443e8123078e)) (q (w 0x13641f585eb022a 0x5821e3c7590b8a 0x2a9c41785df0666 0x13643748c410eae) (w 0x157c44f45eb936e 0xac2f589bd1c02 0x18cc0fb82e70b8a 0x2aac0718aa50dce))) (q (q (w 0x21dc479805b1546 0xf1c53d8aa5135a 0x38c02d802b0eb2 0xeba1e3caa31556) (w 0x2a222f5c1eb174e 0xb141d6475983d6 0x34a23acc759070a 0xb1451b8cdf1056)) (q (w 0x154c1e3482b859e 0x23a612e8c08878f 0x261610382090499 0xf1e02d8311078d) (w 0x1b244f185ef10fd 0x21fc49289ae9513 0x2a8c2a98a88954f 0x45425c4a89878e))))))) (q (q (q (q (q (q (w 0x356c43f89f9171a 0x12e6027805b0c5a 0x2e364f18d1f10fd 0x2a2425c8bf58d92) (w 0x12e65518aab078e 0x2a9c544c62d0dcd 0x157c4534aa794f6 0x240c4ff8e0117ff)) (q (w 0x12e45fa862d13c6 0x2aac071802b154e 0xc442a983c71546 0x2ddc58343c780b6) (w 0x24243b887fb022a 0x28244fe8c8707d6 0x347c50f86210c5a 0x12e64dd84d90bde))) (q (q (w 0x19408a8b2d1901 0x2bec2c8864701b6 0x26ec1e285c909b2 0x191e2f587c08b23) (w 0x1644504892b0d1e 0x15ac48d863305b6 0x164649284b913de 0x16443b8c6c913f9)) (q (w 0x12e44f78239143e 0x16c44589251376 0x2a8c555839101c6 0x8e602d8311078e) (w 0x28242e282f711e1 0x347c4fe8c870c42 0x24944dd84d90d92 0x16460f587588973)))) (q (q (q (w 0x12e44f7891b0f82 0x12e4188888a8973 0x2a8c5558239144e 0x38e02d83c701c6) (w 0x16c11cc7331079 0xf1e01589ed01c6 0x355425cc5551161 0x1ef4635475994c2)) (q (w 0x29bc3f0806501b6 0x13c427181e10eb2 0x1ef62d5802b09b2 0x2ddc17b88450509) (w 0x48c1be8a350f8e 0x1cc450e87bd11ae 0x13642b5830f12ea 0xa161e2802b1112))) (q (q (w 0x14ec142830f1541 0x13c427183c70b56 0x26e407186f300b6 0x1b3c4fd42858056) (w 0xac071828505ef 0x16c0158238850b 0x4045c843c781c6 0x1ef60f5891714c2)) (q (w 0x89c22e86231181 0x19f433f8a070d72 0x2c043828c7f061a 0x235c1be8c9306f2) (w 0x1554458835f0f7a 0x2ddc5cc87e9108a 0x45451a87cf0f8e 0x22c015899d01c6))))) (q (q (q (q (w 0x1fee02d82e70ad6 0x19ec3bb820d08b9 0x1dcc3fc875b0de2 0x1f2c2a885470fd2) (w 0x136451a8a450f8e 0x19dc2e282e70ad6 0x15ac1838c7688bb 0x12ac353477388ba)) (q (w 0xb64593885f1016 0xc2c1d28c5d0576 0x19dc22e877306da 0x3dc4cf84d7140e) (w 0x16c177835f089e 0x1724015899d01c6 0x22c40f587e10ff6 0x1cc450e87fb0aaa))) (q (q (w 0xf1c4f688ef12ea 0x38c01584f109c6 0xe7c3888aca878f 0x17dc129805f077a) (w 0x2c0433a8227140e 0xb9c1be8c93061a 0x28743de88d70016 0x22c441e873106be)) (q (w 0x2ddc5cc88450aaa 0x13c408a8a350f9e 0x15ac317808b122e 0x1176015823913da) (w 0x7ac3f0844f19d5 0x111c05086e28e23 0x2aec56284930b46 0xb3c16c839f035e)))) (q (q (q (w 0x7ac227835f1a5e 0x2e6442280e0835f 0xdf451a87cf16ee 0x1040d788d70246) (w 0x267427884e30e22 0x27b42b586fd122e 0x20f425c8731143a 0x18bc11c89ed08ba)) (q (w 0x38c02d83c713f6 0x2a820d7c08b0056 0x38c0d786f311de 0x18bc54b41af8056) (w 0x22240d782848473 0x15ac4f641af8056 0x1bcc4ba8aa10e66 0x6be56c81ae850b))) (q (q (w 0x19646f48bf711ad 0x222448b897503ee 0x117653d85bc878f 0x38c4f688ef078d) (w 0x7846f445a38056 0x23bc444891712ea 0x15b42b588d7144a 0x168e01580e30b46)) (q (w 0x27b44dc8a7b1835 0xd7c16d88f48dc7 0x36c07788b11696 0xb3c48c477383ee) (w 0x44c02f8b4b0482 0x29746dd800b027a 0x21d453d808b0f32 0x13ac1df83c51372)))))) (q (q (q (q (q (w 0x28d43e38aa90ee6 0x23bc4ba81f70cb2 0xbbc26c84f109c6 0x6bc48b80e300b6) (w 0x27b42d185c91112 0x161c42547738056 0x196458f47fb9a16 0x1dcc477897503ee)) (q (w 0x222448b80e313da 0x361446b46598056 0xb6c2ef885f143a 0x7ac5a5835f05b2) (w 0x290c3eb85551162 0x25d43b9c917146a 0x22240d780e311de 0x168e32c85a30056))) (q (q (w 0x1f8459e84d719d5 0xd3c5368de48cb3 0x23060f085df06ba 0x23bc4ba812311ae) (w 0x6bc48b80e30b46 0x11720d7c02b1112 0x11764f6888903c6 0x29ec22e86e30ff5)) (q (w 0x27b444481e31372 0x38c0d782f688bb 0x6be02d83110056 0x1ed2071c0e30d8e) (w 0x66a2d1c1270256 0xc022876302ca 0x19f418680e111da 0x151c649837d06f2)))) (q (q (q (w 0x38633b8480808b 0x15ac0918c711925 0xebc0bb83a88337 0x1aac5fc417783ce) (w 0x26e1d9809a8903 0x9ba1d9c66b146d 0x7ac25c46ab816a 0x19fc33e81428dc7)) (q (w 0x50e1bc87070e0a 0xac3fdc1af1275 0x1ef432c48ef8d8e 0x19662d584f109c6) (w 0x196409e80f702e5 0x1554458835f0e22 0x1b8c2d584f109c6 0x17244dc893b09ae))) (q (q (w 0x222417b8a0705de 0x1b3c26b46598d8e 0x22c52e8dbb027a 0x1ccc0fb845d1276) (w 0x13c432c89ed14f6 0x26e41778a071112 0xecc358413d8d8e 0x816609868d040a)) (q (w 0x24ec4608b1f0ee5 0x1f3a1d9c9170ad6 0x28d407788dd0c7e 0x48c45883331766) (w 0xb6c46b8b4b075e 0xb9c49d88c1078e 0x22240fb89170bfa 0x183417b40ef8d8e))))) (q (q (q (q (w 0xecc4f680ef143a 0x1c42077c6c71112 0x1121d9c15900ea 0x2e643b4884505ce) (w 0x28d446b87cf16ee 0x22c41d981150eb2 0x14ec37185551276 0x1ccc1428a1d13da)) (q (w 0x13c427180ef0e62 0x10443638889009e 0x27ec3068a1c808b 0x2894367820501df) (w 0x1bcc09e80451542 0x281c48b88ef0bfa 0x22c59c40458d8e 0x1160228af4827b))) (q (q (w 0x2b2c12942858626 0x1a5c54643b39642 0x27ac30589e2878f 0x23cc0458b2088bb) (w 0x18fe34b85f48a77 0xebc44b85551625 0x1b4c16d886f1696 0x262232ccd33050a)) (q (w 0x1d6636987118d9e 0x1d623b9c53b10d5 0x23bc14280450cb2 0x251c04583b28cb3) (w 0xd3c1ac80bb10de 0x17f4699865906ba 0x254232cc28511de 0xa1614286590da6)))) (q (q (q (w 0x253a32cc6cf1261 0x1d6618986cf0da6 0x11447782850c1e 0x1cc41898710850b) (w 0x23c605d83b28f7b 0xa1402286d30f79 0x66c4f3404591de 0x8141d78a1903ee)) (q (w 0x2304468864505b6 0x1b3c4fa419b921a 0xa16506860b040b 0x220c26c89350336) (w 0x284401585fd1402 0xa120cdc0450d8e 0x2844015819b0e62 0x23c20cdc0450d8e))) (q (q (w 0xd741a789350116 0x280444189b30336 0x114508802b0bfa 0x183c102419b8d8e) (w 0x114508802b0336 0x28443fd40458d8e 0x816155869a8337 0x21d416d8b4b0971)) (q (w 0x17fc17b42859112 0x24ec1428a1d05ef 0xa1636380450336 0x1a6e5938a570489) (w 0x1cc450e82f70335 0x66e02286c7050a 0xa16453855513c5 0x2d2c1d781f70d9e)))))))) (q (q (q (q (q (q (w 0x1b3c4fc42f785b6 0x1bb432c82f70f7b 0xbdc39887bc85ef 0x66c01586050c02) (w 0xac435842f7808a 0x14ec46f46598766 0x1bb6189819a8a77 0x22c5d98acb0cb1)) (q (w 0x238c490895714c6 0x1bcc376894710de 0x17f417b8359069e 0x66c01586010c0a) (w 0x1cc46b14659808a 0x66c01586050cb2 0x66e02282f706b2 0xbde0fb86e313d9))) (q (q (w 0x6bc1d78607101d 0x66c02282f71276 0x196636388891422 0x27ec50e82b5165d) (w 0x17f43018607075a 0xbdc49d81af1596 0x11432c834f1766 0x245c4448a110336)) (q (w 0x181c5f041af8d8e 0x1ccc5508a1d13da 0x1bcc26c81af0e62 0x6be0cd80450d8e) (w 0x6bc17bc6090055 0xc44022c0450336 0x28dc1e3419b95ea 0x1ec20d7cbb306ba)))) (q (q (q (w 0xd3e00c800f002a 0x238a1e3c2db1309 0x66a32cc6d3063e 0x27ca022c0450632) (w 0x269a0cdc9f90c0a 0x36644ba46e38d9e 0x18fa022c6c7008a 0x15d231fc26f0176)) (q (w 0x1b4c022457580f2 0x1bb660b8d46808b 0x2ee23dec67910ad 0x4145ea47fb8202) (w 0x215e28d8d12901f 0x2c9205cc5a10171 0x146408c48758c1a 0x23461db8b648233))) (q (q (w 0x31923a2c04f0e89 0x17fc19248ef8c0a 0x4e65c98138864b 0x1992478c5711b09) (w 0xed41fa4665838a 0x242639389c887eb 0x2462498c01119e5 0x7842ef4919924e)) (q (w 0x2276321889c8bbf 0x2a9a1ccc6430731 0xb6c41546438dba 0x1ef632287bc9057) (w 0x382229c60708a5 0xddc51f40e18c0e 0x1be29a806e926b 0x1e32376c5ff0dd9))))) (q (q (q (q (w 0x6e4055478d83b6 0x6e60eb8ad48157 0x24c2282c1d90a09 0x3dc0764931889a) (w 0x101e0ed840681db 0x38a49dc6311459 0x183407149858bfe 0x11418789589393)) (q (w 0x2b12500c6d30d8e 0x161463041838306 0x28663778af2941b 0x21ba2d0c5a11b99) (w 0x6466a4a2d862a 0x28fe2c7858510aa 0x291616082bd0ef1 0xf76214846107b9))) (q (q (w 0x298e4ff86011415 0x2a8e4a7860112a1 0x11650083170089 0x2a9e30786011361) (w 0x2a9c4d7860913e5 0x824667891e954f 0x1a2442e8c849557 0x66a42ec2670d1e)) (q (w 0x18144a8419b9346 0x7b44c349a392ae 0x4ae0958a6a9577 0x29ae443808b136d) (w 0x2b564db86051361 0x63a431c8630b65 0x32a087c095021e 0x2b6605981b1090a)))) (q (q (q (w 0x9346ce828d0449 0xa9e153826e95f7 0x2e8a590c04515d5 0x13dc4be84df10ea) (w 0x25f623083de90eb 0x157207fc0ff1791 0xf0e21384250786 0xed61da83b709e9)) (q (w 0x25621dbc1e71179 0x13846e5455d8632 0xd4e0ec835289c3 0x27322ddc4910b75) (w 0x11436889490626 0xab45d94b258d8e 0x21da596c3ad075e 0x1dcc46f4b2f8826))) (q (q (w 0x2cf60458b489673 0x2bea5b2c22f06a1 0x187405d86b10cc6 0x6a45ac81b08177) (w 0x25720d4c0b115b2 0x9841c746b18db2 0xc444464ad984ba 0x2d662968aa495f7)) (q (w 0x33625c8c619120d 0xc3c4bc4bb98b0a 0x14ac0fb8a3a9793 0x28165028ad497ab) (w 0x2eca56ac2dd04a5 0x7dc12c4be1859a 0x2fd615d80ca84b3 0x3821b1c3630725)))))) (q (q (q (q (q (w 0x192a070c4530d76 0x29c21c9c3b509c2 0x1a1a1f7c67907de 0xfd2229c7010546) (w 0x12627a84f70092 0x36c21fac10509dd 0x2cf4479464b87aa 0x42440d4bf78412)) (q (w 0xeb41598bb297f3 0x2140f980cb075e 0xf9c43a4c0985b2 0x8246bc882290eb) (w 0x5c0068013040e 0x305e2978da89827 0x109420e802307a1 0x1a6634c82b887a3))) (q (q (w 0x13ce35f84f30bc9 0x30764408605110d 0x308e4b6860112d5 0x3072614c313134d) (w 0x18244a34c1d8632 0x182443b4c3d92a2 0x182c4b54c4d9102 0x14bc1fa4c6192e6)) (q (w 0xde082803687eb 0x318e25984bf001d 0x17cc2fa80610815 0x21d643a84fa98cb) (w 0x50a633c6c71111 0x1ac01441439656 0x83c1e480eb0122 0x1bc41bb87048053)))) (q (q (q (w 0x206040823e8123 0xf142988b0b196d 0x8fe289850681d7 0x34ca585c6291a65) (w 0xf146634b2b8c6a 0x31c630f85f298d3 0x31d64f78735143d 0x2b5e1bd822915ad)) (q (w 0x345a642c55311fd 0xd2c16b4c8d8af6 0xb5e6418bab0276 0x28065008ba91445) (w 0x30ba2c9c5931889 0x5fc0b84ba9855a 0x30be0ce80d7065a 0xa4c1468a4f007d))) (q (q (w 0x10a421683bd04c2 0x1b3c28381a70cde 0x35c0ce8c2f0df6 0x263c0ce850a8527) (w 0x16f4575804513ba 0xc844b244298d8e 0x10b602286d110f2 0x142c4b3832110f5)) (q (w 0x10a42168545033a 0x6762de81e703c6 0x5c2214c6d31be1 0x142c06b829304d6) (w 0x131c0ce8447131e 0x5c62de81ed0b72 0x114369831d1295 0x2c5a135c42902e2))))) (q (q (q (w 0xa4e2de85ab02e2 0x11ca214c31f1295 0xa4c6ed442d8626 0x1072135c04504d6) (w 0x1e9c18b896316fa 0x1b4c61486df104e 0x2d7c24c850707ca 0x9ae13585b90d9e)) (q (w 0x2d7c135831712cd 0x35c09a426b808a 0xa4e4c7850b034e 0x9ac022819d10f6) (w 0x6760ce8292931f 0x114369898f0852 0x1b1c4ee426b84d6 0x6761358045033a))) (q (q (w 0x114363817113b9 0x24b20b8c19d04d6 0x2bd2149c9dd0bde 0xa4c21a8c2d107a) (w 0x2d7c0fa817109a2 0x1134022826b033a 0x5c62dc85bd088e 0x1b440cec31712c9)) (q (w 0x2522135c17116be 0x1b4443c831f0da6 0x5c4575817104d6 0x2e5c6a2894e82e3) (w 0x4d7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1823994134176776196),(5,117658348609669),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,126034243265919892595023877),(21,66527433515093),(24,972894627433619589),(26,792726454291046533),(27,65289853472988666008936601),(30,108312969494662),(34,16979255381),(36,56826647007791321735487001621160362056),(38,128450951049373550557331463),(39,67),(45,6235476935654773530676),(55,557133772842391774619338063924),(59,7969898751338826875015),(61,99135754586077220420763656),(64,7969952817074343690373),(71,72846340934460285912645768),(72,210015244501051),(77,262470492295739760873408970758),(83,389300641935207681905832873525591345864708),(85,389300641935232441916208542080267184160785),(92,9408771818932743168154),(93,42540427911506070350592978073182109865),(97,972869339471618183),(100,7674552683927042113669),(104,1042370297902406326266942881811),(110,20605184092936967036127233118293770244),(111,38387453493361538668937248),(112,4685981958111276752969),(113,761166618121920597),(114,62871706577752443885592712),(117,267426484357436309218032951316),(118,8191075032089131950227),(119,9150666049822886010953),(120,111225861386506744799698991),(127,7859159740101816459411),(135,7859159740101682143365),(136,954848893111279751),(140,968391028141875336),(149,6641544022998964535348),(152,9150553421901131186296),(155,815238954265788563),(156,77075699505508196780597405),(157,77379554359460933129224351),(158,70125113998060368868745369),(161,4259926916113631044250770283098939186424872991),(166,1035941177416278153),(169,4381493223491685054086858595696774),(175,8301940149613803806870),(176,14020088513050473963580),(177,2150128559605231334346751075393563),(182,614086268241384489682369183816),(183,855787295844065427),(184,9445872500154973249752),(185,6936696433976968118419),(187,77379554359467529997664415),(193,470474342540193060394013728910),(194,130870389230212331186946065),(195,54407307257454338375327796),(203,22079807592),(204,864776898751406144),(205,1080990369707925609),(206,116561118437460),(207,279807698323500494243930701892),(210,57733144583033619974643860),(211,122060287959175),(212,345764107516461582118808967110381446242440),(215,9408979015304142626978),(219,309521886228262385869476298788),(220,4503140641507796221498039943200820),(224,8560081976655523029127),(254,7969754636150751002757),(255,1040449724912705683),(256,1139543210634780829),(257,6235720160275651002503),(258,1080995317645164721),(264,1842000837849948164),(270,69521536635570077278847113),(272,810742502202318980),(273,1026915284316102788),(274,1026919682631049348),(278,1324114368627269638),(282,1121523314164293729),(283,126455515504774),(284,1040457421494231175),(286,70126110063686956488917124),(287,1013431976379195590),(288,1139540463197888669),(290,945894393560867997995703713830),(300,9445818456958035304601),(301,262462633392378466706752110620),(305,59157136441023982042914050379499282464),(308,13135149224309576999010),(309,59157542396255108758592005536152453140),(310,7932820615056929751176),(311,102266259734690),(316,7969952812676565639318),(318,846764701413228677),(319,126941195826498353548787724),(322,1026943870812586069),(325,68915708509049480019157140),(332,13208337187768912715823),(333,945897415875457571913424764975),(334,13503584176538181550129),(338,126455716831366),(339,860289795288826018),(340,105563317805080),(343,113260906021007),(351,1248986025796747394734326425294449235749904430),(361,77380144857947019029061768),(362,869296994543485073),(363,633898146196650609570183643295),(367,38388006967746293205024816),(369,999917878962168015),(376,126035018141776923609833493),(378,9445818456959042035872),(379,544992185599828041),(388,8302039248048468779060),(402,108505778346419773397311553),(404,128150638163960843855085594),(413,810733703222796349),(414,14020088513050473668653),(420,77077322904560024413290656),(423,981897982156275784),(424,596741507091464576815783280772),(425,76470978287233507569860753),(433,1139514613868953628),(435,9298023808193998979227),(444,1720444882952609823),(452,111527465611576749402406934),(454,999917328668999815),(457,15090976935049859096580),(458,136349643374645),(460,279807395833728110513388732462),(462,14093884498193834369086),(469,77378373754336014173970577),(472,80273342496835),(473,8560158547195238596744),(474,188022797295683),(475,8301904126864232185886),(476,815235655193903188),(477,887298196832829572),(478,896305396087570564),(480,6494042136800291659911),(481,29961965646353279914391515904291907012083186728964),(483,1085495066498506915),(486,72846082535902224762265757),(487,97927603484675491683147780),(488,6653432566578965862614287772098630),(494,954878033323925636),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(503,108203030288100962368938063),(505,12027664488512367419398),(506,959377234703130777),(507,12027736550504854511622),(514,77380661380308926490812592),(515,58337349278957948676317332),(517,963883583378350214),(518,1035941177416278150),(519,1035945575865442438),(534,12080840825),(535,9150598490336890331256),(538,8486502191785355886792),(544,15053020595190753755202),(546,923326993851793540),(548,124825428261900238379884582),(549,932334193106534532),(551,6235720159176139391109),(552,986377388634980484),(553,7748786679091591283086777245089855),(554,119860593524899),(557,1585320401457225760),(558,8855464099249048592480),(564,307042983687519092713074475052),(565,131957302001805),(569,98966248038452),(570,886471457437845056170932953120),(573,15237582624165011775561),(574,7933005268139210096788),(575,9445818439365111021737),(576,9408924973208125710498),(583,314474553079800153585719427120),(587,71939277553794800009076881),(599,1121515609998917656),(604,1116978477548707925),(618,1080987069898621072),(619,8523422693281852891271),(621,75264155630653002701127814),(624,188022797295635),(628,5608467797629438206005),(633,108202919607636519708975187),(639,8191327264457341788313),(642,6383334645262242160775),(647,8191327264457543114887),(651,977398225181523992),(664,12544240880419607224340),(669,127554288820296),(678,9297875169613139968124),(686,136351521865753),(689,77378373749821968246628509),(691,119688342092277903713206338),(698,571997214891512034342143697031),(700,56494725384528362084999568864028565510),(704,107599010140684363212816420),(712,77380661164101506740494489),(713,77380661308229888955900061),(719,1148557007630377119),(720,77077249230186365381238836),(721,7084265880767993774144),(722,118761685573767),(724,1153058409979510953),(733,8818557095910540173472),(735,810733703222960180),(739,13208413752811003355174),(745,1062975419631083653),(751,77378373745318368619258009),(757,77378373691277921869865113),(758,77380661344274631443931270),(759,1121528813467279513),(777,1085494519158849702),(778,1121523316177813670),(780,140204444623079),(786,9445881507353757745305),(789,7933005268139679883414),(799,77077581330116591167545506),(800,633893309312749000191349375135),(801,77380439695048293587943448),(803,42540407510235482474285095342563926101),(805,1031441426146336916),(806,1148557008301703358),(809,14093884496543895789647),(812,139099160649753),(813,8892371081156141301896),(815,13429788193594314162220),(816,500916249433740747871160036878566971506754),(818,38386973832971928358608918),(819,1085493417432424617),(823,1080994217999302828),(824,76171182140357687318487176),(825,1135037413527748780),(829,13208377720715449483311),(835,13503521126143398363182),(836,1085494515534733448),(837,13503584176538181550126),(840,72846340934452039239540872),(844,77076658808259823610937486),(845,124826276857169123925016614),(846,1144046262788145326),(847,1144045712428351662),(853,6862963503626974257287),(854,8892344059559182409885),(856,139652271947828),(862,7121298999746992775313),(866,1035941177416278183),(881,9334953320186674749492),(886,34156213174254881670037540),(895,70126110063690805182537894),(903,13134550210374361849933),(904,9335133464171769569332),(906,58337607564905675761115289),(916,968373436022988947),(919,9482765963555997745204),(927,8301940156211544694937),(930,15717068780756244143063044),(931,16711122969),(932,1153058409375604889),(933,1787965337157812228),(934,14352044320389790793794),(935,1842008532686258180),(936,105563317248024),(937,14499618272979467206722),(938,3547445),(939,1860053722890649650),(940,16979533924),(941,14942340130748496445506),(943,3350805),(944,1008892086827352149),(945,3350811),(948,3547423),(949,3350817),(950,1643872141999194156),(951,3252519),(952,138555176222820),(953,1044928033221836824),(954,1783483730447679532),(955,1819512527466643500),(956,1842030525603495980),(957,3187015),(958,869294244422172825),(959,574473699433001609407595872390),(961,2576138397908276708165766120521750),(962,14020088513050473570349),(963,12950091770787864870978),(964,3252549),(965,1040453574210543817),(966,477902286077325450119790960788),(967,3547457),(968,38388007008281438160666684),(970,3252551),(971,3318085),(972,8301940149613870915732),(974,80273342496875),(977,9297920205609078169724),(978,3481929),(979,3514697),(981,92368775725188),(982,1026900988382969956),(983,136901277941812),(984,900800198816596040),(985,954843394345042004),(986,864771401797632064),(987,1134987379439861884),(989,12885336089),(990,279808000370424893023302664236),(991,3449173),(992,1134992876326625365),(993,309517049491862665987245850668),(994,2924887),(996,3449175),(998,116558702551137),(1000,12147720276),(1002,1143994578694602878),(1007,3514721),(1008,5030592243528567645568295047970964),(1010,1080944183911415920),(1012,3416421),(1013,3449189),(1014,3481957),(1016,14056991010046415265854),(1017,309521886228302928163606331430),(1019,3449191),(1020,3481959),(1021,6936696433977102311557),(1022,1711436585125765173),(1023,1026918033095172228),(1026,963850593599782998),(1031,707149264137011284),(1032,3481969),(1033,1035908187637710950),(1034,1157565308677881920),(1035,684627416702812184),(1036,1008886589873487968),(1037,810728206269186100),(1040,13208440776058035019846),(1041,657604719426961424),(1045,77078208514915346291171490),(1046,4464575988282216226838),(1048,9187383865151929393300),(1049,16711385140),(1053,3137893),(1060,1153058408905646249),(1061,1117012568181407864),(1062,4464621025928227135520),(1064,9187491944945446731924),(1065,1121528813467664553),(1066,1148541615004549255),(1067,1040455223679312073),(1070,4888635188481643205678709427503273),(1073,279807698175895012607363776544),(1076,111225787599526599590420497),(1081,8486475169636828758163),(1082,484618917284410936155224662267531169546244),(1090,14093884498193834369118),(1095,9187527986387922763828),(1096,77078319244940828349309135),(1098,9408956494009484279928),(1101,8302007694811383079048),(1102,309519165997544756919495245870),(1109,9187383865151929393302),(1110,111225344855152482161500205),(1115,9408924951217087725728),(1117,36573843403006862235525142),(1120,77380587377125211902304409),(1121,54407528654424115141181492),(1122,1121495273731432500),(1128,32039670540121858879045636),(1129,13614260143428863828028),(1134,77379812613877415105822880),(1136,4612231016111485501508),(1138,574473094970082794893888102536),(1140,633901471333126026385056727215),(1141,1080989266169765993),(1142,15053020599039514230850),(1143,111225861422538290866479152),(1144,12987079847173117173777),(1146,633901773527669405504108732564),(1148,1153060606586691772),(1150,56494339996462971996124668918069895174),(1152,9187509969790390550692),(1154,37783396483986388941447241),(1156,631417429234187251788138356884),(1157,1144046262788169905),(1159,1711437685778645052),(1160,1026940575633997924),(1162,1148557009039663261),(1164,586851588115106511314404843673),(1166,9371914347487110922366),(1169,279805582297411222430007156758),(1170,1153058407294771353),(1171,8892344063958369771673),(1173,1121527164670107745),(1176,67103020661321796974485639),(1177,1035937876733272169),(1178,572017632392921147),(1179,72846304040972138493558980),(1181,1153058409979388057),(1186,8486403092793753395252),(1194,564568363958570214106283081752),(1200,9445881505702947012766),(1208,314474552969101674194794111049),(1214,1026935627428962436),(1216,8855473082259450224692),(1217,76169447804097750861881429),(1218,51081285320316933118812245),(1219,954862087519248519),(1220,8855464075059792781364),(1221,720660063086247957),(1222,9371972920119112179817),(1224,8412616104406569263134),(1225,9335065917328211706009),(1226,1080989268317249641),(1227,8412670170691841892436),(1228,70125667467947571225632921),(1229,9298240002412830990441),(1231,1116972980930379896),(1233,8855473082259047522356),(1234,1153060608667017403),(1235,8412616116501197168692),(1242,83571205636120),(1252,51081285320315832667643977),(1260,633898146455076169985966858400),(1268,13577312604388730724423),(1275,123315119627687931564097602),(1280,9150296699128104280149),(1281,108203546837467422882717769),(1282,1080990367828877417),(1286,9408852910117603582087),(1287,111225344864161882049978405),(1289,14610384314611207356482),(1291,109964048924744),(1292,2576170584952838601561957374214188),(1293,9445602253386978418845),(1300,12618036868861838114889),(1301,981897982155915292),(1302,98966247579700),(1303,846776247090651269),(1304,1720444885033271358),(1305,1720444885033271327),(1306,1540282755446382614),(1307,1148524020670759074),(1308,1720444882952806462),(1309,9408852906269245710496),(1310,1116978477884440661),(1311,9408852910117267865652),(1312,1148536666665377990),(1313,3383639),(1314,15089945617330784911409),(1315,1720444885033295903),(1316,3416445),(1317,631416522429015963489000358022),(1318,14093884496544566927422),(1320,1878068121400131637),(1321,8302039248048467902494),(1322,1540282755446104086),(1323,3383679),(1324,3137917),(1325,38386604875566957466009631),(1326,8301940149613870915734),(1327,1540278907021344799),(1328,9150301217023463555192),(1329,9371981942711529709673),(1330,1139547610023534761),(1331,12147720312),(1332,1157562001754161216),(1333,8855198339041673674776),(1334,869299742987010207),(1335,7969862721992052097160),(1336,13208364209916567396422),(1337,1121515614495211592),(1338,977365239832674376),(1339,1121515614495309896),(1340,977365239832772680),(1341,977347096280104984),(1342,8006697660041149349940),(1343,3137913),(1344,1544781406935744532),(1345,1134990677303107637),(1346,1157562001888608320),(1347,136902083248192),(1348,1153058409174204585),(1349,65287639638491247896166430),(1350,1148557009173881022),(1351,1544788004810915872),(1352,3137889),(1353,8301741982433502462088),(1354,9298055312498387615868),(1355,1044962120633229447),(1356,9408852909568317464736),(1357,1148554809748234456),(1358,111225640025578959729721392),(1359,977365238222078024),(1360,1157494381789249600),(1361,8486529193585601749044),(1362,1153058408301666473),(1363,1035953272043544681),(1364,3416405),(1365,1085495069048594558),(1366,1040450275608436886),(1367,1720444885033402462),(1368,123709487833241),(1369,115465033918161135642271766),(1370,7933005284632488460420),(1371,9298185943824139755625),(1372,123155503644725),(1373,68009899583546597808709767),(1374,1153061708313141463),(1375,9408852905719019782279),(1376,1616859343012642866),(1377,257522661627167870579594543126),(1378,57429843203460139597349006),(1379,136905372737737),(1380,689132662241525788),(1381,869296994543542434),(1382,5111702061300211775084397369278588),(1383,7822288786995836600404),(1384,972894631259349140),(1385,9445818439364976648352),(1386,8892375571561427640456),(1387,38387896273771601955954735),(1388,139650795937950),(1389,206716307120201),(1390,7379386762146062336052),(1391,14130714927699797540944),(1392,3023207),(1393,136901278269492),(1394,16711122996),(1395,9150274193224595308596),(1396,139104864895060),(1397,16979525716),(1398,139100301197364),(1399,16979230772),(1400,8855126288044705611828),(1401,262470492037476332793191841836),(1403,136902620020788),(1404,206716307038281),(1405,139648178307125),(1406,9445881489758954447001),(1407,1121495271651156020),(1408,14093884491596093440062),(1409,574473094970082794893887996036),(1410,105015844151461),(1411,12618036865013211799574),(1412,977365239832690760),(1413,16175145189),(1414,8855464059666629992472),(1415,3514709),(1416,1135023664531251224),(1417,6641553030194527731764),(1418,7822144650911939199040),(1419,7895931627206777421888),(1420,8892375584755768656008),(1421,855787295844049043),(1422,725165861937872960),(1423,1116979577060253719),(1424,16979525719),(1425,38388006967746293205024828),(1426,16980017239),(1427,3383655),(1428,2941285),(1429,16175145161),(1430,77380587377129060528570528),(1431,7379382221162167181336),(1432,314473344153958015459305963568),(1433,8892344075504450019488),(1434,1040442026653720711),(1435,77380144857964063808397509),(1436,127554288156696),(1437,9445818439365110866080),(1438,8892235973167320187033),(1439,77380587521266241387331744),(1440,8560325171035266678918),(1441,689133764974657566),(1442,7822108621017824526366),(1443,9445602263832338882705),(1444,8892235973167320187016),(1445,9445872482559699689625),(1446,1013430327178879174),(1447,7969898762884168753285),(1448,954862085438447668),(1449,9445881489758954578080),(1450,9482747966750613733440),(1451,7969714102104837128325),(1452,1153058408100339881),(1453,9445872506199065510045),(1454,2271904730338006202848682145497134),(1456,9445602257235269116061),(1457,3449161),(1458,4888506426093388507251787042971780),(1459,105565196288025),(1460,11990861078954968186946),(1461,7708197100478707265419444872511524),(1462,981901280825409620),(1463,8560081976655388745861),(1464,120410952949917),(1465,13134568226422340083780),(1466,136904231616608),(1467,3514711),(1468,869298644079460514),(1469,1135012665723887680),(1470,8412616123095850721344),(1471,1540282755446382662),(1472,633901471333153050184327495884),(1473,12618144956902162473030),(1474,7969961813278951940243),(1475,633901471333153050184327233708),(1476,14093884498192089227295),(1477,12987016787982039646225),(1478,75264192587187691981635608),(1479,1153027620096827559),(1480,1148554810351706214),(1481,851279847053607069),(1482,8855464086055177527368),(1483,8412616116498780954676),(1484,3547447),(1485,869283245211238424),(1486,6936818032816711508108),(1487,7969862721992052097172),(1488,940942028867007175288410374204),(1489,14610298737421724516418),(1490,72845455238512379174199438),(1491,869298643609600157),(1492,1153027619224346784),(1493,77380144655277888233537695),(1494,136902620250184),(1495,99136086627470547662479430),(1496,140202430685341),(1497,1139516821281816738),(1498,109963242962969),(1499,1153058409308422313),(1500,9445881516150925041883),(1501,1720444882952634419),(1502,869299192425062449),(1503,136903559659545),(1504,9445818464106941358256),(1505,16711680025),(1506,7822131125819473125460),(1507,118761684983831),(1508,139650862661685),(1509,29319919505397767626555414),(1510,633902377326244210292368334998),(1511,716158662482231443),(1512,39881383643390443131807643919503704200),(1513,279803768798001336046537932822),(1514,9408852904619978268825),(1515,972865490711134341),(1516,15385134050510213890067),(1517,4868332964281059952614886513688712),(1518,7748766872050519959116362566647870),(1519,138551351017525),(1520,9335137974922786513058),(1521,77378373754332164943773841),(1522,9482761497890326970421),(1523,77380661164111952100982929),(1524,14093884496544566927454),(1525,314470926191642825358326612016),(1526,41210733388109899868707539066578862216),(1527,314474553079809160784370073648),(1528,6936754982421794029713),(1529,77077544288009656045191330),(1530,7674566190327676338225),(1531,8892199931175758929992),(1532,64381941411478205394632756),(1533,1121495273731760180),(1534,9408924967160811716770),(1535,1026906485336866901),(1536,314470925933311840535187865622),(1537,77379554359460933263442077),(1538,103366240018453),(1539,1144046262788087982),(1540,633901772346920148354513182865),(1541,314470321470415540720478142508),(1542,9445602259984048185489),(1543,1148541614534877334),(1544,38388006967746293204910118),(1545,792726454089752592),(1546,1720444885033213983),(1547,7859218291844371890324),(1548,8301994206003069091976),(1549,9445746394416463552672),(1550,1080990364607651945),(1551,65894390187793823386845316),(1552,77380144799411771631329440),(1553,8486529200182671515712),(1554,7969898751339095335045),(1555,7047444454062500708488),(1556,1026930678283837545),(1557,1153058409979633880),(1558,1121528813870391512),(1560,77378373745324965554774164),(1561,1144031963700273247),(1562,3088727),(1563,14315051745353585434628),(1564,25703686248),(1565,4464580491881843671062),(1566,8486403092796035375156),(1567,855787295844065437),(1568,572025877991956511),(1569,4686036011203080994878),(1571,8855473099851636269140),(1572,36574175444400188403482655),(1573,105565196853300),(1574,8486403077402872586264),(1575,99136086640974748669059080),(1576,1148544913472086175),(1577,1144046262788145329),(1578,77380144857962415681773744),(1579,8302021240249378193558),(1580,1153027618216861757),(1581,9298023808193663434908),(1582,13208364209916567396390),(1583,27918278760),(1584,8855464081656862548032),(1585,1085487370991116421),(1586,8781695141207252517064),(1587,139098422444056),(1588,13134563722822712729673),(1589,99136086640987943144554504),(1590,6936718953624775065733),(1591,13208332683068834390054),(1592,1121527164602753222),(1593,702645113142812696),(1594,9482761497890326970464),(1595,38387564200851427920691238),(1596,1153045214161797215),(1597,5172638443557316751253578446143660),(1598,1135011022027219100),(1599,1720444883154198590),(1600,1134993975838171159),(1601,9445818439364506919072),(1602,123156242079829),(1603,9298185943824139460677),(1604,111225344864159682825683021),(1605,4686036011203080937503),(1606,1540300897388240927),(1607,968373436358566035),(1608,9150454357554480742416),(1610,1148536666665377993),(1611,9150589481488032718968),(1613,981897982156210240),(1614,53199119357155448965939336),(1616,1153045214162182304),(1617,314468809833471633322033012780),(1618,107599010140684363213062212),(1621,14020097521898996146236),(1622,1148557009375576286),(1623,574473094970082798742581878982),(1624,13208377720165357969481),(1625,869298644079050780),(1626,77380661380308928101482672),(1627,13134568226422474448964),(1629,8264848494286016135264),(1630,99135754568059523376398344),(1632,1040449725718405270),(1633,38388007003775639711367199),(1634,13909313446075121041416),(1636,1720444884026376251),(1637,869283249036984348),(1638,2150187984959095415146879673450502),(1640,981902380337037398),(1641,869299194304921649),(1644,1153061708514517214),(1645,9372080983420290474079),(1646,1148539964663324862),(1648,111225344855152483302244369),(1650,869294244891959444),(1651,1139543212715155613),(1652,1080983771162443888),(1654,981897982155882520),(1655,9445881515601102094542),(1656,65289669010057028514799751),(1658,53198639737299335484866695),(1659,1144046262788169902),(1660,12027664488512367419431),(1661,999917878961823879),(1662,23690420328),(1663,1076486768202145926),(1664,981886983952621719),(1665,1121528812863561921),(1666,12986944728737324933137),(1667,77379554490087314904653984),(1668,1035947774888738918),(1670,27649843304),(1671,67103352950413652806238343),(1674,69823436013043914066395305),(1676,972895727079465095),(1678,972865490711117959),(1679,1121523865665151129),(1680,7859218291844841676948),(1681,1013420427815624854),(1682,9408924951216752156825),(1683,38387859393790403114434591),(1686,1157565304919687264),(1687,38552257027463477718431273704848826504),(1688,12618036868861838041110),(1689,168),(1692,314473646385435442613838397520),(1694,99136086640974748669124625),(1695,77380144848953015792959657),(1696,38388007003780587782389822),(1699,13134590746619634556964),(1700,77380144799411771564171424),(1701,1540278906820018201),(1702,12986944728737324982289),(1704,13208620918393929523301),(1705,1121520017173127321),(1706,7969754636151019479173),(1707,1540340480276619286),(1708,1031427680908943508),(1710,9187383869000824160409),(1711,107598235323386772274618404),(1712,9150292209824074612856),(1715,262463237744553761983627837444),(1716,1044962121572753543),(1717,138550545711225),(1718,12987016787982039621649),(1719,846776246755074181),(1720,9445818456959444771017),(1721,14094316844858177626215),(1723,9445746381771072995481),(1725,14093884498193632993367),(1726,9298059812248247607377),(1727,462801633109047799366691630839095225655302),(1728,9445881516150320775343),(1729,1540278906820042759),(1730,12987016787982039638033),(1731,118761685901462),(1733,2576145827361938038853907807453232),(1734,8302007716801951219860),(1736,7969754636150751019143),(1737,1008926177124515936),(1738,77380587593335931865243849),(1739,262470492037476332790507159556),(1740,105565196853312),(1742,1044931881915957381),(1744,9445746393866908999833),(1745,77380144857960215047700649),(1747,113945944521174806136946767),(1753,117111478493317),(1754,7969952820925856006277),(1755,8302007697010741919892),(1756,9408708777335999340706),(1757,972865490711109768),(1758,77380661164108104280064160),(1759,7969961801733610045587),(1760,8301994206003068993669),(1761,8301994210403799998597),(1762,77380661164111952772087968),(1763,53199193144132843315757192),(1764,810728206269186169),(1766,981897982156111924),(1767,77380661164111952570761376),(1768,477902286077325450119790960793),(1770,105563317805120),(1771,4706043976286440924873786215661721),(1772,83571206201396),(1774,58337681405932863178948768),(1776,6420241645857945133211),(1777,119860593524904),(1779,1012737713966424133435226759174),(1780,9408978994411810865312),(1781,77380661375804228358488238),(1782,77078356066349937293803673),(1784,98966248038465),(1785,138548666663033),(1786,13134550211474074664996),(1789,1013398437381013534),(1790,138551351017593),(1791,77077544396096047102050463),(1792,9408852893622244491421),(1793,1013398437112578076),(1794,1153061707239252167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4e4a480451295 0x141a214cb2113b9 0x1fa465b483d87f2 0x293e1e28cb6931f) (w 0x3560c680d502f1 0x5e62c4851b1079 0x6340c580330141 0x146c2c48d068143)) (q (w 0x2bd660d8de3107b 0x34241dd8c1f126d 0x5400c800f19d2 0x1145b64b218a36) (w 0xd40514b5f99a2 0x30245968c270986 0x2d2c0ad835d1766 0x2141d783ad1826))) (q (q (w 0x7dc39980bf05b2 0x103462b80188147 0x2ec4c38113028e 0x1b4c28f86d106a2) (w 0x2d2c5d4826704ba 0x1ccc16283ad056a 0x368205dc1f71a66 0x28c05d84c389a2)) (q (w 0x2ee3998d330a3e 0x134642f8313109d 0x58c08f83291acd 0x1c24106867d014e) (w 0x1d540148a5705f6 0x1e843cf87a50ed2 0x27ec1e284210f52 0x26e451288b1143a)))) (q (q (q (w 0xc4c4e68a1111ae 0x58e24c836d05ce 0x251c5cb81970841 0x1b3c3698aef12b2) (w 0x1dd408f874a8653 0xa417d820d014e 0x1ea43d087690eaa 0x27ec37883c50842)) (q (w 0x235c4dc8a251162 0xb9c189864915d6 0x17f4268832902c6 0x8741f286cf0bea) (w 0x4a46dd80650a1a 0x13042b28113019e 0x36842de84990da2 0x13c06d80bb08ae))) (q (q (w 0x147c05186d30d8e 0x37b44608ba9052e 0xebc1998b4b04ca 0xb141d682b506da) (w 0x2ee0fb8d330e66 0x34740948dc9133d 0x1b1c28f80bb02aa 0x7f205dc1f70da6)) (q (w 0xb145d480bb006a 0x34cc28f81f70e66 0x47e2c181708177 0x2ecc4718313122d) (w 0x1ccc363851f167e 0x130a0b1c1f70da6 0x11545d983af05b6 0x1ccc08f80bb02c6))))) (q (q (q (q (w 0x147c69980a303ee 0x7dc17185c08147 0x1ccc28f80a30b12 0x22c162824a8147) (w 0x47c60d8ba91bc6 0x7dc051883d0a3e 0x2bd405140bb8e66 0x7dc399851f023e)) (q (w 0x44c48c824082c7 0x58c3cc86d3059e 0x1b4460f8bb3075e 0x5400c84550776) (w 0x147c08f8c1b001e 0x1ccc0fb80a3107a 0xb145a5811282c7 0x7dc39987990da6))) (q (q (w 0xd6458283a882e3 0x2ec0b882211326 0x1b440b1825d04ce 0x20f408f800f0032) (w 0x7dc39980a31836 0xc6440b40a38a3e 0x58e1258d328177 0x206a03cc0791a65)) (q (w 0x88636981718622 0x9062b7867d0e0d 0x254c4a5805b1591 0xca62c5864c85c7) (w 0x136452787c51451 0x213c04389468843 0x130e1ae8a6c810f 0x5dc1aa834b0c81)))) (q (q (q (w 0xef428344d19a66 0x193636c87b28c93 0xac4b347a98aa6 0x24662518c888f8b) (w 0x30b24c9c56b01c1 0x17bc6994af58a6e 0x2cb61f58bd2960b 0x2cfe0f88ba70751)) (q (w 0x17e25b6c51d10a5 0x2f4e47d83fd0412 0x30262cd85951b99 0x24ea149c6d10525) (w 0x18b4481471d8e3a 0x1f942f787aa9827 0x30b636688e2984f 0x3400b87b5061e))) (q (q (w 0xc3c3da4c2f8026 0x315e07187aa988b 0x1eaa644cc2f122d 0x324e009800d002e) (w 0x3464cc3170f69 0x15fa64fc0170026 0x188c69947878f0e 0xc2e185882c994f)) (q (w 0x238a644cc9f1911 0x182429d4ca98db2 0xc4c4cf453b8bfa 0x32fe36589169973) (w 0x331e20886370ee5 0x3212667c6c91205 0x246c644886b1a3e 0x17f40714cd5808a)))))) (q (q (q (q (q (w 0x324e649890d19aa 0xac2fe86091671 0x246c0fb8c849673 0x33564358c890d8e) (w 0x1b1c66bc5531235 0x214627882299bf 0x4c006801700ca 0x1ac03388d099c7)) (q (w 0x208c2988c4f0ab6 0x92c0ad82d901b6 0x1fbc3d38b0f19c6 0x1eb432883c5149e) (w 0x17bc36485fd1226 0x335466f88ff1a3e 0x8241038cc70f62 0x3224363891b121a))) (q (q (w 0x3464988050a4a 0x1eac4358013002e 0x19e009800d002e 0x19c035c6cb0f65) (w 0x32e4009800d002e 0x19e0098017001a 0x24ea627c4830819 0x331c3d54c938e6e)) (q (w 0x2cca66ac8f3198f 0x15943f2851f03ee 0x291c519839d11fe 0x2ce44028b4306fa) (w 0x21ac64486d911ee 0x2cce00b8013001a 0x32240fb8a5d0f55 0x21ac0098017001a)))) (q (q (q (w 0x78431587aa99bf 0x337c47f8a471172 0x2ce44028c391666 0x3464486d911ee) (w 0x21ac29d80170026 0x8740ac48b991c6 0x154c47f851f03ee 0x175461c8b331172)) (q (w 0x23dc59c88050a76 0x21ac64488e30db2 0x87600b8013001a 0x162c2e08c4f0a0d) (w 0x4c28f81f70e4e 0x1044642886b1912 0x246c47186d911ee 0x1b6466b88f68a77))) (q (q (w 0x2cce03388e31173 0x162c6a4883d1bd5 0x2ccc47f81f70e4e 0x8743ea853b11e6) (w 0x20142ea82651236 0x322436c88f71672 0x3403388e310d6 0x238a41ec013002e)) (q (w 0x1b3448b4b338da6 0x19c4718b33107a 0x2ccc10e891a80cf 0x238c59988b8843b) (w 0x331c48b483d8626 0x3400b88f3107a 0x18cc1e348b98026 0x2c9c65887e51873))))) (q (q (q (q (w 0x180c1e2841d0f3e 0x237c36487ad0b8a 0x3400b86cb11ee 0x22e41f4849b0026) (w 0x5c65c8c8900ce 0x23ea3cfc013001a 0x267c2ea853b1672 0x2ccc36c88f7185a)) (q (w 0x3400b879f11c6 0x194a29dc8b90026 0x2c9c52b85e50d72 0xfa430486df103a) (w 0x14ec48f86811172 0x29c4667479f80ce 0x1f9416d89009667 0x180c303890311be))) (q (q (w 0x81c009800d002e 0x210c55749018412 0x1b1c599891b0ff2 0x15bc3cf89171202) (w 0xfa429d891f0d02 0x14ee0338c891172 0x1fe44218885184d 0x21ac009800d002e)) (q (w 0x14ec47f86c71236 0x29c460988de8f3f 0x2d0c28448b98bfa 0x15942bb857d100a) (w 0x15de009800d002e 0x322468f879f1171 0x10342bb868107d2 0x1754009846f0822)))) (q (q (q (w 0x19c29d88ff0a6e 0x108447d43e990d6 0x33bc32885650b16 0x23dc46f85ef1226) (w 0x1f5436486cb0f5a 0x4c006801707d2 0x246c033846f0baa 0x21ac68f85fd0d8e)) (q (w 0x322429d88ff0e72 0x4c006801719aa 0x1ecc36c8dc880cf 0x189447d8b3907d3) (w 0x14ec47f81f70e4e 0x19c4cf886b1912 0x10860098017001a 0x108448f83130439))) (q (q (w 0x3400b8067133e 0x1b3c48d40678026 0x10863648916843b 0x246c237c55300d5) (w 0x5c41e89170d8e 0x267a29dc013001a 0xddc66445778632 0x179c67c85e48afb)) (q (w 0x20f639c88488f3f 0x4c00680170f56 0x204a45cc53b11fe 0x16c26d80e901d6) (w 0x243410484f109b2 0x5c009800d0f62 0x162c442891e81d7 0x295c0f885bd0aca))))))) (q (q (q (q (q (q (w 0x293c2af87e71126 0x147437386211026 0x194430680eb100a 0x1b2c47b86c71236) (w 0x1ec429d88ff0e72 0x5c009800d1172 0x347c310890681d7 0x237c075886b00ce)) (q (w 0x5c3d6853b11fe 0x3ae3648013001a 0x19dc37488d30d49 0x311229dc6510bfe) (w 0x4c006801701d6 0x3400b86cd1036 0x19644cf40eb8026 0x6c2af88f68cb3))) (q (q (w 0x5c00686d31236 0x15da449c6d90026 0x4c00b800d01d6 0x32240818ce49173) (w 0x22e4469c20710d6 0x3ac4cf8dc91126 0x3ae0098017001a 0x141a449c31f00cd)) (q (w 0x194452748b98a3a 0x2406366881a91ff 0x112c18b884b061e 0x240e0758451088a) (w 0x171469c84130b95 0x1ec43d686511042 0x1ba42fe86370c5a 0x204c31085f28827)))) (q (q (q (w 0xef43838b010cea 0x104c4094b0181d6 0x147c2b88d928827 0x114428886491686) (w 0x13c4222844b077a 0x9dc6588af29667 0x1a8c14f86b9064e 0x19dc34d8a9d17d2)) (q (w 0x9de52b8b270c22 0x1eaa14fc1e119a5 0xabc56281691bba 0x11043b581d5017e) (w 0x1a9c33a867d0bf6 0xd7c13b8813053e 0x151c2aa87b71456 0x209440885530aa2))) (q (q (w 0x129436f884d103a 0x1ec40c881e10c22 0x364c2d3899f0f66 0x149428c85230a02) (w 0xef41d8879d0a3e 0x114422589031936 0xdb437e80eb088a 0x2d0a05fc565027e)) (q (w 0x14320eac4f106fa 0x2fc0ea80eb077a 0x3ac1de81d50a22 0x17cc158869c817f) (w 0xc7c4cf41d58bf2 0x205c366857684ef 0x1e543cf429f817e 0x205c14f8170855f))))) (q (q (q (q (w 0x2c043d540bf817e 0x104a14fc7d714ae 0x1fa43fb8d330c42 0x1edc518883f1082) (w 0x143409a8d1f0d8e 0x22e428e85650b1a 0x112c4818c9b077a 0x2fc075844508a2)) (q (w 0xc9e36387b68563 0x104e40b83111201 0x13c41de850d1686 0x1cb43db450181d6) (w 0x341441187a9181a 0x2fc4818c9b053e 0x14843d88525102e 0xac46c981910a02))) (q (q (w 0x3ac22884450896 0x149440b817182e2 0x1bf42d381910a02 0x3ac228844b0562) (w 0x205c0b88134853f 0xa7c28886490a4a 0x104a0b8c0eb077a 0x3ac0b885651666)) (q (w 0x1eb42b28d4082e3 0x2fc1de86d70a0e 0x1edc0758171133e 0x182c36b8910853f) (w 0x11143d48d928827 0x3ac3db84510896 0x1e1c0c881348a03 0x144c3d985410ab6)))) (q (q (q (w 0x2ccc28885010b56 0x207452b87030cfa 0xa7c62186df0aca 0x1e743db86e90826) (w 0x112c27883bd0762 0x2fc075844508a2 0x37243698171133e 0x1eda05fc171133e)) (q (w 0xc4c40d86d30f52 0x2fc3ea858b1b26 0x3ac228844b088a 0x1edc2a987b2826b) (w 0x4d442586c70d96 0x1144225858b1b26 0x2fc3ea80eb088a 0x1b4c2a987b6826b))) (q (q (w 0x364c3d983131036 0x149428f8519133e 0x112c1de81350a0e 0x4d6075844508a2) (w 0x154c0b8c2210f6d 0x15da110c135102e 0x2a94699429f8d96 0x8843d945018a42)) (q (w 0x88609a8817053e 0xef42c588b90aed 0xa7c1108d92853f 0x11442258135102e) (w 0x2fc3ea80eb088a 0x4d62c588b8817f 0x14b429784e9133d 0x11142258451069e)))))) (q (q (q (q (q (w 0x15843de422181d6 0x584351820d0dd6 0x29244088d470ffa 0x194440f88250fd2) (w 0x188c40986df068a 0x10e421d801b0932 0x9dc676808b07ea 0x1b444cf87b70c16)) (q (w 0x1b543d682210d96 0xd3c1de83bb0762 0x3ac222844b08a2 0x22426942218f56) (w 0x32e213bc4370876 0x111422889110d92 0x1b6a14fc0eb0896 0x111422880bf16be))) (q (q (w 0x205a1d8c0eb0896 0xec429c84d38622 0xbbc1a7829f0b92 0x112c22284510442) (w 0x22c05d429f81d6 0xeec01585fd0876 0xd3c05f8cd1077a 0x3ac222844b08a2)) (q (w 0xa7c11087b30f56 0x205c18d87b48443 0x10ec13b808b107a 0xa7c110884b0c6e) (w 0xef41dd86a10f56 0x11142258451069e 0x9de480822181d6 0x267c209805b0c99)))) (q (q (q (w 0x2fc668879d04ee 0x3ac222844b08a2 0x8863d582211036 0x315a13bc6c91221) (w 0xa7e05f8cd10f3a 0x14c42e882f91741 0xf1455487e91492 0x1114225829e85f3)) (q (w 0x88430680eb08a2 0x1144222844b04ee 0x2bca035c06b01d6 0x153c19c83470536) (w 0xac1f442778ac2 0x884035899f0c22 0x112c22280bf19a2 0x69a035c0eb08a2))) (q (q (w 0x160c0d340bf8b12 0xa7e0fb8a988443 0x13e21d8c72319b1 0xe141b443e98d76) (w 0x5821b4c32b04ba 0x19443748da704ee 0x207452b881f1492 0x2a4a13bc8251022)) (q (w 0xfec65744138206 0x154c51343fb8c3e 0x274227cc04509d3 0x158457945138d96) (w 0xce619c83470a9e 0x31a1a3c5131449 0x2f2a244c0cd0912 0x141a296c5690936))))) (q (q (q (q (w 0x14222a0c5f30922 0x1ac2246c48d0922 0xd1e1a389d10626 0x63a076c1d701d9) (w 0x7f21b3c18906ce 0x1cd42dc44918072 0xff449b4561896e 0x9442d28b408bf3)) (q (w 0x192607b80d88b4b 0x174c21f84bd0ce1 0xfe400743d987b2 0x121c1fd43f9983e) (w 0xfee63881d50886 0xb7a2e9c25d0449 0x1be229dc53b18b2 0xeb4199836d0fe2))) (q (q (w 0x194429d82bb075e 0x17bc490453b8dd2 0x19c602d89208c9b 0xe5c26481c9109d) (w 0x225c01d8371087e 0x251c0f18c250f32 0x16c5c4860d117a 0x225a0e4c07f12a6)) (q (w 0xe5c0da81bb1aaa 0x252c55888bd06de 0xe444d41c98392 0xaec1618255109e) (w 0x295c0e441e380fe 0x1be441c882f0f1e 0x7260f186e90ca2 0x72419d81ed1aa9)))) (q (q (q (w 0x1b244a785371242 0x25245728d1f1282 0x2a6c4ae41c98d96 0x255a0e4c5370392) (w 0x7260e481e38c9a 0x2a6a05ec2b70179 0xcc06642b78a6e 0x1fc699403382b6)) (q (w 0x24821cbc15b0677 0x4d2264c1c90c6e 0x16c4a5858b0bda 0x254c38f86cb1292) (w 0x13240e485fd0012 0x17b641d839c826b 0x8fc4a48371149e 0x208450183e51296))) (q (q (w 0x17f46a98941064a 0x253c32884c9128e 0x18844a88ae50d92 0x248409a895d0392) (w 0x213c0fa8032847f 0x123c24c84a90576 0x1ba411f85651a72 0x1fc4a8813512ba)) (q (w 0x14dc32889210c42 0x7242fe86c9129e 0x78c264894715ca 0x1fe02d89488067) (w 0x17f449089530d96 0x162c4a5895d056e 0x19f43e1413592ba 0x1ce429d888e8393)))))))) (q (q (q (q (q (q (q (w 0x8fe364894f1a3e 0x1274427808701c9 0x1a8c15d82c30932 0xcd43e1867d0d4a) (w 0x20440b0833d01e2 0x28cc41f88431492 0x16342c188bd1b9a 0x250c02d894b0b12)) (q (w 0x1944374856512a6 0x135c03740e583da 0x17fc4a389510116 0x8fc4a080e50c1a) (w 0x7b436589491242 0x4d4364894f17f6 0x2312037cae503c6 0x1bc29b85bd03da))) (q (q (w 0x206a072c6cb1292 0x2082078c12f0252 0x3c42854135864a 0x8fe045892083c7) (w 0x17fc4c08a71128a 0x78c4a58951064a 0x1ce44a0872b12b6 0x1cd44ab871f12ba)) (q (w 0x253c019806f01ca 0x94a15bc5370d92 0xb7c49082bb0c6e 0x251411382b706e2) (w 0x17fc1928a7118ba 0x78c4a589511302 0x1ce44a0872b12b6 0xcc037873512ae)))) (q (q (q (w 0x257429b86c9129e 0x1eba15bc0e50e3e 0x305442087c9191a 0x78c4a5812b117a) (w 0x1c7c4ae872b12b6 0x14dc019806f01ca 0x183433887ae85bf 0x255c0f1894b12a6)) (q (w 0xcc03780e50e6a 0x1be29b86c9129e 0x206c2df80f710a1 0x1b2c4a483fb0802) (w 0xb7c03789470c3e 0x1cd438f872b12b6 0x14dc364803301ca 0x4145814033856e))) (q (q (w 0x3963198d3280df 0x22f20f1c2b504dd 0x1bbc5f442b7825a 0x1e6c3ca87530ace) (w 0xabe157877485bf 0xcd625b84c11b99 0x2fc45c8c4f0b81 0xcd219ec51d0b12)) (q (w 0x10062de85c30b06 0x2482264c7391579 0x33fa2b3c71f176e 0x162c2b38507034e) (w 0x24820d3c51d0992 0x24820d3c1a7107a 0x7c42df44c996da 0x254426489570a76))))) (q (q (q (q (w 0x2b8c364894f0e72 0x251a264c6cb1292 0x254c41e805b0c06 0x1b244a786cb1292) (w 0x170631989208acf 0x38429d857b076d 0x20f43168947129e 0x25442e089571242)) (q (w 0x13244a5873915c6 0xbb4020809a81c3 0x296c20f808d0a7e 0x1a0424c84cd066a) (w 0x1c2435a80650bb6 0x15ec15a821b06a2 0x97446e8ba906fa 0x7c460188bd075a))) (q (q (w 0xb6c2af8897079a 0x255c4a787a5108a 0x181c30187cb16ee 0x252426c805b1a96) (w 0x251c4a286e70a52 0x25444a988e3107a 0x21bc57186e90e72 0x384264894b0066)) (q (w 0xa440f1409b9242 0x38619586b70d6a 0x351a0f1c2cf0449 0xa4632a88ef04e6) (w 0x252a1dbc83d1a65 0x254c28e852900fe 0x1834364894e80ff 0x69c2b3894a879b)))) (q (q (q (w 0x69e39c8bb712a2 0x2edc0d3809b12b9 0x159c4a841a78e72 0x69c28e894b0c32) (w 0x7c44ec8c02883f 0x107c4ae809b1066 0x17f41e6895705b6 0x34cc39c81a700fe)) (q (w 0x2bfc4a6407f91c6 0x2dba03fcae300fe 0x1fc4ac409b85b2 0x69e2a98ae280ff) (w 0x19441e6c5ff196d 0x154c3d78958883f 0x251c1db894d15c6 0x254203fc95900fe))) (q (q (w 0x13261f283fd1042 0x8163868205074d 0x13360f58b530bd5 0x30aa29fc5211549) (w 0x97437f45678e6e 0xb7e16f879e8b83 0x2e1a2d4c7370b51 0x176e5d3835b0d1e)) (q (w 0x2e9a262c4c51b99 0x542326cbab059a 0x36cc078467185c6 0x2a8c55684730d03) (w 0x11ca358c6d5134e 0x1432358c6b10a32 0x125405e46db81e2 0x1b4034874a817b)))))) (q (q (q (q (q (w 0x251c308895680db 0x252c0158948892b 0xf7a375c51f0a56 0x13bc23084330daa) (w 0x22f41b18b468867 0x6fc0e38941109e 0x13fa0e3c1d1039e 0x70c43788bd0a46)) (q (w 0x230449041cf839e 0x13fe36a898883a3 0x141c37fc52308e5 0x1dae30b8d328e97) (w 0x2d9a3bac4831481 0xc5c4ac478780fe 0x1e7636a894e8f37 0x1e6a3d4c6cb12b1))) (q (q (w 0xadc284479b95c6 0x143215bc5650ae2 0x256a340c5150d02 0x1a143b647ab8da2) (w 0x2bb2342c4690cbe 0x256a1e5c95b0796 0x1bfc68a476d95da 0x12643b68b970992)) (q (w 0x2bcc13989210d52 0xe642e583bf0796 0x50c33f867d1302 0x2444a989430d42) (w 0x1c1437786b90e0e 0x1fa44ad829306fa 0x204440e8b27103e 0x2b8c4ac86df104a)))) (q (q (q (w 0x26620a1c5c91466 0x255c24c89210c6a 0x3c41ff815284e7 0x21c3fd84cb0872) (w 0x70c44b8363109e 0x16cc2aa81b5038a 0xc64437852304e6 0x1f7c4ad829311c6)) (q (w 0x2b8c4ac86df104e 0x25020a9c9571466 0x24846d1831705b6 0xf140a9894d0e5e) (w 0xdf43838675172e 0x28cc571895912b6 0xefc0a189570b92 0x9ce51987aa82a7))) (q (q (w 0x25221e5c6351241 0x1a120a9c27302a6 0x54c2e585cf04f6 0x1c1c04889531286) (w 0xdf438286ef0d72 0x256436f881f0fd2 0x50e0a18a3315c6 0x256c0a1870f15dd)) (q (w 0x1fa41be87050d72 0x2b8c4ac86df103e 0x5ac44b41439466 0x15c42aa8545117a) (w 0x33620a9c5b30aca 0x165c45e416b9812 0x25020e7c1c3039e 0x10ec18b803d1632))))) (q (q (q (q (w 0xff4291808b03fe 0x1bcc57189590526 0x17f449084d708e6 0x1bcc57189590e22) (w 0x2b8c4ac86df0d9e 0x36540b541ff8de6 0x1c442fe87170d1a 0x1bcc57189590526)) (q (w 0x73c3ef815282d7 0x318c0ff884f104e 0x2c0c4a684990996 0x148c493808b087a) (w 0x1ac44a487110bfa 0x257414983fd1242 0x2b8c4ac8aa302d6 0x2b8c4ac84730de6))) (q (q (w 0x37320a9c6cf0de6 0x1e6a0b5c5970b3a 0x4b453741cf8de6 0x9ce051847283ff) (w 0x1afc28383e50bc9 0x167653f87068b2f 0x173e3798ae30ab9 0x9cc14945e590de)) (q (w 0x9ce3798ae312b2 0x125a342c1cf1282 0x213c096816b091a 0x1f7c0a18b8b117a) (w 0x1b7c40e882714ae 0xadc367894f02a6 0xfe46e68c9512ba 0xa4c342894d11c6)))) (q (q (q (w 0x12363798ae312b2 0x5ae096816b0a11 0x12362e7848d10dd 0x238c34281c71299) (w 0x124c28341c7891a 0x10e436883e30192 0x213c0438897096a 0x5ac45e81c3037a)) (q (w 0xfe424681c710de 0x104414988e31b9a 0x21e342894d0d9e 0x7ac47a81010db5) (w 0x2504149889706c6 0x5ae677895c8193 0x13244ae8c0919dd 0x3220e3c6a107fa))) (q (q (w 0x207459381c70aaa 0x253c0a982930dbe 0x21c577844d039e 0x1a144a686cf0d42) (w 0x11cc3798ae312b2 0x21e3798ae312b2 0x28dc1ae866d0df5 0x29c44ae86750e1a)) (q (w 0x1b7c40e8b270992 0x238c1f283fd12a2 0x2504367894f02a6 0x2b8c4ac8293039e) (w 0x15c40b540c98de6 0x6fc5c5416b8aca 0x22c044886f109e 0x118c21b84390c76))))))) (q (q (q (q (q (q (w 0x15541b188f90df6 0x110c0e786a102d6 0x1b7c41387df0192 0x1b444a486cf02a6) (w 0x2564342894d010e 0x1bea0b5c6f315c6 0x27a4327855506c6 0x2574410898105be)) (q (w 0x17140b588bd0b3e 0x13c44a9894312a2 0x73c4a086a10822 0x207452b8b2708ae) (w 0x54c36f88251022 0x1b444a486cf129e 0x1a144a68293010e 0x5ae3798ae312b2))) (q (q (w 0x5ac556812d08e5 0x1bcc57189590526 0xaec1d5884e837f 0x19d435186a50956) (w 0x193c3368a37151a 0x15540d788970df6 0x5ac28381bf0b4e 0x238c36f88251022)) (q (w 0x110c0e7894102a6 0xa4c3688949088e 0x2b8c4ac8685129a 0x21e04380c90de6) (w 0x1b7c40e8a570285 0x1b3c4a781530193 0x1bcc571895902d7 0x21c38d895d0ae2)))) (q (q (q (w 0x1a144a681cf1282 0x6be07d881a810f 0x784096862b1241 0x22f40e789410526) (w 0x2b8c4ac8473010e 0x256414986ff0de6 0x3732043c6f315c6 0x80462540b38166)) (q (w 0x25343978d70837f 0x71e04389570526 0x250439881d10bc9 0x21c4ab88e3039e) (w 0xd762aa8aec83a3 0x15940e8816b1179 0xeae3798ae312b2 0x25242aa81bf112d))) (q (q (w 0x162c60486d1129a 0x256414983ab12ba 0x21c4ab86f315c6 0x302c15f8262837f) (w 0xde422d85b318fe 0x32b44ae857106ea 0x11d42f486750542 0x2c9c52b87df14e2)) (q (w 0x2074413878f0fd2 0x250c36f8829103e 0x255c0a9841112a6 0x25442e283e5010e) (w 0x70c367894f07fa 0x256414981bf038e 0x74445e86f315c6 0x15c40644263909e))))) (q (q (q (q (w 0x19ac5fe895d0193 0x238c0bd83630df6 0x22f4367894f02a6 0x25640df81c703a2) (w 0x250439886f315c6 0x746043895704c6 0x225c0df835d038d 0x9a412741bf83a2)) (q (w 0x18d416e80890d66 0x17a433a82271242 0x20743f48b2714e2 0xf940a986df103e) (w 0xa4c1fe89510b8a 0x253c3798ae312b2 0x255c0df84cb0d9e 0x249c6f84089810e))) (q (q (w 0x22413989411a66 0x25644a6808712ae 0x1d2a0dfc6f315c6 0x2b8c4ac82930112) (w 0x2d6c44b41c78de6 0x1adc6ca82ab0aaa 0x19a425f871711c6 0x1b444a4808712ae)) (q (w 0x71c60483cb037e 0x21c4ab829312ba 0x74629182b6838f 0x2b8c4ac816b038d) (w 0x4b42f2416b8de6 0x14340b588bd0526 0x22f20b5c0890526 0x8046e68b710286)))) (q (q (q (w 0x14544a48555112e 0x25044a7829302d6 0x295c0438957039e 0x54c0df86df103a) (w 0x2b8c4ac81c70d9e 0x74423941438de6 0x2240df81c70286 0x1bcc57189590526)) (q (w 0x18d43408cae8287 0x12cc22180891242 0x21bc291808712ae 0xa4c0a186cf0632) (w 0x21e3798ae312b2 0x1bc44a083730ef1 0x225c383870119ce 0x200420e855508f2))) (q (q (w 0x11a432f856f0936 0x251c35089531286 0x22632786f3010e 0x357c2e5827b0e1e) (w 0x1e9c40e8a570fd2 0x1b7c40f8547104e 0x256404389470c1e 0x1c120a1c6f315c6)) (q (w 0x10742d6815388a6 0x200c079800307ee 0x2e8c3a9875d0f2a 0x11e420e40038e9a) (w 0x3ce2b7849b0e02 0x400f83f70845 0x3cc5d180030f2a 0x17142a885310aaa)))))) (q (q (q (q (q (w 0x151c0a186b90d7e 0x13c44a98943172e 0x207c55486a10526 0x209c3d3881d14ae) (w 0x251c4a7860f0dbe 0x1bcc5718959010e 0x3cc10888ec8003 0x172c2e880e70d72)) (q (w 0x254c4a1808904d6 0x1e9c40e8a570fd2 0x207c5548547104e 0x21bc4a7860f0dbe) (w 0x1bcc5718959128e 0xe2a88087172e 0x1a1c21385ad0e01 0x1d4c06e880300d2))) (q (q (w 0x172c07386b901e6 0x254c4a1826b149e 0x1e9c40e8a570fd2 0x207c5548547104e) (w 0x251c4a7860f0dbe 0x2e5c3798ae312b2 0x2d9200fc551010e 0x2416d8ba706b6)) (q (w 0x30f4375408980ea 0x25345898a5d0186 0x174119807f0722 0x15c42558b3081bb) (w 0x22f41b68957109e 0x257415d82db05b2 0x16442f585df0752 0x39e03f88e3174e)))) (q (q (q (w 0xa4c0a1c55912b5 0x6fe089851902d7 0x2400880e7112e 0x54406e8951045e) (w 0x71e119805d00ea 0x24008817b037d 0x17403a815101ba 0x310445e41bf8186)) (q (w 0x1c94697895d039f 0x17f455189a305b6 0x148c4ad894b05c6 0x2b2403f88e3010e) (w 0x15bc2e3866083a3 0x257425282451302 0x256c3988de912ae 0x20442a985510a8e))) (q (q (w 0x20744128b2714ae 0x7444a38c3d0dbe 0x2e9c06181511592 0x238c4a1889703d6) (w 0x174117822700ea 0x37403f823312a2 0x255c693895c83a3 0x15644ad87310e36)) (q (w 0x29f2100c07f128e 0x80610084110aaa 0x74406e80870285 0x2e2c34d87d68423) (w 0x33ec4ab895d0aca 0x256c14987310e36 0x8041088c3d0ab2 0x7cc0f0884f117a))))) (q (q (q (q (w 0x89c0e881bf036a 0x37403f823312a2 0x21c61e8cfc83a3 0x33ec28c89488403) (w 0x8046a685650aaa 0x50c03f8087128e 0x8cc0df81f3109e 0x50e06e816b01ba)) (q (w 0x1d40f081c714dd 0x22f20dfc1d100ba 0x39a0a1c1bf0286 0x7440a1889703d6) (w 0x8bc119895101ba 0x22f4661895a81bb 0x2d845a585fd06da 0x99c16283b3075a))) (q (q (w 0x238c2c880e712ba 0x7ac06e807500fe 0x2bc34c8bd081cf 0x4bc28c8278815f) (w 0x15b42a9894b1292 0x1f7c057884f1a9a 0x2b6c39e8827070a 0x1fc2d586dd0de6)) (q (w 0x1672057c957128e 0x50e36f89810ae2 0x1c6c1d2895d06da 0xe44057895b06c6) (w 0x2be03f889703d6 0xe0c05a81830e29 0x2bc45e812b0406 0xd4411285fd0c5e)))) (q (q (q (w 0x99c16283c10766 0x1d400488e304ba 0x254407381eb01ba 0x2e9c6e840af912e) (w 0x256a0c1c8e3112e 0x15c42a9895d0e36 0x252a0dfc07f109a 0x54428c81151246)) (q (w 0x6fc4a48ac902b6 0x213c0c188bd0386 0xe9416d82d912ae 0x254407381eb00ea) (w 0x225c47180af174e 0x50c45e4183928e 0x85451b8a6d12ba 0xe7c129824b0c52))) (q (q (w 0x37403a818306da 0x225c471895101ce 0x9420a1c07f187a 0x22f20c1c25303c6) (w 0x357c2b88ac90406 0x2574105836d1886 0x1c9412583a512b6 0x60c31c82db0e62)) (q (w 0x171436f881f0fd2 0x251c61e8143129e 0x37403a80090dba 0x2544073807f03d6) (w 0x225c47180af174e 0x25245648d20815f 0x252c097862a81cf 0x2d244d180e700b6))))))))) (q (q (q (q (q (q (q (q (w 0x1d403f8953015e 0x2be44b81eb01ba 0x50e057823909ad 0x23420dfc6171ad1) (w 0x357c4ae802101e6 0x256c35d86bf1bd2 0x154c2988c6b08be 0x1fa452b87a704d6)) (q (w 0x207c40e88271552 0x184447189530dbe 0x2e5c4a7807f128e 0x54406d81bf0043) (w 0x184402d894b025e 0x1d4020807f12a6 0x225c0f58143128e 0x374057865b12ae))) (q (q (w 0x70c624404180ea 0xb640df884f1296 0x2403f82530306 0x1d406e865b12ae) (w 0x23841e4887481e7 0x207435f87e91486 0x256c36f8c3b103e 0x252c149894f0ada)) (q (w 0x184407985190c2e 0x5444a388bd022a 0x2b24073815b0406 0x196c4ab80411292) (w 0x1fc4a98943015e 0x225c0f580dd00ea 0x56c07882e28083 0x73a057c6eb02b2)))) (q (q (q (w 0x2974073895b0256 0x6fc4a3894b0526 0x196c4ab89890c22 0x238c700895d01ba) (w 0x7ac020894d015e 0x1fc0048075112e 0x3cc16d89a281e7 0x253405785fd04a6)) (q (w 0x1fc44b81eb0082 0x10606e80750012 0x268c3088239128d 0x94c0c182db12ae) (w 0x1d4004807f0bfa 0x5ac02040af81ba 0x56428c811281bb 0x24008812f02a2))) (q (q (w 0x28ec50685bc81e7 0x252c645895d0e4e 0x4ac45e829312b6 0x3744a686eb02b2) (w 0x2bc020817b01e6 0x1d44a3800900fe 0x1aec0b0879c8287 0x292452181bf89ee)) (q (w 0x255c56d881f103a 0x16f42b2885505ea 0x25743938dcf0666 0x4ac45e81431916) (w 0x25243758159022a 0x37402d895b129a 0x2bc079894b0526 0x2403f88e312a6))))) (q (q (q (q (w 0x2be020817b00ea 0x1eaa06ec4f102d5 0x4bc0ab81130ab2 0x5ec03a80090022) (w 0x2bc1c88b130082 0xe44589804102d6 0xdf406f4011815e 0x14642aa894881e7)) (q (w 0x2c4c00880dd1296 0x461c88041015e 0x19ec48c857d15e5 0x10633b85c50522) (w 0x1e1a057c4090a19 0x50e43780dd8632 0xc20b5c33b01e1 0x8fc4a340318212))) (q (q (w 0x73e0428d32838f 0x143436f83e51989 0x206a0e8c4ef077e 0xc40e880fb1a32) (w 0x19428c86b1038e 0x2032018c16b0f52 0x21a4328816b931e 0x7ac0ad41c78c06)) (q (w 0x1ea418b89410212 0x74628c803101e2 0x2a620f1c5591625 0x78c0ad41f38b16) (w 0xc5c08481d1112e 0x146401880f10f52 0x2b8435141d18f56 0x424008881a83c7)))) (q (q (q (w 0x4640ab89211282 0x7440188519062e 0x17fc53840318f52 0x1b2c2ae4119864a) (w 0x1b7a0e8c03110de 0x104330420184ee 0x2604252839d0482 0x25444a9894312ae)) (q (w 0x2e9c5ce404198fe 0x11b2108c2cb05aa 0xcbc153423989aa 0x1fa45248ba0847f) (w 0x92e15a869c848b 0x19dc2ff816b0d49 0x93e0f087e082d7 0xf143288b730a61))) (q (q (w 0x1ee2131c7e91552 0xb0c25683f30ef6 0x34e4247804b08e2 0x17fc19285e70232) (w 0x194437485c50cee 0xcac14182a68233 0x1434218814c84cf 0x21456a414d9b0e)) (q (w 0x2403a823c84d3 0x14e429286cd09b6 0x122c66e40098c42 0x1ac3f2423d8816) (w 0x9ce075891284d7 0xa0e07e810d04d5 0xa4643c804510f5 0xa864e6804513b9)))))) (q (q (q (q (q (w 0x267a040c52f0101 0x256a153c0fb0212 0xaae4a7895711c2 0x241c555861d11bd) (w 0x3ac48986fd00ce 0x239a075ca370632 0xa8c55742b78642 0x2e4413942a39462)) (q (w 0xb0e3638428857f 0x9ca165cbf704e5 0x78410142d5878e 0xb8e39d82588407) (w 0x9a21a8c51b0bf1 0x183c03d42698c66 0xd7630586de80f7 0x3821b1c4030a81))) (q (q (w 0x9cc5e640e184ce 0xb5e39d82d684cf 0x14b21b9c4551641 0x7bc108437587ce) (w 0xde612e885c8423 0x9da041c08307b1 0xed443a42778c16 0x22c29a843c8757)) (q (w 0x26ec3048a088767 0x233c30088cc876b 0x282430089fc8783 0x2c343568c72878f) (w 0x1b5c022888b0056 0xc6418b8d3310e2 0xc5c6cc43c9885a 0x258c39f81988797)))) (q (q (q (w 0xf2c36b896b0c1e 0x34cc022802b12ee 0x26221e5c3c9062e 0x23941de8b4f0626) (w 0x1e640cd8dbb0aea 0x7dc171808b0a6a 0xf6669985fd05aa 0x12dc1bc8b791851)) (q (w 0xb6c1d683af01c2 0xf6455389950e76 0x34cc2fe82d503ee 0x8546eb866687b3) (w 0xde41898c3c87e7 0x12dc26083f304de 0xeb41d780e10656 0xb540fb873b05b6))) (q (q (w 0x3861ec8d330bfa 0x1b5c07083130929 0xc4c00840e187b2 0x20c36b8dbb04d6) (w 0x384171808b0a6a 0xf241e581f707b2 0x11427184f11a66 0x2822041c02b0bfa)) (q (w 0x3a44ad40e18c0a 0x38450f40e99116 0xf263918bb881c3 0x9aa1e5cb371701) (w 0x15cc0a943d9801e 0x54e4fb88090882 0x3ca1f9c25d18b5 0x162c28340f38ae2))))) (q (q (q (q (w 0x2594041896687f3 0x41c0fe440392ea 0x1c94075847e8817 0x11462089ee8853) (w 0x10c609f8b9b03ee 0x10de094812f1031 0x147c4e7808313bd 0x161c2de44478a56)) (q (w 0x162c38f85bc88a7 0x7dc5ef44558a3a 0x2b94445845508b7 0x2a0458344558e8e) (w 0x38c4ef445f89b2 0x273c2fe8a1508d3 0x2aec0ab446d8d96 0x361c0a6840d02b2))) (q (q (w 0x1b74533846d0a1a 0x188431b86e50d96 0x342236c7471116 0x1ddc3b3800709ba) (w 0x1fac13f40a7814e 0x8340498341149e 0xc8c43080a70caa 0xc3c4bb8acb05b2)) (q (w 0x8ac11480350576 0x141c2b28783044e 0x355420680db1166 0x7422d833d02b6) (w 0xac433b82e706fa 0x4bc51388d90f46 0x285422a8ab10252 0x273c572891b1342)))) (q (q (q (w 0x1b8437285fd0d96 0x18cc50f86371376 0x27f43108a090b8a 0x4543a3888b0d92) (w 0x28542fe846908da 0x2f7a049c6cb139e 0x299c07480a79a3e 0x1b2c4e78ae50dba)) (q (w 0x2b92068c93d0126 0x2b945418093014e 0x29c53486e6814f 0x16ac22f89df0a3a) (w 0x1b2464389bb0126 0x2b92053c6cb139e 0x20f44bb80db861e 0x34449e80a7127a))) (q (q (w 0x3465348bb6814f 0x342074c4d90a61 0x222c2d5853701b6 0x24f40538a090e8e) (w 0x28544e48c74814f 0x1b2c4e786c913fa 0x1b9c1878a6881a3 0x26ea06dc5ab0a3a)) (q (w 0x3202068c9df01a2 0x16ac3a480d102be 0x24c06d89df022a 0x46c44540d195ca) (w 0x29c06d89df01a2 0x24e49e8ae50126 0x37f2053cc87084d 0x41c0ad80d183ee))))))) (q (q (q (q (q (q (w 0x8f45f940db888e 0x24c0418a2282bf 0x8a618c8a22841b 0x266c11ec6d71ad5) (w 0x288a13fca230056 0x8f41e342b1862e 0x191a19eca230056 0xb6c55b808b0d12)) (q (w 0xc4c4ad893d0dae 0x222c015891b067a 0x8344f78a230452 0x9fe13f82b112ee) (w 0xcf610687c113dd 0xd0648d84071ad5 0x35641138b3d156d 0x256c5dd8357061a))) (q (q (w 0xd0446c831306fa 0x138c27887e1022a 0x24f439e856b0056 0x9fc3a0833d03d6) (w 0x1f3c5cc82291116 0x288c5138b77108a 0x35aa1a0c20d13de 0x222c51183410206)) (q (w 0xf1a1a0c33d0452 0x8cc0448c811a5e 0x40c3d187b704a6 0x45422787e101ee) (w 0xcf40f58341146a 0x1d0439e893d05b6 0x246c513856b04fe 0x8344f784e309e2)))) (q (q (q (w 0x222c511802b0bfa 0x8641e340898452 0x1e8c3db82550466 0xc4c4ad810701f2) (w 0x3e46b5427f8bfa 0x9fc0e08d9d0f6e 0x222c511802b0bfa 0xc4c51141c18452)) (q (w 0xb6c36b899a84ff 0x9fc4ad831712ee 0x706511802b0382 0x2e3a13fcdfd1445) (w 0x17411b84cd18fa 0x2cf436b82db0e4a 0x246c1da80e1078e 0x8f611e8a2281c3))) (q (q (w 0x1a3404582d318f5 0x266c55b82db0e4a 0xac2fe80e1047a 0x224114888b1446) (w 0x260c3f0408984fe 0x13c40e0827f0112 0x222c10689ef09c6 0x2eaa044c93d0452)) (q (w 0x49456140e18e6e 0x260c4f741c187e2 0x28540714229841a 0x18343b8423d927a) (w 0x222c49289bb04ff 0x11ec20a88fc85a7 0x45409288ab1376 0x2aa45218b7f146a))))) (q (q (q (q (w 0x15ac2d987d90fae 0x28541c882291542 0x8344f784d91342 0x2f7c49e80890dba) (w 0x8f4044893d05a6 0x36ec56642299116 0x27bc0f487c085a7 0xec54a433d841a)) (q (w 0xcf441888ab1b76 0x21429c843d087e 0x12ac25288611376 0x8f42fe82290932) (w 0x24f4445820d13de 0x2245f2803b8112 0x10546f381528453 0x15445c18a2907ce))) (q (q (w 0x1f5c5548a4314ae 0x136425385b30fb2 0x49402641538ad6 0x9a40528005044e) (w 0x35f45d2844109d6 0x126424d841b0832 0x13644d08a15151e 0x15ac11e85510a8e)) (q (w 0x24f4114893b1376 0x222c01d8a1f0112 0x2aa43e5820d13de 0x10546bf40058f8e) (w 0x2aa400283ed07ce 0x13644d08a150f8e 0x26ec11e85510a8e 0x287c04482291276)))) (q (q (q (w 0x8344f7888b0076 0x1edc0b38648800b 0x113c36480090466 0x28a408a8c811412) (w 0x15544598005146a 0x8344f784d90ad6 0x24ec4dd86330dce 0x287c044893d0452)) (q (w 0x38a002c88b0076 0x1364fe8a090c06 0x1451386c90c32 0x2854114893b1376) (w 0x287c044893d1116 0x1344dd40058076 0x285438e86c90c32 0x287c044893d1116))) (q (q (w 0x4840a9404d8076 0x21846be88d90cca 0x7ac0f481d712ee 0x28544dd85551166) (w 0x29610689ef1342 0x8f40528c9317bd 0x287c002804d144e 0x1644580890076)) (q (w 0x70c4bb82d910c1 0x17446c8253038a 0x6d461282d30a9a 0x26c430403b8116) (w 0x7340e5803912ee 0x36ec01d88b30226 0x18dc29c88311156 0x27ba01dc1b50116)))))) (q (q (q (q (q (w 0x176106804d8aaa 0x38a04dc5630bbd 0x24f40448a1504fe 0x222c01d8a1f1376) (w 0x8344f78089127a 0x9a4430403b89c6 0x17ac46c8ba90386 0x25dc39b82db0136)) (q (w 0x27bc48d803b061e 0x24f444582ef041a 0x22cc00281b50112 0x222002c31100ba) (w 0x3632002c00515ca 0x1c9465a403b888e 0x4bc09487b680bb 0x40c517847d0113))) (q (q (w 0x1b644e7800513be 0x44e36b8ab6814b 0x1554068c0d113dd 0x144ef80890c56) (w 0x22cc08386d9139e 0x85c04440a5814a 0x277c052847d05fe 0x29636c89cf000a)) (q (w 0xc5c2aa8cb312ed 0x36e06d89ef0243 0x144ef847d0112 0x29404586d9139e) (w 0x273c08187c0814b 0x18ac06881538db2 0x1b3451181070112 0x1b644e7800513be)))) (q (q (q (w 0x2963668a23014a 0x142c0d0854302e9 0x1e8c06c832d02fe 0x273c00289df02ae) (w 0x36a068c2ff0db2 0x277c06880890296 0xbfc36c89cf000a 0x56c5c287a281a3)) (q (w 0x273c00289df01a2 0x4844e740d18db2 0x1b5c05340d98db2 0x44c03280851afa) (w 0x1b644e780a51376 0x147c06c89ee814f 0x144ef82ff01a2 0x37f2068c6d9139e))) (q (q (w 0x36636c89cf1306 0x3640a88197014d 0x277c04480a50226 0x85c36c89cf000a) (w 0xec6fe40a581a2 0x85c04480a513de 0x273c00289df01a2 0x273a01dca670db2)) (q (w 0x54c01d40a58aaa 0x25dc36682b0814f 0x29e05389ef03ee 0x29c0ac851f0099) (w 0x3e445980890f46 0x277c01d8103020e 0xee36c89cf000a 0x136097852300ed))))) (q (q (q (q (w 0x1de28f8129181d 0x56a01dc03b1279 0x268c36f4089820a 0x1afc1df82aa814f) (w 0x2b2402483f50c96 0x254c2ac8549112e 0x251c24f84a312b6 0x255c3548957094a)) (q (w 0x204440e8a430056 0x28fc2de4049904a 0x34ca068c72305ea 0x2c4c54c40d98c3a) (w 0x30da06dc94d1282 0x17c13541138e9a 0x17e0ac8c251b76 0x1ddc5798797079d))) (q (q (w 0xf9c65e412188b2 0x25040198a2c8297 0x892019c6dd00fe 0x94c12882810072) (w 0x1fe31b88e5046a 0x252401981a71299 0x1a5c15c40338d96 0x35ec53f80a682a7)) (q (w 0x29e4c0803312b2 0x5d657c8c35160d 0x20660b8081035d 0x9540bfc4910255) (w 0x29f404581e114de 0x295c52388bd0286 0x250427184111242 0x2564043895b062e)))) (q (q (q (w 0x5fa0cbc94d0066 0x2954186417f83c2 0x211c4208b990f92 0x22f4523837d0343) (w 0x954113811502fe 0x29f40458b3d0102 0x250416d842d166a 0x21c4ad8411062e)) (q (w 0x15ac271803312b2 0x18d44a681d11296 0xf542e940819242 0x9543bf823707ae) (w 0x18d416d8011167a 0x22c271841114fa 0x25044908081085a 0xcc4ac81d1062e))) (q (q (w 0x262432880488103 0x65c36a82bb129e 0x255c2b5881d0286 0x20405386230baa) (w 0xcc4ac808712b6 0x24840e8894b129a 0x29c27f86de814f 0x2d4401989590102)) (q (w 0x2064a6808712b6 0x2562043c6cf12b5 0x29e4ad80330dc6 0x312a0bfc4bb0989) (w 0x155444b895b19ce 0x7444a689490aa6 0xa0cbc03312b2 0x409f801f04ae)))))))) (q (q (q (q (q (w 0x154c4ad864f0cc6 0x25344a481970d42 0x3244ac400183a2 0x262c01040038066) (w 0x21a00fc921129a 0x25340e889490aa6 0x9042ea8ccc8043 0x25644a189530082)) (q (w 0x7a020c9570066 0x25040ed842d025a 0x194021804106e2 0x2ebc0018c6b117a) (w 0x1294010894f172e 0x1e9c408800112ae 0x20943f48b2714ae 0x1b7c40f881d104e))) (q (q (w 0x15442a38897014e 0x7444a485530aaa 0x2534019895909e2 0x243a000c081128e) (w 0x155c44e8ca3115a 0xdec524847b1022 0x2074412854906ee 0x129456d8c43103e)) (q (w 0x250c4a98957092a 0xcc4ac856b128e 0x7e18584488007 0x16cc0da85590ce1) (w 0x50c3d3814b00ca 0xf9c27d81151242 0xc350801f16ba 0x209c3ef85570a92)))) (q (q (q (w 0x310c1bd8a571af6 0x2044a389531286 0x256c36f881d1486 0x44a5856b0526) (w 0x126c0198959129a 0x155c6bd801f16ba 0x20742a4837b14ae 0x250c4a986df1886)) (q (w 0xc350856b128e 0xcc4ac829312b6 0x253404080011296 0xc36a89a68007) (w 0xa4c4ad85531292 0x25644a680810002 0x1b545a840018066 0x253440e86df1312))) (q (q (w 0x225a001c03312b2 0xb6c39284cd0ab2 0x25042168003003f 0x257449088e3062e) (w 0x13c4149895b0002 0xe4a6803312b2 0x44ae88e3003d 0x2534278829312b6)) (q (w 0x1940a5401f9242 0x209c08a87a702a2 0x12541f38adb09f6 0x2b240f58d21128e) (w 0x154c2ac8949112e 0x256c490801f12ae 0xcc4ac84f10526 0xc521894d0ad2))))) (q (q (q (w 0x10b401989591896 0x2ca001c03312b2 0x21406680cb0132 0x164200fc1d705ba) (w 0x238c62580218e4a 0x50c000895d1242 0x256c4a68559112e 0xcc4ac84f10526)) (q (w 0xfa40b083d08083 0x10c6ff89448087 0xccc1ad834d022a 0x22f41c3878d0372) (w 0x15b45248a430f4e 0x207c40e88270aca 0x125456d84a5109a 0x25040f580e7128e))) (q (w 0x238c0208957062e 0x225c000895d1242 0x50c2a985591592 0x250c2ab874d0f26) (w 0x256c4a6854912a6 0xcc4ac84f10526 0x418006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123157382946868),(1,1008905278416609332),(2,138546787311701),(3,1823994134176776196),(4,75264155693712743333150873),(5,117658348609669),(7,119860593524869),(8,7121253953303814922292),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,40047415453351650975696116439135166516),(16,77077913200363785579372697),(20,126034243265919892595023877),(21,66527433515093),(24,968391029953863732),(25,16711581748),(26,792726454291046533),(27,65289853472988666008936601),(29,138550613057660),(30,108312969494662),(32,1008905278416388128),(34,16979255381),(36,2311191866337915215178421036528437415209317798771293585456),(38,968384431541919879),(39,67),(45,6235476935654773530676),(46,77077913376038258994585776),(47,594276508267729143855567806600),(51,10939588632),(53,80273342496881),(54,14647043593583743614985),(55,38552236802003045694404781046993322116),(59,1148541614467260563),(60,13490004103),(61,99136381775375726545518600),(63,338959623536557242865388188803465607184481),(65,123703179010133),(68,7969952794534623781000),(71,72846340934460285912645768),(72,210015244501051),(73,138555177050236),(77,77378373659746127207178393),(80,61662153550824910076723344),(81,1139534415212847257),(82,1135023662652203037),(85,389300641935232441916208542080267184160785),(87,1040450275608019079),(92,9408771818932743168154),(93,684627416702812281),(94,131402243891334),(95,1013428677844263047),(97,972869339471618183),(104,77077913344504813386465332),(106,539798683504857145659517739148),(108,16175145191),(109,631416523388336724012285034548),(110,12080021529),(111,38387453493361538668937248),(112,75264524470952287177801887),(113,761166618121920597),(114,16712081641),(116,12544240881519320178708),(117,1148524020670759033),(118,999886538988003475),(119,9150666049822886010953),(120,7932910683750807928884),(121,4685968444012919783455),(127,7859159740101816459411),(135,7859159740101682143365),(136,954848893111279751),(137,2150158272584468679683760567369732),(140,172884213875438210139559112320511715639361),(143,9445872500154771898583),(144,170158797374481700172127803837005831700484),(149,6641544022998964535348),(152,9150553421901131186296),(154,38388006967746293205090369),(155,815238954265788563),(156,77075699505508196780597405),(157,77379554359460933129224351),(158,70125113998060368868745369),(161,12080840756),(166,8597218685024631701641),(169,77077544251975361669415054),(175,42373828132161427100400783086505443462),(176,14020088513050473963580),(177,96768164659336),(181,38387564223370526038982704),(182,614086268241384489682369183816),(183,855787295844065427),(184,657599221734539289),(185,6936696433976968118419),(186,4464575984433589985302),(187,77379554359467529997664415),(188,123709488226505),(191,8892312543157816533044),(193,574473094121388434720839237764),(194,130870389230212331186946065),(195,54407307257454338375327796),(204,864776898751406144),(205,1080990369707925609),(206,116561118437460),(207,279807698323500494243930701892),(208,14130629346659406233622),(210,57733144583033619974643860),(212,345764107516461582118808967110381446242440),(215,64381941411478204589310004),(219,309521886228262385869476298788),(223,517286026537245211392945828751860698611734),(224,31435871780660140451348487),(227,309519165776233364882236907537),(228,21104030014093996422233764457689235500),(231,10268844169),(232,118211795648564),(234,9372026980913873797318),(241,13245271212161739063376),(249,9408852906269715472544),(254,7969754636150751002757),(255,7969961819875954598024),(256,2576175541247758973851958472359965),(257,7121204408210355814535),(258,633902377990588229915770339516),(264,58337201673478512206553228),(270,15369265276),(272,1013430327178879111),(273,1026915284316102788),(274,1026919682631049348),(278,1324114368627269638),(282,1121523314164293729),(283,126455515504774),(284,594282553745404487982694662284),(287,860284847150874779),(290,126035128867289459990233148),(293,1144046262788145343),(295,41210611658986027037979724266419175572),(300,9445818456958035304601),(301,262462633392378466706752110620),(305,1032479775865302696978226421780),(307,633902377990552182424838856854),(309,131951194325124),(310,7932820615056929751176),(311,102266259734690),(313,1966243),(315,7646782895130054720405976321114141),(316,7969952812676565639318),(318,846764701413228677),(321,1080963426908545158),(322,1026943870812586069),(325,68915708509049480019157140),(328,1139528367697231896),(329,139102583685172),(332,13208337187768912715823),(333,945897415875457571913424764975),(334,13503584176538181550129),(335,9408852909568317464729),(336,1139547059529613432),(337,1720444885033271343),(338,126455716831366),(339,9150544411403207360632),(340,105563317805080),(343,3991983132392807325053002493891056829720805420),(347,105564056002585),(351,140204443983974),(353,16980295800),(357,869287647755051080),(362,127556302217379),(363,72846082535908821832040607),(367,2341921085449123768912464039332733233478656735290516373570),(369,1085491218744877209),(376,126035018141776923609833493),(378,9445818456959042035872),(379,544992185599828041),(380,8458074322377402419127344983253045),(388,8302039248048468779060),(402,108505778346419773397311553),(403,1121476580557750396),(404,1148557008301646014),(410,8892344073304956895284),(412,37782842924017847047143453),(413,10268778629),(419,17046683732),(420,77077322904560024413290656),(423,981897982156275784),(424,8892371098751414640836),(425,76470978287233507569860753),(430,206716307120229),(433,1044962121640239311),(435,623979814880775734392358338700),(436,9408974489714014150812),(441,557138912068617926376648736870),(442,3579060206902842753046),(444,596757225156450586630701834409),(452,111527465611576749402406934),(454,999917328668999815),(457,15090976935049859096580),(458,136349643374645),(459,972865490711117957),(460,279807395833728110513388732462),(462,14093884498193834369086),(469,59157582676319694354885823030704128004),(472,1148550411634614494),(473,70125999509340898131779737),(475,136904298799297),(476,815235655193903188),(477,887298196832829572),(478,896305396087570564),(480,8486529181490973843486),(481,29961965646353279914391515904291907012083186728964),(484,1148550411634614491),(485,633901471333153050184327495877),(486,13134590746619634556996),(488,6653432566578965862614287772098630),(492,8855419053362740609158),(494,954878033323925636),(495,1026932878649892996),(496,1026937276696404100),(497,1026937276964839556),(503,108203030288100962368938063),(505,1135012671898640540),(507,12027736550504854511622),(508,1148541614534877382),(509,42208039780443733308574319003521589446),(512,633898146196754211054518796340),(513,9150598488138068787264),(514,77380661380308926490812592),(515,58337349278957948676317332),(517,7969808684294551576709),(518,1035941177416278150),(519,1035945575865442438),(521,8301850071023783952520),(527,13134644792563942072388),(528,15369265272),(532,77077913200374231611023481),(534,12080840825),(535,9150598490336890331256),(536,58336611337118160574406741),(537,7969952821472054550660),(538,8486502191785355886792),(539,8265109703064537825376),(544,15053020595190753755202),(546,923326993851793540),(549,932334193106534532),(552,986377388634980484),(553,9445746396066468855967),(558,8855464099249048592480),(559,31133049971391631775154196),(565,131957302001805),(567,9187136147929091252321),(573,15237582624165011775561),(574,7933005268139210096788),(576,9408924973208125710498),(580,7637744768020833730696),(584,7969754638899999875205),(586,8855337974270226407476),(599,1121515609998917656),(604,1116978477548707925),(609,9334921801041160978591),(614,77380661164105355031191705),(616,9445746381770468901023),(617,684627416702812213),(624,188022797295635),(628,1144052852273717333),(633,108202919607636519708975187),(636,1143983581094928469),(640,140754200223945),(642,6383334645262242160775),(647,8191327264457543114887),(649,139654687866964),(651,977398225181523992),(664,12544240880419607224340),(669,633883636688441236072824627301),(671,1153058408234557609),(688,9187564039927511056591),(689,77378373749821968246628509),(691,1121528813870317761),(698,571997214891512034342143697031),(699,1116972980930379801),(700,56494725384528362084999568864028565510),(702,210015244632123),(704,107599010140684363212816420),(712,77380661164101506740494489),(713,77380661308229888955900061),(715,886432171481282662989499785299),(719,1148557007630377119),(720,77077249230186365381238836),(721,7084265880767993774144),(722,70126184012818126881456264),(724,1121528812863496361),(733,8818557095910540173472),(735,810733703222960180),(736,70126110063690805383864486),(749,348491019297543399918651723892460371591325),(757,77378373691277921869865113),(758,13171547294508356788286),(759,1121528813467279513),(777,1085494519158849702),(778,1121523316177813670),(786,9445881507353757745305),(799,77077581330116591167545506),(800,633893309312749000191349375135),(801,77380439695048293587943448),(806,633898145015986920813239722141),(809,14093884496543895789647),(812,76473708409852867841654809),(823,1080994217999302828),(825,1135037413527748780),(829,13208377720715449483311),(837,13503584176538181550126),(840,72846340934452039239540872),(846,1144046262788145326),(847,1144045712428351662),(853,6862963503626974257287),(854,8892344059559182409885),(862,7121298999746992775313),(866,1035941177416278183),(886,34156213174254881670037540),(906,58337607564905675761115289),(916,968373436022988947),(927,8301940156211544694937),(930,15717068780756244143063044),(932,1153058409375604889),(935,1842008532686258180),(936,105563317248024),(937,14499618272979467206722),(938,3547445),(939,1860053722890649650),(940,16979533924),(941,14942340130748496445506),(943,3350805),(944,1008892086827352149),(945,3350811),(948,3547423),(949,15638257893),(951,3252519),(953,1044928033221836824),(954,1148536666665394383),(955,1819512527466643500),(958,869294244422172825),(962,14020088513050473570349),(964,3252549),(965,1040453574210543817),(966,477902286077325450119790960788),(968,38388007008281438160666684),(970,3252551),(972,8301940149613870915732),(975,7261909808262209505806627541467208),(977,9297920205609078169724),(978,3481929),(979,3514697),(982,1026900988382969956),(984,900800198816596040),(985,954843394345042004),(986,864771401797632064),(987,1134987379439861884),(989,12885336089),(991,3449173),(993,309517049491862665987245850668),(994,7896071221203576725568),(996,3449175),(998,116558702551137),(1000,12147720276),(1007,3514721),(1008,5030592243528567645568295047970964),(1012,3416421),(1013,3449189),(1014,3481957),(1017,309521886228302928163606331430),(1019,3449191),(1020,3481959),(1022,1711436585125765173),(1023,1026918033095172228),(1026,963850593599782998),(1031,707149264137011284),(1032,3481969),(1034,1157565308677881920),(1035,684627416702812184),(1036,1008886589873487968),(1037,810728206269186100),(1040,13208440776058035019846),(1045,77078208514915346291171490),(1046,4464575988282216226838),(1048,9187383865151929393300),(1054,1121520015763841193),(1060,1153058408905646249),(1061,1117012568181407864),(1065,1121528813467664553),(1067,1040455223679312073),(1073,279807698175895012607363776544),(1076,111225787599526599590420497),(1081,8486475169636828758163),(1090,14093884498193834369118),(1096,77078319244940828349309135),(1097,89618318680117),(1098,9408956494009484279928),(1102,309519165997544756919495245870),(1115,9408924951217087725728),(1116,1121520017173307590),(1117,36573843403006862235525142),(1121,54407528654424115141181492),(1129,99516742344728),(1134,77379812613877415105822880),(1138,574473094970082794893888102536),(1140,633901471333126026385056727215),(1141,1080989266169765993),(1144,12987079847173117173777),(1146,633901773527669405504108732564),(1151,881451091072486304541118734409),(1154,37783396483986388941447241),(1156,631417429234187251788138356884),(1157,1144046262788169905),(1162,1148557009039663261),(1164,111225344864159682825822285),(1166,9371914347487110922366),(1170,1153058407294771353),(1171,8892344063958369771673),(1173,1121527164670107745),(1176,67103020661321796974485639),(1177,1035937876733272169),(1178,572017632392921147),(1186,8486403092793753395252),(1194,564568363958570214106283081752),(1200,9445881505702947012766),(1208,314474552969101674194794111049),(1214,1026935627428962436),(1218,51081285320316933118812245),(1219,954862087519248519),(1222,9371972920119112179817),(1224,8412616104406569263134),(1225,4685981958111478079561),(1226,1080989268317249641),(1227,8412670170691841892436),(1231,1116972980930379896),(1234,1153060608667017403),(1242,83571205636120),(1252,51081285320315832667643977),(1268,13577312604388730724423),(1280,9150296699128104280149),(1282,1080990367828877417),(1287,111225344864161882049978405),(1289,14610384314611207356482),(1291,109964048924744),(1292,2576170584952838601561957374214188),(1293,9445602253386978418845),(1300,12618036868861838114889),(1304,1720444885033271358),(1305,1720444885033271327),(1307,1148524020670759074),(1308,1720444882952806462),(1310,1116978477884440661),(1313,3383639),(1314,15089945617330784911409),(1315,1720444885033295903),(1316,3416445),(1317,631416522429015963489000358022),(1318,14093884496544566927422),(1319,107598382910852910686052425),(1320,1878068121400131637),(1321,8302039248048467902494),(1323,3383679),(1324,3137917),(1325,38386604875566957466009631),(1327,1540278907021344799),(1328,9150301217023463555192),(1329,9371981942711529709673),(1330,1139547610023534761),(1331,12147720312),(1332,1157562001754161216),(1333,8855198339041673674776),(1334,869299742987010207),(1335,7969862721992052097160),(1337,1121515614495211592),(1338,977365239832674376),(1339,1121515614495309896),(1340,977365239832772680),(1341,977347096280104984),(1346,1157562001888608320),(1347,136902083248192),(1348,1153058409174204585),(1349,65287639638491247896166430),(1352,3137889),(1355,1044962120633229447),(1359,977365238222078024),(1360,1157494381789249600),(1362,1153058408301666473),(1363,1035953272043544681),(1364,3416405),(1367,1720444885033402462),(1368,123709487833241),(1369,115465033918161135642271766),(1370,7933005284632488460420),(1372,123155503644725),(1375,9408852905719019782279),(1376,1616859343012642866),(1379,136905372737737),(1380,689132662241525788),(1381,869296994543542434),(1383,7822288786995836600404),(1384,972894631259349140),(1385,9445818439364976648352),(1387,38387896273771601955954735),(1388,139650795937950),(1389,206716307120201),(1390,7379386762146062336052),(1391,14130714927699797540944),(1395,9150274193224595308596),(1396,139104864895060),(1397,16979525716),(1400,8855126288044705611828),(1401,262470492037476332793191841836),(1402,1121528813870391449),(1403,136902620020788),(1404,206716307038281),(1405,139648178307125),(1406,9445881489758954447001),(1409,574473094970082794893887996036),(1410,136905372737689),(1411,12618036865013211799574),(1412,977365239832690760),(1413,16175145189),(1415,3514709),(1416,1135023664531251224),(1417,6641553030194527731764),(1418,7822144650911939199040),(1419,7895931627206777421888),(1420,8892375584755768656008),(1421,855787295844049043),(1422,725165861937872960),(1423,1116979577060253719),(1425,38388006967746293205024828),(1426,16980017239),(1427,3383655),(1428,2941285),(1429,16175145161),(1430,279805582297442755326731616278),(1431,7379382221162167181336),(1437,9445818439365110866080),(1438,8892235973167320187033),(1439,77379554359468629844836509),(1442,7822108621017824526366),(1445,9445872482559699689625),(1446,1013430327178879174),(1447,7969898762884168753285),(1450,9482747966750613733440),(1451,7969714102104837128325),(1452,1153058408100339881),(1454,2271904730338006202848682145497134),(1456,9445602257235269116061),(1457,3449161),(1460,11990861078954968186946),(1461,7708197100478707265419444872511524),(1466,136904231616608),(1467,3514711),(1468,869298644079460514),(1469,1135012665723887680),(1470,8412616123095850721344),(1474,7969961813278951940243),(1475,633901471333153050184327233708),(1478,75264192587187691981635608),(1481,851279847053607069),(1482,8855464086055177527368),(1484,3547447),(1485,869283245211238424),(1487,7969862721992052097172),(1489,14610298737421724516418),(1491,869298643609600157),(1493,77380144655277888233537695),(1494,136902620250184),(1495,99136086627470547662479430),(1496,140202430685341),(1497,1139516821281816738),(1498,109963242962969),(1499,1153058409308422313),(1502,869299192425062449),(1503,136903559659545),(1504,9445818464106941358256),(1505,16711680025),(1506,7822131125819473125460),(1507,118761684983831),(1508,139650862661685),(1509,29319919505397767626555414),(1511,716158662482231443),(1513,1044962120633180246),(1514,9408852904619978268825),(1515,972865490711134341),(1516,15385134050510213890067),(1517,4868332964281059952614886513688712),(1518,7748766872050519959116362566647870),(1520,9335137974922786513058),(1521,77378373754332164943773841),(1523,77380661164111952100982929),(1524,14093884496544566927454),(1525,314470926191642825358326612016),(1526,41210733388109899868707539066578862216),(1527,314474553079809160784370073648),(1528,6936754982421794029713),(1530,7674566190327676338225),(1532,64381941411478205394632756),(1534,9408924967160811716770),(1535,1026906485336866901),(1536,314470925933311840535187865622),(1537,77379554359460933263442077),(1538,103366240018453),(1539,1144046262788087982),(1544,38388006967746293204910118),(1546,1720444885033213983),(1548,8301994206003069091976),(1549,9445746394416463552672),(1550,1080990364607651945),(1552,77380144799411771631329440),(1553,8486529200182671515712),(1554,7969898751339095335045),(1559,16711680163),(1560,77378373745324965554774164),(1561,1144031963700273247),(1564,1121528811319795875),(1566,8486403092796035375156),(1567,855787295844065437),(1568,572025877991956511),(1569,4686036011203080994878),(1571,8855473099851636269140),(1573,105565196853300),(1574,8486403077402872586264),(1576,1148544913472086175),(1577,1144046262788145329),(1578,77380144857962415681773744),(1583,27918278760),(1584,8855464081656862548032),(1586,8781695141207252517064),(1587,139098422444056),(1588,13134563722822712729673),(1590,6936718953624775065733),(1591,13208332683068834390054),(1593,702645113142812696),(1595,38387564200851427920691238),(1596,1153045214161797215),(1599,1720444883154198590),(1601,9445818439364506919072),(1604,1573027),(1605,4686036011203080937503),(1606,1540300897388240927),(1607,968373436358566035),(1608,9150454357554480742416),(1609,1121528811856863385),(1610,1148536666665377993),(1611,9150589481488032718968),(1612,864771401797632121),(1614,53199119357155448965939336),(1615,12886237305),(1616,1153045214162182304),(1617,314468809833471633322033012780),(1618,107599010140684363213062212),(1619,15638257865),(1620,14295523380),(1621,14020097521898996146236),(1629,8264848494286016135264),(1631,14295523448),(1632,1040449725718405270),(1633,38388007003775639711367199),(1636,1720444884026376251),(1637,869283249036984348),(1645,9372080983420290474079),(1648,111225344855152483302244369),(1654,981897982155882520),(1655,9445881515601102094542),(1656,65289669010057028514799751),(1658,53198639737299335484866695),(1659,1144046262788169902),(1664,981886983952621719),(1665,1121528812863561921),(1670,27649843304),(1671,67103352950413652806238343),(1678,972865490711117959),(1679,1121523865665151129),(1680,7859218291844841676948),(1681,1013420427815624854),(1682,9408924951216752156825),(1686,1157565304919687264),(1688,12618036868861838041110),(1689,168),(1692,314473646385435442613838397520),(1694,99136086640974748669124625),(1695,77380144848953015792959657),(1699,13134590746619634556964),(1702,12986944728737324982289),(1704,13208620918393929523301),(1705,1121520017173127321),(1706,7969754636151019479173),(1707,1540340480276619286),(1708,1031427680908943508),(1710,9187383869000824160409),(1711,107598235323386772274618404),(1712,9150292209824074612856),(1716,1044962121572753543),(1718,12987016787982039621649),(1719,846776246755074181),(1720,9445818456959444771017),(1721,14094316844858177626215),(1723,9445746381771072995481),(1725,14093884498193632993367),(1728,9445881516150320775343),(1729,1540278906820042759),(1730,12987016787982039638033),(1733,2576145827361938038853907807453232),(1736,7969754636150751019143),(1739,262470492037476332790507159556),(1744,9445746393866908999833),(1747,113945944521174806136946767),(1753,117111478493317),(1754,7969952820925856006277),(1755,8302007697010741919892),(1756,9408708777335999340706),(1757,972865490711109768),(1758,77380661164108104280064160),(1759,7969961801733610045587),(1760,8301994206003068993669),(1761,8301994210403799998597),(1762,77380661164111952772087968),(1763,53199193144132843315757192),(1766,981897982156111924),(1770,105563317805120),(1772,83571206201396),(1776,6420241645857945133211),(1780,9408978994411810865312),(1785,138548666663033),(1786,13134550211474074664996),(1789,1013398437381013534),(1792,9408852893622244491421),(1793,1013398437112578076),(1794,1153061707239252167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c2a981bf1291 0x2074521881f1492 0x256c4a680410b5e 0x57a021c4f10526) (w 0xd6c5d3834d0462 0x250400883870f1a 0x2b2444b892111c6 0x256c4a685530ab2)) (q (w 0x25740a184f10526 0x20609188bd0002 0xd9c13380990b41 0x14144618188810f) (w 0x1d0c4278087012e 0x2ec4040839103a6 0x248408a8123117a 0x2b2444b800112ba))) (q (q (w 0x256c4a685530ab2 0x50c01984f10526 0x1a8a040c041036a 0x10c37b8049053a) (w 0xfac3a7801d0102 0x50c000894507da 0x201c22085531292 0x250c2a485570eb6)) (q (w 0x10442d889530006 0x138441288110c22 0x256c56d881d1486 0x25644ab84f10526) (w 0x253402085af0066 0x109401183928087 0x1e9c02184fb083a 0x184440e88271486)))) (q (q (q (w 0x15242ab844115b6 0x2564278829312b6 0xc4a189530066 0x253402085b10b5e) (w 0x34844a3400392ae 0x156456489491242 0xa4c4ad894d0aa6 0x1040da814309e2)) (q (w 0x2ec40bf801e8047 0x7140e988bd109e 0x8c00180211282 0x238c2ac88970082) (w 0x44ae8921129a 0x50c278829312b6 0x7e07d8bf88007 0x7ac6f4855312b5))) (q (q (w 0x2574490894d11c6 0x50c01889490002 0x225c62580031296 0x25342aa803312b2) (w 0x252c0a180311292 0x14ac06840018006 0x18944a540038002 0x256400189490106)) (q (w 0xe00087230066 0x147c4a480831295 0x401989590a56 0xcc62589588047) (w 0xa4c645895a8063 0x25642c18a531296 0x30f2020c0010066 0x1041c785fd06f2))))) (q (q (q (q (w 0x328426083350612 0xebc19584010b86 0x34cc16d8b3b05c6 0x8c00185bd12ba) (w 0x1cec06e886f1626 0xcc4ac80310722 0x3482001c0010b56 0x16ac5898dc3035e)) (q (w 0x25040008d330022 0xcc4ac842d062e 0x34cc008801e8063 0x256421683171282) (w 0x4ac5cf401f8066 0x25040118d3303fa 0x256418b842d1626 0x10600085ab0066))) (q (q (w 0x7c0208c8b1179 0x256c4a48031092a 0x25644a582930106 0xe00180010066) (w 0x34cc0aa81fd01e1 0x8c00085ab1626 0xcc4ac8317085a 0x206c07b85be8063)) (q (w 0x7444a48d330022 0x421680a312b6 0xcc4ac83171282 0xc2008c0030062) (w 0x256c0e88949030e 0x10b400080110146 0x256418b89410006 0x118427740038066)))) (q (q (q (w 0x20c4a4801f0b86 0x16142c7894b1b9a 0x257439380db03e6 0x2c4c01189410006) (w 0xcc4ac842d062e 0x1a92000c0010b56 0x33ba001c6f904ea 0x12144984011889a)) (q (w 0x32c0638465099e 0x26fa00fc0ad00e2 0x40c451810b0abe 0x8c369803a8047) (w 0xe442ac8b168047 0x7ac45186d30076 0x1b644df403195a6 0xc41ab88a30abe))) (q (q (w 0x26fa018c6d30076 0xec36c80338aa6 0xc439d89d30da6 0x1062c78c208063) (w 0xa7a021c8b70001 0x2de400040498b0a 0x20636b800080e3 0x3382043c3590001)) (q (w 0xec6f940999022 0x2fc00a40a78da2 0x290c1d540ad8442 0x8446e340b38fd2) (w 0xe0c5d340bf974e 0x2be09780ae818f 0x12064c64d16c1 0x34602280cb8aa6)))))) (q (q (q (q (q (w 0x1b745848a7314f2 0x1b9c319892881b7 0x37606d89b70e6e 0x39e64989251271) (w 0xfec1d1823504a5 0x324c365807f02b6 0x1564457407f8c6e 0x287c39c89eb03d6)) (q (w 0x37464980e70e5a 0x309402f806e81e3 0x29ac4188559115e 0x4fc2e489390c6e) (w 0x1cb450f873913d6 0x324c07880db01ce 0x1b244fc406f81ba 0x1be06e8c9300de))) (q (q (w 0x206dc12704d5 0x144e740dd8d9a 0x165400840e793be 0x4ae374879081e3) (w 0x32a0a1c2ad046d 0x21f443c887b0522 0x1cdc41e8b590a7e 0x1bc188887710da)) (q (w 0xc4400040cb81ba 0x32c443814b8d9a 0x1144e540cb80de 0xc4c50e415f8da2) (w 0x134135417f8196 0x272a0c3cb4f170a 0x276c04181978db2 0x40fb8535030e)))) (q (q (q (w 0x6be18c8886834f 0x28744db817f034e 0x80c06d41a78196 0x36e17f8217049e) (w 0x287c0d3855313d5 0x40cb89db02be 0x148c0c3415f82fe 0x28744db81af030f)) (q (w 0x57c0bf80010196 0x3e4094847c82bf 0x22bc2aa89ca832f 0x6bc4f581eb0db2) (w 0x5fc0658a1d0002 0x2f620afc15f034e 0x20c4e8417f85d2 0x20c45041a793c2))) (q (q (w 0x160c6b841b99146 0x71630d8bd2837f 0x2bca0e6c52715a1 0x29c07341d18ffa) (w 0x74e01d888a814f 0x270209ec6350279 0xb341d341e98056 0x836188887683e7)) (q (w 0x27ba108c21b1a65 0x1144e9421b8126 0x259c4e4896a8453 0x8d64b7897312c6) (w 0xfea11ecadf1af5 0x90630f852107fa 0x19443f48a4916d5 0x95e29b8afa849f))))) (q (q (q (q (w 0x412b84f913e1 0x2eda12bc9e10d9a 0x9a65e482678e72 0x278400080d113e2) (w 0x95e49f86cd04ae 0x24fc12b851d04d1 0x95c27489f084af 0x147413342578d8e)) (q (w 0x144c12b80dc84cf 0x9a6187800084af 0x2ce40680b31015 0x154c43c85910f99) (w 0x1c8436585d5057e 0x9fe2a989ca84eb 0x272a148c6cd04d1 0x1e140e842938d96))) (q (q (w 0x8f433a892a83a3 0x8f632884a50c1a 0x26a403fc08b00fd 0x1b244e1823d14e6) (w 0x23dc04d87370526 0x27044df827504ae 0x273c43c86211a3e 0x26e14889650d8e)) (q (w 0x29cc4d4807f0dcd 0x1b1c4e785c9047a 0x18844b28d1f1382 0x355c30a407f84ae) (w 0xa4c0048566847b 0x89c11e89c300fe 0x21045cc87c9061a 0x28cc091837d108e)))) (q (q (q (w 0x95c2b5809b118e 0x1b1c4e789bf04ea 0xa444b28d1f1382 0x417388790c42) (w 0x1ecc4078dbe8013 0x18842928d551ad2 0x1fc366800880ff 0xa444b2887903d6)) (q (w 0x347c4e789c10f9a 0x188443c89650d8e 0x39a004c6cb0522 0x2427186c70aa6) (w 0x21ec68f89d280ff 0xebc2ed87608137 0x27ac39b82db0d92 0xb543638d1f0862))) (q (q (w 0xeba11ec0090c42 0x1b2463981f10bb6 0x21f4443873905b6 0xb543638009047a) (w 0x158c639423d8c42 0x1ce4620886702ee 0x188416a800910fa 0x9d64f389c882ef)) (q (w 0x157c4528ccb00bd 0x26b453d808b07f6 0x138c36e8b8d04ea 0x347c11e86a10012) (w 0x1b24310825702ee 0x2427186c701ce 0x26e310807f0136 0x5de43e85911149))))))) (q (q (q (q (q (q (w 0x5dc68f8e0110c9 0x26c2af872105aa 0x188436380e700fe 0x25ca03fc00909c6) (w 0x4187887115ea 0x1fc5ba807f0d9a 0x5de03f8b748137 0x1884045805f07f5)) (q (w 0x226470182350d92 0x14dc38f86c90abe 0x5dc14888710e92 0x138c310809b0d42) (w 0x86a03fc07f0012 0x258a03fc07f0d8e 0x154c004409b861e 0x39a03fc07f02ef))) (q (q (w 0x24271807f0d8e 0x314c2f885c080ff 0x5dc4454235980e 0x21c4133887d0d8e) (w 0x2dea0bbc07f0522 0x149436380090ace 0x8f6148807f02ee 0x205211ac23503a9)) (q (w 0x24ac11e82350aa6 0x1b2437386cd0012 0x5dc29283630522 0xbe211ec07f0c42) (w 0x1834328826309ce 0xc345e38a3284eb 0xa4e1be8781107e 0x29242c082f30df1)))) (q (q (q (w 0x183411382930fd2 0x1ba44b18b7d0bea 0x95c12082350ca2 0x2bd438f88bf12e6) (w 0x138c4b589691562 0xa4437386c90012 0x4173852506c6 0x8f410d86210d9a)) (q (w 0x8d603f81770d8e 0x32ec6aa843702a9 0x99c2af88a51996 0x35a411e821b046a) (w 0x1fc0bb85250d8e 0x9aa004c6210012 0x24699407f825e 0x5de11489c08013))) (q (q (w 0x8a632883c50489 0x211ac07f0a15 0x4a4285423d8db2 0x36e45f14235846a) (w 0x541ec424197ce 0x27a420e42458032 0x95e40687a1093a 0x98c2c083331809)) (q (w 0x18341e287e90452 0x1a542cd870a84c7 0x1ba419c816084cf 0x260a580088527) (w 0x328a14ec4bd0489 0x1cdc06442ab8cfa 0x1d2410640c983b6 0x212438f86cd0002))))) (q (q (q (q (w 0x381421a420d8e3e 0xc3c57b42ad8a0e 0xab2158c20d0c6e 0x121c2dc42bf8b16) (w 0x24a169ccef0e16 0x380444f86c70abe 0x1b2c4d4863304e6 0x83431b82b112c6)) (q (w 0x9e0138112841b 0x17fc1f78ad70525 0x26a2089c6e90cee 0x157c39c8a890a52) (w 0x26bc57b830f12c6 0x29244d9897b0226 0x2fa442087f7107e 0x26dc10689bd0dd2))) (q (q (w 0x44e2b280091362 0x157c2a789e9004d 0x171441083cd0b9a 0x25ec4d78b950bfe) (w 0x115c36489b71366 0x26ac2c18589069e 0x1fa43fb88110226 0x2fa441f88411086)) (q (w 0x26dc4de889f0dd2 0x159410680091362 0x44e52c8caa804f 0x157c5434293910a) (w 0x24c41e82691132 0x9e04980270d9a 0x7b402f85b70765 0x18dc4438a6b124a)))) (q (q (q (w 0x25cc18a89b70a66 0x2bda134c0270196 0x482158c0010e7e 0xf343fe89e9041e) (w 0x20846a38ad71a72 0x1fa433b804f0ca2 0x210c40888410fee 0x20fc52486e90f0a)) (q (w 0x16dc21e4121910a 0x190c0458b1d00be 0x20f431b85ab10e2 0x83e01383110a66) (w 0x159410785ff0241 0x244b682690126 0x83441e897912de 0x2eb2090c29101ba))) (q (q (w 0x258c39c81f10a76 0x244d88027062a 0x24c1068121137a 0x14ec321420f84d2) (w 0x7b418789630e72 0x26f4107887715ee 0x9c13481211362 0x8342d580090126)) (q (w 0xc4443d40278d8e 0x83e56380268243 0x285a134c31512c5 0x1a842f780cb041e) (w 0x1b345da4027804e 0x83e2d586dd14f6 0x26cc4298985136d 0x26a410780091362)))))) (q (q (q (q (q (w 0x1e7c3ca8a1285bb 0x17fc2ad811908ee 0x24c19281350cee 0x1cd43958963136e) (w 0x26cc4bd85ab0e72 0x46600489b10b8a 0x4d621a84830b71 0x83c00480270a0e)) (q (w 0x26a416e81191356 0x26a013c20d137a 0x26e3168af71a3e 0x83c373873904d1) (w 0x26bc04d88770c5a 0x14ea013c6cb004e 0x259204dc73903ee 0x1b9c534883d0332))) (q (q (w 0x4662d585330c6e 0x17c41886c911c9 0x22c350811903da 0x1b2c01385330c6e) (w 0x9c41e829110e2 0x25cc2f788708233 0x8362af88ae8333 0x157c457830f0561)) (q (w 0x1b2c4e58a650126 0x221a107c5ef004e 0x4640cc820f10a6 0x4660138533107a) (w 0x666013883d1786 0x83e4b48b7b12c9 0xb7a134c6c70332 0x194c2ab85ad03c6)))) (q (q (q (w 0x1ba42ff85c5110a 0xa640e841e38ca2 0x208448c86a513d2 0x29243fb88110a92) (w 0x78c41f88411086 0x271c4bf86cd0002 0x27142ff81991382 0x74632886e90012)) (q (w 0x2a94396855313f9 0x94c1d1849083c7 0xdf463b82270306 0x7fc66d88d90b4a) (w 0x39c44581d30116 0x240f185531412 0x32c36486fd0c6e 0x52c1348aa50e5a))) (q (q (w 0x10fc1df83cc8307 0x34e441f84990fd2 0x194437485ff110a 0xaec1138c1083c7) (w 0x22c31b8d5d04a2 0x2c9c6a882528533 0x351c37687e70576 0x194404582990416)) (q (w 0x278c43e86770bfe 0x18dc00489e514d2 0x7442b581e28533 0x270c4e788790116) (w 0xa640c189c5188e 0x340c552872d0296 0x2436482690196 0x18f20a5c6370332))))) (q (q (q (q (w 0x60e00486e70d92 0x746022855f0009 0x20f1c4810305 0x1614008426986ae) (w 0x162c67740118012 0x195c1e84299992a 0xdfc61f42b18ca2 0x19dc07942dd86ae)) (q (w 0xb7e0968b9e81e7 0xba61d68be10751 0xbce32a8a0f0b99 0x6c2081c1030001) (w 0x2c920bec1b302fa 0x1b4c00041b38da6 0x8f2184c31305f3 0xd84000430b868a))) (q (q (w 0x84e1098000864b 0x2196c34b0001 0x42c000433586aa 0xbfe17f80008217) (w 0x2086c10d0001 0x3e400040fd81fa 0x41e083800081f3 0xdaa10bc2170001)) (q (w 0x864000433985de 0x87e10f80008433 0x2112c2ef0449 0x299c00042fd85fa) (w 0xd065c98000867b 0x21a5cc830001 0x1f44000434d991e 0xa2e1458000869f)))) (q (q (q (w 0x21aacb4f0001 0x30c400043579ab2 0xd86394800086b3 0x21b1c3b90001) (w 0x2e1400043678efa 0xbbe177898686d7 0x21bbc9090001 0x4e4000416d82da)) (q (w 0x4de09b80008273 0x21a4c3490001 0x1ab400043799b7a 0xdfe203800086f7) (w 0x21c1c4d10001 0x104c00042d785ae 0xe4e4698000871f 0x2141c2830001))) (q (q (w 0xec00043a38816 0xece6b780008077 0x206dc0db0001 0x8c0004187830e) (w 0x74e0e980008047 0x2018c0310001 0x65c00040a7814e 0x4f609e8000832f)) (q (w 0x2120c2410001 0xb74000426384c6 0x273400489c48003 0x27745008a2485bb) (w 0xbbe1778d1c876b 0x7dc1dcc31910f5 0x9a42af81b8877f 0x207c13189d506ae)))))))) (q (q (q (q (q (q (q (w 0x8c3cc89ab15b6 0xc4c43d803113b6 0x39c4df8d330632 0xc2011c3bf0612) (w 0xee44ed80318626 0x1b1c0494309925a 0x146c1fe83f8877f 0xa6628d8298878f)) (q (w 0xc4411e43cd8e32 0xf560cc8d32879f 0x93a14ec4b10539 0x4e2127c28b0666) (w 0xd5209cc34117e2 0xc5c4fd428b83ee 0x36d45a6829c86ab 0x1a84122429d8a36))) (q (q (w 0xc4c11e437386e6 0xf9e3658a0707b3 0xdce0bc837310ae 0x34c21c805104d5) (w 0xd4466083fd053a 0x12f41e981cd07ce 0x1432028c51b06e6 0xef2069c3ff19e2)) (q (w 0x4fc6d980fb00ce 0x3ec0338444853b 0xe521a8c13f1b66 0xdce11e86cb07b2) (w 0x12f41e980d306a2 0x34e02881cd0a36 0x25aa0e6c5ed083d 0x51c5f64351862e)))) (q (q (q (w 0xeec28689270d96 0x146c056829d04d6 0x36cc06985d50daa 0x14409f806701f6) (w 0x224c1dd414786e6 0xf5c3658051133e 0x51c056823d09de 0x1512028c51b01a6)) (q (w 0x642c1850b01ae 0x146c069817900a2 0x1cec16d8d3e80a3 0x34e0af8972815b) (w 0x120a3c31910f1 0x2df46524005808a 0xc644ba417992d6 0x15c41be8c76853b))) (q (q (w 0x6e60dc88b086e7 0x98442f8c911939 0xf9e2c5829e87af 0x138c2a9802313a5) (w 0x7ce39281f287d3 0x1cc417484c31755 0x29346648a1885d3 0xb0424e84a114ae)) (q (w 0x5ac0cf87e7057a 0x180c2e283c5149e 0xa444ee416b8cee 0xaf616189de8523) (w 0x24b42f789db0136 0x259c4ea800913ae 0x228a160c9dd0522 0x277c47d8e010abe))))) (q (q (q (q (w 0x1b2c4df892d0d8e 0xa444b382c113c2 0xa464ee86c913ba 0x7ac2f588e91675) (w 0x1b2c01942c185b6 0xaf44ee829113a6 0xa460058bd68067 0x24b215ec10302b5)) (q (w 0x276c4b380330062 0x21ea1f6c3b90063 0xc41f689dd177e 0xb5e0f382d68063) (w 0x34ca1f6c2db1a65 0x15ac55942d985b2 0x1dda1f8ca571486 0x63a1fac0070122))) (q (q (w 0x10321fcc095021a 0x113428e8b4d0442 0x35cc2cb42218012 0x34ca1fdc6770d76) (w 0x34c44ee42c5858a 0xc4c63344019372 0x101c05182c2880f 0x27ea161c3110626)) (q (w 0x9c49444078d8e 0x26cc63489f4804f 0xe261c486a28817 0x265a161c2c305f1) (w 0xc244ee440d8102 0x104e10b82fe8613 0xb0c18786c712e9 0x105617c831305f2)))) (q (q (q (w 0x34ca00fc1df003d 0xece1d981df842e 0xa5410ac2151a65 0x14ec0f88c728833) (w 0xec62c583b08837 0x18fa20ec603149d 0xb72213c0eb1636 0x17540048a230aa6)) (q (w 0x1f3405288b2885b 0x274402289e0814b 0x147c0fb81fc886b 0x486019812083fb) (w 0x108a21ccadf0e05 0xfa4019404b8096 0xfa411e89be87d3 0xfa417c89de87d3))) (q (q (w 0x10fe2af803a87d3 0x34ca223c22b1b2d 0x104c699425584aa 0x2552224c107010e) (w 0xbfc209821f0abe 0x87e0838391027e 0x87c227c2690ec1 0x8f44e084490076)) (q (w 0x87c0fe8d32843f 0x310a0fec3e9020e 0x87e39d81f718f2 0x112630780810f59) (w 0x9ac1bd855f0035 0x1ecc051803b1a66 0xdee28f81f706d6 0x183c22ac08113c5)))))) (q (q (q (q (q (w 0x232c1a6876088b3 0x1b7c40e8a571466 0x1ec22a445b88b2 0xbfa03dc51107ca) (w 0x1e9c03d445584d2 0x116c36f8565104e 0x54403282f90076 0x317a03dc0f908b2)) (q (w 0x1ec4f88d2d04c6 0x10dc1ac808113c6 0xbe401d83611382 0x3e41b58a9f08b2) (w 0x8f40fe837b1032 0xbe401d844f07d2 0xfa40fe837b1382 0x84c699407b847a))) (q (q (w 0x10de2af8cca86c3 0xbe401d89c100f6 0x7f41f4823d06f6 0x1ec06e89ec80f7) (w 0x8f41f481fd06f6 0x7f603a8d3280f7 0x8cc699437b82b2 0x116e21b89c088b3)) (q (w 0x116c232c2f90075 0x7f40a8445b847a 0x229417c843e88d3 0x4bc4e084690206) (w 0xfa411e807b08b6 0x1cec16683ae887f 0x7dc28f837a859b 0xfa403d812f087e)))) (q (q (q (w 0x10fe033890680f7 0x141a22ac10308a9 0x784136445b8a46 0x54406b807e84db) (w 0xe9456582430662 0x11542098213146e 0x9cc081826903d6 0x35e040899480ff)) (q (w 0xbe401d807f0f99 0x2ad4581407f847a 0xb2c58c8081042e 0x65c291808b0c6a) (w 0x843e641978822 0x1fc17c803b040e 0x11543e64021847a 0xfa417c803b0042))) (q (q (w 0x8603d8d33047a 0x4fc1c9810306fd 0xe941b68cc280ff 0x1fc4e8840d118e) (w 0x2942a9826903d6 0xb6c0cb82f90076 0x1ec699823d07d2 0xd641b3407f8042)) (q (w 0x40c134819783d6 0x85e2d5873d014a 0x9ce4d48555113d 0x1b7411e82f9042d) (w 0x8603d802100fe 0x1fe5eb807504d5 0x85e17c85530075 0x8411e80dd139a))))) (q (q (q (q (w 0x4bc4cf402180f6 0x1564458407b8252 0x8c61188d328597 0x2732198c3571a65) (w 0xb6c38a4357847a 0x13c411e821301b6 0x34cc17f82070042 0xd6605289c081b7)) (q (w 0xd6401580a508b9 0x45435f88ba86cf 0xdfc3f085cd118e 0x154c40f824f0fd2) (w 0x81c1ae860b0ca2 0x7ac01084f10416 0x109c54b87ac849f 0x265447582130826))) (q (q (w 0x270c01585fd0336 0x93c0f4419b840e 0x27aa0f4c0210c16 0x10c0cd81e904fe) (w 0xbfc103837703d6 0xbe401d823d01ba 0x10a20cdc0210102 0x2944f5892f0426)) (q (w 0x7a4350836683d3 0x81c1bb80210336 0x20417c823d05fe 0x93e06889ec8337) (w 0x8417f820706ee 0x3741ab427f81ba 0xd84075427f84fe 0x66e0cd827e86bb)))) (q (q (q (w 0x8406e824f06ad 0x9fc11e836684ff 0xcc401084650de6 0x66c06e873c84ff) (w 0x65e17c827f032e 0x9fe2068c8b118d 0xcc62788083034e 0xcc41abc3b51399)) (q (w 0xe92198c02109e2 0x2043ff822315b2 0x66c17f815b005e 0xcc2017c19703ee) (w 0xbc29585350a6e 0x65c17c803b0336 0x37411e8330805f 0x88e17c803b0336))) (q (q (w 0x65c0fb802f0f32 0x9ac0b78aca805f 0x104c1018a6d0e2a 0xbc17f82070426) (w 0x38406d402f9a66 0x38601782ff040e 0xac4c68c411321 0x231c4cb8c8a82df)) (q (w 0xd5c0b7c16f068e 0x84278823d0102 0x38417c803b0336 0x154c4e640e181ba) (w 0x2040b789ed032f 0x78417c823d0076 0x374010819b01c2 0x310411e89c081c3))))))) (q (q (q (q (q (q (w 0x5be01089f11196 0x291c1be81230341 0x8f41138553118e 0x842788c33167a) (w 0x38464980db02de 0x686699819b005e 0x5bc0d084f9068d 0x38464980db0042)) (q (w 0x36e232819b005e 0x20429a828b0ffd 0xb5c1d78ad30446 0xbc06d81f70e76) (w 0x34ca017c2ff040e 0x2b3a06dc1f70f32 0x20c1da40e1847a 0x1844645416f89e2))) (q (q (w 0x231c4e889cb0337 0x5bc0d0c9a9139a 0x9dc04089c28407 0x27444e58adb0427) (w 0x88e4d489cd138e 0x5b402d808101dd 0x80c11180831422 0x1cec39c823d0372)) (q (w 0x84278804f0e4e 0xbc043803b04d2 0x19020b6cd3301b6 0xcb419a816f122e) (w 0x682111c0210106 0x4ec15a8b87047a 0x91c1218071075a 0xcd404382070432)))) (q (q (q (w 0xb5446e80708343 0x80c10f89cc840f 0xcd4010823d01c2 0x3861b680870076) (w 0x6445368ca91689 0x17f412483ad01c2 0x5541d181a1040e 0xec19a802102b6)) (q (w 0x37411181f7010e 0xbc06d8d3302da 0x2b2c09d827e81c3 0x14ac47b89cd13a2) (w 0xcd4010822301c2 0xbc043803b065a 0x34cc0b680dd01b6 0x1ecc224805a81c3))) (q (q (w 0x243465488f3122e 0xd2400b800d0026 0x36c69980dd01c2 0x23da06dc02103ee) (w 0x1f344e040e19952 0x21c01d82690277 0x36c227816d847a 0x154c01780870076)) (q (w 0x36c043803b02da 0x1b544fd402f805e 0xb744b889a881b7 0x284402d416d988e) (w 0x5d456e41a18056 0x2d1427983051a46 0x295c60a8be9073a 0x42c0418107164e))))) (q (q (q (q (w 0x343433b86050dd2 0xb0c01d81f70c0a 0x2b720bac02f0042 0x48c2bd882d04b2) (w 0x2bc439d82d7118e 0x20c09f806702ea 0x5d6017810b0042 0x81e39383791a65)) (q (w 0x42c2788175034e 0x8409f8067005e 0x16a4699417583ee 0x88e2af81b8843f) (w 0xa8401d8ae70206 0x13c4017810b02ea 0x93a0bac0dd0042 0x840ba841100de))) (q (q (w 0x270417c80a48487 0x5d40858103048f 0x31045314249805e 0x90c0d081e90782) (w 0x1c541248005008a 0xb6c31a8b1905fa 0xe4403780d3027a 0xbc08581030042)) (q (w 0x22c20881750baa 0x4fc0338d330102 0x1be302802a80cf 0x34e01080dd0341) (w 0x34c2ff80dd13f5 0x34cc040802100de 0x42c081824700ce 0x2c62033c175005e)))) (q (q (q (w 0x2a9c49980750432 0x1ec401585fd140a 0x3e408380211372 0x92403385d5005e) (w 0x344124406781ba 0xbdc4f6406f8042 0x92406e806700de 0x27ca033c02102ea)) (q (w 0x2c6412982190466 0x35c03a806705b6 0x104430784491a66 0x17f401780f9020e) (w 0x40c040828480df 0x182c0108083005e 0x279203ac06f02be 0xbc08581030f9a))) (q (q (w 0x84041800500ce 0x34cc1198b3c81a7 0x1d603a80d301af 0x40c03a82731359) (w 0x20c037802f0216 0x1f3440c40758042 0x40c083808300ea 0x1401780f90216)) (q (w 0xbc0818a3d0042 0x34ca03ac021000a 0x1d601080750342 0x27141b180810ae9) (w 0x34cc033802f0216 0x40c3e640d38a6a 0xbc08580751382 0x34e03a80d3069e)))))) (q (q (q (q (q (w 0x7dc1038213034d 0x6cc01d8adb06b2 0x13c402780d315ba 0x271c0708ac90206) (w 0x1d4033802105ba 0x69a069c02f0216 0xb5c02188c71916 0x34c57880e103ee)) (q (w 0x1bc0d9803b09e2 0x1d456e82dd0042 0x1be033802f0216 0xec03785591381) (w 0x42c0108ac90366 0x2bc406b8075005e 0x1d41b189c501a6 0x374033802f0216))) (q (q (w 0x347c29b81e28043 0x1c8409f8009087e 0x19e2c88d32805f 0x4fc21f855f1152) (w 0x26b2037c0090e42 0x4fc6998119124a 0x229a03ac5530e42 0x2421f86c90b22)) (q (w 0x2292069c721027e 0x10fc6a9806780ce 0x35e390813f0012 0x17bc1e2841f115d) (w 0x19c699859101a6 0x1c8409f8009087e 0x159451487c70fd2 0x1bc2a9855f01ae)))) (q (q (q (w 0xba033c07509b2 0x4fc004843f1056 0x1be50d8d32805f 0x22a445a853b114d) (w 0x34e0a58d3280eb 0x1fa451088ff13fd 0x34cc3e385ef1512 0x22d403788db14be)) (q (w 0x17f41ea83eb0abe 0x282c68f85370e72 0x4fc004843f13e2 0x2332037c55300ce) (w 0x35e037809b1882 0x1bc06b8c4111a9 0x3860e888ae81af 0x38403ac55f00e9))) (q (q (w 0x2421f80d71436 0x1bc2188067027e 0x18b42f787390aa6 0x286c45440679a3e) (w 0x19c620855f119e 0x4fc004843f0e72 0x17645ee406780de 0x29443fc88450bc2)) (q (w 0x296c3e387cb16ee 0x1364646857b06fa 0x27aa06bc3eb05ce 0x279406480e30c0e) (w 0x232c3b089e70012 0x10fc03389e501ae 0x154c010813f0012 0x26b2033c06f0dd2))))) (q (q (q (q (w 0x19c53b81990296 0x1bc2a984e30722 0x154c4d640679a66 0x664271814b00df) (w 0x1c842a989f08193 0x664064806f124a 0xcc29283911a66 0x36ea037c6dd00ce)) (q (w 0x87a064c129029a 0x1b7403380330a4a 0x1ce439089f081af 0x9ac48e8d9081c3) (w 0x157c06488b51aaa 0x1b9c00489f103ee 0x14942a980e10306 0x104436e80670066))) (q (q (w 0x16443b040e380de 0x10fc0c180e3057e 0x1044292813f0012 0xcc2a980e100de) (w 0x149410f86dd00ce 0x38636e80670066 0x4b40ff887300fd 0x1fe292800903c2)) (q (w 0x1494004812910e5 0x3e60978d9081c7 0x233c465809b11a9 0x3554106409b8012) (w 0x27ac0fb80f904d6 0x34cc2a980e30a4a 0x19c019806f0822 0x1d2085c0d70dba)))) (q (q (q (w 0x1ce407c826b1aaa 0x1bf4292800903ee 0x104407180d701c2 0x172436e80670066) (w 0x279203ac06f1a66 0xdf40858075039a 0x38400485530136 0x35c699807f078a)) (q (w 0x19c019806f0822 0x35545ff40758dba 0x2e3431e80f90f5a 0x1494004813f0d92) (w 0x1bc20880e301ae 0x19c01980750aa6 0x19e2a984370dba 0x34ca037cd5504d5))) (q (q (w 0x2364350841100fe 0x19c00280330d8e 0x34c4dd40758dba 0xcc29284e30137) (w 0xe4403a86dd000a 0x1ba03ac0670d8e 0x6f469988b301f2 0x104425280e301e6)) (q (w 0x1a840048a090a4a 0xcc363821b00ea 0x26c03386dd000a 0x1b1c29284e30722) (w 0x19c36e80050066 0x1d60f580a480df 0x1b1c10d84e300de 0x138c03a406f80ce))))))))) (q (q (q (q (q (q (q (q (w 0x1d603386c70436 0xeb40ad81430069 0x3e441587a304d6 0x1a8409f843f0306) (w 0x2a1437380750192 0x1b1c0378a270722 0x19c00280330a4a 0x2a1428080090dba)) (q (w 0x14019839100de 0x287a01ac6dd00ce 0x14943638035043e 0x1b7403380050066) (w 0xd436589ce806b 0x1b2c07340678d8e 0x17bc160813a80df 0x4fc004843f0c66))) (q (q (w 0x272c39b80670de6 0x1d62e48d33006a 0xd403a86c91385 0xfbc26f844680eb) (w 0x1f243fb84fd18de 0x2ac3b287670052 0x33c6dd808510b2 0x48c135827108ae)) (q (w 0xdb456782450aca 0x328416988c70522 0x2bf41d688a105de 0x274401785910022) (w 0x2c544e0853b0a6e 0x2421f804f0722 0x17fc35089c7027e 0x24944d483eb09e2)))) (q (q (q (w 0x8403380751a66 0x1b7416e86c91386 0x16440524011806a 0x444c989d1005f) (w 0x1bcc09f8009087e 0x1d469989251352 0xd436e82dd00ce 0x2421f802e8023)) (q (w 0x19c699813f0de6 0x1ba42b88d38805f 0x17fc252802f13a2 0xcc03f88c71352) (w 0x34cc49286a10022 0x270c03380750ca2 0xd436e82dd0d92 0x14ec15f89d0805f))) (q (q (w 0x12bc0178b151382 0xe4449280110066 0x1d46998009027e 0xb7436489c300ce) (w 0x2f12008c6dd006a 0x12940198d3900fe 0x1a8400489a902da 0x1d43288d330bfe)) (q (w 0x1b7416e86c91386 0x2d5437487391382 0x19c1c880350022 0x104429c814a805f) (w 0x34cc0088b55005e 0x34ca008c0350722 0x1b2c008402f8c6e 0xd618980208023))))) (q (q (q (q (w 0x22c44f685591445 0x9e400886d1006a 0xd6097815903ee 0x21f2033c2511a65) (w 0x1fe01080758632 0x244eb40858626 0x29604188788137 0x216c42f808310b1)) (q (w 0x1242298ad88157 0xf82064c52b03ee 0xada067c6c90d96 0x1441f18467015a) (w 0x13c413581c5087e 0x1a7a069cd330776 0x18c41e585b90b16 0x34c48b87350d8e))) (q (q (w 0x71413283e30886 0x146c02883bb09e2 0x1ed2069c26b098e 0x35e699832105aa) (w 0x34c3648627133e 0xeec13581c5087e 0x35c1dd40d389e2 0xf72070c6c9133e)) (q (w 0x7dc30985c30daa 0x322421f851f0e76 0x82413580e110d6 0x3861358b0b0776) (w 0x9ac39d8da10175 0xeec067899f193e 0x33e06980e112fa 0x1a7c69986330d5d)))) (q (q (q (w 0x99413580090e6a 0x1cec2e140d38776 0x21ac6448b9b0a56 0x183c64583190b56) (w 0x118422180d3133e 0x1ec420a87b708ce 0xeec067880507a6 0x1bf41ed87ad04d6)) (q (w 0x38664483ba81a7 0xb6c35b86330aed 0x205c13587231a66 0x34c48f80e117aa) (w 0x34e1dd846108ce 0x10441ef862905a9 0x9ac1dd8d3301a6 0x1b5433980ac81c3))) (q (q (w 0x9ac69980e111e6 0xb0c06983bb04be 0x1082056c3bb1912 0x201405687b30106) (w 0x10f2069c3bb019e 0x103c2e182e1018a 0x119c06581990d6e 0x131c29986310886)) (q (w 0x34c1f083e30822 0x20c48b80090e6a 0x33c40280ad0f66 0x99412f806b04d6) (w 0x32c61740ad8776 0xf841dd806b0822 0x34cc31a80d680d7 0xeec13581c5087e)))))) (q (q (q (q (q (w 0x316035899f07c2 0x17f469980d70ee5 0x10443d983bb0056 0x314035899f07c2) (w 0x322430e82d480d7 0x33e69980c5887e 0x32fc18c83bb04d6 0x874035c06b0776)) (q (w 0x20643d985530776 0x1ae03586d5015a 0x9ac0628c390cb1 0x2b669987b71912) (w 0x1eda062c13f019d 0x155400d40cf8da2 0x1ed439882db1696 0x33c3d9826b063a))) (q (q (w 0x114418f8ced0f6e 0x34cc056844b088a 0xb0c18e87b48037 0x6e3db801b1032) (w 0x114400d86c71095 0x2b422584450f6e 0x2b601089b48037 0xf9a067c5271835)) (q (w 0xe140f940d38a3e 0x3860048cee81af 0x2b5a071c7270b25 0x8ac0e040f98d06) (w 0x4663228b5c8217 0x2fa09dc60d0451 0x76409c40bf83ca 0x107437a82f08273)))) (q (q (q (w 0x102c699805b0b8a 0x37d422f84110b92 0x136458387c70fd2 0x16e1e280050c06) (w 0x34ca09ec2cf1a65 0xb24699414b85a2 0x57e1638d32829b 0x34ca045c08b1a65)) (q (w 0x1cc699407d80fa 0x5b61178d3280e7 0x34ca0bac23b1a65 0x94c6994183849a) (w 0x6860108c988333 0x6e193899f0036 0x6e00d8171102d 0x2ec291808b0875))) (q (q (w 0x9ac03587b11656 0xc4c0d0406b877a 0x31bc5948d5e82e3 0x89412a41a18b8a) (w 0x2c142378818834f 0x5c44cf801b04d6 0x3740b8c4d30037 0x6f607286e68367)) (q (w 0x6cc4cf41c18e6a 0x6cc00d80ba8367 0x2204008896c8177 0x2cac21e41c58012) (w 0xc641ab41cd8116 0x78e1e787270e72 0x22c20f2ccab01b5 0x794199830b006e))))) (q (q (q (q (w 0x1cec50e87331446 0x7dc39c8727144a 0x305441f8a490a56 0x288c46b8a250406) (w 0x1c9c39989dd1112 0xde0f187390e76 0x221c43b819b1119 0x29c010887b10ce)) (q (w 0x1c9c399873b0626 0x370201bc03703c6 0x7f405d40a78676 0xd60fe80348337) (w 0x1d5a0f1c0fb0175 0x7a65938a5707f6 0xa4a0f9c1fd1515 0x445ba41ff868a))) (q (q (w 0x95415280668407 0x5a435581b2840f 0x6b60d681b102ce 0xc5c189802112d1) (w 0x6ce10189ed0363 0x33d2101c0d90331 0xfb45a5420980e6 0x9bc1b08254841b)) (q (w 0xbfa029c16d00a6 0x2ea0b6c3a706ba 0x84e00780150032 0x269210cc2c312c9) (w 0x16e4007896108c6 0x28c11a8ab1023e 0x162c13383290a3e 0x23c01e8206823f)))) (q (q (q (w 0x2cac0e6808b07fe 0xf603b84c70a36 0x902016c02d0119 0x8540b1408d83f2) (w 0x7360fb83ae811f 0x3c00c801502e1 0xcac19c80c90082 0x13340e68d7705ea)) (q (w 0x14ac01081f7018a 0x14c0c1400f87da 0x6625b8212802b 0x3641f6805d1782) (w 0x16f2020c68d0792 0x161410940538a4e 0x14e06780530b1e 0x1760fe833b02e1))) (q (q (w 0x316143828d04a9 0x1102064c7c512c9 0x2044b540cf948a 0xc5c10b896482e3) (w 0x37520d8c1b10626 0x2ea0d8c1b1062e 0x1c6415642158676 0xee01d851f0b16)) (q (w 0x7b4687821502b5 0x5c210bc51f0206 0x25cc438803b04c6 0xc644b68af9103e) (w 0x6c436e83170806 0xc5c4b1403b8626 0xee0ce803b02e3 0xec391851f0559))))))) (q (q (q (q (q (q (w 0x4c05d403b8b16 0x100a006c017001a 0xc5c0d886dd0076 0xea2009c3171baa) (w 0x2b200bc13d01d6 0x2b6189803b8632 0x6c600980eb8aa6 0x21210ec31910ed)) (q (w 0xeba042c0130362 0x1c9c0f88269002e 0xb0c0698df2802f 0x2414040887e8363) (w 0x6c418988871102 0xc64009808501a6 0x21400980d3043a 0x50c016816281a7))) (q (q (w 0x2341d3816d0222 0x8400b833506c2 0xc4c00983ed0e4e 0x162c00680d317fa) (w 0x51a00bc013010a 0x216189802d8042 0x2d5a00bc0170026 0xac1dc408d83d6)) (q (w 0x8400b8a0501a7 0x3132088c0130626 0x1a84018802b0632 0x8400b83910222) (w 0x840a380130626 0x2ea009c0130626 0x4bc094820703be 0x154c17c8976802f)))) (q (q (q (w 0xc6189831712d2 0x4a064c3170191 0x2afc05d4111879a 0x50e03b8107028a) (w 0x8dc14782e502c5 0xecc21583f3007e 0x5c035845b03be 0x7d40a18157025e)) (q (w 0x22c03b8187042e 0x342c5841110e2 0xc4c08880130a36 0xc435083170632) (w 0x25cc01e8870802f 0x5c18c8013062e 0x7b415e40178062 0x5e00b80c8807b))) (q (q (w 0xc4c18b80811845 0xf200bc19d002e 0x81a01fc5350116 0x1af2030c06700c2) (w 0x20c011406785b2 0x1fc07580168047 0xa62035c0170626 0x5c009806b0e4e)) (q (w 0x307401080d280d7 0x5c03583130042 0xeb41628b3e80d7 0x21400b407783e2) (w 0x1e411b406b80d6 0x2cac06b82550306 0xfb41d3835d07da 0x16640fd40798e4a))))) (q (q (q (q (w 0x1ad462a82130996 0x1a4c6c08b871782 0x1014021807106d2 0x9a404380210e4a) (w 0x2cac1f68079066a 0x4c00b806b0626 0x118c2674013801a 0x25c0668489052a)) (q (w 0x10e0d9887c802f 0x84a035c719023d 0x30fc13740718982 0x56c093805c80f3) (w 0x3764189846480ff 0x21e2a980858626 0x3640a682310331 0x8404380748193))) (q (q (w 0x207a018c3130062 0xc5c4b9408784c6 0x1b7c40f8263019b 0xf1c4ca835102e2) (w 0xc4c00980850102 0xc5c20140858062 0xc404286dd01a7 0x2141d880d2810b)) (q (w 0x21601880130dba 0x221c43f808710ed 0x265401d83190dbe 0x8c02083c70102) (w 0xc404280210e4e 0x3612009c0130626 0x57c15c40238ada 0x1a5c118838b0162)))) (q (q (q (w 0xc5c01689648063 0x21fa009c3130026 0xe32016c96b0042 0x1f4135403b8266) (w 0x7bc5ed404180e6 0x6e084801a80e7 0x832042c3d90025 0x78417440878e62)) (q (w 0x59c02e40b1801a 0x172069c26d0316 0x7ac1d240d7979e 0x75c096815881d7) (w 0x281c2ff80da8223 0x1cd40df8220823f 0x1dd4070407180e2 0x38638f858b0b72))) (q (q (w 0x10405d8039002d 0xd4c0c6820902ce 0x52c1b2825d03b2 0x70200bc00d012e) (w 0x147407040398a3a 0x1346dd80ba8083 0x1c2026c08b184a 0x162c02085b90ac2)) (q (w 0x23d2020c51d0e3e 0x1c637d846b01aa 0x2c4206ac6770871 0x1b1c3658ab90622) (w 0xaac51840e1872a 0x292452b8785155e 0x4be37487d90fae 0x43c04a807d017d)))))) (q (q (q (q (q (w 0x72203ec00d03b6 0x4d445c40958cfe 0x228205fc51d0012 0xb744e589c303fe) (w 0x9d444f410f93a2 0x22a44538885107e 0x43c2af88af116a 0x272c29d89c2821f)) (q (w 0x21fa099c9d105ba 0x220444688870836 0x43c0f881330622 0x140404980bf0aca) (w 0x1ce436386cb0d92 0x3841ca80410012 0x2fc1888870817f 0x31cc43c40bf861e))) (q (q (w 0x14740e080be821f 0x288a05fc0e1072a 0xa0411240e18d9e 0xec36280610332) (w 0x27c11c403b8a22 0xb1403c4017802e 0x325c00b871514da 0xf840cf864f0076)) (q (w 0x4046b0814f0cee 0x167c09680d3144a 0x22c40f5835f09c6 0x27b450e84a50aaa) (w 0x13c458483c501de 0x18e4187897515d6 0x281c2e280bf0a46 0x66200bc00d13f6)))) (q (q (q (w 0x89c15d885f039e 0x3cc1b98d8b0386 0x129433b857106fa 0x110c1c082048077) (w 0x3c4038813d0cde 0x289455084cd122a 0x18e400b88d70076 0x7ac1af8a1d140e)) (q (w 0x288c57585551162 0x148c187897513da 0x2c2407080ef13f6 0x5e00680bf09e2) (w 0x2dc05a869d0bf5 0x53c22c840900c6 0x167c09680d31ac2 0xc3c4ba81eb06be))) (q (q (w 0x11640b14061817e 0x4046b0814f044a 0x1f74478885e80c7 0x2ebc0a887a5039e) (w 0xad42fd83e50a06 0x62c197826f0462 0x342788b09094a 0x7ac0758ad900c6)) (q (w 0x235c4fd85551162 0x1bf405f830f12ea 0x1f741cc809880c7 0x19fc33e88f10646) (w 0xb145f5885f04de 0x18c15d82d9027a 0x151c027857106fa 0x3bc50e84a506be))))) (q (q (q (q (w 0x22c403088d713f6 0xc3c4ba8aeb0aaa 0x3405f84f11612 0x133409e8dc480c3) (w 0x184031ca251542 0x7ac1af80e1002e 0x288c57585551162 0x2fc187897513da)) (q (w 0x7f46b04017801a 0x18a030c11105be 0x25d40f58a2306be 0x18e401d4063801a) (w 0x3bc4fd8a1d140e 0x2bc6b0403b9372 0x1e619d807a80e3 0xec038815502b6))) (q (q (w 0x38403088d700c6 0x22c40f58017009a 0x25d405f8aeb0aaa 0x5e51189ed061e) (w 0x5c04384b915d5 0xc3c4ba80bf1446 0x4a402e401793da 0xee05f815b02aa)) (q (w 0x22c428b810503d6 0x5c2a98559139a 0x2fc09f84f113da 0x78a00bc30f12ea) (w 0xd628f8035014e 0x4046b0807b06f5 0xd44e6855f1162 0x288c0fb851f0076)))) (q (q (q (w 0x25d405f80170146 0x1b1c1074017861e 0x5c008830f0d96 0x7a43f34035817e) (w 0x380c026817905ce 0x17142af86e91132 0x25ac4b285ff0126 0x1b2436589730d8e)) (q (w 0x4fc0e28525160a 0xd4008804112f2 0x5e18780bf002e 0x28201ac67b055d) (w 0x28da01dc00d1bc2 0x341374041801a 0x1860068a6c809b 0xd02031c00d16c1))) (q (q (w 0x345d34071801a 0x24e0068bb2810f 0x38a04cc00d1805 0x341c1409f801a) (w 0x28e006823e8143 0xb5a057c00d018d 0x3409c40b7801a 0x31e00681ac817f)) (q (w 0x133203bc00d00ed 0x3400a40d3801a 0x5603083a8801b 0x5640aa80f700b9) (w 0x38e39280d281c3 0x3c6063813d01d5 0x18c0ed813d0029 0x32e0658750802b)))))))) (q (q (q (q (q (q (w 0x3ce00a80af00ed 0x20d452187eb0755 0xb640cc40f7905e 0x76c04383a48223) (w 0xb1404983a88253 0x1c6c57e81e1070e 0x15b451288d7025b 0x42453041338ad6)) (q (w 0x4260f08a6f02b6 0x2774511800515d5 0x7ac1654135802e 0x27ec07b8caa8273) (w 0x3de508801d0daa 0x217c113876b0221 0x1944478830d13f6 0x211c095812f1732))) (q (q (w 0x235c519837d0aae 0x28444ce815114c2 0x264c50380f70a92 0x27342ac88b1020a) (w 0xb9c2b589b90aa6 0xe5400b89dd0272 0x54162808681ef 0x2a446a6406380c6)) (q (w 0x3dc0e7885f1466 0x27742b589b9072a 0x22c403188d7002e 0x1bcc37e873d0ab2) (w 0xe2207bca1d0b56 0x1c4c4fd86750ca2 0x281c08f83eb0daa 0x159450e89b9094a)))) (q (q (q (w 0x54a088c01713ba 0x132095c2c50462 0x4ac094812f827a 0x4a61c381a302d2) (w 0x7f40e781271495 0x9f2095c39500ba 0x22c45308129010e 0x13b4628855902a2)) (q (w 0x1594088812b0212 0x15b446b838703c2 0x3dc512801713ba 0x65c4ba8135072a) (w 0x19e45b44111826a 0x4ae35486a70562 0x69a03ec07d14c1 0x3ac1ad86d50c72))) (q (q (w 0x2fc402040eb872a 0x2c07541438736 0x34c42f807d0286 0x54409582bb0182) (w 0x155c2ac88b1020a 0x1e94408842500ca 0xfac20081b50f96 0x2674503811f165a)) (q (w 0x3dc51283951422 0x28744dc84a50a92 0x196271801713ba 0x21c04e80b91095) (w 0x4a4530827d0312 0x35c0a840b983c2 0x7845d880b90183 0x36a05cc395020a))))) (q (q (q (q (w 0x290c27b86bb02c2 0x35343ec87d71492 0x89206dca1d01af 0x8c40b181990ed6) (w 0xb64033808706b6 0x36e06d885e81d7 0x27742ac88b101d6 0x25c06d40eb802e)) (q (w 0xe140208087031e 0x4140a8800b01d6 0x27742ac88b103d6 0x36e46b8395002e) (w 0x36c0e780d710bd 0x156445880b911ae 0x26e450e839500ca 0x3dc512801713ba))) (q (q (w 0x4d44ba8111032e 0x2e609c839480cb 0x2e40ad81050595 0x22c0cb83950a5e) (w 0x25d409a839500ca 0xf442eb817e80cb 0x1d7c3c482fb01ea 0x11045d1865d04f6)) (q (w 0x28c455786531946 0x29243d288450df2 0x1f1c3e58b770eaa 0x26741f584010f9e) (w 0x26e41ca813f1422 0x1ba400b89dd0ad6 0x21c63640b985ce 0x281c06c80c904aa)))) (q (q (q (w 0x1f442f84a70172 0x28944dc85490aae 0x544530801d09c6 0x34942ac88b1020a) (w 0x761ca81e107da 0x7402e8127179d 0xe542ac88b1020a 0x1f606889cc803b)) (q (w 0x7600b89dd003a 0x2e65bb8845148d 0x21c22c8173133d 0x36406481990016) (w 0xfb405c8401140e 0x4140a888d70ada 0x38a005c9dd03d6 0xa8c08c40b987da))) (q (q (w 0x155c1f58a5707e2 0x15241ba8bcb0fae 0x15b425381c31a9a 0x73c005807c81af) (w 0x2e451280d710be 0x7446b85591162 0x5c4ee899d1372 0x422005c6a1072a)) (q (w 0x22200ec9cd14ea 0x7ac03ec1970a5e 0xe54005808b0596 0x2e09a897500ca) (w 0x196511812d163d 0x172a044c1cf0351 0x1ae41cc83c3082e 0x1c1463f809109ea)))))) (q (q (q (q (w 0x295c23d8b631472 0xc143f480291486 0x35b43ec87d70fb6 0x24c14b808910be) (w 0x454508899d074a 0x289451181330b56 0x4744dc84a500ca 0x277409188d703c2)) (q (w 0x1dda044c395002e 0x19fc00386a90caa 0x1f7443180291022 0x35b40e583230fb2) (w 0xb1409e885f009a 0x28444ce82bb05b2 0x542003c9b9094a 0x7e0e7801f054e))) (q (q (w 0xa452b867f07e9 0x72c3ec87d701be 0x9c400f885f1ada 0x1c044836d00c2) (w 0xa84508899d1162 0x49408e84a50266 0x1b3c07789fb03c2 0x2874512812311ae)) (q (w 0x45451189dd00ca 0x26e400b83950b56 0x3fc02e8150800f 0x784003835f020a) (w 0xe544ee812311ae 0x5c51182a1022a 0x1c0588b1e800f 0xe5400589751446)))) (q (q (q (w 0x22c2003c01713ba 0x16ac39e855900c6 0x414060401f8de6 0x154c2ac89cd1162) (w 0x1c032c39503c2 0x2c7c4ba800b022a 0x1e005801713ba 0x2774002801d163d)) (q (w 0xe540458411002e 0x740328b1e803b 0x25d400b89dd000e 0x1ca003c00b022a) (w 0x13468082b3089a 0x19c04b8151065e 0x2e0f581cf05b2 0x5c4ee80d115d1))) (q (q (w 0x28c082818a803b 0xea41d788b115b2 0x1cf41a28139003e 0x25d41ca801d1446) (w 0x27342d580070666 0x7600b89dd01a2 0x22c408281a500c9 0x4e41d289cd068a)) (w 0xccc4ba83ed072a 0x745758a23000e 0x7e00b89dd01a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,869297543091298356),(1,7708226811039982178460666365280301),(2,8322211925),(3,9150125545845831467061),(4,2040039),(5,2676394350059050803037164105506602995627991181),(6,8560127016499953066036),(7,633902378433359637727403319449),(8,16711688345),(9,17114497145),(10,1153027620096696477),(11,14429388853),(12,1085491219885859020),(13,959350843269857414),(14,76775940211519400308113461),(15,76775939846727830491103285),(16,12953264180),(17,12987016787981569875985),(19,136904298790984),(20,126034243265919892595023877),(21,66527433515093),(22,1026875694917255192),(23,16712016073),(24,1148544910317838481),(25,117658012811350),(26,3991987216445864941503620972782266137371426860),(27,9482639881464035418270),(28,136905372737751),(29,505136361962198684488487379088),(30,8302007697010741805108),(31,1013420427614298164),(32,140200686117036),(33,15033171992),(34,16979255381),(36,9408852907919050023065),(37,99135754459967082723344391),(38,12483674284),(39,67),(40,123709488275657),(41,9445881507353623863456),(45,3800484190580992712726),(46,84122438541365),(47,594276508267729143855567806600),(48,106115691282591),(49,140750441668765),(51,869299194304897169),(53,77078356133924826183819417),(54,14647043593583743614985),(55,138555176960124),(56,103915527053364),(58,123155503849568),(59,1153045212618539165),(60,9150553418602596343928),(61,9150553418602596302968),(62,5030535281964232739359257722290273),(63,65287897933450026016735285),(64,1876020),(65,123703179010133),(66,2089081),(67,106115557081245),(69,13490135177),(70,7969862720892540354693),(71,1031421083302281352),(72,210015244501051),(74,2576175538829833547635957575401516),(76,9445746381770133455005),(77,136903559790678),(79,1148541612990914717),(80,1153045212618285108),(82,8301989679861305368600),(83,1013427027099984005),(85,9150598488138068394000),(86,12953026681),(87,869299744127836317),(89,7484488950236605767855424013516804),(91,1085491218207727668),(92,1148550409083920537),(93,9798992004),(94,131402243891334),(95,77075441183528923159470132),(97,972869339471618183),(98,130307698565256),(99,4503165401215313196312055503683704),(100,132506654728328),(101,9187163157428200448024),(102,131954281226352),(103,2292174755704676234238833057022001),(104,6510272597),(105,9445881489758954430617),(106,314473646385435442613838282814),(108,16175145191),(110,2039860),(112,7969714102104837242933),(114,16712081641),(115,138552828133500),(116,12544240881519320178708),(118,999886538988003475),(119,9150666049822886010953),(120,302202813305315005162398695627950079901816),(121,1153045212618285213),(124,4686022491058282995759),(126,86321663205428),(129,86321931657268),(131,84122639835188),(133,3837386691975114801159),(134,86321663090740),(135,954848893111083032),(137,14130777986341253455932),(144,117655797940277),(151,106115355779246),(152,9150553421901131186296),(154,136347764326453),(155,716158662482223156),(156,74960521984483121754472545),(157,126035128889805807785943100),(158,12953460909),(166,16174686383),(175,11879702673),(177,96768164659336),(181,172882219932039912992374453480341973246014),(183,9372063005857702142037),(186,15637733541),(187,1139533865390080096),(190,67102393467518591308046478),(194,130870389230212331186946065),(204,127555161342088),(205,84122438541444),(208,257522661737848336671320621092),(215,131951596871792),(219,309521886228262385869476298788),(220,9150598488138068492316),(222,140754200436952),(226,136896043286552),(227,309519165776233364882236907537),(230,9445746381770938777753),(231,10268844169),(232,5839167517),(233,138546787024920),(234,9372026980913873797318),(239,11074052148),(242,940909391116590117212641959996),(249,65287639638490698140352542),(254,10268778631),(256,2576175541247758973851958472359965),(257,1085494515601817736),(264,15369281669),(266,84122438541446),(268,1139534415010627648),(269,138555176222816),(273,74961702814827057089847381),(278,1324114368627269638),(280,15503581351),(286,1744948),(293,1144046262788145343),(298,127555161325704),(299,125732454690528032190963780),(301,262462633392378466706752110620),(305,126035128889805807785943092),(308,106115556941876),(314,126035128889805807785943093),(321,1080950232232017972),(333,945897415875457571913424764975),(334,136352327270425),(335,9408852909568317464729),(336,1139547059529613432),(340,105563317805080),(351,77380661330765482903134408),(353,16980385985),(354,12953460911),(358,8892344059559652221088),(364,12953460881),(366,116556286443604),(369,1085491218744877209),(377,911231467481445198121057140781),(380,2072628),(383,103365100077108),(388,1117010368284983382),(402,103915459944500),(412,9298010295745312423989),(413,10268778629),(414,8322482228),(421,9445818439363969941556),(422,968361341596360756),(426,136354743484481),(427,9372062999814012649592),(432,11611185204),(437,7969961801733610037300),(442,3579060206902842753046),(455,8301741982433502363700),(458,136349643374645),(459,972865490711117957),(462,14093884498193834369086),(472,1148550411634614487),(473,103364361756724),(475,136904298799297),(479,16711950460),(484,1148550411634614491),(485,633901471333153050184327495877),(491,5030515478852723785504544193970192),(502,16174817457),(507,12027736550504854511622),(508,6936696433976565342260),(512,846825948168123464490605592598),(513,9150598488138068787264),(515,139103522717796),(524,8707894630471481794700),(526,13134568225872584286281),(527,13134644792563942072388),(534,1135034113918435425),(535,9150598490336890331256),(537,7969952821472054550660),(538,1144053407936053374),(544,15053020595190753755202),(556,15503515783),(647,8191327264457543114887),(664,12544240880419607224340),(669,633883636688441236072824627301),(700,56494725384528362084999568864028565510),(702,210015244632123),(721,7084265880767993774144),(733,8818557095910540173472),(837,13503584176538181550126),(840,72846340934452039239540872),(930,15717068780756244143063044),(937,14499618272979467206722),(940,16979533924),(945,3350811),(948,3547423),(949,15638257893),(951,3252519),(965,1040453574210543817),(970,3252551),(989,12885336089),(991,3449173),(993,309517049491862665987245850668),(996,3449175),(1007,3514721),(1012,3416421),(1014,3481957),(1017,309521886228302928163606331430),(1019,3449191),(1032,3481969),(1040,13208440776058035019846),(1076,111225787599526599590420497),(1090,14093884498193834369118),(1096,77078319244940828349309135),(1098,9408956494009484279928),(1102,309519165997544756919495245870),(1157,1144046262788169905),(1178,572017632392921147),(1280,9150296699128104280149),(1289,14610384314611207356482),(1304,1720444885033271358),(1305,1720444885033271327),(1310,1116978477884440661),(1316,3416445),(1320,1878068121400131637),(1323,3383679),(1327,1540278907021344799),(1328,9150301217023463555192),(1340,977365239832772680),(1364,3416405),(1367,1720444885033402462),(1368,123709487833241),(1376,1616859343012642866),(1379,136905372737737),(1388,139650795937950),(1397,16979525716),(1401,262470492037476332793191841836),(1403,136902620020788),(1410,136905372737689),(1411,12618036865013211799574),(1415,3514709),(1416,1135023664531251224),(1425,38388006967746293205024828),(1427,3383655),(1431,7379382221162167181336),(1467,3514711),(1475,633901471333153050184327233708),(1484,3547447),(1485,869283245211238424),(1502,869299192425062449),(1515,972865490711134341),(1527,314474553079809160784370073648),(1530,7674566190327676338225),(1536,314470925933311840535187865622),(1544,38388006967746293204910118),(1546,1720444885033213983),(1548,8301994206003069091976),(1554,7969898751339095335045),(1567,855787295844065437),(1583,27918278760),(1584,8855464081656862548032),(1586,8781695141207252517064),(1591,13208332683068834390054),(1619,15638257865),(1621,14020097521898996146236),(1659,1144046262788169902),(1678,972865490711117959),(1694,99136086640974748669124625),(1702,12986944728737324982289),(1712,9150292209824074612856),(1723,9445746381771072995481),(1729,1540278906820042759),(1747,113945944521174806136946767),(1755,8302007697010741919892),(1757,972865490711109768),(1789,1013398437381013534),(1793,1013398437112578076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x89c50381cf0405 0x3534186840110be 0x1f7c00f88d70246 0x21044228b990f92) (w 0xe941b68a31108e 0xfb45758a230272 0xe5417380d1003a 0x26e4003833312ea)) (q (w 0x5c4ee8a250ad6 0x4f461f804c803b 0xccc1c383a5058a 0xd1445881eb003a) (w 0xe544ba8007026a 0x1da40548194803f 0x8c1ba87e315e6 0x574005885f0386))) (q (q (w 0x2734082818b031e 0x26742a985490aae 0x7ac2d589b91422 0x48c46b856d143a) (w 0xd0c19b833312ea 0x1c09a83451162 0x277400f88d7072a 0xd1445880b9002e)) (q (w 0x25d41ca801d026a 0x22c03e400b800e 0xd1445881eb0016 0x4d41ca8975000e) (w 0x3ec00d4007861e 0x29840f981550017 0x29c29581f70322 0x79200dc97513da)))) (q (q (q (w 0x289460a883f1492 0xb0c511801713ba 0x7646b800713da 0x2c02e80c302c5) (w 0x159414f400b81f6 0xe5400d801d0a56 0x27b41618a23068a 0x10200fc975000e)) (q (w 0x35dc0e6800b0512 0x2ca005c52b03ee 0x1944354880d0052 0xaec36a89fb01de) (w 0x118442f84ef0016 0x12424c8895085e 0x277450885c30b7a 0x288c50e81f7002e))) (q (q (w 0x27b429589750586 0x7400f8395000e 0xd1450e89b9006e 0x27b44ba82c31446) (w 0x1c00d88d70246 0x2e00b89dd072a 0x14a00ec1131829 0x27ec00e8a250e4e)) (q (w 0x6c46b800b0daa 0xe540fb801713ba 0xb0c5118345143a 0x2e00389ed12ea) (w 0x273200ec55f1445 0x22c4005801f8abe 0x27b44ba82c31446 0xdc2e1400b800e))))) (q (q (q (q (w 0x41460c808b0866 0x7dc29580a70036 0x1062011c9ed12ea 0x2bc030839f0302) (w 0x23a014c17d0356 0x21c0788061073e 0x281a024c059016a 0x12a42fe876b01aa)) (q (w 0x18432783d7018a 0x1240be802906da 0xa60808d610292 0x1dac1138c01140d) (w 0xea024c25502c6 0xe840c7809d027a 0x84402482d9058a 0xa40a8811514c2))) (q (q (w 0x1efc6c185788053 0x4ec12b88350f8e 0x3bc1e286511956 0x2874508899d13f6) (w 0xee00b89dd09b2 0x16d4076805d0051 0x3cc0fb801713ba 0xe5404f8a250dd2)) (q (w 0x27b44ba82c31446 0xcec0464029800e 0x25d40fb80e114c2 0x12600389ed072a) (w 0x203441f829b0f85 0x9d419b834304ae 0x3bc01d83c50ca2 0x28444ce802913f6)))) (q (q (q (w 0x8c4e684d9143a 0x2894374801713ba 0xb0c5118395013e 0x12400389ed12ea) (w 0xe540248a790016 0x102014c00b000e 0x34c03b803b827a 0xd5c01bc0370083)) (q (w 0x5ba024c9750a6a 0x242c0cc4037806e 0x281c65385f7087a 0x1f2418684fd0bc6) (w 0x20fc4208b9914a2 0x30541be857b108e 0x288c1738a250dd2 0x235c09184d90586))) (q (q (w 0x56c6b080c300be 0x27744e680370116 0x2c01180290092 0x27b44ba81f7002e) (w 0x102014c395000e 0x27b400580290e4e 0x2e1ca8975000e 0x288c56c801b003d)) (q (w 0x35dc19583391162 0x1cec1f681cd0586 0x1c4f683950016 0x3c00f401b92ea) (w 0xb0c51188b10036 0x27b41ca800b0e76 0x2732007c975000e 0x3c0118063006e)))))) (q (q (q (q (q (w 0x25d4005873b05c6 0x27b41ca801713ba 0xcec5304007800e 0x1e18780068017) (w 0x3e51182c312e9 0x10a00dc3110389 0x1b1c00340238622 0xde00b81208053)) (q (w 0x10618885591115 0xc3c008855912ed 0xa60148041000e 0x2194008830f1131) (w 0x1c01483110083 0x4444640238046 0x444b5402992f2 0x1b1c037404990fe))) (q (q (w 0x2592026c007002e 0x1a029c8790022 0x1a020c3110082 0xcc43d4059877e) (w 0x17636580068067 0x1640038011021e 0x122031c0230622 0x157c4b240498d92)) (q (w 0x8c02c806300ba 0x25cc00888868047 0x104187802280b3 0x10636389de8047) (w 0x18e0eb807f01c1 0x219a02cc30f00b1 0x1eea008c8bf0022 0x154c0294065876e)))) (q (q (q (w 0x10c003804d00ba 0x14a037c30f0622 0x14e02e80070622 0x168a02ec73901e5) (w 0x14dc07080630202 0x37ec008805d10e2 0x48c02d80488023 0x14c01b801b0022)) (q (w 0xc44003802300de 0x1bc00380270037 0x1c0378065004f 0x13f42ee8bee806f) (w 0x2e643e482bb061a 0x30c42388410332 0x15ec60a837d0932 0xb9c21e80bb0cee))) (q (q (w 0x45402f8dbb0052 0x384612808b0e3e 0x21c400886e71c06 0x259c4b684d9006e) (w 0x9c299802f076e 0x5ec0038009002e 0x14c037804d0046 0xc4402c4011861e)) (q (w 0xda008c0070022 0x8640bb40178636 0xc3c00d4023808a 0x4400b86a10196) (w 0x2c140374017800e 0xc4c0088007002e 0x277c1618966800f 0x5e162812e8023))))) (q (q (q (q (w 0x1a8c352849917e9 0x1a9424e80ce8037 0x2144f840278d46 0x6626080188053) (w 0x10d2008c01113a5 0x4c4e8402f8026 0x1161848966806f 0x372024c0070101)) (q (w 0xc5c444404d800e 0x21ec010896680a7 0x1c0004059800e 0x10600280408003) (w 0xc9202ec3171399 0x1c17f405f800e 0x196003810680c7 0x8f2037c00705f1))) (q (q (w 0x1c19e4073800e 0x1c6003807080fb 0xd3203fc0070695 0x1c3a24081800e) (w 0x21e003836a810b 0x96a044c007026d 0x1c050408d800e 0x24e003838e811f)) (q (w 0x74a04bc00715ed 0x1c07e409d800e 0x2860038102813f 0xa0a051c00704d1) (w 0x1c13140a7800e 0x2be003810c8153 0xfe2058c007016d 0x1c05f40b3800e)))) (q (q (q (w 0x860038020816b 0xd8205bc00703bd 0x1c1d940b9800e 0xfe003803e817f) (w 0x3201ec0070079 0x1c016400d800e 0xb618b8a1c800f 0xa057c0af0175)) (q (w 0x26e2001c7c3113a 0x86c5114097812e 0x30e02689cc8183 0xa82062c04d140d) (w 0x2772020c0e70082 0xdc4e6409b8136 0xa601489ec806f 0x7b401e807902a9))) (q (q (w 0xeba03cc51f0142 0x28c0f880770076 0x57c0b1403b8e4e 0xaa44444077839e) (w 0x39c01780408197 0x1060ee80c6805f 0x31e4b2802110f1 0x2592019c3170065)) (q (w 0x2732067c07300ba 0x1cc4b240d180e6 0x35e037809c81a7 0x33c4f6855300f9) (w 0x154c06b40db862e 0xa7406d80cf12d2 0x1841d240cf81b6 0x58a030c0a303b6))))))) (q (q (q (q (q (q (w 0x18a06dc13d0172 0x21e205bc0bb016e 0x2da06ec02100e6 0xc6406e40a7814e) (w 0x1bc58840b7819e 0x33c05b84e30042 0x27c05740b78632 0x8405b8074813f)) (q (w 0x154c0684075819e 0x1bc03a8a2313da 0x18a057c04d00eb 0x28c04f80610172) (w 0x1243ac8406813f 0x85205bc04913fa 0x28401e80871a3a 0x1341aa40cf83da))) (q (q (w 0x37618c8049000e 0x2bc06e803913f5 0xe602489d513f2 0x19d40f8807f170d) (w 0xdf40e88709114e 0x2ddc46688450af6 0x25ac58380b107da 0x270c18a811b09b2)) (q (w 0x6f44d7887f0a52 0x27cc5638b0501ca 0x3744fd80090e6a 0x2dc37986e90072) (w 0x2602480af13f2 0xe60ac8bd70335 0x25d203fc0a11b6d 0x2de01080b1809a)))) (q (q (q (w 0x7c405182cd0131 0x222204cc3ed0e76 0x147c06740dd80f2 0x33c15480dc819f) (w 0x2bc04c8315019f 0x2bc04c80cf053a 0x22c42af80d081bb 0x1bc04e80dd062e)) (q (w 0x22642af80d2813b 0x1cc08740d18042 0x2222068c0d701a2 0x27406840b7816e) (w 0x157c061409d81ba 0x25d41618a2300e6 0x37445880af062a 0x11204ec09d0632))) (q (q (w 0x13404e89dd062e 0x27600f88b0808b 0x6bc02280210199 0x13450e40cd808a) (w 0x1fa022c045019a 0x66a005c03d0016 0x2fc53080930112 0x16d407680ba807b)) (q (w 0x3245c3833b03fa 0x1240a680d90d1e 0x2c01e807100be 0x219401088988017) (w 0x220c010896e80bf 0x16002805c80ff 0x6e418b81d11399 0x2bc2788073007e))))) (q (q (q (q (w 0x1761c883150196 0xc1c1808ac118dd 0x22626c85c500b6 0x224503800b0445) (w 0x1ba44e680971402 0x1cc00283170de6 0x2418a80cb00ba 0xe44057804509e2)) (q (w 0x1cc0634005809a 0x2605780b70106 0x2640dc8319003d 0x1cc011840301ce) (w 0x11427885ab0012 0x2da002c005015e 0x13c42018021014a 0x1602680048013))) (q (q (w 0x840d7400b805a 0x1450e800b12e6 0x1941cb4005809a 0x2e043803900f6) (w 0x32ac42f81851071 0x2c19f81bb03ea 0xdc44fd88b111ae 0x147c55880d7062e)) (q (w 0x2bc0028391019e 0x13401980530092 0x82c03b401f862a 0x28c04080a68047) (w 0x1e2c2c481d4805b 0x1a8437e8ca707fa 0xce057851b000a 0xe600f804d016d)))) (q (q (q (w 0x116024804d13f5 0xd2029c01f0161 0x295c40882f30afa 0x20946d387e9164e) (w 0x1944374881f103a 0x142ff85c50cee 0x235c287802c806b 0xe74442837d0aca)) (q (w 0x146c02680050d42 0x24d4046402d815e 0x107c1798cab09ca 0x210c3f48a491022) (w 0x157c458802d107e 0x3e42e286771422 0x1ba400280450bfe 0x7c02680730186))) (q (q (w 0x20dc2be8002805b 0x1fb412b880d107e 0x10741e280a90a96 0x1cc061802d1372) (w 0x1ba433b85ff01f2 0x284400280450ca2 0x9c40204003809a 0x2541b6858d0262)) (q (w 0x2abc518809111ae 0x284400280af1466 0x12a41be80d4805b 0x7c03789768083) (w 0x1b1c007405d815a 0x16ac02e80658182 0x17a02ec0af003e 0x2bc18c80cf0402)))))) (q (q (q (q (q (w 0x257c4b5805d0dba 0x1a8400f8c6112de 0x1a02fc049000a 0x2ef2003c0490632) (w 0xdf43f98c111736 0x2bc2d5836d0606 0x1de00286770dd2 0x181420880350dbd)) (q (w 0x17418c801f00fe 0x107c4108b2f000a 0x20fc42087e90fee 0xc6403b80d5073a) (w 0x194402f80210dd2 0x1c002860500ba 0x2a462f4035803e 0xcc43b8073018e))) (q (q (w 0x8402e83191102 0x1c305803500be 0x12a003c005003e 0x14c201ac22d00d2) (w 0xfdc02381930282 0x1b43f78423161e 0xbac17685cb02ca 0xd418686c10d86)) (q (w 0xdb4016857f022e 0x19c05987630fa6 0x1dbc3ca80a303e2 0xa6c42f84410ea6) (w 0x156c2a58a131162 0x203441f82571a7a 0x157c3c087650f42 0x3bc06180a9078a)))) (q (q (q (w 0x31401989b900e6 0x14c0268a110006 0x11401c8651009e 0x16ac02e86e9000e) (w 0x12405780050d42 0xc18c80588007 0x10442d4007803e 0x14ec4d588c903f2)) (q (w 0x1ce41db85ff011e 0x1ba400389dd0136 0x275400889670ca2 0x2bc2d5801f0006) (w 0x22001c049000a 0xc05780730632 0x1f4003c3170dba 0x8c401180aa8013))) (q (q (w 0xccc0388869036e 0x2a401e8a07101a 0xfc4dc816f02d6 0xc27880af0dfa) (w 0x222450886e9009e 0x27ec3288371139a 0x1cc0048005000e 0x2bc4e682230092)) (q (w 0x24003800309e2 0x2618a804d00e6 0x1c05785ab00c9 0xdb40468b228023) (w 0x1403083a504e2 0x7e05180af03ce 0x7c00b839f187d 0x17fc2e280f9126a))))) (q (q (q (q (w 0x4400286e90cee 0x16ea00ac0a3002a 0x14f42fd824b19ee 0x3406d8ca700aa) (w 0x97413080b908b2 0x1bf4030809f074a 0xc00284f10d42 0x1605180af03ce)) (q (w 0x281c0028001002d 0xd5c2af81b9002a 0x4fc03989cd09b2 0x2dc4ba8a1113f6) (w 0xc27880af0dfa 0x1240048011000e 0x1241aa4001809a 0x1618a80d68007))) (q (q (w 0x403980370aa6 0x1442af8036800f 0x2600080791162 0x71c50e8723057d) (w 0x26e40398037078a 0x2c0fa885f0012 0x277400380290a3e 0x175418b8a251112)) (q (w 0xc540008003000a 0x2e03980368013 0x2400186010056 0xfc04e400d8002) (w 0x1403980070086 0x212008c00d1112 0x2aa407480250abe 0xc1c63781a10fea)))) (q (q (q (w 0x136402d810b023a 0x26e43018073006e 0x1400185c50022 0xc54000800d0012) (w 0x1601880b48007 0x10c03780730859 0x281c51289dd0762 0x22c2004c0010006)) (q (w 0x1e403582dd003a 0x24003802900e6 0xc5038a251112 0xc54000831713ba) (w 0x319404586908013 0xf2400c88910796 0x281c06c868d0e46 0xc00389ed144a))) (q (q (w 0x2427880730542 0x402483171112 0x27b401f8a3c801b 0x1cc16e802f000e) (w 0x222400484f10006 0x2f2008c001062e 0x5633a801b00ae 0x5e03181750bf5)) (q (w 0x1a2c18682eb004d 0x5c0388297045a 0x297c1f280150be6 0x24c46b811506de) (w 0x7b442f81cf000a 0x21a43b788030142 0x284c3a988b11b06 0x157c3c087c7101a)))))))) (q (q (w 0x2a412b854b0ab6 0x28945038a11009e 0x222426c800713da 0x13c40178a1d0ca2) (w 0xf1400680ef0012 0xb744fd80111372 0x4001831700e6 0xe02683150092)) (q (w 0x8444683191449 0x16000800312f2 0x28f2000c0010015 0x25d403a800f0076) (w 0x1400084e30026 0x4d0006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h20 h27 h28 h44 h46 h58 h59 h64 h91 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4148,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1801,Z2649⟩,⟨⟨Z182,Z3933,Z182,Z182⟩,(R u85 Z1103 85),Z1983,Z2823⟩,⟨⟨Z496,Z4001,Z496,Z496⟩,(R u28 (R u27 Z1344 27) 28),Z2203,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z702,Z4082,Z702,Z702⟩,Z1583,Z2406,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,Z4164,Z930,Z930⟩,Z1841,Z2682⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),Z2023,Z2859⟩,⟨⟨Z530,(R Z4017 u20 20),Z530,Z530⟩,(R u28 Z1413 28),Z2257,Z3297⟩,⟨⟨Z754,Z4099,Z754,Z754⟩,Z1647,Z2428,Z3653⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,Z1025,(R u37 (R Z1888 u5 5) 37),Z2700⟩,⟨⟨Z370,Z3967,Z370,Z370⟩,Z1197,Z2051,(R u57 Z2927 57)⟩,⟨⟨(R u28 Z577 28),Z4035,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1517,(R u46 (R u37 Z2278 37) 46),Z3313⟩,⟨⟨Z785,Z4115,Z785,Z785⟩,Z1723,Z2486,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),Z2778⟩,⟨⟨Z466,Z3983,Z466,Z466⟩,Z1229,(R u57 Z2080 57),(R u122 Z3089 122)⟩,⟨⟨Z621,Z4066,Z621,Z621⟩,Z1543,(R u46 Z2349 46),Z3433⟩,⟨⟨Z809,Z4132,Z809,Z809⟩,Z1762,Z2607,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1811,Z2655⟩,⟨⟨Z186,Z3937,Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z2830⟩,⟨⟨Z500,Z4005,Z500,Z500⟩,(R u27 Z1353 27),(R Z2218 u105 105),(R Z3237 u59 59)⟩,⟨⟨(R Z719 u110 110),Z4086,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1595,Z2413,Z3594⟩⟩,⟨⟨⟨Z61,Z3864,Z61,Z61⟩,(R u27 Z954 27),Z1845,Z2686⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,(R u85 Z1158 85),Z2030,(R Z2885 u64 64)⟩,⟨⟨Z542,(R Z4022 u20 20),Z542,Z542⟩,Z1470,Z2261,Z3301⟩,⟨⟨Z771,Z4103,Z771,Z771⟩,(R Z1655 u92 92),Z2434,Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3896,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z401,Z3971,Z401,Z401⟩,Z1215,Z2055,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z595,Z4039,Z595,Z595⟩,Z1521,(R u46 Z2332 46),Z3321⟩,⟨⟨Z791,Z4119,Z791,Z791⟩,Z1728,Z2541,Z3719⟩⟩,⟨⟨⟨Z150,Z3920,Z150,Z150⟩,(R u85 Z1068 85),(R u101 Z1938 101),Z2793⟩,⟨⟨Z475,Z3989,Z475,Z475⟩,(R u57 Z1245 57),(R u46 Z2135 46),(R u57 Z3106 57)⟩,⟨⟨Z647,Z4070,Z647,Z647⟩,Z1550,Z2387,Z3467⟩,⟨⟨Z814,Z4136,Z814,Z814⟩,Z1771,(R Z2618 u59 59),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z904 u20 20),Z4156,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1818,Z2664⟩,⟨⟨Z258,Z3941,Z258,Z258⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2840⟩,⟨⟨Z507,Z4009,Z507,Z507⟩,(R u28 (R u27 Z1397 27) 28),(R (R Z2222 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z724,Z4090,Z724,Z724⟩,Z1606,Z2417,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1854,Z2690⟩,⟨⟨Z334,Z3958,Z334,Z334⟩,(R u85 Z1168 85),Z2042,Z2907⟩,⟨⟨Z551,(R Z4026 u20 20),Z551,Z551⟩,(R (R Z1496 u89 89) u125 125),Z2265,Z3305⟩,⟨⟨Z775,Z4107,Z775,Z775⟩,Z1659,(R u46 Z2450 46),Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3903,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),(R u101 Z1898 101),Z2764⟩,⟨⟨Z429,Z3975,Z429,Z429⟩,Z1220,Z2060,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z612 u92 92),Z4043,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1532,(R u46 Z2340 46),Z3328⟩,⟨⟨Z796,Z4123,Z796,Z796⟩,Z1737,(R Z2567 u58 58),Z3746⟩⟩,⟨⟨⟨Z172,Z3925,Z172,Z172⟩,Z1076,(R u37 Z1959 37),Z2803⟩,⟨⟨Z479,Z3993,Z479,Z479⟩,Z1296,Z2170,(R u57 Z3118 57)⟩,⟨⟨(R Z665 u69 69),Z4074,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1560 27),Z2392,Z3506⟩,⟨⟨Z819,Z4140,Z819,Z819⟩,Z1785,Z2639,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4160,Z924,Z924⟩,Z1830,Z2678⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,(R u21 Z1130 21),Z2011,Z2852⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,(R u28 (R u27 Z1404 27) 28),Z2253,Z3293⟩,⟨⟨Z749,Z4095,Z749,Z749⟩,Z1634,Z2424,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,Z1866,Z2694⟩,⟨⟨Z346,Z3962,Z346,Z346⟩,Z1180,Z2046,(R u57 Z2923 57)⟩,⟨⟨(R Z562 u91 91),(R Z4030 u20 20),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1510,Z2269,Z3309⟩,⟨⟨Z779,Z4111,Z779,Z779⟩,(R u37 (R u1 Z1678 1) 37),(R Z2482 u110 110),Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3907,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1049 21),(R u37 Z1906 37),Z2768⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3979,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1225,(R u57 Z2067 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z616 u92 92),Z4047,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1539,(R u46 Z2345 46),Z3345⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,Z1754,Z2598,Z3759⟩⟩,⟨⟨⟨Z177,Z3929,Z177,Z177⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2812⟩,⟨⟨Z488,Z3997,Z488,Z488⟩,Z1305,(R (R Z2194 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4078,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1569,Z2400,Z3525⟩,⟨⟨Z823,Z4144,Z823,Z823⟩,Z1796,(R (R Z2644 u113 113) u123 123),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4149,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1808,Z2650⟩,⟨⟨Z183,Z3934,Z183,Z183⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2824⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,(R u28 (R u27 Z1346 27) 28),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z703,Z4083,Z703,Z703⟩,Z1587,Z2409,Z3577⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z4165,Z932,Z932⟩,(R Z1842 u44 44),Z2683⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1144 21),Z2025,(R Z2880 u64 64)⟩,⟨⟨(R u27 Z531 27),(R Z4019 u20 20),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1447,Z2258,Z3298⟩,⟨⟨Z761,Z4100,Z761,Z761⟩,Z1652,Z2429,Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1027,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z385,Z3968,Z385,Z385⟩,Z1202,Z2052,(R u57 Z2928 57)⟩,⟨⟨(R Z587 u44 44),Z4036,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1518,(R u101 Z2317 101),Z3316⟩,⟨⟨Z786,Z4116,Z786,Z786⟩,Z1724,(R Z2487 u110 110),Z3713⟩⟩,⟨⟨⟨Z139,Z3917,Z139,Z139⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2790⟩,⟨⟨Z469,Z3984,Z469,Z469⟩,Z1231,Z2117,(R u122 Z3090 122)⟩,⟨⟨Z622,Z4067,Z622,Z622⟩,Z1545,(R u46 Z2354 46),Z3449⟩,⟨⟨Z810,Z4133,Z810,Z810⟩,Z1763,Z2610,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4153,Z883,Z883⟩,Z1813,Z2658⟩,⟨⟨Z187,Z3938,Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z2832⟩,⟨⟨Z501,Z4006,Z501,Z501⟩,(R u27 Z1358 27),(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z720 u110 110),Z4087,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1599,Z2414,Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 Z956 27),Z1847,Z2687⟩,⟨⟨Z309,Z3955,Z309,Z309⟩,(R u85 Z1159 85),Z2031,Z2892⟩,⟨⟨Z543,(R Z4023 u20 20),Z543,Z543⟩,(R u85 Z1475 85),Z2262,Z3302⟩,⟨⟨Z772,Z4104,Z772,Z772⟩,Z1656,Z2435,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1036 u92 92),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z404,Z3972,Z404,Z404⟩,Z1216,Z2056,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z596,Z4040,Z596,Z596⟩,Z1527,(R u46 Z2335 46),Z3322⟩,⟨⟨Z792,Z4120,Z792,Z792⟩,Z1729,(R Z2562 u58 58),Z3721⟩⟩,⟨⟨⟨Z154,Z3921,Z154,Z154⟩,(R u85 Z1069 85),(R u101 Z1941 101),Z2794⟩,⟨⟨Z476,Z3990,Z476,Z476⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z648,Z4071,Z648,Z648⟩,Z1551,Z2388,Z3475⟩,⟨⟨Z815,Z4137,Z815,Z815⟩,Z1773,(R Z2619 u59 59),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4157,Z920,Z920⟩,Z1819,Z2674⟩,⟨⟨Z261,Z3942,Z261,Z261⟩,(R u85 Z1112 85),(R u101 Z1999 101),Z2841⟩,⟨⟨Z510,Z4010,Z510,Z510⟩,(R u28 (R u27 Z1398 27) 28),Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z745,Z4092,Z745,Z745⟩,Z1608,Z2418,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,Z1857,Z2691⟩,⟨⟨Z335,Z3959,Z335,Z335⟩,(R u85 Z1169 85),Z2043,Z2908⟩,⟨⟨Z556,(R Z4027 u20 20),Z556,Z556⟩,Z1500,Z2266,Z3306⟩,⟨⟨Z776,Z4108,Z776,Z776⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2460 u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3904,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u101 Z1901 101),Z2765⟩,⟨⟨(R u65 Z434 65),Z3976,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2061,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z613,Z4044,Z613,Z613⟩,Z1536,(R u46 Z2341 46),Z3330⟩,⟨⟨Z797,Z4124,Z797,Z797⟩,Z1749,(R Z2590 u113 113),Z3752⟩⟩,⟨⟨⟨Z173,Z3926,Z173,Z173⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2804⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,(R u28 Z1299 28),Z2181,Z3158⟩,⟨⟨(R Z666 u69 69),Z4075,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1562,Z2394,Z3517⟩,⟨⟨Z820,Z4141,Z820,Z820⟩,Z1787,(R (R Z2641 u113 113) u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z4161,Z925,Z925⟩,Z1837,Z2679⟩,⟨⟨Z290,Z3947,Z290,Z290⟩,(R u21 Z1131 21),Z2016,Z2855⟩,⟨⟨(R u27 Z522 27),Z4014,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u28 Z1406 28),Z2254,Z3294⟩,⟨⟨Z750,Z4096,Z750,Z750⟩,Z1636,Z2425,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,Z1868,Z2695⟩,⟨⟨(R Z349 u69 69),(R Z3963 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z2047,(R u57 Z2924 57)⟩,⟨⟨(R Z563 u91 91),(R Z4031 u20 20),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1513,Z2270,Z3310⟩,⟨⟨Z780,Z4112,Z780,Z780⟩,(R u101 (R u65 Z1692 65) 101),(R Z2483 u110 110),Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3908,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u46 (R u37 Z1907 37) 46),Z2770⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,Z1226,(R u57 Z2070 57),(R u122 Z2998 122)⟩,⟨⟨(R Z617 u92 92),Z4048,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1540,(R u46 Z2346 46),Z3405⟩,⟨⟨Z806,Z4129,Z806,Z806⟩,Z1755,Z2601,Z3760⟩⟩,⟨⟨⟨Z178,Z3930,Z178,Z178⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2813⟩,⟨⟨Z489,Z3998,Z489,Z489⟩,(R Z1313 u58 58),(R (R Z2195 u44 44) u59 59),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z671,Z4079,Z671,Z671⟩,(R u27 Z1571 27),Z2401,Z3530⟩,⟨⟨Z825,Z4145,Z825,Z825⟩,Z1797,(R (R Z2646 u113 113) u123 123),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4150,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1809,Z2652⟩,⟨⟨Z184,Z3935,Z184,Z184⟩,(R u85 Z1105 85),(R u101 Z1986 101),Z2826⟩,⟨⟨Z498,Z4003,Z498,Z498⟩,(R u28 (R u27 Z1347 27) 28),Z2214,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1588,Z2411,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4166,Z934,Z934⟩,(R Z1843 u44 44),Z2684⟩,⟨⟨Z300,Z3952,Z300,Z300⟩,(R u85 Z1156 85),Z2028,(R Z2881 u64 64)⟩,⟨⟨(R u27 Z532 27),(R Z4020 u20 20),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u21 Z1449 21),Z2259,Z3299⟩,⟨⟨Z762,Z4101,Z762,Z762⟩,(R Z1653 u92 92),Z2430,Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1028,(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z396,Z3969,Z396,Z396⟩,Z1213,Z2053,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z592,Z4037,Z592,Z592⟩,Z1519,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3317⟩,⟨⟨Z787,Z4117,Z787,Z787⟩,Z1726,(R u57 Z2490 57),Z3716⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u85 Z1065 85),(R u101 Z1935 101),Z2791⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,Z1232,(R u46 Z2122 46),(R u122 Z3092 122)⟩,⟨⟨(R Z643 u5 5),Z4068,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2382,Z3462⟩,⟨⟨Z811,Z4134,Z811,Z811⟩,Z1765,(R Z2615 u59 59),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4154,Z901,Z901⟩,Z1814,Z2659⟩,⟨⟨Z189,Z3939,Z189,Z189⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z2837⟩,⟨⟨Z502,Z4007,Z502,Z502⟩,(R (R u27 Z1367 27) u59 59),(R (R Z2220 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z721 u110 110),Z4088,(R Z721 u110 110),(R Z721 u110 110)⟩,(R Z1600 u91 91),Z2415,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z959 u20 20),Z1851,Z2688⟩,⟨⟨Z331,Z3956,Z331,Z331⟩,(R u85 Z1166 85),Z2033,Z2904⟩,⟨⟨Z545,(R Z4024 u20 20),Z545,Z545⟩,(R u85 Z1481 85),Z2263,Z3303⟩,⟨⟨Z773,Z4105,Z773,Z773⟩,(R Z1657 u92 92),(R u46 Z2437 46),Z3663⟩⟩,⟨⟨⟨Z113,(R Z3900 u20 20),Z113,Z113⟩,(R Z1037 u92 92),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z405,Z3973,Z405,Z405⟩,Z1217,Z2057,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z600,Z4041,Z600,Z600⟩,Z1529,(R u46 Z2336 46),Z3325⟩,⟨⟨Z793,Z4121,Z793,Z793⟩,Z1732,(R Z2563 u58 58),Z3722⟩⟩,⟨⟨⟨Z156,(R Z3922 u20 20),Z156,Z156⟩,(R u85 Z1073 85),(R Z1957 u110 110),Z2799⟩,⟨⟨Z477,Z3991,Z477,Z477⟩,(R u57 (R u27 Z1251 27) 57),(R u122 Z2159 122),(R u57 Z3112 57)⟩,⟨⟨Z650,Z4072,Z650,Z650⟩,Z1553,Z2389,Z3496⟩,⟨⟨Z816,Z4138,Z816,Z816⟩,Z1774,Z2626,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4158,Z922,Z922⟩,Z1821,Z2675⟩,⟨⟨Z284,(R Z3943 u20 20),Z284,Z284⟩,Z1128,(R u101 Z2000 101),Z2849⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,(R u28 (R u27 Z1400 27) 28),Z2251,Z3291⟩,⟨⟨Z746,Z4093,Z746,Z746⟩,(R u28 Z1617 28),Z2420,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u91 91),Z1863,Z2692⟩,⟨⟨Z343,Z3960,Z343,Z343⟩,(R u85 Z1170 85),Z2044,Z2910⟩,⟨⟨(R Z559 u91 91),(R Z4028 u20 20),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1504,Z2267,Z3307⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2467,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3905,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),Z2766⟩,⟨⟨(R u65 Z437 65),Z3977,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,Z2062,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z614 u92 92),Z4045,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1537,(R u46 Z2342 46),Z3339⟩,⟨⟨Z798,Z4125,Z798,Z798⟩,Z1752,Z2594,Z3756⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2806⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,(R u28 Z1300 28),(R (R Z2191 u44 44) u59 59),(R u46 Z3166 46)⟩,⟨⟨(R Z668 u69 69),Z4076,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1563,Z2395,Z3521⟩,⟨⟨Z821,Z4142,Z821,Z821⟩,Z1788,(R (R Z2642 u113 113) u123 123),Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z927,Z4162,Z927,Z927⟩,(R Z1839 u44 44),Z2680⟩,⟨⟨Z291,Z3948,Z291,Z291⟩,(R u21 Z1133 21),Z2017,Z2856⟩,⟨⟨(R u27 Z528 27),Z4015,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u28 Z1407 28),Z2255,Z3295⟩,⟨⟨Z751,Z4097,Z751,Z751⟩,Z1640,Z2426,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1021,Z1869,Z2696⟩,⟨⟨(R Z352 u69 69),Z3964,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1191,Z2048,(R u57 Z2925 57)⟩,⟨⟨(R Z564 u91 91),(R Z4032 u20 20),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1515,Z2273,Z3311⟩,⟨⟨Z781,Z4113,Z781,Z781⟩,(R u101 (R u65 Z1698 65) 101),(R Z2484 u110 110),Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2771⟩,⟨⟨Z460,(R Z3981 u20 20),Z460,Z460⟩,Z1227,(R u57 Z2074 57),Z3052⟩,⟨⟨Z618,Z4049,Z618,Z618⟩,Z1541,(R u46 Z2347 46),Z3412⟩,⟨⟨Z807,Z4130,Z807,Z807⟩,Z1760,Z2604,Z3761⟩⟩,⟨⟨⟨Z179,Z3931,Z179,Z179⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2814⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,Z1331,(R Z2196 u59 59),Z3211⟩,⟨⟨Z698,Z4080,Z698,Z698⟩,(R u27 Z1572 27),Z2402,Z3568⟩,⟨⟨Z830,Z4146,Z830,Z830⟩,Z1799,Z2647,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4151,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1810,Z2653⟩,⟨⟨Z185,Z3936,Z185,Z185⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z2829⟩,⟨⟨Z499,Z4004,Z499,Z499⟩,(R u28 (R u27 Z1349 27) 28),(R (R Z2217 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z718,Z4085,Z718,Z718⟩,Z1589,Z2412,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z4167,Z936,Z936⟩,(R Z1844 u44 44),Z2685⟩,⟨⟨Z305,Z3953,Z305,Z305⟩,(R u85 Z1157 85),Z2029,(R Z2884 u64 64)⟩,⟨⟨Z539,(R Z4021 u20 20),Z539,Z539⟩,(R u21 Z1462 21),Z2260,Z3300⟩,⟨⟨Z763,Z4102,Z763,Z763⟩,(R Z1654 u92 92),Z2432,Z3658⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1031,(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z400,Z3970,Z400,Z400⟩,Z1214,Z2054,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z593,Z4038,Z593,Z593⟩,Z1520,(R u46 Z2330 46),Z3318⟩,⟨⟨Z790,Z4118,Z790,Z790⟩,Z1727,Z2511,Z3718⟩⟩,⟨⟨⟨Z148,Z3919,Z148,Z148⟩,(R u85 Z1066 85),(R u101 Z1937 101),Z2792⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,(R u57 (R u27 Z1239 27) 57),(R u46 Z2124 46),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z645,Z4069,Z645,Z645⟩,Z1548,Z2385,Z3463⟩,⟨⟨Z813,Z4135,Z813,Z813⟩,Z1770,(R Z2616 u59 59),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z4155,Z903,Z903⟩,Z1817,Z2661⟩,⟨⟨Z190,Z3940,Z190,Z190⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z2839⟩,⟨⟨Z503,Z4008,Z503,Z503⟩,(R u28 (R u27 Z1395 27) 28),(R Z2221 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z723 u110 110),Z4089,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1605 u91 91),Z2416,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1852,Z2689⟩,⟨⟨Z332,Z3957,Z332,Z332⟩,(R u85 Z1167 85),Z2034,Z2906⟩,⟨⟨Z547,(R Z4025 u20 20),Z547,Z547⟩,(R u85 Z1487 85),Z2264,Z3304⟩,⟨⟨Z774,Z4106,Z774,Z774⟩,(R Z1658 u92 92),(R u46 Z2439 46),Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u101 Z1896 101),Z2753⟩,⟨⟨Z406,Z3974,Z406,Z406⟩,Z1219,Z2058,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z606,Z4042,Z606,Z606⟩,Z1530,(R u46 Z2339 46),Z3327⟩,⟨⟨Z795,Z4122,Z795,Z795⟩,Z1734,(R Z2565 u58 58),Z3724⟩⟩,⟨⟨⟨Z159,Z3923,Z159,Z159⟩,(R u85 (R Z1075 u69 69) 85),Z1958,Z2802⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,Z1288,(R (R Z2165 u105 105) u110 110),(R u57 Z3117 57)⟩,⟨⟨Z656,Z4073,Z656,Z656⟩,(R u27 Z1559 27),Z2390,Z3501⟩,⟨⟨Z817,Z4139,Z817,Z817⟩,Z1782,Z2630,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,Z4159,Z923,Z923⟩,Z1822,Z2677⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,Z1129,Z2009,Z2850⟩,⟨⟨(R u27 Z518 27),Z4012,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 (R u27 Z1401 27) 28),Z2252,Z3292⟩,⟨⟨Z747,Z4094,Z747,Z747⟩,(R Z1630 u64 64),Z2421,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u91 91),Z1865,Z2693⟩,⟨⟨Z344,Z3961,Z344,Z344⟩,(R u85 Z1171 85),Z2045,Z2911⟩,⟨⟨(R Z561 u91 91),(R Z4029 u20 20),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1507,Z2268,Z3308⟩,⟨⟨Z778,Z4110,Z778,Z778⟩,(R u37 (R u1 Z1677 1) 37),Z2469,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3906,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),Z1905,Z2767⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1223,Z2063,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z615 u92 92),Z4046,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1538,(R u46 Z2343 46),Z3341⟩,⟨⟨Z804,Z4126,Z804,Z804⟩,Z1753,Z2595,Z3758⟩⟩,⟨⟨⟨Z176,Z3928,Z176,Z176⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z2811⟩,⟨⟨Z486,Z3996,Z486,Z486⟩,(R u28 Z1302 28),(R (R Z2193 u44 44) u59 59),(R u46 Z3178 46)⟩,⟨⟨(R Z669 u69 69),Z4077,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1566 27),Z2399,Z3524⟩,⟨⟨Z822,Z4143,Z822,Z822⟩,Z1791,(R Z2643 u113 113),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,Z4163,Z929,Z929⟩,(R Z1840 u44 44),Z2681⟩,⟨⟨Z293,Z3949,Z293,Z293⟩,(R u21 Z1140 21),Z2019,Z2858⟩,⟨⟨(R u27 Z529 27),Z4016,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u28 Z1410 28),Z2256,Z3296⟩,⟨⟨Z753,Z4098,Z753,Z753⟩,Z1641,Z2427,Z3652⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,Z1022,Z1870,Z2699⟩,⟨⟨Z353,Z3966,Z353,Z353⟩,Z1196,Z2049,(R u57 Z2926 57)⟩,⟨⟨Z565,(R Z4033 u20 20),Z565,Z565⟩,Z1516,Z2276,Z3312⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,Z1712,(R Z2485 u110 110),Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3915,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u46 (R u37 Z1913 37) 46),Z2777⟩,⟨⟨Z463,(R Z3982 u20 20),Z463,Z463⟩,Z1228,(R u57 Z2076 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z619,Z4065,Z619,Z619⟩,Z1542,(R u46 Z2348 46),Z3420⟩,⟨⟨Z808,Z4131,Z808,Z808⟩,Z1761,Z2606,Z3762⟩⟩,⟨⟨⟨Z181,Z3932,Z181,Z181⟩,Z1102,(R u37 Z1974 37),Z2815⟩,⟨⟨Z492,Z4000,Z492,Z492⟩,(R (R Z1335 u89 89) u92 92),Z2201,Z3225⟩,⟨⟨Z700,Z4081,Z700,Z700⟩,Z1582,Z2404,Z3570⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4147,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1800,Z2648,Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
