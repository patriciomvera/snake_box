import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1562335 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597603) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 110511187370117) (lf 131954818023496) (lf 110511187370117) (lf 110511187370117)) (lf 7315267629) (lf 14295916691) (lf 3449251)) (node (lf 29139004497941) (lf 12685058197) (lf 139103053717709) (lf 3473729)) (node (lf 120407060603027) (lf 1441185969645944864) (lf 893035) (lf 85771570872336))) (node (node (node (lf 872488965) (lf 17046683683) (lf 872488965) (lf 872488965)) (lf 29139809902597) (lf 15906480269) (lf 8389615675)) (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 117112082825364) (lf 3490073)) (node (lf 117110136316053) (lf 12685107379) (lf 123710025195679) (lf 3391829)) (node (lf 103914386186381) (lf 46734412161093) (lf 132507057823949) (lf 92369177608216))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (lf 3154452519) (lf 14966972559) (lf 16980599021)) (node (node (lf 113810124955783) (lf 17046683755) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 5839069209) (lf 3375401)) (node (lf 5838725143) (lf 4094009373) (lf 15101321425) (lf 3309933)) (node (lf 86441664369572614550798358) (lf 8412670172895966150788) (lf 16175194287) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 1835203) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 132505178579145) (lf 2089201)) (node (lf 7674638256168252833928) (lf 1466419) (lf 68725718605909) (lf 3473717)) (node (lf 18143619768329) (lf 1135011022027194524) (lf 129757741859012) (lf 3219847)) (node (lf 1318945) (lf 110514274869385) (lf 16175177937) (lf 10603749406)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1008894837687255184) (lf 7315497029) (lf 8389566565)) (node (node (lf 110512261243017) (lf 15034122324) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307602444) (lf 8043744303020015894674) (lf 3293453)) (node (lf 46732801187861) (lf 1396180759832051750) (lf 9298167940976811344076) (lf 3178821)) (node (lf 981886983952621714) (lf 175926021586976) (lf 1941739) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 7449747535) (lf 16980598971)) (node (node (lf 918828891648401540) (lf 1925344) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 6376054807) (lf 3293467)) (node (lf 117110136283269) (lf 12819325083) (lf 123710025097375) (lf 3539287)) (node (lf 121508719730837) (lf 125907840344261) (lf 130307497500845) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 11342766215) (lf 62127843434569) (lf 2089087)) (node (node (lf 18143082831881) (lf 139654889193596) (lf 18143082831881) (lf 18143082831881)) (lf 3288703017) (lf 6241869907) (lf 3506473)) (node (lf 118207768879251) (lf 68723570810909) (lf 15101206689) (lf 3375473)) (node (lf 122606218076311) (lf 118211393167559) (lf 1974385) (lf 109961632350236))) (node (node (node (lf 22541666230281) (lf 1925187) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 132506252353737) (lf 2072801)) (node (lf 10134659219) (lf 12148170899) (lf 68725718491165) (lf 3408183)) (node (lf 10268893333) (lf 8523341883) (lf 129757741613220) (lf 3441021)) (node (lf 2214846481) (lf 110514207752328) (lf 1007733) (lf 117658348077086)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 811043) (lf 14832771277) (lf 7852564533)) (node (node (lf 7379454317793767399558) (lf 131955623329876) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15906250925) (lf 5704818709) (lf 3457297)) (node (lf 117108257235091) (lf 1482921) (lf 69825364451359) (lf 3490121)) (node (lf 51129237069845) (lf 581699) (lf 1941613) (lf 15033565200))) (node (node (node (lf 11074117765) (lf 15033761832) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 14027448519) (lf 9372081034554964132026)) (node (node (lf 9961593097067841052678) (lf 15772450916) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 11879702671) (lf 118211661586583) (lf 3522847)) (node (lf 1237015) (lf 9224227824150620029082) (lf 140202699612319) (lf 3318163)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 9298226494919463764140) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 26940786663461) (lf 62127843385361) (lf 14093884496544365527102)) (node (lf 114908697043081) (lf 62125695639569) (lf 16846135515) (lf 3260715)) (node (lf 118208171532435) (lf 139100906021045) (lf 1876195) (lf 3539313)) (node (lf 122608365592727) (lf 13490512007) (lf 13577312605488510992432) (lf 125354795368476))) (node (node (node (lf 84122371432583) (lf 16913031292) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 8855378520966094717072) (lf 3187075)) (node (lf 12013723795) (lf 33538661720085) (lf 139103053766869) (lf 3522871)) (node (lf 1269787) (lf 8523341871) (lf 15973761190) (lf 3359103)) (node (lf 10625473221738958618640) (lf 745539) (lf 974899) (lf 138549069316126)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 15906480325) (lf 974935)) (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12684992653) (lf 117112149942421) (lf 3211543)) (node (lf 86321931657349) (lf 1531963) (lf 12913148743045081579550) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 68727060930637) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 14966972615) (lf 14020088513050675216444)) (node (node (lf 96217938927759) (lf 16107044971) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 122060220711062) (lf 3309861)) (node (lf 5838675991) (lf 8389107771) (lf 140202699514015) (lf 3391845)) (node (lf 17044242358287) (lf 125908377182341) (lf 13503521126143666798638) (lf 138548666662936))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331929636) (lf 132506252353743) (lf 17114718431)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 14698569883) (lf 3457327)) (node (lf 963853893275631750) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3539315)) (node (lf 8191210140627843104918) (lf 7896134315035445444742) (lf 13577312604388730732592) (lf 139648446742556))) (node (node (node (lf 110512261111943) (lf 117661166649416) (lf 110512261111943) (lf 110512261111943)) (lf 1532079) (lf 5704933395) (lf 3293443)) (node (lf 1220629) (lf 11363716796102272647188) (lf 139103322218709) (lf 3277117)) (node (lf 10404369013426501148690) (lf 140200551866527) (lf 62129454227529) (lf 3473791)) (node (lf 88521357598865) (lf 1794253) (lf 811059) (lf 12080021539))))) (node (node (node (node (node (lf 548869) (lf 13422362659) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 1679437) (lf 1859763)) (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 4094009381) (lf 14698602707) (lf 3514795)) (node (lf 46731190542357) (lf 12148056213) (lf 121510330736797) (lf 3506497)) (node (lf 120407194820755) (lf 175926021685296) (lf 909419) (lf 86871082516496))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (lf 55528894308389) (lf 8707854109071898083468) (lf 8523833435)) (node (node (lf 112711552868493) (lf 139652339056726) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 990909030104334484) (lf 3522841)) (node (lf 99516339626117) (lf 12685107355) (lf 123710025162959) (lf 3490133)) (node (lf 88521223348365) (lf 55531042054213) (lf 132507057823917) (lf 98966247473176))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 2751782919) (lf 16040714383) (lf 16980484317)) (node (node (lf 113811198828687) (lf 17047576702) (lf 113811198828687) (lf 113811198828687)) (lf 3288719401) (lf 5704851481) (lf 3408169)) (node (lf 5838659591) (lf 8389107757) (lf 15101321377) (lf 3211631)) (node (lf 86441664369572614550798350) (lf 1630279) (lf 17114718415) (lf 98966515908636))) (node (node (node (lf 22541129293831) (lf 15301640259) (lf 22541129293831) (lf 22541129293831)) (lf 11342766217) (lf 114912724066449) (lf 2089185)) (node (lf 1204243) (lf 434227) (lf 68725718605853) (lf 3506485)) (node (lf 2214797335) (lf 1564735) (lf 129757741858980) (lf 3375485)) (node (lf 18144022470681) (lf 114912455598217) (lf 16174948529) (lf 13087522846)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (lf 303139) (lf 5167947789) (lf 8389566549)) (node (node (lf 6198790635083801870468) (lf 125358553464916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 1744981) (lf 3211535)) (node (lf 46732801122309) (lf 1396180759832051734) (lf 9298167940976811278492) (lf 3293511)) (node (lf 1286173) (lf 175925887369248) (lf 1958123) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 88255274378863047984037892) (lf 7449862223) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 16107962480) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122137102) (lf 52232641470487) (lf 3490077)) (node (lf 6641530511650192507012) (lf 16845889723) (lf 140202833862815) (lf 3227993)) (node (lf 121508719730829) (lf 112713432342661) (lf 9298240007368016167116) (lf 116558433779736))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 62127843434513) (lf 14093884496544902529118)) (node (lf 26939175854089) (lf 7583703085) (lf 8255135771) (lf 3522857)) (node (lf 87421443301511) (lf 68723570745373) (lf 1013431976714698912) (lf 3408241)) (node (lf 105014032031887) (lf 13893181639) (lf 62129856946281) (lf 116558702215196))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 385069) (lf 123709085524113) (lf 1974497)) (node (lf 10403094675) (lf 12550824083) (lf 12839352759550854397980) (lf 3424567)) (node (lf 10268893321) (lf 516143) (lf 15235342503) (lf 3473789)) (node (lf 2214830105) (lf 114362699792520) (lf 958515) (lf 15033679902)))) (node (node (node (node (lf 1204359) (lf 15302156388) (lf 1204359) (lf 1204359)) (lf 1351843) (lf 15906513101) (lf 7852433461)) (node (node (lf 7379454317793767399556) (lf 138552693194836) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12684992677) (lf 102762974726246480931749908) (lf 3490067)) (node (lf 99516339626131) (lf 1482905) (lf 69825364418639) (lf 3539273)) (node (lf 51129505521685) (lf 680003) (lf 68727060930661) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 14966989007) (lf 2072701)) (node (node (lf 9961593105863934074886) (lf 131956697071716) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040468655) (lf 122060220809414) (lf 3211553)) (node (lf 1677910035) (lf 1548349) (lf 140202699579599) (lf 3514795)) (node (lf 8117414157133615939724) (lf 125908377247941) (lf 1957999) (lf 10201423896))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (lf 22542605918217) (lf 123709085573321) (lf 14093884494345342271550)) (node (lf 114910844559501) (lf 7583703057) (lf 14832853147) (lf 3309867)) (node (lf 118208171532423) (lf 139100906021021) (lf 1876069) (lf 3359091)) (node (lf 122608365592719) (lf 14430101703) (lf 111225344864161882050265136) (lf 10469859356))) (node (node (node (lf 92918464454791) (lf 17046683715) (lf 92918464454791) (lf 92918464454791)) (lf 1532077) (lf 8855446076609906966672) (lf 3195139)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 121510733455517) (lf 3359035)) (node (lf 17044376608787) (lf 8523341855) (lf 15168225446) (lf 3383707)) (node (lf 88521357631641) (lf 12175328519692063703106) (lf 1007715) (lf 139648580960286)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 13758931085) (lf 2056315)) (node (node (lf 86321394720901) (lf 14362173526) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 121510330671253) (lf 3375385)) (node (lf 99516339658901) (lf 8254873627) (lf 12913288357382577635358) (lf 3293515)) (node (lf 85837127663780156267462668) (lf 1728707) (lf 68727060930605) (lf 86871619387416))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526037914533249156) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 113810124972175) (lf 16108052592) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 999917328870719638) (lf 3211559)) (node (lf 2080563219) (lf 4094074925) (lf 9371954918371161194702) (lf 3424613)) (node (lf 52228882915351) (lf 7822338331541218279556) (lf 13503584176538449985582) (lf 139648178307096))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 10920940892388331929608) (lf 123709085573265) (lf 17114718399)) (node (lf 7674638247921714299016) (lf 1080961229026328744) (lf 16846119067) (lf 3375413)) (node (lf 963857191877664902) (lf 1135011022429913260) (lf 107598678076771388835266596) (lf 3252619)) (node (lf 8191210140627843104910) (lf 1646665) (lf 16175194349) (lf 10603487262))) (node (node (node (lf 84122371432581) (lf 15034024008) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 5839151123) (lf 3326211)) (node (lf 29138736029715) (lf 12148170917) (lf 123709890928797) (lf 3375425)) (node (lf 87421711769747) (lf 140200551768223) (lf 62129454227497) (lf 3506559)) (node (lf 123705863954585) (lf 1695939) (lf 111830139851395718072385586) (lf 12080930868))))) (node (node (node (node (node (lf 548871) (lf 13423108168) (lf 548871) (lf 548871)) (lf 123705863905425) (lf 6241787981) (lf 1728691)) (node (node (lf 110511187435657) (lf 139651399532616) (lf 110511187435657) (lf 110511187435657)) (lf 7315234853) (lf 14430134419) (lf 3547567)) (node (lf 46732801155093) (lf 846776247694688404) (lf 139103053717661) (lf 3522881)) (node (lf 837756402579759250) (lf 175926021685280) (lf 876643) (lf 9663963152))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 1695823) (lf 8523833403)) (node (node (lf 112710479093893) (lf 15302656100) (lf 112710479093893) (lf 112710479093893)) (lf 7449485359) (lf 120960574849172) (lf 3244315)) (node (lf 117108525670533) (lf 16845873339) (lf 140202833862871) (lf 3424599)) (node (lf 103914386137229) (lf 97926681079912863791333380) (lf 139104127590605) (lf 10201096216))) (node (node (node (lf 1543626759) (lf 15033860148) (lf 1543626759) (lf 1543626759)) (lf 10846892702916925472774) (lf 8781650092566125265038) (lf 16980353213)) (node (node (lf 927837190414786694) (lf 138554572243056) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 189121772027976) (lf 3424553)) (node (lf 84023517438318590189256710) (lf 8389107741) (lf 15101305041) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 47833655336967) (lf 16040714415) (lf 10469531676))) (node (node (node (lf 40134925950983) (lf 15302418532) (lf 40134925950983) (lf 40134925950983)) (lf 11879653541) (lf 132506252353741) (lf 17114734817)) (node (lf 1543675923) (lf 483379) (lf 68725718556749) (lf 3522869)) (node (lf 1677910025) (lf 516155) (lf 125909249589412) (lf 3391869)) (node (lf 2214846493) (lf 114362699792580) (lf 1085498367919390896) (lf 109961766567966)))) (node (node (node (node (lf 1204357) (lf 1835043) (lf 1204357) (lf 1204357)) (lf 319523) (lf 7315628109) (lf 8389566517)) (node (node (lf 7379454313395251101828) (lf 14227955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685025453) (lf 5704933397) (lf 3244303)) (node (lf 83418980732527781374738436) (lf 1396180759026647062) (lf 1826911) (lf 3408201)) (node (lf 18143888236565) (lf 1597507) (lf 1925347) (lf 109960827043856))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 88255274414894044026257412) (lf 7449731087) (lf 17114816699)) (node (node (lf 1171471) (lf 16913268860) (lf 1171471) (lf 1171471)) (lf 11879702695) (lf 103367511432038389123694614) (lf 3359007)) (node (lf 7822230218758660702340) (lf 12550824091) (lf 140202699612375) (lf 3178845)) (node (lf 6936696433977169445004) (lf 125908377215173) (lf 8855504637150434525356) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 131953475846196) (lf 9597689991) (lf 9597689991)) (lf 783718705347707014) (lf 62127843418185) (lf 14093884496544902529086)) (node (lf 82208726765350394861289480) (lf 3288670225) (lf 14967087323) (lf 3195179)) (node (lf 118208171548823) (lf 95509714816837451367415836) (lf 1859683) (lf 3457393)) (node (lf 105014031999119) (lf 14430052551) (lf 62129856946225) (lf 117658213859356))) (node (node (node (lf 40134926016521) (lf 16107724912) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 132505178546321) (lf 139654890127584)) (node (lf 12013707411) (lf 837768498751226002) (lf 123709890978005) (lf 3473719)) (node (lf 10268876937) (lf 516127) (lf 16040648871) (lf 3506557)) (node (lf 2214830097) (lf 114362699776136) (lf 1007735) (lf 125354929586206)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 14027432077) (lf 8523800663)) (node (node (lf 24740957888517) (lf 139652204838996) (lf 24740957888517) (lf 24740957888517)) (lf 11611185293) (lf 121510330785989) (lf 3178773)) (node (lf 117108525670547) (lf 1384601) (lf 69825364418591) (lf 3162443)) (node (lf 51129505521677) (lf 811075) (lf 62129722662989) (lf 138548129792016))) (node (node (node (lf 11074183301) (lf 131952670539816) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 16040730831) (lf 14020088513050675347548)) (node (node (lf 87420906365063) (lf 138553766936676) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 122060220809366) (lf 3178789)) (node (lf 2080579607) (lf 4094124085) (lf 122609976598687) (lf 3228003)) (node (lf 8117414157133615890572) (lf 117111747289221) (lf 69826572574799) (lf 15771828248))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (lf 57727112241189) (lf 132505178595529) (lf 17114816751)) (node (lf 114910844690577) (lf 97318524493969) (lf 16846151899) (lf 3326251)) (node (lf 711652314142883974) (lf 103915996946589) (lf 107598678076773038304280644) (lf 3391859)) (node (lf 7010483411371519295630) (lf 13893165191) (lf 13577312605488510795824) (lf 131951865233436))) (node (node (node (lf 110510650499207) (lf 17047249022) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 1728595) (lf 3227907)) (node (lf 14161240211) (lf 11363716799950764785700) (lf 139103053766813) (lf 3391803)) (node (lf 32437673631771) (lf 8523341871) (lf 15973531814) (lf 3408255)) (node (lf 88521357631633) (lf 1695949) (lf 1007699) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 15906611405) (lf 8523849851)) (node (node (lf 112709673787525) (lf 15772336214) (lf 112709673787525) (lf 112709673787525)) (lf 15906218125) (lf 120960574963908) (lf 3424537)) (node (lf 117108525703317) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 1859779) (lf 68726792429645) (lf 10200834072))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 13893165199) (lf 114852565098911132447113276)) (node (node (lf 113811198713999) (lf 16912449643) (lf 113811198713999) (lf 113811198713999)) (lf 16040583343) (lf 5839167561) (lf 3227943)) (node (lf 5838659603) (lf 4094074909) (lf 9371954918371161129118) (lf 3457381)) (node (lf 52228882882575) (lf 8412634141899923931268) (lf 17114734831) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 10920940892388331913224) (lf 132505178595473) (lf 1148555359906676926)) (node (lf 7674638256168252850316) (lf 1080961229026295952) (lf 9224371956933029675162) (lf 3391797)) (node (lf 1253401) (lf 1135011022429913244) (lf 107598678076773038304034852) (lf 3449251)) (node (lf 8191210140627843072142) (lf 99135754491495030974873608) (lf 16175194321) (lf 10940039198))) (node (node (node (lf 92918464454789) (lf 125357748158536) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430754) (lf 14430150867) (lf 3350935)) (node (lf 29139004465171) (lf 12148170901) (lf 139103322218701) (lf 3408193)) (node (lf 102815008792731) (lf 139650796044462) (lf 57731139051561) (lf 3539327)) (node (lf 123705863954577) (lf 1794255) (lf 2056419) (lf 548899))))) (node (node (node (node (node (lf 548883) (lf 14228414548) (lf 548883) (lf 548883)) (lf 1008894837821505688) (lf 6241755205) (lf 137454121795762)) (node (node (lf 110512261177481) (lf 117661971955796) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 14698569875) (lf 3383707)) (node (lf 29139004465157) (lf 1396149972701069334) (lf 139103053652125) (lf 3547567)) (node (lf 981886983818403986) (lf 1441185969645944864) (lf 1007723) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 6376005711) (lf 16980599003)) (node (node (lf 918820095555379332) (lf 1835115) (lf 918820095555379332) (lf 918820095555379332)) (lf 3154436111) (lf 1761367) (lf 3277083)) (node (lf 117110136348821) (lf 12819325107) (lf 123710025162911) (lf 3490135)) (node (lf 121506572181645) (lf 117111747322053) (lf 139104127590573) (lf 13087473688))) (node (node (node (lf 2617368583) (lf 125356405981236) (lf 2617368583) (lf 2617368583)) (lf 11745435815) (lf 1712209) (lf 1139548160517701820)) (node (node (lf 1187857) (lf 139654083887216) (lf 1187857) (lf 1187857)) (lf 7583703087) (lf 6376104027) (lf 3457321)) (node (lf 87421443301523) (lf 68723570810925) (lf 15101304993) (lf 3342703)) (node (lf 87421577519247) (lf 12027664488512300269574) (lf 9372026984762365821102) (lf 13087506460))) (node (node (node (lf 22541666164741) (lf 876611) (lf 22541666164741) (lf 22541666164741)) (lf 11342749833) (lf 123709085556881) (lf 2072817)) (node (lf 82814444134824463330082835) (lf 417811) (lf 68725718556701) (lf 3359031)) (node (lf 10330320810210796666888) (lf 4228341791) (lf 1062975421309026468) (lf 3416479)) (node (lf 2214846489) (lf 936859236700815496) (lf 974965) (lf 116558836432926)))) (node (node (node (node (lf 1335429) (lf 1835171) (lf 1335429) (lf 1335429)) (lf 417827) (lf 14027432133) (lf 7852564565)) (node (node (lf 7379454317793297612932) (lf 15772319828) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686285) (lf 6241820693) (lf 3293455)) (node (lf 86321931657363) (lf 1396180759831953430) (lf 69825364451415) (lf 3457353)) (node (lf 51129505521691) (lf 565315) (lf 2056427) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 117659019165736) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 100949364644900102929432590) (lf 16846119099)) (node (node (lf 43433863667727) (lf 17047486590) (lf 43433863667727) (lf 43433863667727)) (lf 12819243183) (lf 122609976631495) (lf 3490079)) (node (lf 7822230220957683957892) (lf 16845856923) (lf 122610245099679) (lf 3211615)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 9298240007368015970476) (lf 15033630744))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 1384489) (lf 62127843418129) (lf 14093884496544902398014)) (node (lf 114910844559503) (lf 7583703081) (lf 14832853203) (lf 3244331)) (node (lf 118207768879239) (lf 103916399665309) (lf 13060772240729089523746) (lf 3482023)) (node (lf 122606218043535) (lf 118210990497927) (lf 62129722695761) (lf 15033663516))) (node (node (node (lf 40134926082057) (lf 16912449603) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 8855446076609906966728) (lf 3162371)) (node (lf 10403111059) (lf 1482805) (lf 123709890977949) (lf 3506487)) (node (lf 720660063086346376) (lf 1040447) (lf 15973761222) (lf 3539325)) (node (lf 2214797329) (lf 647235) (lf 974931) (lf 131951999451166)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 1466531) (lf 14832738501) (lf 1040503)) (node (node (lf 9887797121270329483268) (lf 15034138710) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 121510330785941) (lf 3293461)) (node (lf 117110136283283) (lf 12080971928) (lf 69825364353055) (lf 3195211)) (node (lf 51131384569877) (lf 1614019) (lf 62129722662957) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 6641602578041397330052) (lf 14027448463) (lf 14020088513050675347516)) (node (node (lf 113809185431687) (lf 139653278580836) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 118211594469526) (lf 3227941)) (node (lf 1677910023) (lf 4094124061) (lf 140202699579551) (lf 3342691)) (node (lf 1302559) (lf 125907840311429) (lf 69826572574767) (lf 131951596797976))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 10920688686960707141640) (lf 114912858284177) (lf 17114816735)) (node (lf 6493974569610265067656) (lf 97318390276241) (lf 14967070875) (lf 3457325)) (node (lf 963857191877664914) (lf 139100905971869) (lf 107598678076773038304280612) (lf 3424627)) (node (lf 8191075032088930599054) (lf 14430036103) (lf 13577312605488242360368) (lf 138548935098396))) (node (node (node (lf 110511187370119) (lf 116561655005256) (lf 110511187370119) (lf 110511187370119)) (lf 1433763) (lf 5839167571) (lf 3252619)) (node (lf 7748434236364146507923) (lf 11363716799950764785684) (lf 123709890928845) (lf 3522875)) (node (lf 10404369013426366930962) (lf 8523341855) (lf 130857051930790) (lf 3441023)) (node (lf 123705863954589) (lf 1679555) (lf 1007667) (lf 11275624488)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 14832738445) (lf 8389615707)) (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 120960574963860) (lf 3473689)) (node (lf 117108257235077) (lf 12819341499) (lf 140202833862875) (lf 3359055)) (node (lf 86322065875085) (lf 1613893) (lf 110016382146554406048989228) (lf 10939990040))) (node (node (node (lf 1006706695) (lf 109963242962996) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 16040845519) (lf 14020088509751603462204)) (node (node (lf 96217938911367) (lf 16913358972) (lf 96217938911367) (lf 96217938911367)) (lf 16040452239) (lf 5839167513) (lf 3309863)) (node (lf 2080563207) (lf 8389107765) (lf 15101321437) (lf 3539301)) (node (lf 86440483642843358226989070) (lf 8412670170696942895236) (lf 16175194319) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 1835075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766245) (lf 123709085556937) (lf 2089213)) (node (lf 7674638256168252850312) (lf 1080961228892078224) (lf 1810525) (lf 3424565)) (node (lf 18143619768341) (lf 1135011022429847708) (lf 130307497435301) (lf 3187075)) (node (lf 8191210140077751713934) (lf 114912455614661) (lf 16175194289) (lf 98966650126366))) (node (node (node (lf 110510650499205) (lf 13422649416) (lf 110510650499205) (lf 110510650499205)) (lf 3288703013) (lf 14698586323) (lf 3416479)) (node (lf 46732801122323) (lf 12685058213) (lf 123709890863261) (lf 3440961)) (node (lf 120407194837147) (lf 4228259873) (lf 62129453998121) (lf 83572547584016)) (node (lf 88521223381137) (lf 1794243) (lf 2056403) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x794465c36d0709 0x233e30e864e919b 0x6b2468c61706ee 0x193a469c293052a) (w 0x11122f7c5ef0bea 0x62429481dd00b6 0x235613c82af0566 0x1d2c39cc7670e71)) (q (w 0x236620d80a891af 0xb8c309810505ed 0x14ce29984b291b7 0x1d9246ec7730dcd) (w 0x90418448df8ece 0x1b3c115826d06ea 0x19d433886770d6a 0x1ad630b80090cde))) (q (q (w 0x15c2470c2bf0189 0x2dc06d48e38c06 0x622472c4010156 0x239e0d781b50646) (w 0x23a632785f70615 0x1a0434187770dde 0x1002340c7250e4e 0x72475c5290a42)) (q (w 0x127424f8037022a 0x504171830a91db 0x23c60a684b491df 0x1d8c479c7730ee1) (w 0x51c0a5801c91eb 0x7ac081816691ef 0x23e61d784a08207 0x237c3a548fb8252)))) (q (q (q (w 0x23fe08082f691fb 0x1c5a480c7670df9 0x1d4c2fd47178ec2 0x197c45647538d0e) (w 0x1b7a482c8af1207 0x237436d49078eba 0x1c863b387209213 0x15ca343c6870db5)) (q (w 0x240436e490b879a 0x132c18d8178921b 0xc6e1e684b682f3 0x1272265c5270969) (w 0xc54412490f874e 0xf3c25c49118626 0x24561b7864e9227 0x1bea48bc7730df5))) (q (q (w 0xe24184891991ba 0x1f0c09087ca9237 0x51634c8144923b 0x75a34cc3a70949) (w 0xb8c179491f83e6 0x1d263b9874885e7 0x2252341c6830d55 0x1c6a090c8510242)) (q (w 0x9b41f986d30e62 0x248608b801c8d57 0x1b56136867d0da9 0x1562491c47d093d) (w 0x14dc47849258bf2 0x249e0f9816e91e3 0x247408d811d1081 0x2476282849e8237))))) (q (q (q (q (w 0x24a627985030801 0x24ae1f4840f07d5 0x12da496c7670db9 0x245c3b8492f879e) (w 0x1c8a498c389122f 0x7cc3f547238e66 0x149c25c49338402 0x24de18a8838926b)) (q (w 0x20c2369c6d304d9 0x1d243b84939862a 0x137249dc64d0e93 0x720c0c4870302) (w 0x5243eec7dd0fc6 0x1fa23f1c14d029e 0x1f8c405885d11ee 0xf4c1e588788fc7))) (q (q (w 0x24f648c838491ef 0xbdc483c9070ed1 0x23b649488ec927f 0xc12490c1291241) (w 0x10441af83ed0056 0x741d384a50a02 0x181423f84810802 0x250626886069253)) (q (w 0xe9c00e840105d2 0x24a4250849f075e 0x49425249299242 0x100400e8503074e) (w 0x250e476847f0902 0x10044a2c5030d31 0x195c318494788fe 0x195e13d827909aa)))) (q (q (q (w 0x187430b88f51229 0x252e46e87629293 0x14dc47885ff0cb9 0x18e44a58308929b) (w 0x252e30e836f0c2e 0xe124a7c36f0611 0x24f418449518df6 0x1d924a9c61706de)) (q (w 0x25561c289019202 0x255e36e87670d85 0xb3c2bd82f504b2 0x1d7437f49598446) (w 0x135c29d495b8d8a 0x14ee0ee81d50872 0x1bc425686850e51 0x25761d685648e53))) (q (q (w 0x251a4afc62f0c0d 0x9e449488ed024e 0x854188824d04de 0xdc074801c9253) (w 0x135424e849f096a 0x1d0a4a3c47d09a2 0x16e62dc83f30e2e 0x23b238bc21b04b1)) (q (w 0x8541cc83d908fa 0x93c18b474380ba 0x1c963ae872491db 0x1baa4b0c3730711) (w 0x1dfa375c7770eba 0xa5c2d7496380da 0x1b124b2c5610aca 0xee44b249678eba)))))) (q (q (q (q (q (w 0x25ae17182f492d3 0x246e30b836f1235 0xe224a7c617129d 0xb8c184496d86de) (w 0x9f24b8c61712df 0xdf21a9c35306b2 0xca60ee81d70652 0x9321acc67d0cf5)) (q (w 0x19f602e867b842a 0xfb2393c7330e4d 0x88c12c497380fe 0xdbc4b849758af6) (w 0x25de30e863892e3 0xbda4bcc7630c71 0x18e24bdc2e3067e 0x24341c2497d92aa))) (q (q (w 0x23ba4c0c2f712ff 0x98412648ef8c32 0x240431b4261855a 0xcfc306838b1307) (w 0x261e167825a930b 0xcfc4c4c59b0c6d 0x1b2439987109317 0x1c462e686368d93)) (q (w 0x22351c6850d45 0x220233ac6770cea 0x8da33bc87d0b26 0x1a14365498d8072) (w 0x1bc634286f08d97 0x1b924c7c24704f9 0x1b3c13646e58d0a 0x26461b1865c8d9f)))) (q (q (q (w 0x22ca4c9c5f30aa9 0x1c641f948b38afa 0xd541a7827c8e33 0xd563a7874c869f) (w 0x14c43a6c17f09b9 0xb3c4ba49958c56 0x1764342875092eb 0xac04746858e0a)) (q (w 0x1c3e3a7870e932f 0x6d2079c0f305d9 0x169c2b149998136 0x185c09a830e9337) (w 0x267e2fb864e933b 0x19be338866f0011 0x1b1a338c3771339 0x5fc200499d8e9e))) (q (q (w 0x1a763ae869c9343 0xc1a130c21504c1 0x12d2183c30f0be2 0xf2c494430f88fa) (w 0x24a62b5805d0732 0x724d1c3b90ac9 0x181424083050072 0x2486490849f094a)) (q (w 0x254c1b785eb12f9 0xcfc31b497d8c3a 0x269e0bd81b0934b 0x8541cc894307b1) (w 0x17dc31c49a980ba 0x1b743b289ab85ee 0xd8c4c0467f8cfe 0x18ac303865d05c2))))) (q (q (q (q (w 0xf343a149ad88fe 0xee425249a99352 0x26c61bc865c935f 0x18343b686e31355) (w 0x26ae03d80d88edb 0x1b024d9c4830801 0x24724dac6e70ee6 0x5043f849b78902)) (q (w 0x26ee07581d69373 0xbd24dec36d12dd 0x164c31a497f92fe 0xcbc1968606937f) (w 0x12bc32b8606865f 0x5340ea81dd01e6 0xc8c1ad44af84f2 0x18b631689b09383))) (q (q (w 0x1daa4d8c2cd0715 0x17dc36386370e9e 0xcfc306895912ea 0x9cc1b046c78b26) (w 0x1d242e8435d86ba 0xb162db82c50c96 0x1e8c42084bf1085 0x1d2648482f686c3)) (q (w 0x24261c48919060d 0x7740ec843d1341 0x152a4acc39911d6 0xbbc18b49a18a4e) (w 0x8da4e2c15d1387 0x15842b2802b0b52 0x271e22f83a907da 0x40444a89430fb1)))) (q (q (q (w 0x1dcc36d82f711b6 0x186409c830d0dce 0x8fc1e683cb1146 0x230c02e8399042a) (w 0x19a4464833f0c1a 0x22da4a1c2e3115e 0x27262c885930ac6 0xf4c4e5c4c11145)) (q (w 0x40444a87d91352 0x183446182f711b6 0x22bc33488c9067e 0x27364a1888505c6) (w 0x23ac1e989b30969 0x4c409c87f31146 0x18dc2f6830d137a 0x1d9c3ae86e90ed2))) (q (q (w 0x27244e686dd0dbe 0x15ac1cc823f04be 0x183433588c71186 0x22bc33488c9067e) (w 0x22524d9c9c505c6 0x149c25a847d0986 0xc344de81310fe6 0x1ba43b486370bda)) (q (w 0xf644e487670eba 0xfd412f86dd0dbe 0x250c44289b3139a 0xe6411f89c505c6) (w 0x19ac463856b00ba 0x19a4464833f0c1a 0x12bc3f94943915e 0xe0c1c5836d03c2))))))) (q (q (q (q (q (q (w 0x159420c8562895f 0x1b7417a821b1367 0xf6425786fd0ece 0xbbc1cc83f5138e) (w 0x19a4464833f0c1a 0xc5441c82cf05c6 0x158a257c66b118e 0x26362d78965131a)) (q (w 0xad436388b7095e 0x93441c826f056e 0x17410a823f062a 0x231c33488c91186) (w 0x250c3dd82ef0cd6 0x228a257c8af0ad6 0x130c44283cd097e 0x13ec3ec4943912a))) (q (q (w 0xccc1a28921137b 0x10e4218854a9243 0x1f644d489c589f6 0x24841c581e103d6) (w 0x96c362875d0dfe 0x24a4442806f0afe 0x1741cc8215047e 0x1eec33488c91186)) (q (w 0xc4441c82cf0626 0x19ac46384af10a2 0x130c4424921915e 0x1eec4908942938f) (w 0x12be25788510626 0x104c490c08107d9 0xea42b28561046e 0x18dc2c885629287)))) (q (q (q (w 0x25bc17a85ed0436 0x1d9c37386dd0eca 0xe0c37d86fd0ee6 0xf644a687eb06da) (w 0x22944c683f51286 0x183419f86c705c6 0xe6410a823f108a 0x93c45688a900ba)) (q (w 0x962363c8ab059e 0xc4c36346e78d96 0x854126826f056a 0x197c2b6856b00ba) (w 0x12bc3318661049e 0x225c260887a849b 0x1ebc1e983cb0d8f 0x1d962578663049a))) (q (q (w 0x4143e789a91111 0x270a4a1c8a90202 0xe2a4a6c24f049a 0x1bfc4c6c34503d6) (w 0x1b143a1875d0f9e 0x15fc261825b1112 0x22a411f887b00de 0x12fc44446c5859e)) (q (w 0x24a44e4c8971353 0x253442286c5079a 0x22ac12687af0eca 0x197c45688a90cc2) (w 0xc32126c4af0cc6 0xcfc17189430e92 0x197c456823f0c1a 0x2112362c4af0cc6))))) (q (q (q (q (w 0x186409c86c50622 0x12bc331824d1062 0x1d9649c87ae8d8b 0x12bc33183cb0d8a) (w 0x93449c46c5849a 0x1eba494c4af0cc6 0x21ec49489398982 0x12bc33188970d8a)) (q (w 0x93418888308d8b 0xa7a494c4af0cc6 0x186c05186370b22 0x18b432e840104fa) (w 0xb4c29b8791135a 0xe141c587eb06c6 0x1f3c1ae81eb119a 0x2224130825f0e86))) (q (q (w 0x1d7437e87690986 0xbdc36e86df0ece 0x183419f82e31286 0xe6410a8929108a) (w 0x22ac2b6856b00ba 0x197c45688a90cc2 0xf4c1268831048e 0x198c36283cd10f6)) (q (w 0x12bc3318765095e 0xdcc32740a3849a 0x17e42ab424d8a2a 0x15ae037825a895f) (w 0x24ec2e8462d8afe 0x1b1605c80de8cbb 0x12ca36ec5510ae5 0x147425946df8a46)))) (q (q (q (w 0x121425b47438906 0x1bc034878c8ecb 0x24a621d85c68f1b 0x234249dc2950369) (w 0x1d7439d49438a2a 0x1a1e34387708e77 0x20f442588eb0fbd 0x23ae2c986368ee3)) (q (w 0x228446485150fe1 0x1cf63a7873c929b 0x15ca198c17d0661 0x14340ee49ad80a6) (w 0x18d447e85d8939b 0xd661ac800891fb 0x12e247ec61d11f9 0xb443cb49cf8a4a))) (q (q (w 0x11ac06f49d1918e 0xd7e13c835e93a7 0x12b24eac3d107d5 0x1e4a3bdc77b0e4e) (w 0x1c124ebc2cf059a 0x1df41c387058e0e 0x276622885d8870f 0x276e3bf82d10f6d)) (q (w 0x55a4eec0bb0889 0x1dfa0abc15b0026 0x15442b7415b88a2 0x1ac638386b093bf) (w 0x1f22126c61d0499 0x24c24f0c883068a 0x2592126c24d06e6 0x22d2498c4a509ee)))))) (q (q (q (q (q (w 0x8e24f1c8830746 0x23824f2c031052a 0xcc46c48e18886 0x279610989e491b3) (w 0x18c2176c21705d9 0xe641ec458f8b1e 0x12261cd848887b3 0xeea1e0c3970781)) (q (w 0xe5c1de43bb872e 0xefe1cb83be877b 0x16aa2e3c58b0b8d 0x16242d645ab8b12) (w 0x16be2c485ae8b5b 0x8e22d8c5890b61 0x84c11b42398426 0x8ee109823a846f))) (q (q (w 0x3ca11ec2130479 0x162c49440f3865a 0x167e2c0859e865b 0xe92122c20d0489) (w 0xe441e343a5871e 0x16ee2c185ba878f 0x8aa2a7c5850a9d 0x82c116422b8416)) (q (w 0x18c630b8914845b 0x2562340c6170d01 0xffc4a3491583ee 0x93630a824c9253) (w 0x239246ac2b111a9 0x82c35a48e5802e 0x19e633c80088d6b 0x39a004c6730011)))) (q (q (q (w 0x1b3413640e78d26 0x9b6368826c8ce7 0xaaa144c6d70511 0x1bcc18e42ab8db2) (w 0x1b3637a831c8d27 0xfca18ec6f70639 0x1c6c1f946d18e2a 0xfce38e83f28daf)) (q (w 0x153a217c71f085d 0x1cdc2a746d98e6a 0x1bce3aa85fa8a9f 0x17ea37ac7570bf5) (w 0x1dcc35645fb8eb2 0x1a4e3b986928d5b 0x1b32217c773085d 0x1d9c37946cd8ece))) (q (q (w 0x1a463a786908de7 0xaaa144c74f0511 0x1d7437a42ab8e9e 0x1a8639986a08deb) (w 0x39a357c7330d5d 0x1c1c18e40e78e66 0x1b463af86d0863b 0x19ca004c7610011)) (q (w 0x1d6c35b46738ec2 0x1af63ad86bc8d6f 0x1b6237bc75b0e55 0x1d1413646d98eb6) (w 0x1a26398868884db 0x1a5a347c7310d1d 0x1cc435446978e62 0x1c1e398870a8d53))))) (q (q (q (q (w 0x1b5a33cc7310cf1 0xfec00e46d78e62 0xe6e1cd801c87f7 0x721cbc3970039) (w 0xe6400e438d871a 0xe761ce801c8733 0x721fbc3f70039 0x20a400e43ff87fe)) (q (w 0x1c56432801c8e17 0x7238dc8550039 0x21c400e471d90b2 0x1cae43a801c8e3f) (w 0x72398c86d0039 0x1e9c00e473390ba 0x1cde430801c8e6b 0x723a2c83d0039))) (q (q (w 0x6c200401d8f8e 0x1d3e40084008037 0x1002008c0110801 0x205c3a74017802e) (w 0x3ce10b80f28803 0xe7210bc7ff0719 0x8442a7438d8432 0x84610886d8873b)) (q (w 0x1c522a7c7f70e15 0x201438d46d99026 0x1c56403871c8e17 0x1caa38dc81f0e3d) (w 0x206c398471d9046 0x1cae40587328e3f 0x1cda398c79f0e69 0x1fec3a24733901e)))) (q (q (q (w 0x763df801c8e6b 0x239239bc01311a9 0x16442b347458016 0x128426f86010c7e) (w 0x88c2ae474f894a 0x88c49282f48eab 0xcf419f87d68eaf 0x24b439c87568eb3)) (q (w 0x1ce42ab47578c22 0xe2c33f86fc8eb7 0x424309833d09ce 0x1cec25782f48cff) (w 0x18dc3b787690dca 0x1834111857b0b26 0xdb40a0830a895f 0x1d7630488ea8e77))) (q (q (w 0x1d7e169859313b1 0x1d8619f83450f85 0x17cc370873d0aad 0x18442bd84af05ea) (w 0x12bc2fb85930446 0x1d9e15f80d6895f 0xe2a3b9c1330ce9 0x82c12c47a7859e)) (q (w 0xb9c18547bf841a 0x1be23fbc1330f8f 0xe5a1a6c34d04da 0x106c05546f9816a) (w 0x45c09482169003 0x20a6093849e902f 0xc3241ec129093d 0x5c38e48558486)))))))) (q (q (q (q (q (q (q (w 0x38242cc8c30022 0x35a42ec09b00fe 0x382430c0b5013e 0x4dc3b9409d813a) (w 0x21961e684b28ee7 0x4d4185486d88fa 0x21d60a9891290e3 0x155246ac8f311d1)) (q (w 0xe54431886f0b26 0x18dc45e48e5871e 0x1d722c3c5810b0e 0x224c44588e98c3a) (w 0x5860b0830691d7 0x128c20d80330779 0x24ba489c127036a 0xa94329492582a6))) (q (q (w 0x16142ab42a38546 0x16161e6856e854b 0x20a2152c5810549 0x264c31b482988fa) (w 0x251e01c8396925f 0xd9e19c83670709 0x4400d80170db1 0x894033825c92b3)) (q (w 0x276623e831a80cf 0x142a4a3c213128d 0x3324f3c4a1082e 0x117406e40998132) (w 0x6c1cc40cd8176 0x1b5c3a0859e93d3 0x4400b872a93d7 0x15ba44ec89d0036)))) (q (q (q (w 0x256c12d49ed8c02 0x17b432849ef8712 0xe2448b86518ca6 0x18a631486468ca7) (w 0xef246ac8dd11a9 0x245e24f84a1082e 0x25da4f8c00d022e 0x27ce1b7895592aa)) (q (w 0x105c4fac0110779 0xe124fbc49f0942 0x256c1c049839306 0x230c00d885892b7) (w 0x27e630b864c90b3 0x22ca4fdc5b30ca1 0x18042b948b38afe 0xf5c25b44bb8976))) (q (q (w 0x27a24ffc15313fb 0x6b21e7c3c9079e 0x1c7a4f4c30513ca 0x280645d801b002e) (w 0x280e37d88dd0615 0xe6246ac61711a9 0xeac1f64a05822e 0xfaa504c463140f)) (q (w 0xf041f44a0b80ea 0xdbc46a4a0d9256 0x19ea507c69b11ab 0x28462b9856f0572) (w 0xfaa504c07f1411 0x11ca236c07508da 0x15d2509c3eb1256 0xfaa50ac3eb0bba))))) (q (q (q (q (w 0x28665098a178866 0x286e1f5802d07c9 0xe2250ec3c107c9 0x45c2504a1f8df6) (w 0x288e268858e9443 0x192a512c4850735 0x1814182464b8c3a 0x4d43f44a2793ca)) (q (w 0x28ae21a85c69453 0x28b636786bd0489 0x28be09a836d0615 0x712518c24904d1) (w 0x372519c13506da 0x12ca51ac0df004e 0xdb4183452d8a5a 0x28c2b84a37826a))) (q (q (w 0x192451dc56f1473 0x3a40088398947b 0x127425084f709da 0xeb411c4a3f80b6) (w 0x75c15d80c49483 0xff429080c583b2 0x291637987749487 0x291e3ba88df0eb9)) (q (w 0xbc20f81a70155 0xa3e06c80df051e 0x19762c9861d0cb9 0x132a524c4890c0d) (w 0x1444d64a4b829a 0x29061d78a40935b 0x29362d182330ac5 0x8fc527c5b30ae1)))) (q (q (q (w 0x158a529c65114a3 0x15442b04a558aa2 0x296652084a494af 0x127252dc3cd07c9) (w 0x1aa40bb4a5d875a 0x15443034a5f8da6 0x298e1b7887294c3 0x219626c84d710c9)) (q (w 0x217c4918037147d 0x219442984c310ae 0xff443487ff0f4a 0x12d4259821709a6) (w 0x12ba432c4d909ae 0x21bc4358a65867e 0x298443186690cd6 0x219418a882710be))) (q (q (w 0xbbc07984d909b6 0x135c26c84b501de 0x136407784b489b7 0xdc24f486589ae) (w 0xf344294a67893a 0x12cc41e88570986 0x85c26984d709b2 0x20ec18987a510ca)) (q (w 0x205c24f44db89b6 0x29a6335886a90cb 0x214a531c66314c5 0x1e2a535c85b0982) (w 0x7842a5846b03de 0x29be25f885694db 0x1f840c1821714ce 0x1e2c538c2d3049a)))))) (q (q (q (q (q (w 0x11ac439886b10de 0x152c331866b0cd2 0x135c2698a6d09b2 0x21ac538886e94e7) (w 0x198c335866910e6 0x135c2698a6d09b2 0x145434084ac94db 0x198c1b6887314e3)) (q (w 0x29b43c581fd0fc2 0x4e430c83930722 0x3ac10b4a6d94e6 0x29ac536885e94e7) (w 0x299c5394a6b90b6 0x29b626984d9093e 0x1d8c1c187110c99 0x1bcc3a986fd0eea))) (q (q (w 0xe541c982e3067e 0x20ea388c36f0c3a 0x182c3888a738626 0x19a4439886b10de) (w 0x217c30c86630cd6 0x1e94536885710b6 0x1dea26dc4db14d6 0xe440a089430a2a)) (q (w 0x12923bdc6190726 0x2542535c125075e 0x21cc30e836f0ea6 0xe4c2a581e10cca) (w 0x199619f82e3072a 0x170c4a8c3cb0add 0x29d623e88f094db 0xb8c19f875312f1)))) (q (q (q (w 0x239a4bcc3950726 0xe445384a77814a 0x85a538c1410726 0x116453cc01b0022) (w 0x29f621b81dc94f7 0x8da53fc10905ed 0x119453d4a81852e 0x2a0e1d684a094f7)) (q (w 0x191a542c3cd07d1 0x286c50e4a878a0a 0x1b9e373873e943b 0x4640da802702dd) (w 0x2a2e098816e9513 0x12da546c66910bd 0x21c2547c4b50872 0x1414491487185c6))) (q (q (w 0x127c20b84a09523 0x279e4f3849e9527 0x14ca54ac2c104d1 0x280c1c2453387a6) (w 0x2a661e984b8952f 0x24aa54dc2cd0711 0x21a453d4a9d879a 0x2a7e30e863094f7)) (q (w 0x21ac26f8a7b0cc9 0x1996306871112f2 0x187430b83131076 0x187430b866492f3) (w 0x2a8633188728ccb 0x50447786190e51 0x14943f0885b06da 0x14341c983910a56))))) (q (q (q (q (w 0x18745228a9e8a57 0x143429588730c2e 0x183417183950726 0x14ac4bc8aa08a57) (w 0x21bc42f83131076 0x2392394c4db151a 0x152a4bcc8630c12 0x18d40f0844709be)) (q (w 0x1d2c3b583890bb2 0x1cfc39c873d0e0a 0x218c304859311ca 0x130c429476b90de) (w 0x15944d183b110ae 0x1f840bd8217046a 0xe241a281e70f8a 0x85e1b787050706))) (q (q (w 0x77428c84a702b1 0x19cc3f0817b0e5e 0xce40f081e70f8a 0xe0c1c483450686) (w 0xfc443387fd07de 0x1ca43d28a8d10de 0x214c1e6885a8a33 0x259c183862d0272)) (q (w 0x146437d86ff11ba 0x8fc33d82b7056a 0x19342d985b70ae2 0x284410b877d0c62) (w 0x209c167876b0aa2 0xdbc332883b0622 0x1ca43d2866b10d6 0x21bc30e84db10be)))) (q (q (q (w 0x12b228cca8d0c2e 0x149c42d88e58272 0xb3c1c481e70fc2 0xc443828725104e) (w 0x2a7c41d877d0eee 0xe4c1c8836f0a56 0x2916286886f0c2e 0x217c335886b0a32)) (q (w 0x146654687290f4a 0x15ec4318551042d 0x1df41888827059e 0x14342958a9f1076) (w 0xe4c1c888e4842f 0x14ae1bb88708727 0x24c210bc21714d1 0x12fc42b8817075a))) (q (q (w 0x154450883cd10b6 0x15ec2bf886310a6 0xc44335882710d6 0x1e94546851910d2) (w 0x20ea40bc85f0e52 0x146410b88170cca 0x217c546886f09b6 0x217c55087290f4a)) (q (w 0x12cc02d84b4842f 0x171a28cc47d09b7 0x15cc2b7824b087e 0x10cc24180168ccb) (w 0xfac49584b70972 0x14f2394c05100b2 0x135c2ba8659087e 0x12dc26d815300b2))))))) (q (q (q (q (q (q (w 0x1e9240bc60107ae 0x198c0a78873148a 0x12dc26d886b0cd2 0xf5c30088170cd6) (w 0x12e43358664902f 0xf5c2b98059139e 0x85c40b885f10e3 0x239602c84b6902f)) (q (w 0x15842b285a9046d 0x24c6331885e8b53 0x1daa388c60d0e21 0x1874431857b148a) (w 0x273e167836f10de 0x92c522ca2b07d5 0x154436e89ad0ade 0xc443d28827139e))) (q (q (w 0x21ac43983d10626 0xc4c26087a494d3 0x20ec5348853151b 0x19ac437886b0e22) (w 0x21cc30c885f0cd2 0x205c42d82171262 0xb8c1b7830a842f 0x24c6378894e902f)) (q (w 0x11f4550c11d1239 0x1364269849e9547 0xd140f58384954b 0x2aa622f854a954f) (w 0xdb4555c1e70709 0x29ee00b8a7a955b 0x127a557c3ad0949 0x5c53c4ab18902)))) (q (q (q (w 0x11644348a7a94f3 0x29e64348a7888b3 0x159253dc29d0b5d 0x14a42a54ab38aa2) (w 0x14742918a78956b 0x14a42908a78956f 0x2aee04483ea9573 0x21ac30b871114e5)) (q (w 0x19a4335887310de 0x185c3884a738cc6 0x19ac439886f10d6 0x297a388c6630cd2) (w 0x7041a28343054e 0x2ab41b38a371466 0x149c3f0813503ce 0x1ac4392839310b6))) (q (q (w 0x1df43bb87050de2 0x21bc30b836f153e 0x1434331866910e6 0xfc400388670ffa) (w 0x6ca153ca730f4a 0x13fc10183678142 0xd1416987c50f16 0x85c55683890666)) (q (w 0x19ac435866910de 0x79c331887306de 0xb2c1678a2c8727 0x1c9600288670ffa) (w 0x139c0b3806f0989 0x5dc1a289550322 0x1a9c12280b3037e 0x9b435e86f70d16))))) (q (q (q (q (w 0x1ff41f786cf0ce6 0xfc4003800510ce 0xd0c4c4400783ce 0x123c491885682ef) (w 0x9720dfc0f909be 0x18d42c985cb045a 0x9140348167037e 0x1b3c00386b70d7a)) (q (w 0xb94154872502ee 0x28bc51b864d0bd6 0x23cc46f89670d3a 0x1bf437f86ad11ba) (w 0x1dec42d83930df6 0x219c3fe813503ce 0x19ac43580050006 0x21bc30e836f0c2e))) (q (q (w 0xe33188730cd2 0x1627f81f70a95 0x215c28c847d10c9 0x216a003c4df09ce) (w 0x25f418380070272 0x218c2a88571047e 0x237c326875d0b66 0x1bec37e88f311ba)) (q (w 0x1f141a281eb070a 0x187400187e1000a 0x21bc435861706de 0x198c334866b10e6) (w 0x20ec1538a730f4a 0x11442eb40038e22 0x2ae43f0400785a6 0x6fe55b885b0ef6)))) (q (q (q (w 0x29ba116c29b0b5d 0x25945468853075a 0x209c4e788690aa2 0x21ac18987a50622) (w 0x198c43987111076 0x9b633480030cd6 0x24a4153c4c310ad 0x29e41e688530ffe)) (q (w 0x15444388a1107a6 0x1e941888827139e 0x1c4441d886b0626 0x19a4136885b0cd6) (w 0xaa6001866310e6 0x1374153c4ed054d 0x29e442984830552 0x21c450883d3079a))) (q (q (w 0x273c2a8826d10b6 0xc4c18887a5104e 0x21bc435883b037e 0x19a4335871110e6) (w 0xe10b80030cc6 0x215c241892909b9 0x1ffc26084c310b6 0x136a0dfc2a7042e)) (q (w 0x130442d426d8906 0x1e920dfc1bf04da 0x6fe42981bf14e6 0x259453483df1421) (w 0x198c4398317139e 0x11a44358a730f4a 0x93c0018869037e 0x8fc2bb41bf8c66)))))) (q (q (q (q (q (w 0x1c4c365825b04db 0x15fc168806d07ba 0x10c443588530f16 0x1164229845b086a) (w 0xe3c1c881bf14f2 0x25e20dfc003088e 0x1ce412d823f0dba 0xf74389870d0d96)) (q (w 0x1e2c2bf82d100da 0x116c218886b10a6 0xe4453c845908a6 0xa9e3198447071e) (w 0x17f4300854509b9 0xc1538217037e 0x6fc334886e837f 0x1f841bb8a70837f))) (q (q (w 0x186428f852110e6 0x2adc219885b14f2 0x20ea0dfc003037e 0x6fc41387110622) (w 0x218c2bc876a837f 0x298c30e82d314ae 0x19a42a0887310de 0x214c435878b0cc6)) (q (w 0x103c232841308ce 0xe00181bf08be 0xbd20dfc2cf0bad 0x121418d4217867e) (w 0x28443948572854f 0xb462a882a9879a 0xfaa001c00310bd 0x1dc0b743778796)))) (q (q (q (w 0xe4624184b4871f 0x18042b28a810ac1 0x154411885648727 0xfc627c849c87df) (w 0x8da22cc3f90a79 0x6c38a4465852a 0x11a644780170022 0x12e425a83d71449)) (q (w 0x13fc05081ae898b 0x14f615985c68a3f 0x1a2e20684c707e5 0x2772353c039046d) (w 0x179c18546bd88ae 0xd4c31445e78bd6 0x6c398462984fa 0x1bde3da8011002e))) (q (q (w 0x5a386c0e91375 0x9f2388c45308be 0x445004725863e 0xbf417647299176) (w 0xd64345476b81da 0x18e417b8637004a 0x120c296468b85ea 0x1dde0a589268a5b)) (q (w 0x18043bdc4f7121d 0x50c42a822a8f17 0x1b4c36786790d6e 0xbd4142863e8f4b) (w 0xa1646f892d068e 0xd6e137827906b5 0x15ec4a789b50f7d 0x198c40c8821059e))))) (q (q (q (q (w 0x2034107820d0cd6 0x85a3dac3110fea 0xfa210bc20b041e 0x183410b47bf875e) (w 0x1f16334880c842f 0x68e06f81a301b5 0x20323f0c5510b09 0x185c3fec8210cc6)) (q (w 0x200c4ce862c8fff 0xb3c4a782d10dda 0x1ed440c88211022 0x83c106866b0cc6) (w 0x1e7418887f5102a 0x1bac32648158626 0x83430e894f06de 0x209e3e2881d041e))) (q (q (w 0x274a40ac8151019 0x1e1433d82610172 0x1a40f0880300ba 0x18b42b8856f00c2) (w 0x1f6c2d982571236 0x15444a18827059e 0x19ac40888211032 0x207410587b50cc6)) (q (w 0x267418887f50f8a 0xc34378877d0dda 0x2024189879d0272 0x83c10687ff102a) (w 0x82e3ad86c280d3 0xf62034c0691019 0x1d6e2b8820f8876 0x1a43fc892d042d)))) (q (q (q (w 0x9241e88572842f 0x1fe44b887fc8f0b 0x83410b86e900d2 0x83620983ec80d3) (w 0x85e210829d0b59 0x203403486691039 0x1b1616a86c480d3 0xef2153c149054d)) (q (w 0x163c303479d8836 0xcbe19780f302fe 0xe72108c3950421 0x108453d4395872a) (w 0x147e101851e873b 0x1d5239dc6190e75 0x15e43af47558c22 0x1ed60f38a328ebf))) (q (q (w 0x24ba39bc3fd0e6d 0x2c04947c58c12 0x9bc16f40918122 0x12044f8409385ba) (w 0xfa401b8a0c85bb 0x1d96074876485bf 0x1f6e3c689630f51 0x1d4a10bc2170369)) (q (w 0xacc5154395872a 0x1fe645889588feb 0x1ff60a781490e39 0x4be009800b025d) (w 0x181a3ffc1291409 0x280c1c148038caa 0xdbc30b82e31013 0xaec14c8724901b))))))))) (q (q (q (q (q (q (q (q (w 0x76448f81af0362 0x149c0a884c48533 0x1aaa15dc019001a 0x15642ab84090b2e) (w 0xf343a1440980d2 0x1d0e0fe81d68e4b 0x1a428785130d55 0x1dbc38283829023)) (q (w 0x119c22d8010902b 0x19be034866e9033 0xd62004c0690011 0x1a433a435980d2) (w 0x19e603486788ceb 0x1b52369c0690da5 0x1a436746d580d2 0x19ce03486728d9f))) (q (q (w 0xd32355c0690d55 0x1a43b9434d80d2 0x1a2e034868a8ee7 0x2aaa034c0690f49) (w 0x17c44cf47a586e6 0x19e435f82448be3 0x207608289808d7f 0x20863be87050709)) (q (w 0x209e14b828b0bc9 0x214e11586790d71 0x6c00880170e65 0x88c17c48579152) (w 0x1edc0ad87a890bf 0x20b4261882a82b7 0xa7414d81b490c7 0x219e10a898e90cb)))) (q (q (q (w 0x21a607a84d9030d 0x13ae368872d09d5 0xbd417b802510a5 0x9241eb85728da3) (w 0x1074209854a8e5b 0x184c19e8a7e90a7 0xebc08f84a490d7 0x186409c830a90e7)) (q (w 0x19ec2bb488f85c6 0x249e02983d8921f 0x15ba494c22304b9 0x162c497c57100ba) (w 0x166c35549598b1a 0x1b9e373855692c7 0x255e12e895705e9 0x25e6308822305c6))) (q (q (w 0x15824c4c21b0ac5 0x9d4353c5630d4e 0x19ea13ac58d0b12 0xa1c2ab498f80b2) (w 0x24341c142878506 0x243604283ea8aaf 0x2392004c0090289 0x1b543a3414580ba)) (q (w 0x16342c485628e8f 0x15c44ac867a8b13 0x9ee2c6827b0b16 0x22a2472c93d111d) (w 0x8fc4b8493d8cd2 0x1bc42c6858b0ae2 0x162c51e49598ede 0xc4413d499f8b1a))))) (q (q (q (q (w 0xcfc4ac875c84f7 0x230c30e827b1096 0x22ec49e88bf133e 0x15c2425c8a90cd6) (w 0x162413d827504be 0x16342c5884b1162 0x165c2ca86aa84eb 0x1626199838284f7)) (q (w 0x162e111861105e9 0x223a2c6c8150eb9 0xb2412e459586c6 0x144c38c421f843e) (w 0x90c33a45978a1e 0xb3c1c1484b8d9e 0x1dcc2db86ce9153 0xd0c16583829163))) (q (q (w 0x91433986ba9177 0xdc41b486d2917f 0x230e08789a686e3 0xc1a49ec125135d) (w 0xd943674959847e 0xe0c128896e933f 0x26be121867884a3 0x19d24ddc23d04d1)) (q (w 0x109c2eb49cf8216 0x13fc0da44278856 0x274e31086368baf 0x1ad24eec5b70ca1) (w 0x1ad611182e3043a 0x1c624f8c0b500bd 0x1ef2500c4e509c2 0xc42324a0383f6)))) (q (q (q (w 0x39e09e80e688cb 0x8da09ec13d0f8d 0x64c1c245a78b4e 0x9d413e4197832e) (w 0x1d1613a874484fb 0xd4a3e3c27512d1 0x9d41a7435384ea 0x259613a8964869f)) (q (w 0x4248ac2751229 0x9d400b401184ea 0x6e13a801a802f 0x27d24b4c27513ed) (w 0x9d451f49f584ea 0xf3e13a83ce93ef 0xb42154c2750551 0x9d438842d184ea))) (q (q (w 0x18a613a86288e23 0xa6240cc2751031 0x9d4433429984ea 0x219e008873484eb) (w 0x1b4a502c2cf0bb1 0x6c38d4a2586d6 0x114c3888011145b 0x114c42c4a3388be)) (q (w 0x13bc37b4a3f88be 0x6c00b886694bf 0x8bc2d1856290cf 0xdee1bd827c8b47) (w 0xbd2531c33f0c7d 0x5c5164a698bee 0x9fc1c14a2d8022 0x1b4a13fc2f50da2)))))) (q (q (q (q (q (w 0x1f02368c3350676 0x29a431c4a6f868a 0x24cc50187ce94e3 0x15762c9855c9407) (w 0x71c1a982d501ad 0x71e04d81af036a 0xd4e08781190e65 0x4400d80170039)) (q (w 0xa660bd829894e7 0xbd21f3c41307cd 0x1e0253cc33b044e 0x1cd253dc201040a) (w 0x51c14c4a7f81d2 0x2a062db864c8533 0x8f214cc0190531 0x9a442e80e1052a))) (q (q (w 0x2a362ef826890bb 0x2176043846b10b9 0x15ca555c5b70ba1 0xcb42b8475b8eb6) (w 0x2ae62f1866c956f 0x77255ec5c10ae1 0x290a55fc2b7056a 0x1cc4304a438306)) (q (w 0xb7e1e882de80e7 0x1fb2430c993137d 0x16ba4c9c6d9028e 0x2b062b285630832) (w 0x19323a8c7050ea1 0xdbc1248a4f949e 0x1da2561c8af0e66 0xb5c03946f58dea)))) (q (q (q (w 0x1da62cc896280e7 0x6a4b1c1470e69 0x2592562c4ef09fe 0xc441b04ac78776) (w 0x93c253848b1222 0x2b2e0b881c09593 0x2af613e82751579 0x2692555c2c71555)) (q (w 0x1dbc32683830b9a 0x24b437288f30dfa 0x9fa566c2f70db6 0x295213fc7050dca) (w 0x8fc54a4acf8436 0x52c0a3871c952b 0x25264a4897695a3 0x1df2569c2910b5d))) (q (q (w 0x1384355427f84fe 0xb8c39d4ad589ca 0x2b6633188c895af 0xe0a56dc6630f75) (w 0xd9451246858d0a 0x2b7608487d8944b 0x2926079817b1491 0xca235ac2210d69)) (q (w 0x2b7e2e2843f0886 0xaf415f853b0db9 0x14ee56f85c70572 0x1b72107c20f1421) (w 0x5ec4694ae18572 0x2b962df857495c7 0x158401886430369 0xc61d881190aca))))) (q (q (q (q (w 0x169e2b085a70ac9 0x2b9e1d882350ac9 0xfba574c0590ae5 0x2adc2b943ef8762) (w 0x4400b870a95d7 0xf2c572470b8036 0xb7e03c82de95cb 0x16f62de85bf10b1)) (q (w 0xdea4a8c5bf12a1 0xa740d6437986f2 0x36415882da86f7 0x26d44b742b181c2) (w 0x2bb61b5824112ea 0x2bbe054827306f9 0x2bc621a84310add 0x159235ac6b505e9))) (q (q (w 0xe22579c02d0056 0x1bec12b80b10192 0x1bb446e899d0556 0x1a342db824112e2) (w 0xb3c33c86750da2 0xb1c36840b186de 0x118c05084228193 0x1a362d283a90a0e)) (q (w 0x15924ccc1191331 0x2041d8816f006a 0x3d426c848895eb 0x24b42f882f681eb) (w 0xe0c37d86fd11e6 0xdbc2ab82f68913 0xcc40044d985c6 0x4f630c813c9003)))) (q (q (q (w 0x262a40bc617102d 0xb9c073498b8c1a 0x29e63088a7881cf 0x26922aec6090ab9) (w 0x183453149a58c1a 0x26fe30489be94c7 0xa12521c0131485 0x170c56f42858c1a)) (q (w 0x1da62c0876895bf 0x207213dc58104f5 0x80c42e481d8c26 0x71e00781c690bb) (w 0x1a2152c2a50811 0x183434540698c32 0x39e23d80e68813 0xa62039c1f500e5))) (q (q (w 0x7d40e34299821e 0x11ee1cc8a10838f 0x1b7450880590a75 0x1a2e2a883cb0d7a) (w 0x2d436e805903ad 0x5fc0c083ff07a2 0x1a2c42b862709ea 0x19a4407868d03ea)) (q (w 0x19a431989048d17 0x17cc31182a48d1b 0x194431883350b6a 0x9042bd82cf0912) (w 0x205c4b888ab0952 0x2374479873d0cce 0xb8c17c86db0dc2 0x88c309800306de))))))) (q (q (q (q (q (q (w 0x12b41a98a8a8be7 0x15bc1e183d107c2 0x1c9c30a86510b66 0x2a2e378877d0dde) (w 0x6ca524c17f1491 0x86c26f899b11b2 0x143417c84930d16 0x1ba4545892d0e42)) (q (w 0x184c3248477094e 0x1544018866705c6 0x14ec2b84721873e 0x205c4b88131047e) (w 0x262229dc5510c92 0x24b452482f90c82 0x169c29d86e90e42 0x122c3f58a030062))) (q (q (w 0x1544171836f094e 0x136419e87cf0666 0x20c433388ab059e 0x15ba390c8450c26) (w 0x1bc41e1877d13f6 0x14544778681095a 0x11dc2a887210282 0x22941b788450c2a)) (q (w 0x21ec42287af0be6 0x19a425f84bd1062 0x19a43d745f38d1a 0xc4c390c4bf0d1b) (w 0xc5439045f38be6 0xfaa2f9c5f30e43 0x114c008498980ee 0x170c35e499b88be)))) (q (q (q (w 0x1d1c2dd45398a72 0x1af60bf81d88b77 0x1d1e1e8824b0db9 0x169a4fdc4bf0f5d) (w 0x129c2a8853b1516 0x1b0a524c84506de 0x2bb412e86d10eae 0x292445282230af6)) (q (w 0x19e40b780610102 0x5040a187eb1406 0x229c00181310952 0xb3c3e78615108a) (w 0x95a361c8ab1062 0x1a2c121879100c6 0x145428987eb0162 0xc42d38a8b0a1a))) (q (q (w 0x229c00184a70aa2 0x784376899d0666 0x211446e86fb0712 0x20c416788af06de) (w 0x26bc36840319156 0x2292031caed12ea 0xbc44ce80630062 0x1b0c40b880d0dda)) (q (w 0x229c00180f9059e 0x22bc30a88451062 0x42c33388ab0f9e 0xc4c422810901fe) (w 0x27ec2f984770922 0xc425e887a8063 0x18e20d81b48063 0x28f2058c07b02dd))))) (q (q (q (q (w 0xc2085c5510b86 0x2142018c6331206 0x19a4018425795ba 0x1bc440b40318e42) (w 0x6c008838c85e3 0x52c4b14491802e 0x1a2e33488a48be7 0x22aa361c6691111)) (q (w 0x19a443d47218cd2 0x190c01a8a588eaf 0x25742b085a7052e 0x116c2a54297875a) (w 0x240e08a89b68b4f 0x268c4b1c0350949 0x3241c449758772 0x6d2064c371070a))) (q (q (w 0x25724d7c09b024a 0xabc13e495d8aa2 0x14f413789ba936f 0x27ee16583709377) (w 0x268a03ec07d038d 0x1b4a0e3c5510462 0xe2a19bc3370682 0x1b424fdc38513f6)) (q (w 0x32606489fb04d6 0x29261d6846b07d9 0x16b252cc1150e69 0x9f4314817d06ce) (w 0x269a16bc2d705aa 0x2adc36e4367822a 0x9a416a82d70aa2 0x1ccc124826905b2)))) (q (q (q (w 0xccc10d89af06ce 0x141440782f705f2 0xdb40f388e485ab 0x15441f78ac285af) (w 0x240c2f486110d16 0x1e443e7808705aa 0xb8c0f081ef03d6 0x1a2a314c6690cbe)) (q (w 0x17a43088ac30aa2 0x240c0fa82d5135e 0xb4c3e787910a0a 0xe24199833d00c2) (w 0x186431488e502ce 0x1b0c333872105c6 0x1a84374892d06de 0x1df446e86fb0dde))) (q (q (w 0x19a445788170de2 0xb5609c80310cbe 0x10b4065868f0165 0x32432882a3007e) (w 0x14540e281670712 0x1df416a87eb03ce 0x1bc435086af0df6 0x205c1b786ef11ba)) (q (w 0x1c8433488af114e 0x1864333865f0eae 0x211201fc4c10272 0xfe01f80b38cd2) (w 0xc5a064c61110bd 0x120424e403f807e 0xfe01f868c8197 0x7162fe861b149d)))))) (q (q (q (q (q (w 0x100400b801b072d 0x128a151c3b90766 0x444fa801b0736 0x1a216ac401002e) (w 0x21f2216c223043a 0x128e45988810af6 0x120423f84010731 0xf2c1e883af074e)) (q (w 0x18a61f583ed093e 0x15cc4d682150735 0xb41f086010902 0x18a6314849f094a) (w 0xf7c2b982490e65 0x18a43008317075e 0x1414481891d094a 0x130433487cf10f6))) (q (q (w 0x3e401881010d86 0x10b201fc0b3007e 0x362216c00305c6 0xef4345c033005a) (w 0x19bc34a810c8d1f 0x9044b746958006 0xfc346437586ea 0x26ac220854a807f)) (q (w 0xcc1dc881905aa 0x127c23f84a5076a 0xb3c169878685ab 0x1c844eb88348e43) (w 0x44408f87328eaf 0x206605a80d88f0f 0x217e2078435002d 0x5ba42ac14310a9)))) (q (q (q (w 0x2a436e807100b2 0x215c432821707aa 0xcc20d8a870e66 0x240c2528aa50bfe) (w 0x14140d881b51542 0xccc19e87cf023a 0x14ec45242178cce 0x1fac46e892d0b16)) (q (w 0xe0c0a086fb0dfa 0x85c171836f101a 0xc5441882cf094e 0x1a29dc6671156) (w 0x15c443d85b30afe 0x162c4528551052e 0x8fc0fc833d0f22 0x23bc4b887eb1406))) (q (q (w 0x1c0446e892d06aa 0xdbc1c486fb0dfa 0xb3c29d81e105c6 0x22bc45583151062) (w 0xfc3338669108a 0xa5e2ab858a800f 0x1e01880070d85 0x127a29dc2e30b15)) (q (w 0x11fc24e455788fe 0x26ae23f8606923b 0x30e061852903bd 0x26be278850110ad) (w 0x171412583d50aed 0x2a2e074812a949f 0x9723a4c749111d 0xe6a55bc9d70fb6))))) (q (q (q (q (w 0x30422244018802 0x2b7614682da9587 0xe2c1c282cb1449 0x244c51381b495ef) (w 0xd04164838a9227 0x289e1c9849c8683 0x2bda1bbc45706ed 0x1c72368c6d70da2)) (q (w 0x103c2b04af7816a 0xe6a237c46f0826 0x19e419b4af98022 0x47e08f8392866f) (w 0x265257dc139102d 0x4843dd499588fe 0x14540a088d48243 0x115423080108283))) (q (q (w 0x1e1c558873288c3 0x2bf63018a108f0f 0x1e1257fc2870699 0x157c18247858c02) (w 0x2c060a086fa8abf 0x85c0f08a030712 0xb8c1b78297067a 0x22bc4528313108a)) (q (w 0x199c45582cf0cbe 0x85e43d89391062 0x85a49cc36f1071 0xcd417a42178cd2) (w 0x1afc35d82290ce6 0x50c53c8611048a 0x1b944b7813d0616 0x17420a1c2e30de2)))) (q (q (q (w 0x11f42594245859e 0x29e62df89de8d77 0x18da581c3ad14ad 0x17ac582c2e50ed2) (w 0x15442b8823f0612 0x145c28885b3108e 0x185c3268a810eba 0x2144426861d153e)) (q (w 0x21141b686630cd6 0x1bf446e88f311be 0x2c1e1a288cd0df6 0xc1c33d8131157d) (w 0x15bc2b8823f00ba 0x14342d988470aa2 0x237c54f864d0eba 0x1bec37e88dd11e6))) (q (q (w 0xdbc30b82cf0706 0x7ec428884d0c3a 0x1f7c42286630cd6 0x213c4128345160e) (w 0xc4c18a80030f86 0x212e120884a957f 0x96c2e585cf085d 0x104022804b0a36)) (q (w 0x19cc3b486750e5e 0x172c155404b8d9e 0x24020804504b6 0x25c418386190096) (w 0x644349884b0612 0xc4d2863909c6 0x237c37d88dd0e02 0x88410e86ff12ce)))))))) (q (q (q (q (q (q (q (w 0x183417b80fd05ea 0xe0c37e892d05c6 0x212c4b74009859e 0x24020c5ed0c42) (w 0x1bec46e800301fa 0xbd4110821d05ee 0x1bf449682e30c1a 0x2692004c2cf0706)) (q (w 0x1f642b1861d0b22 0x1f3c3e886630aa2 0xbd42c3821b0012 0x24b417182970c1a) (w 0xb3c1c186fd11be 0xafc4e640098eb2 0x16cc1968651057a 0x4c411f86dd0ae2))) (q (q (w 0x7ec464881712e2 0x22b43f885510cc6 0x17240ae8009116a 0x237447982e3052e) (w 0x1d6416783830df6 0x16cc3294009957e 0x8fc18785710a1a 0x232440b89710262)) (q (w 0x21ac0f286631126 0x1f5c45688a10aa2 0x1bf449682e3116a 0xe0c37d88dd11de) (w 0x145c20440458eb2 0x205c54f813f0276 0x1b3a025c2e30c3a 0x1a4c215884b0556)))) (q (q (q (w 0x88433a821d0812 0x6ec171860d05ea 0x4ec020813f037a 0x183417a821d0442) (w 0x1a520ddc8dd05c6 0x19d438c8a0109c6 0x1a4c36941bd8006 0x1f62057c0af0372)) (q (w 0x70a0dcc7cf0cc6 0x6ec0de80af0322 0x1044d286390b32 0xc09f813b0cf2) (w 0x1bec46e86ad0e02 0x88410e82f711be 0x24b4171860d05ea 0x79416783830dfa))) (q (q (w 0x212c0ba86cc815f 0x2bc07e83070082 0x874110804b0372 0x183417a82f70b0e) (w 0x24b446f8009008a 0x1bec37e88dd11e6 0xc1678383052e 0x2afc171875902ba)) (q (w 0x1f3c33587d48013 0x11633588c48083 0x874425404b915a 0x1bec4bf89530d26) (w 0xb8c0c881970326 0x1ad2057c10701fa 0x90c37886e5063a 0x27cc4a5876f031a))))) (q (q (q (q (w 0xb8c07e80af12ee 0x1aaa057c61d0c1a 0x10ac206818f0d26 0x19344bb89a5098e) (w 0xb24479876f153e 0x136436d86e50586 0x185c057898105ee 0x22e446380af8c3a)) (q (w 0x183417186630cd6 0x198405788ae8277 0x183409d88a71156 0xc00480410096) (w 0x2655f82e30eb2 0x2b32020c5cd1349 0x185c30e860d05c6 0x20cc567897e815f))) (q (q (w 0x26943ae81930b22 0x4ee30e860d12ee 0x25c454080490d7d 0x1d8c37888f3102e) (w 0x3f4083813b0ede 0x20d430e8617015e 0x20c4331866b1072 0xc00488370f82)) (q (w 0x2afc1718759062a 0x24e433188308013 0x1b9421682f48277 0x18fa09fc2e30de2) (w 0x1bf42cd83410326 0xbd433c892d144a 0x1864171842d10aa 0x3f4083813f0ede)))) (q (q (q (w 0x5d61b583650c1a 0x1aac2bf844907b9 0x166443d8065078a 0xe7c1d686790c3e) (w 0x1d3c51286390c7e 0xe2c10d821d0326 0x237449686fb05ea 0x1c4c3b781750dd2)) (q (w 0x222453a8897027e 0x3e408480fd020e 0xd941b582e30006 0x18341b687eb114e) (w 0x19653288a5059e 0x158c2b2841910ad 0x12e40ee8601087a 0x14dc0a688f10722))) (q (q (w 0x86c10e8069112e 0x229445382e30006 0x215c03d809c80d3 0x1ccc13982db08de) (w 0x2e402b843d0552 0x774300848510d2 0x23c41c884b903b2 0x2763318537029a)) (q (w 0x166c14481950c7d 0xc0348679144a 0x229c1b2836b06c6 0x1b84532836d0fd6) (w 0x1b943b786db11ba 0x24b437e838b03c2 0x1834171806505ee 0x2541444069859e)))))) (q (q (q (q (q (w 0xa8c51340958b36 0x52c05a81dd0a62 0x1aac44484250f0e 0x137c27484e309ce) (w 0x21ea083c8a70006 0x124c2bf88891606 0x66c010802304ba 0x18fc2fa81790b22)) (q (w 0x289435481070c72 0x1a400f8221012a 0x229c1b2836b06c6 0x2994452836d0fd6) (w 0x1c8c34186e1133a 0x784372876f0dc6 0x1bf41c581ed0f22 0xb8c03282f7125a))) (q (q (w 0x8e33182cf0c1a 0x251c034c14b03b1 0x295c51e85630cb2 0x63c31f85910aa2) (w 0x8c07180e702e2 0x27444b861910aa 0xe2c0f081ed0f22 0x1b9446e86fd0ede)) (q (w 0xbdc36d86e3125a 0xb3c53288a500ca 0x22b43f588ab0c1a 0x1d6418986610cc6) (w 0xdb41b18abf05c6 0x2409d836f0372 0x14840344023862a 0x22541dc82a30e3a)))) (q (q (q (w 0x1c8c0cd849302e2 0x3f404b876d0d06 0x7ec30680e30002 0x15fc4424001873e) (w 0x88401083ad04ba 0x66c2498097112a 0x1b843418723133a 0xe7c30682f70eda)) (q (w 0x11fc276849e8043 0x3e408488950546 0x1fcc00081790042 0x13b42a540018bea) (w 0xa8c23880218a42 0x19fc44a83ad0766 0x295c00080c703da 0x18e430f8769084a))) (q (q (w 0x7ec30682e30006 0x299445b82cf0fe6 0x231c2cc859b0b22 0x44457b81dc8003) (w 0x152c24f847102d2 0xee4151852108fe 0x1960fd83ad0766 0x1942b086010939)) (q (w 0x139c3b48895084a 0x231c00184df09c6 0x180452540698b22 0x86c0ba85631146) (w 0x1bc437282f505ee 0x1aa403480010ede 0x16442cd8a250d12 0xdac1b182e30006))))) (q (q (q (q (w 0xdb43f988c106ca 0x231c53288b70c1a 0x149c187400186de 0x22540ba88a3029a) (w 0x1bc4372886b05ee 0x1fcc46082e30006 0x1a6306836d06de 0x1aac3a7842500c9)) (q (w 0xbdc10d821d01f2 0x1834460800305ea 0x129408f849c812b 0x19429485a6812f) (w 0xe2c0f68797012e 0x225404a892d0dfa 0x137c27484e309ce 0x4034876f0c7e))) (q (q (w 0x231c1678a65116e 0x1fcc335860d03f6 0x4ec01188af1192 0xdb41b583650372) (w 0xb8c004836306de 0x2afc3ac8313062a 0x14a453e854a8003 0x11c407586f88013)) (q (w 0x152c0ec81dd093e 0x24151852108fe 0x261dc83b3075a 0x1742011c1091301) (w 0x15ba032c5930af6 0x18f2034c5710cfa 0x42427382f7120e 0x14aa04ac3490c1a)))) (q (q (q (w 0x1d442ea40978c2e 0x31e15e837c813b 0x1e0a073c8cb0fe5 0x12ca083c1ef03ce) (w 0x11a208fc5230792 0x15da09dc89d0062 0x18fa09fc4b30c02 0x26520b8c63b0bd2)) (q (w 0x24642f3417589e6 0x6361b78955070a 0x20fa0c7ca251011 0x12720c8c789010a) (w 0x1aaa0c9c2a309ee 0x176412c84050506 0xe6c2594195859e 0x18742c6419b8732))) (q (q (w 0x256c12e41b986de 0x26c20ddc2cd00da 0xb8c3a441c383de 0x85410c857283cb) (w 0x5bc4d68734843b 0x1d8427d811d1512 0x88624086010666 0x204a12cc3a90b5d)) (q (w 0x9c43198a651582 0x9c640d82190426 0x12407280250d7d 0xa26335880e8507) (w 0x2baa155c33f0705 0x9dc10c82150cbe 0xc542a78271103e 0x1e7c18987350512))))))) (q (q (q (q (q (q (w 0x3e00a800f0032 0x6e2138c4670a95 0x84c2b14289859e 0x13fc55442138432) (w 0xc261b689808593 0x75a07fc0ff139d 0xc7625c80c5087a 0x12921a0c4df137d)) (q (w 0x13ec09543c589f6 0x10b6331832c880b 0x15ca217c6dd0ae2 0x8542e48571085a) (w 0x85640782770432 0x9de16981ef0715 0x2682216c4fb1051 0x53449a444988d6))) (q (q (w 0x146e10a819a88df 0x1bc440b83130e69 0x12dc0988a9f0efa 0x1c743ee81e70dee) (w 0x146c28685250a4e 0xe641ff86690e36 0x8541cd83f707f6 0xfdc1fd83ff10ae)) (q (w 0x1494259452b842a 0x215c10a839b0732 0x8541fb83ff07f6 0x16364b287f88aef) (w 0x16cc136459b94ca 0x12cc293885684db 0xffc25b815d02aa 0xe6c1fb83fb0732)))) (q (q (q (w 0xc542a745a7842a 0x235437d8389059e 0xe6c1cc84b70262 0x1bdc2bb871d0a56) (w 0xffc1fd83f70b4e 0x146e28d850d042a 0x146c1b987e3096d 0x15dc38e85a70dee)) (q (w 0xfdc1fd839907fe 0x146e25382150736 0x15cc2b782b90b8d 0xe641c685c90a57) (w 0x15de324821507f6 0xffc1c685c90b35 0x8541fb83fb072e 0x13ec24e459b8c66))) (q (q (w 0x1c6c1f8813a8b4f 0x146c1cd83970b36 0x8541ff83f707f6 0xffc1fb83fb10ae) (w 0x89c534413b842a 0x89e308898b068e 0x8541cd83970939 0xfa40438472868f)) (q (w 0x224202459b87ca 0xd1c1f4859b0942 0xe6c1cc83970b92 0xfdc1fd83ff0e16) (w 0x4ec2a782ef042a 0x22425f8730868f 0x153c1a3871507d2 0x22741cc83970276))))) (q (q (q (q (w 0xfec1ff870b0a36 0x1cd2044c21507ee 0xe3423d80890622 0xe345084089842a) (w 0x4ee10a83110732 0x21942b382931275 0x146c25e889c868f 0x8541ff83f707f6)) (q (w 0xc5437b44058112 0xfec28d889d0982 0x22410a83ff07ee 0xd24257858c88f7) (w 0x169c1f8801d0e36 0xe6c1cb838d0b92 0x8541ff83f707f6 0x101438a813b0e6a))) (q (q (w 0xfec42b847b0a9e 0xfc610a83ff07ee 0x136a202c52309b5 0x7a4126447b8a3a) (w 0x9360f3824c89b7 0x1b4a2a7c62b1355 0x18da2b3c37113ba 0xd2e36a87690696)) (q (w 0x1636394801107e1 0x5c22cdc0751031 0x21622e7c6fd11be 0x175627684f70796) (w 0x17660b889010f4d 0x28722f4c34503d6 0x19ac46345ed8796 0x24b446f8a708beb)))) (q (q (q (w 0x116c23388588c43 0x18ee18988508c57 0x2ad231ec31110a1 0x27940bf82a30c56) (w 0x49c25281b50362 0x1f643f9879709f6 0x7840f581e703de 0x19d62f487d88c7f)) (q (w 0x28fa33cc4df09f6 0x19e424f862908fe 0x17541f246798b26 0x22dc55783ad0a8a) (w 0x232433588c70cf2 0x20e43dd83030cd2 0x2364315854a8bab 0x240bf81c9052a))) (q (q (w 0x6c40da84a51226 0x1fcc3ec81f709f6 0x1e9c1b1836d068a 0x9744ce87010712) (w 0x19ac46382cf0afe 0x1bc18186691192 0x22bc31f85d5110a 0x1eec31e883905fe)) (q (w 0x86c41188510c76 0xcfc4ab45d5912a 0x2324167857f0c1a 0x18ee3358669118e) (w 0x129455780390475 0xeb41c98a5c8c7b 0x8ee31e80350476 0xe4a31ec03912c5)))))) (q (q (q (q (w 0x10dc06b4393875a 0x19e62d085608c7f 0x2bda1c9c3931505 0x7e40b780d70222) (w 0x19f6297839083f3 0x19fe306833f12fd 0x22ba349ca651191 0x7e43cb46958cd2)) (q (w 0xa5431d806100da 0x221411b8ad10516 0xbbc10d823b0c7a 0x7e617188af1072) (w 0x7e427d86950001 0x237439d87f3115e 0x183419f896b0db6 0x86c17186951192))) (q (q (w 0x8ee16782aa83f3 0xdb437e866b118e 0x292c4b587f3125a 0x228c306833f08fa) (w 0x22bc34a81f91192 0x7e610d88391386 0x454571428b862a 0x245231dc0730e3a)) (q (w 0x1d6c362805b08ce 0xf6c2a886dd085e 0x74c354c4a7115e 0x268406f854b1146) (w 0x22bc524888509f6 0x76c2ca88a28d6b 0x45438e80b508f6 0x18ac23f817f093e)))) (q (w 0x99c13286b50a82 0x25ac36d88dd04be 0x18ec306833f047a 0x19ac334863d1192) (w 0x22bc3ec879709f6 0x86c0f081eb03de 0x59585de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16912711833),(1,67),(2,8302034746649542385821),(3,139654956744791),(4,326709125959567186963181674737730659278998),(7,1335320),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,8302021238599640678559),(17,287227781075541544904599797789),(24,16979255381),(31,139100301754455),(32,114852565098909483380678705),(34,138553565610096),(37,16912449648),(49,66498484131187316948705428),(50,111225787599531549271654441),(51,89464348029139843910148101),(52,130857051734184),(57,6383334645262242160775),(62,5131994374424140835061297017135237),(68,657599221734449224),(72,900812294652559497),(73,131953274978448),(74,37783433354946639397535773),(75,1396185707030241305),(76,370271745889421828350556932640439307141124),(78,11843318662559812943920),(81,13356032126),(87,38388006967723750465118228),(88,5903647236803349586053),(89,16980017204),(97,68009715161149553970987158),(98,549707643026093256057979797638),(99,139654017310906),(100,11363649242107862130708),(101,120960574849171),(102,72845418376549429549342860),(115,11807060208349339942944),(121,12081062043),(122,117661972979867),(127,14647097636781151133702),(129,10330559503190271901704),(131,86871082541081),(133,17114636495),(141,689132662241525788),(143,1013428127752904905),(144,9371617095063800545304),(151,954862087519248519),(157,815231805896556657),(158,170430141284371),(159,1071978771534889126),(160,227057674674207),(161,71946858858665619433505211067887108136),(162,118211594215559),(171,117658348617879),(173,8855337958878606925848),(176,11437260569769754697737),(184,1711436585126035516),(186,1148538315798208669),(187,14020088513050675388461),(188,1270082716897075218),(192,9224371956933029240979),(198,4686035995257209094166),(199,1000291218965245880774225657878),(200,6641516992599805034512),(201,69219305189672520399831245),(202,2256054939973788870689774367182248334240479095478701858854),(203,1441203012210237461),(205,8191322731717166416004),(209,62870636581021727692275848),(220,4686036006804832878640),(221,257513593355233567821487407121),(222,20771337599837721755763337266649415684),(223,13577312605488242360361),(225,1441184868859060241),(226,14094442967088556326974),(227,125908376952965),(242,35062058781549237331238932),(252,9371905348535132864565),(261,89767022237457257977364516),(262,1067465825119142024),(263,8818561598410118725766),(264,26643038307),(265,15839568035),(266,1335409),(267,9335079439123485098071),(270,1622179),(271,10920940921525658525704),(272,37388858057161440875180245457006207028),(275,114859316620751259287593005),(277,10773348923201055662084),(278,1135039063399170237),(283,810742502202318980),(284,1026915284316102788),(285,11806479219254102499369),(286,1026919682631049348),(290,13577312605488510992425),(294,4686035992507624710169),(296,792375321247374367257736323109),(299,9371756723147742289941),(300,76171182140356037849948332),(304,11879637126),(310,124258102403111),(312,8302034753246612160657),(314,102266125492391),(315,1441214007192264721),(317,279807395833728110513388732462),(318,102266259734690),(319,521331861957220994496963768412722857918470),(321,19948973304261590716178453),(322,15385147558008279416877),(323,107598678058756990325727277),(324,4686036006804832878633),(325,9371905346885060116533),(327,66800826099900788803485832),(331,30527664611779644701933609),(332,67103500276667713489936531),(337,1031444175731146949),(338,3969690555134157295794631275832246199942234148),(339,118210990121107),(340,124259243991208),(341,1441220604396478512),(344,594274089346039146732810502280),(349,123709487833235),(354,2576168112700828905866535981408297),(356,8302034745000006516893),(360,125908511432872),(362,4564086918821590725477637479866501),(363,391846156487090201),(366,1026937826452086931),(367,8412670171244819292295),(374,102266662445202),(376,238052790673430),(377,1387141674136010772),(387,170428463366166),(388,35061062616831361401741332),(391,122060220833942),(397,118211594494102),(398,549710363109187388973622886534),(404,76774980683611986398986382),(406,1144046262788087982),(407,628949710622483077491944824987),(408,75564874335441879278280861),(411,262463237855234218179547938820),(416,14020520860264573050981),(419,567044850418962585529831628948),(421,37363872916020383205422857533858124810202204454941),(422,307041168527758110209454997532),(423,851279847053607069),(425,1008892638462648454),(426,3481969),(428,1842008532686258180),(429,138551150149807),(430,138551150149788),(431,1135011021691650204),(432,963886880570671156),(435,66498779238544706425299091),(440,1819524075560099884),(442,11437553347727341248553),(443,113812943544456),(444,1148522919883980959),(445,71635791567149200395419796),(451,1724912746170286112),(454,124804368744580),(455,7416311777694326096007),(456,122060489285782),(457,69218862391235412944388228),(458,1022661787384861841762042921010),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,138554573168781),(466,11953940561512800755716),(477,954875284611965060),(478,1026932878649892996),(479,1026937276696404100),(480,1026937276964839556),(482,1013427027301343380),(483,1468220762757849094),(487,65894390187793823386845316),(492,963883583378350214),(499,8744680039376146169992),(503,125907571646597),(504,80273342496881),(505,15053020595190753755202),(507,923326993851793540),(509,932334193106534532),(511,986377388634980484),(512,65894242622850078675615876),(514,1013428127752904839),(516,34714098371530974360876913147404806476809793323014),(531,13577312602189103489072),(534,1013428127954018461),(535,8855468603955167477926),(548,68010194889099754821902481),(556,9371954918370355814558),(560,1085487370991116421),(562,98967322140813),(564,981901280825409620),(566,1085478024403624071),(567,1013428126947205273),(573,1013430327111729287),(580,314471832295522556093642702868),(584,124809201172684),(593,1080989268317118505),(599,4612194980714644938793),(605,999917328065151126),(610,999917325649100932),(613,1013428127752511638),(620,4685995445267907084308),(621,4686035992507624710161),(629,262471399174598936929398964252),(652,122060220833927),(653,968354193227153521),(655,8301958157414907936913),(661,1144046261915730118),(662,140202431144134),(665,140202162667727),(668,9408771833228944466065),(669,1387164214594281513),(670,1144046262788145329),(679,1148542164492001458),(683,120960977641620),(686,107599010140684363212816420),(687,71637304308265030409142420),(691,1000371008844342418965220769836),(693,89464347903039054343880729),(699,657599221734563953),(706,130857052070089),(707,1711506404651393084),(708,175934544527408),(709,11363649245956354228265),(710,8855419053362740609158),(711,1144052860663316666),(714,5152259452867463880083729178435609),(715,119688342092276803664707650),(717,62871558931741709610090631),(719,13429734148748914294828),(721,1085493419445690537),(723,1013427028241186973),(724,69219342024604524800704644),(725,1135039063399366860),(726,1080994217999302828),(727,1135039063399170220),(728,1135037413527748780),(732,277332120402534598015944507438),(733,38085258972469627871150124),(734,1085498916467212414),(739,1144046262788145326),(743,1445724207111176252),(746,1144005023517802548),(747,68009641365157813406564492),(748,37783101313557161385992224),(755,170432154550294),(756,37783101313557160110825497),(758,8412670175095660576969),(759,1720444882952806462),(760,1720444882952634419),(761,6641544022998964535348),(762,139653077254256),(765,130568490055422470280331314),(784,126035128903311657187844132),(788,990909029970157716),(789,9371959419221404950654),(790,89464679944432381115809817),(792,210015244730462),(798,120960574595205),(799,63174011819632395212128392),(805,14093884498194169970782),(808,1720444884026638398),(809,4685968442362444513312),(811,138555311251631),(814,2576175540341064627155385100779568),(818,9372026977614801977479),(823,1751936540138848260),(824,1396185706023608345),(825,1769972931565568044),(826,5152118314705556839173754439671833),(827,8855464086055177527368),(828,1085493419445952708),(829,95668787273862),(830,120410952949910),(831,4611965270744698748960),(832,1544804497485185046),(833,3514653),(834,34156139369251541321482288),(835,3137845),(836,3318029),(837,7674732831760427630725),(838,16979787800),(839,564563529583925776382690467982),(840,3481873),(841,76776087272057784441937961),(842,17047724158),(843,3318037),(844,990909029768831124),(846,3449113),(848,3514649),(849,3547417),(851,8707894651362471149736),(852,190087290009863194164250810475076983270799826177679433),(853,262470492037476332793191841836),(854,3383583),(855,3514655),(856,3547423),(858,190087290009894506622196862646253448909679372660703358),(859,3252517),(861,122060220833990),(862,67103463518288104782012566),(863,19948973304261589440970756),(865,16980279380),(867,123159665246233),(868,2695465),(869,3547433),(871,1783483730447679532),(872,53171412006152339592386521243465400352),(875,14942340130748496445506),(876,1026900988382969956),(878,15369552038),(879,1013428127752904902),(882,3547445),(883,2353026940507877404979661744947236),(885,3137847),(888,3547447),(889,126035018231867610875183154),(890,115154685855335948302827570),(891,981897982155882520),(898,3547457),(899,3318087),(902,8191075032088595030158),(903,3481929),(904,1013429776953188487),(907,10921215642752396894246),(909,1134987379439861884),(910,1143994578694602878),(911,1080944183911415920),(912,92368641335345),(913,3514709),(914,123709756727497),(915,3514711),(917,963850593599782998),(918,124259243729031),(921,123155101302916),(922,810728206269186100),(923,557135889458790364289495687303),(924,3416421),(926,3481957),(929,68010268423848631332905102),(930,4422080338314117699579800034803847),(931,125907571695751),(934,75566055071195379098968221),(936,3023169),(937,124826092412252981700476978),(938,107598382910851808959569961),(939,131952670801969),(940,138548934582325),(942,14020088513050473963580),(943,13577366650332836864017),(944,98966516506685),(946,118210788761747),(947,72239811764105944402854024),(948,309519165997544756919495245870),(949,12483715221),(950,15790975927630359339028),(952,8302039248048467902494),(953,1787965337627713540),(955,5866771764703707332743),(957,1013427028241260745),(962,116011966996615),(965,1022440824767094985),(966,900799093062967305),(974,1026930679424852100),(978,1441221703773708313),(979,1441214007192395808),(986,1288081172555046926),(991,959377234837176453),(994,940942028867007175288410374204),(995,76171182104325592368906373),(1005,900803498021822473),(1008,130857253396681),(1018,1144046262788169905),(1019,1396180759831846931),(1020,1026940575633997924),(1022,9371914347487110922366),(1023,7859209291242790887558),(1024,108313439338637),(1025,1148549311787319474),(1030,571990141582049302),(1032,2576128491667288936085707345477676),(1034,209461126332464),(1035,170432825565206),(1038,25691961333321128002977817),(1040,210560637960224),(1043,1085498366040055973),(1054,990909030104211589),(1061,262463237744544753136515039236),(1065,1067476821644779680),(1067,123159933731020),(1068,1144034165945630846),(1070,4624946523405423334011783657791633),(1071,1076480171736342663),(1072,63145550647122476797166260155119796292),(1073,954873083439939609),(1074,8744747577974843482260),(1075,981897982156111924),(1078,122060220833993),(1080,124259915194503),(1081,990909029500002437),(1082,999917328266420359),(1095,1396163717401845785),(1108,1441214007326769193),(1112,21103786620225479811911502521063104516),(1113,1080989261941514281),(1117,1441220607819104301),(1119,32038674249289998237229062),(1121,66497856775239681491280019),(1126,175925887229981),(1127,14093884498194169839678),(1128,1720444885033271327),(1129,6383316631413488566420),(1130,227057674731542),(1131,3023205),(1132,108313439240333),(1133,1387155418501259289),(1134,3383607),(1135,3416445),(1136,131401304367238),(1137,15973376166),(1138,3210012724991264817177),(1139,544759509646406076895413289100),(1140,14020097521898996146236),(1141,940910600596194861120471334972),(1142,12080840745),(1145,3383679),(1146,3137917),(1147,113812808843336),(1148,959382182840926341),(1149,959382182841196677),(1150,2576175539736601708340870654853168),(1151,93091568025196665124397081),(1152,3121473),(1153,139102516387987),(1154,15033417852),(1155,3121461),(1156,279249567726436374),(1157,124259243991206),(1158,936859236700463249),(1159,8781668101464861769862),(1160,10268082216),(1161,37887460537405815708595513796095877268),(1162,68009604521225754697244822),(1163,8412674679794329354372),(1164,2629943),(1165,571984643688284192),(1166,120960977641668),(1167,67101249760377172994998414),(1168,936859236566245509),(1169,120960709206164),(1170,968389382095757447),(1171,963883583378350217),(1172,89464348029142593159110664),(1173,112713432350856),(1174,3416373),(1175,15973761159),(1176,238052790648870),(1177,88521223381022),(1179,139648245415976),(1180,139649251532840),(1182,1031445275242373253),(1183,14056941434712359321620),(1184,1017935026519163058),(1185,1720444885033213983),(1186,959379434061930644),(1187,108312969494662),(1188,4686036008453630820412),(1189,38388006981251042021621798),(1190,9372081014208897974367),(1191,170432825540646),(1192,132506319446217),(1193,571990141380640800),(1196,170435509993494),(1198,125908377215140),(1199,1017933926403367090),(1200,1441221702968410143),(1202,9298240002969432588484),(1203,3449129),(1204,68916815457832183499653268),(1205,1387172460931489828),(1206,175930383663136),(1208,170432825565222),(1209,936859236566179973),(1210,1031448574247477381),(1211,14020097521899197399100),(1212,31435797822528365793714184),(1213,1387177412491911188),(1214,4686035995257209143328),(1215,35061136435334504106983456),(1216,35061136435334504106950676),(1217,37783433390988081404280864),(1218,4612235516959112167456),(1219,10920981455571303841800),(1220,936859236700463239),(1222,1441220603456757785),(1223,95668787273879),(1224,1148555359906676799),(1225,68914417101837637952241694),(1227,7379454324941129851014),(1228,66497856775238581711151237),(1229,1013429776953188485),(1230,3481897),(1231,1783483730783223852),(1233,1031448573777313925),(1234,1711436586065690677),(1235,66497856775239681491239059),(1236,123159530102809),(1238,15167725703),(1239,1139533865859850446),(1241,125909249663140),(1242,2548009),(1243,860289795288826018),(1244,1134993975838171159),(1245,345766766479607484551960406334024570699908),(1246,9371959420870940672028),(1247,14020088513050473963612),(1248,1135011022027194523),(1249,11275534389),(1250,8301994213702737592477),(1251,1144024264971296793),(1252,123159665344537),(1253,1144031961552592921),(1256,9372026932528314458153),(1257,14020088509751603200059),(1258,114362699284615),(1259,131951059410985),(1260,118211795820694),(1261,8855121781692070961176),(1263,15973785798),(1264,1135017067729715261),(1265,9298185943824139460677),(1266,125355601207437),(1267,76170591758968490734878868),(1268,4624854909797813294788254985568404),(1269,2271899778577775274351287710793772),(1270,15973638342),(1271,31434358922440823179313160),(1272,59847953106111429574983815),(1273,4686036008453496340512),(1274,8412697195593711812805),(1275,557137400726875964603970633879),(1276,1720444884832075838),(1277,122113314269304002955411488),(1278,118211594076295),(1279,118211594150023),(1281,88520953937948),(1282,13577312604388730732585),(1283,936861435924906117),(1284,112713431916677),(1285,936859236700397703),(1286,8412670171246765342852),(1287,154489907298326),(1288,124258102870150),(1289,72543814246074809807143048),(1290,1085478024403796104),(1291,1004416529847599240),(1292,72543814322636003472441480),(1293,114362699792517),(1294,8412670175095459225798),(1295,226503556464672),(1296,959382182505652371),(1297,1144052860663341242),(1300,963857187447447575),(1301,1144046262788169902),(1302,1135026966690889852),(1303,1396180759026589721),(1304,792726454156722311),(1305,9298172442926567202940),(1306,7674638256168252850309),(1307,170426852696089),(1308,130857051938942),(1309,15973761150),(1310,17114710242),(1311,9371959419221405409406),(1312,7859218307238809895077),(1313,68010157747890537482051728),(1314,76775645059155158327738504),(1315,14130768977492731273276),(1316,8449622212786611429512),(1318,1085493419445756077),(1319,124258706907271),(1320,15167512615),(1321,14094330355655180271655),(1322,15839568036),(1323,15839568068),(1324,64381941429492603098791988),(1325,118211460276420),(1326,1031445275242807497),(1327,68010231742057154660728856),(1328,137454323122354),(1329,1711436585126035509),(1330,563012082606710825),(1331,120960574963845),(1333,990909029500035205),(1334,140202900840649),(1335,756690507694317608),(1337,981897982155915292),(1339,4462669916623847844076646281920645),(1340,132506520772806),(1341,1013398437112283152),(1343,6641507992001781465140),(1344,115457101795695841719599151),(1345,1031441426750709908),(1346,118210990473352),(1347,9335178530960543547549),(1348,66497856775238581711192197),(1349,6641530511650326749316),(1350,8892407096758819389576),(1351,118211594543254),(1352,1139528917520195732),(1353,117112082899092),(1354,761198506106298407),(1355,4353710857561055690774),(1356,122060220784790),(1357,1441185968370745361),(1358,118211258949768),(1359,210015244755038),(1360,1139527817807241369),(1361,1139528917520195737),(1362,120410818699412),(1363,1441220604396281881),(1365,13577375657532561621039),(1366,175925887229977),(1368,120960574455955),(1369,15369535652),(1371,732933046185504256289761730596),(1372,1144052858851303601),(1373,936859236700594329),(1374,8892348559309915103394),(1375,138548935335988),(1377,71939277558301698171330695),(1378,1013431426018943123),(1379,623994323798635252136325742724),(1380,92914571714612),(1381,86443915016481287933517846),(1384,9371662145907978174590),(1385,1135039063399170225),(1386,2535563671855448907461402672087084),(1387,170430141210655),(1388,138553565626492),(1389,123705259704344),(1390,1080967826297438376),(1391,1076474121133744278),(1392,131407009071279),(1394,132505044328614),(1395,1031448572972146821),(1396,124258102730887),(1397,1144046261915467942),(1398,4353940563682241404969),(1399,76774316677394222095114372),(1400,15168315599),(1401,125909249106053),(1402,69219342006570333269835909),(1404,65894242622850079749456006),(1405,1396185709312122905),(1406,108863665012870),(1407,3969701444668399836492560084647791767146840092),(1408,176480139796511),(1409,129757741752521),(1410,517249969382001811664936694590546565816366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562335,get4 s1562335 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562335 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c74354847b1145 0x127c00480e91516 0x1514315847f093a 0x22bc0fe866b1046) (w 0x1c7420f80ca8013 0x1ad405a80ab1002 0x221400480df01c2 0x7f4335823d1492)) (q (w 0x60c26e4009915e 0x18ac30d871d08fe 0x1d7405a85450a82 0xa5445b80d701c2) (w 0x1e5c0fe8009045e 0xd8c37e876f04ee 0x25ac4bf892d0dca 0x97c133826505c6))) (q (q (w 0x1eec2ca82ef0436 0xcfc306866b118e 0x2645786691192 0x1b942c9876f14c5) (w 0x18f44b588b709be 0x183419f80090462 0x19ac33488c71192 0xfa004c21b115e)) (q (w 0xd425040cb85de 0x22070c47d0072 0x22542ea81f90516 0x7e620e8a568013) (w 0x8f421f826f0b8d 0x5141eb86dd0aea 0x384481871d0a32 0x199c06588a308fa)))) (q (q (q (w 0x19fa065c28b05de 0x23240f3836d05c6 0xa2c3dd821b0196 0x1bf407340cb8fe6) (w 0x86c19e82f3125a 0x1fcc3dd81e30202 0xa2c00480cb0fb2 0xa8a004c8950baa)) (q (w 0x131425b84cd0872 0x10fc25940cb88fa 0x2ba450840e18ade 0x140c279801081cf) (w 0x8be1e986de83c7 0x8f607480ef0359 0x2882145c4d30311 0x7cc14c42958902))) (q (q (w 0x6bc4e081b48533 0xd140f6838a85e7 0x107e28e839083db 0x127a21cc5e107d9) (w 0x2a8446444d389e6 0x165619f833d0fb2 0x127a1e2c11d0789 0x277a2eac481022e)) (q (w 0x26022f0c5511472 0x186e17181eb0202 0x6f454f842b0c99 0x9407e804911e6) (w 0x260454b84e90df6 0x254c4f983850cfe 0x186c30b861d05c6 0x3f61a2860d06de))))) (q (q (q (q (w 0x8da0dec5270989 0x424244462b91a6 0x42630987d70eb2 0x12da0f4c1e91535) (w 0xff428544898292 0xf24008450b87ea 0x10d42f643cf879e 0x18ee2b7852b07ea)) (q (w 0x1e72354c5511345 0x29ec1e281b505aa 0xd143b087890236 0xd5431b875f0666) (w 0x122c3ba877911be 0x211c2c98609107e 0xb5446f834085ab 0x214430e8a9f0eea))) (q (q (w 0xb5628688470cc6 0x25221a0c4ed10cd 0x116c43346b58ec2 0x16240da46c588ce) (w 0x2343be80a10e0a 0x43c286816f153e 0x16261b78577098a 0x2941db834705e5)) (q (w 0x13fc2c48119068f 0x213c3fd841f10ce 0x80441282cf0aa2 0xfe427f8a768b13) (w 0x158c11681b48d9b 0x259427789470066 0x5a42bb86cd10ce 0xf4c2c4814d0292)))) (q (q (q (w 0x213443882a91422 0xc5433188510cd6 0x19a455f82010aa2 0x16bc13780688aef) (w 0x251c1ec85630876 0x39c02d89650762 0xd1a21dc00d0aa2 0xd1e2a8843b09fe)) (q (w 0x10641ce822d0479 0x3bc3158ab30ac6 0x5a402d83470e6a 0x154418a866b01ce) (w 0x15dc3348abf0402 0xf644e283ba845b 0xd1e4d68a1107c2 0x1a41f584350a55))) (q (q (w 0xeec39a874707a2 0xd1c0b7811d021e 0xc54331866b12ca 0x19a455f82010aa2) (w 0x10ba1a3c22d0aee 0xf64353805d04de 0xfd42a883a90832 0xd1c1fa852b0b52)) (q (w 0x154418a86630cd6 0x2bcc0b743478aee 0x80411683470232 0x8b63348551157e) (w 0x1e2441f845111f9 0x2a2403d808109be 0x6521a3c11902de 0x1df44df8a9f098e)))))) (q (q (q (q (q (w 0x1bc446f899d06aa 0x187418386e90dda 0x16dc0dc83390b26 0xdbc167865d0b6a) (w 0x13aa0cac57b0c2e 0x26fc23c84c9080e 0x1ce446f86f30aaa 0xb9c2a6830b0dd2)) (q (w 0x65411f884b0ae2 0x16cc2da83470262 0x164c19983390686 0x6e432e861d0c12) (w 0x15ec427818b0402 0x2afc1b78617059e 0x214442688250cd2 0x20ec331866b062a))) (q (q (w 0x7c11688471092 0x101e08c816e868f 0x11e63af875103d1 0x26fa264c5cf03d9) (w 0x13ae30e88d111ea 0x18c22bbc66310a1 0x26fc3b188f30a1a 0x15dc30e866b109a)) (q (w 0x291a2c4c22d108e 0x16a630e8a9f0ec2 0x15dc286822d108e 0x1cd438886288b9f) (w 0x127c240847f05aa 0x14fc1a3822d023a 0xd0c56a42d58b9e 0x19740dc85b50672)))) (q (q (q (w 0xb3c162836f0b9f 0x164c30e89110af6 0xb3c2e742c58c2e 0x173e2bd861706de) (w 0x20ec16a82c51081 0x143411688471092 0x136a16ac5890aee 0x19ac4264577859a)) (q (w 0x213a16ac2d50b13 0x1cd216ac2d50cd2 0x1fec262814f0292 0x13ec2f68ac48c57) (w 0x15dc3ef82990a8a 0x210c1ed82c90322 0x198c428884f0c56 0x2444116834705aa))) (q (q (w 0x64633480010402 0x5ec56280bb123d 0x137c55842998532 0x145425e84eb1082) (w 0x20fc04682990fbe 0x1cd4087816f0322 0xd1c16a862b1086 0x213c0008201062a)) (q (w 0x211c33188510cd2 0x646335884d045a 0x210408d8221093d 0x152c22388fd0b9e) (w 0x164c30488491076 0x6e400082010316 0x18541b7865d0b6e 0xd1c16a862b1086))))) (q (q (q (q (w 0x211c2bd8669109e 0x214448882cf045a 0x46e335884d0cc6 0x46c27d84bd1081) (w 0xb543158843107e 0x46e3348001068e 0x1dc1c7811d1419 0x8b40c8811b07a2)) (q (w 0x19a40008201068e 0x137c24f88408237 0x15c427582c50c02 0x6543ef823f0a2a) (w 0x46c09881690be6 0xb3c1b7865d0b66 0x210c30a89110af6 0x2134428884f0c56))) (q (q (w 0xb5433586630cd2 0x20ec1168847068e 0x646422811b9092 0x2982110c5c30ae9) (w 0x5440cd422d899e 0x4aa14cc4c502a6 0x189431842c58016 0xd1e0a6831685ab)) (q (w 0x17a2059c0b3109d 0x47c43344cf89ce 0x8f2275c47d0ef6 0x1e9420d80890666) (w 0xf9450d80790df6 0x24ac46a85a90fbe 0x143429385410a86 0xc6c25988670262)))) (q (q (q (w 0x154c31d8601023e 0x214408d87a30b92 0x1c9427583cd0166 0x98c5224089907e) (w 0x211c36e87e1048e 0x20fc1e685c90112 0x2582044c11b062e 0xb94425423d83ce)) (q (w 0x894105806689d7 0x8961e6863a8417 0x15bc2b8805d04c1 0xcbe07a832e8aef) (w 0x233a2f9c32d00d1 0x64c4334387870e 0x12d426a86068327 0x181a26ac0e901da))) (q (q (w 0x128426880cb01e2 0x154423e84d5093e 0x3c62d08a568197 0x11ec24f8a6714fd) (w 0x8bc0c984ed083e 0xf34296419388fa 0x13561b789f889a3 0x5341c845a18b66)) (q (w 0xeb430089648c4b 0xf34570462b9506 0xfd422c46d38b8e 0xeac052842288b3) (w 0xeae2a8872c814b 0x1df40d986b11595 0x2a7c2d481350666 0xdcc0f3841b1306))))))) (q (q (q (q (q (q (w 0x150c43387df093a 0x143428e85270a7e 0x8bc30e81910f46 0x211c2c9860908fa) (w 0x1924319866d0326 0xfda0c8c0b3109a 0x299c49183bd01d2 0x105c1a045a988fa)) (q (w 0x146418789f70b52 0x8bc1ed81910966 0x11f43fd80890326 0x2cc319866d109a) (w 0x49452c41918c92 0xc3c07483988327 0x21121a0c6bb0a32 0x1d320c8c1910cd6))) (q (q (w 0x4c16245a989e6 0x299c1a08922858b 0x80c2a546b188fa 0x1ce446f87c48dab) (w 0x1bce15e85c68dbf 0x1be6019841b0775 0x1d9425b80ef035d 0xc543dc40ef890a)) (q (w 0xf84559470b906e 0x154413182670ae6 0x9a42ed8ad28e27 0xa344db47158ae2) (w 0x118c2cd428d863e 0x96c52885d08b37 0x6fc136825a8e33 0x121c4a041bf859e)))) (q (q (q (w 0x1ca6243895e84db 0xc12397c3450f95 0x1cc611985630536 0x1cee2b289a3072d) (w 0x8d438fc3f10e3d 0x85440d473b8e76 0x1d26091803a842b 0x1d0e0bf85210e85)) (q (w 0x70e41a81c30f25 0x1d364178987113d 0x9163d082450f6d 0x5a28ac5150ca5) (w 0x1c7a2a7c5c30a9e 0x96a089c1130246 0x158212dc7db13ae 0x13cc162474f8546))) (q (q (w 0xb1623f84a1093a 0x1086210841b14ad 0xf441d483e714ad 0x163a3adc551135a) (w 0x7b23c1c32d04f2 0xe5c1f44787859a 0xa0431b47938732 0x25da140c3430706)) (q (w 0xdbc1a283831202 0x1e7e0be81da8f3b 0x18923d2c4f9135d 0x49c0c946258a5e) (w 0x7fe0ff89988327 0x112223dc48308f5 0x1214244444983fa 0x122623f85a88907))))) (q (q (q (q (w 0x3822d4c00d0d99 0x154421740e187a6 0x17b61fa85ec885f 0x1322310c60d0c41) (w 0x49c48944c9868a 0x50e30c81428d9b 0x119417982930369 0xe7443282f288cb)) (q (w 0x3c61d480f08fbb 0x17942b882ad00d1 0x5fc0bd858c855b 0xd7e137835e8bcb) (w 0x1f8e30f84c70c71 0xbcc0da82930075 0xbda01dc411081e 0x156a149c2e30c1a))) (q (q (w 0x18744df42f38b26 0x18341a488fe8ab7 0x5240a787328ff7 0x20262a8890a9003) (w 0x29e2354c2350d51 0x5c4b2881987aa 0xa5420e847f0736 0x206e2a884a50942)) (q (w 0x154433c8819002d 0x166e050859a8cf3 0x7ac1b7882109a9 0x208608a8ab09033) (w 0x76a2e7c5cf0ab5 0x1c340bd81ad051a 0x9cc13c82da9053 0xdce1b9851490ab)))) (q (q (q (w 0x14c40f9c1f30d79 0xcf4169880c8a2b 0x1af6331804b1192 0x1fc2433c5270d61) (w 0x2bec04b88a10a4e 0x21ae13183ea90d3 0xf0c44185750a82 0x17bc2d984ad0982)) (q (w 0x1434378877d0ca2 0x4e41b786ef0e4e 0x213c43483170c2e 0x80c06c489d8f72) (w 0x1ac17b87950eb2 0x22d40b3861100c2 0x106c20780f91106 0x127424f877b0766))) (q (q (w 0x220a035c47d09ee 0x59c2618061153a 0x2b40358893020a 0x24b435086af0f6a) (w 0x1ba437781e7026a 0x148c43487f1145a 0xb8c28685270a3a 0xfac27783ce80d7)) (q (w 0x80c04384030a96 0x14443ca86d108d6 0x194416982c70a2e 0x1bc437d877d047a) (w 0x22f40f38a2f11ba 0x185c171881f10de 0xbc28d40ad86de 0x13bc0a881b10366)))))) (q (q (q (q (q (w 0xb242f28a2d0cfa 0xbe46281f710ea 0x16141e686010965 0x57418b80ad0b66) (w 0x1ac33588c505de 0x1ac01787f1015b 0xbe33587590666 0xf2422986bb1439)) (q (w 0x7bc3ca451787ea 0x13bc0988449152e 0x7dc1648a2d0cfa 0x186c3eb80ad0fe2) (w 0x22d43088517005e 0x1ac1b7861705c6 0x1f5c27784488a2f 0x7bc0f587f10f2a))) (q (q (w 0xe440988a9703ce 0x7bc40e88928893 0x21c2b287950f16 0x15961d483ed04ce) (w 0xfac242807907f5 0x28b41e7811f1436 0x207c2248a330aca 0x574177831705c6)) (q (w 0x121443a83fa879f 0x47c22987f11436 0x1d6401780ad0792 0x185c40f8517079e) (w 0xbe56c806b06de 0x8043eb87590045 0x1c2a011c2e303c2 0x1bec11e402f805e)))) (q (q (q (w 0xfa41e68158815b 0xb7c09680370052 0x132c3f8411f81d2 0xb7e2fb84d4825b) (w 0x1f5c3ac81eb152d 0xc3c358813109f6 0x213c03582e3103e 0xdbc30b870b0622)) (q (w 0x1ae41b86631192 0x220c03584c31125 0x1c2c188884f005e 0xb4c4b6402f906e) (w 0x1304441406b83de 0x13ec101854b08d6 0x2a5c25f87591126 0x4e4188884f05c6))) (q (q (w 0xbc45086190e16 0x9d40e243c9906e 0x299c317871b00e6 0x116c516847f0912) (w 0x13ec2a5882108ce 0x784378877d0c32 0x7ac3eb81e70fe2 0x1bec03587950792)) (q (w 0x22744278afb11ba 0xbc45083150622 0x1ce41b870b06de 0x1c2c03984bf1125) (w 0x11456c802f1142 0xf0c4ef83bc805f 0x16cc256809b0836 0x19442f781b50f2a))))) (q (q (q (q (w 0xf1410084fb03d2 0x1d6437d877d023a 0x1a040a086f10666 0x213c1678ad7101a) (w 0xbc3358313118a 0x224a039c36f0c32 0x1fc44dc8073097a 0x198c464850d07b6)) (q (w 0x71618980b280e7 0xf1213ac57d1251 0xccc3ac811d00c6 0xb3c14b406389ee) (w 0xdbc017866b118a 0xf1400043c985c6 0xf2445a83b3079f 0x224c189884f00c6))) (q (q (w 0x14842948a2d097a 0x198c464807303f6 0x1ce26087b880c7 0x2bc4516406380c6) (w 0x152c207860108fe 0x47427d83c5093e 0x1cc03180010402 0x15c2031c4bd1126)) (q (w 0x13dc51640738b42 0xf2613a88b4878b 0x4c40f48919102d 0x1e5423784b90fe2) (w 0x1e52224c45b0862 0x1d640ff86fb03d2 0x203438d88dd0666 0x4c40a78149102e)))) (q (q (q (w 0x259c52b83c88a2f 0x1e5403681e90dfe 0x220c4298467081e 0x145c20f8a33145a) (w 0x15242a2804b059e 0x198c46485410892 0x1b241ee43c9805e 0x1b445a89e304ea)) (q (w 0x103c2bf87950ac2 0x1804441885308ce 0x132c1e18a33145a 0xb3c0a6846f0c4a) (w 0x1504223802f0096 0xf243f845658a92 0x232401784490aca 0x220a1e4c5410cc6))) (q (q (w 0x7a2224c8a1097a 0x112423587951602 0x228433188c9005e 0x159603188828893) (w 0xf24224458588a6 0x4642f281b08893 0xccc3ac845308be 0x1c6c031880d1106)) (q (w 0x19ac098814b028e 0x12c16786631192 0x16862a48545005e 0x247c0d980bf15dd) (w 0x13640bf81f30666 0x1c6c1c780f9025e 0x2fe52182ef1192 0x2c062817f0001)))))))) (q (q (q (q (q (q (q (w 0x28cc22f846b017e 0xbc02582cf0cc6 0x15942a485410a8a 0x1fc42c288a10b42) (w 0x122c1e488a10892 0xdbc46440bf8c26 0x2fc0e240c58cc6 0x1af43ca40bf818a)) (q (w 0x4c410082050fae 0xf0c48640c5838a 0x25340f484ad0f2a 0x1d52097c8a10fe2) (w 0x22d4576857b04f6 0xe7c1d8850f0a26 0x2041e183ed095a 0x52c0a3871b1436))) (q (q (w 0x11dc0318883025e 0x185c05f886f1142 0xb3c406833506de 0x1ba439c802f0096) (w 0x237437d86ef0e4e 0x198c46481c5102e 0x9cc0c4412f8262 0x1ec04d82b1035a)) (q (w 0x145c08c879509de 0x5243f8871b03d2 0x1bec097814d029e 0x203446e83330eb2) (w 0x714062836f102e 0x2324335824f0262 0xbc02582cf0cc6 0x163c53040c5817e)))) (q (q (q (w 0x108c19180f3077e 0x234050851f036a 0x424087831b0fba 0x12d4516850d0a7e) (w 0x93c38d8485151e 0x122c01782cf0cd6 0xdbc01182ef017e 0x184c02586631192)) (q (w 0x6fa084c0c5083e 0x1bfc380896706aa 0x7a422886010afe 0x1dc3ca84b71106) (w 0x1841b7807100a6 0x28b429f8a98825f 0x9c00085a911ce 0x4bc084800d0052))) (q (q (w 0x23241b78023005e 0x107c309804b0cc6 0x27f2013c7f1018a 0x46438d88710c02) (w 0x3140b78001021e 0x198c464836f0046 0xf4c2f240298c26 0x1ec000831d000a)) (q (w 0x11bc29380530212 0x2fc3358029004e 0x23241b78023018a 0x101a002c6130cc6) (w 0xf4438d40278102 0x9c0b783eb021e 0x50446187f08053 0x97438d86c1158a))))) (q (q (q (q (w 0x9c014806100ee 0x15ec14b83330eb2 0xb3c45a85ed0446 0x31405f848b005e) (w 0x184c1b7802305c6 0x1445080631106 0x1ee02586631192 0xf2c5598ac508c9)) (q (w 0x5b438d8a1107c2 0x457a802900ee 0xbc127807b0aa2 0x8c17780c5017e) (w 0x18c441861306de 0x198c46480051142 0x28cc3144005838a 0x11fc45080631106))) (q (q (w 0x47427d849f1246 0x1600288930002 0x18a424f847f1465 0x19c10f884a8047) (w 0xb7a014c2cf0af6 0x23cc2ba830b0b66 0x242437d823f11ba 0x1f5c1e581eb0712)) (q (w 0x13b427b84fb145a 0xbc167836f0c2e 0x220c00287b90272 0x94c152407b80c6) (w 0x143c0b3854d05ca 0x15cc18585e7084e 0x235439c869d06aa 0x1c0411f824111ba)))) (q (q (q (w 0x15ec37d86fd0dfe 0x7ac45a83891212 0x1c6c3eb895d07a2 0x3e409481270606) (w 0x21bc03d85d50046 0xdbc30b824f062e 0x1ee409c802f059e 0x8e0318883000a)) (q (w 0x1ee409881350259 0x13b41e24063800a 0x18c46a850d0d62 0x7ac1c486fb045e) (w 0x228423e842d0fae 0x1ee440f82cf0046 0xbc1278005062e 0x8e56c804506de))) (q (q (w 0x1fdc18582e50051 0x235405687f0808b 0x12cc031850d0a4e 0x93c15483cd0c02) (w 0x18e00287b9005e 0x1ee403184bf1141 0xb3c0118893000a 0xbe0258ad9005e)) (q (w 0x12e31689b5060d 0x224c01784c31105 0x1600287b90046 0x1372017c4fb14d5) (w 0x2972031c17f09de 0x94203dc47f09da 0x1422040c6f10e0a 0x2b60d981d7099a)))))) (q (q (q (q (q (w 0xec449084210075 0x2c563403b8876 0x15442958a1107ea 0x3161ec8a10817f) (w 0x1582084c0051159 0x7b2096c3a907ce 0x1da44c1412f85a6 0x16d427185eb05ca)) (q (w 0x20640c68a970b6e 0x185430e836f0272 0x2a020a7c1eb068a 0x237c0bb834b06e2) (w 0x27ec37d86fd11e6 0xd1430e86d707e6 0x274a0c4c4e309d2 0x6fe19c8369102a))) (q (q (w 0x19b20e2c8d70aa9 0x282a0f6c6330b92 0x57447641f387a2 0xce41728a96840b) (w 0x164c5818846843f 0x2a5c2f589830b22 0x22fa128c0b30c3a 0x237447983071502)) (q (w 0x17442e427b8c3a 0x1e242358a4907d6 0x1bec1c4806b0582 0x1e4128834304f6) (w 0x2084535871f007a 0x21440a787c309f6 0x13041b0883f0cc6 0x172441d8849043e)))) (q (q (q (w 0x186409c815d094e 0x21140598205104a 0x166c3b8854a8167 0xd8441f84fb08d6) (w 0x1f7c0ae84a70982 0x16436e83bc829f 0x1b143a1891d00b6 0x13ec2a5846b08ce)) (q (w 0x2092128c0b50016 0x1b12102c2051592 0x9442a581930aae 0x282439a419389f6) (w 0x1dc4260814f107e 0x210427d88210326 0x1e243ef87c3040a 0x7840f781e703d6))) (q (q (w 0x1292059c8450166 0x2cc3d1414f876a 0xdbc42840b38236 0x2ce2c480b30cc6) (w 0x64e30584e70f39 0x20fa102cad50c69 0x210408d87a30986 0x210c33188510322)) (q (w 0xf6c044411b8166 0x19ac42686630236 0x15a2044c0b31086 0x24ac1f282670826) (w 0x20c50340b38752 0x245a08dc01108c2 0x21120c8c47d0682 0x26b450840898112))))) (q (q (q (q (w 0x3cc3034251924e 0x46405840f581ea 0x9ee27d86d48163 0x222152c6691141) (w 0xc7617182df8626 0xa1c42581610e99 0x1ce41c1838900ce 0x1dd438286f10d96)) (q (w 0x93c42d889b0efa 0xb9417385f90bd6 0x212c3b9819482c3 0xb9c17186cf069a) (w 0x22ec152419585ca 0x1c143658067032a 0x225c0c5885b1136 0xc743d681611502))) (q (q (w 0x185c2e482cf0af6 0x82a191c5f706de 0xa1c57f81950b26 0x216c44d83230e7e) (w 0xb9417185f90bd6 0x1eb40b08a810316 0x1724167857b063a 0x5862fb836f0c2e)) (q (w 0xa920c5c4c3110d 0xb3c44b81610372 0x11ec202801682c3 0xa1e2a88a4c832b) (w 0x43409e836b133d 0x8ac35c86b70d2e 0x52c4c94025804a 0xc8407b410d836e)))) (q (q (q (w 0x1fe413e86d908fe 0x75405d80b9016a 0xc9413e41b79026 0x73c05c87f90912) (w 0x28404f88130176 0x148429487f8839f 0x76c152c8a50457 0x27c0fa81b7039e)) (q (w 0x6840d2809b0142 0x14d429787f88343 0xe6c52787f8836f 0x127c300847f0902) (w 0xde418f837d1026 0x204c0d281ab0342 0x68604d80a1013e 0x2292068c0d10889))) (q (q (w 0x1cdc06f41a589f6 0x5c02788a508b6 0x6941b381cf8db2 0x26c0d081f50172) (w 0x34218ec17f0142 0x10c406f40d180a6 0xaf415780d100be 0x5c18e81dd056a)) (q (w 0xd9c0d886d902fe 0x26c05081f5034a 0x28415280b90342 0x5f40d281b0857b) (w 0x27c40982bd04fa 0x22920bec1f50342 0x7d406982a50a96 0x34e0be81a70142))))))) (q (q (q (q (q (q (w 0x1fe41de847f0b4d 0x68c452845b08d6 0x2840fa81d7009e 0x45436c80b5033e) (w 0xa94069809b02fa 0x28415240d38142 0xbac0d5833082fb 0x9f436c862f0302)) (q (w 0x2ec05c80b50ff2 0x26c050809f1026 0x73c13e418182fa 0x1e7c0ee817f02f6) (w 0x7d4409818103b6 0x5f404d80a1013e 0x37c22d88a48303 0x9f406382af01a2))) (q (q (w 0x2262063c81306f2 0x37e3d880d1897e 0xca40cfc10d02a6 0x204c1bc80c704f2) (w 0x5fc0cf81d6818f 0x2840fa80c70ff2 0x5f4069888b0136 0x37a063c09f0302)) (q (w 0x5ec0eb810d02a2 0x222c0fa80c70db2 0x31e0be809b01a6 0xc9c07b81a709b9) (w 0x9f436c84870656 0x2e405a81cb0ff2 0x60406381cd0176 0x27c050809b02fa)))) (q (q (q (w 0x2b14452409f9026 0x10ac2e689ea8143 0x233c3268383134a 0x1b9447986fd0ede) (w 0x226205ac6db125a 0x2ec3fc84bf0722 0x1ec408a888b03a6 0x2b1413840b9821e)) (q (w 0x2ec0fa80b9114a 0x2044b540b983a6 0x2840d740818dca 0x27c0fa80bb0172) (w 0x10cc3fc40b982f6 0xa3426680dd0822 0x31e40981ad035e 0x6dc05680311131))) (q (q (w 0x7d40eb809f0456 0x13fc45240ad9116 0x75c06381a9015a 0x2292056c1f5013e) (w 0x21f2047c08f08d6 0x37404780870986 0x2b40d9828d01ae 0x454087888b0f62)) (q (w 0x204c05c81d7018e 0x5ec009809f03ea 0x229422d8ac4811f 0x3a441481af01ba) (w 0x204c04781cd03a2 0x23e0bd809f03ea 0x2b1405d852903b5 0x7d407481af114a))))) (q (q (q (q (w 0x2b6047817b013e 0x5ec0ea80bb0141 0x149c06840a183ea 0x43c44587b1114a) (w 0x76405081af022a 0x5ec04f81f5015a 0x13dc0a7408f811e 0x28617384ea813f)) (q (w 0x18a056c12511f1 0x1bac46840638a42 0x13dc34c40b9812e 0x34620e85b0818f) (w 0x16ba069c3cd1435 0x154455985630766 0x121450b84b281bf 0xfc438983cd0da6))) (q (q (w 0x3de2a8872d0776 0x234c2b1829b06f5 0x1f742328562821b 0x43e10084fb023a) (w 0x28ac33d8989017d 0x1544034842f065a 0x6d20bec6630cd6 0x1064559830305fe)) (q (w 0x6061ce85af083a 0x2b9c181881b14ad 0x67e2a8895d075a 0x6861eb80e713f9) (w 0x68e15589011349 0x6a04ec09d0715 0xee40fc41a58e52 0x69e2a889750f8e)))) (q (q (q (w 0x420d4c5af0d4d 0x9bc19641b3876e 0xfc3348896836f 0x276c26d879a8397) (w 0x163a0e6c7a10efe 0x2b1a0e7ca6104e6 0xc444b41d18022 0x75e317822c83a7)) (q (w 0x7d6535882107e1 0x127c314847f0e21 0x7e609384fb03ea 0x12cc25b816b1431) (w 0x8ae15483cd0c02 0x8bc25c860101cd 0xc6a116c3d30a46 0xebc4b9428d8c02))) (q (q (w 0x4214dc1f30e66 0x1eea152c4ff09de 0x5b418b42af8986 0x2852029c0530ffe) (w 0x299a0b6c0790492 0xc543dd42bd83c6 0x28aa173c8a3097e 0x14418ec3eb0bba)) (q (w 0x154436e8a110572 0xc7e16780648573 0xc4c190c4bf0f75 0xc8445143239146) (w 0x13fc0b487dc8643 0xcbc0d486a703aa 0x5f4000826f057e 0x22dc1b185510bc2)))))) (q (q (q (q (q (w 0x19ac4638a651152 0xcfc56b87f303f6 0x24b446e86fd115e 0x182c245897b0db6) (w 0x22445180310212 0xc8417388390646 0xcae25e8884864b 0x2acc2b1826f04b1)) (q (w 0x86c2a8817d0cd6 0x20e42c582f5116e 0x10840d6425985c6 0x5f4086835b0352) (w 0xcbc4638a65116e 0x80404488390cd6 0x154453288b6821b 0x1fcc335810d118e))) (q (q (w 0x96436d88dd15ae 0x20e404488a3067e 0x5f619f858a821b 0x95c457810d0655) (w 0xc8c190832501f2 0xc4084860b05ce 0x17d2086c48b1146 0x1b8439e88af0aba)) (q (w 0x15f4111817d0746 0x16ba0bec2e3110a 0x10642ed80bf036e 0xbd410d8ab30ac6) (w 0x184c171848b067e 0x17842a88633049e 0x22ba0dbc17d116e 0x11442e942578cd6)))) (q (q (q (w 0xac06d89d10f2e 0x10642098ab3046e 0x6a435384210b22 0x15fc13782b3057e) (w 0x95c46380bf065a 0x16cc0db86e106aa 0x5f445b85510bc2 0xbbc442848b0c66)) (q (w 0x1a54464417d849e 0xabc49b817d0353 0xc4c3dd417d910a 0x5f60be8089138e) (w 0x1a843f9813502cd 0x1e5c37182bb03de 0x21c46d81050e3a 0xcfc3dd806100f2))) (q (q (w 0x232455d8a1b07d6 0x22bc3928669147e 0x5f41e683110112 0x3bc3ec41b7821a) (w 0x13c3dd871d099e 0xfac2c9841b0ffa 0x21644638a5b1436 0x14fc2a185411192)) (q (w 0x1c94334822d0cd6 0x12cc18d8839116e 0xf340db82a90c02 0x3be457810d02fa) (w 0x202438982470639 0xf3407785e105a2 0x22ba077c10d02fa 0x225443683eb0a82))))) (q (q (q (q (w 0x2162086c3cd01de 0x10fc24f8a93099a 0x98c38e85750eca 0xf3408680790106) (w 0x3bc44a886d08fa 0x13b410481da821b 0x7520bec4f3099a 0x137454585210412)) (q (w 0x60c0be849f1042 0x10fc0ef417d8902 0xe9c54580eb10b2 0x120424e849f1042) (w 0xe9c20883e48307 0x13ec26487d8836f 0x231c336859305a6 0x60c26f81b70b7a))) (q (q (w 0x15d42fe88e102fa 0x244ae88b70ae6 0x20c03c871d04c6 0x23941b687f306c6) (w 0x1eec043879703de 0x228c01f88c9067e 0xc440448315021a 0x1db20bec0ef112a)) (q (w 0x3e426f81670d42 0x5f41f084a1093a 0x1c743cb848103de 0x18403c8083010e) (w 0x232419f87bb0272 0xc5408688a3007e 0x3bc44a83110112 0x10c023809882fb)))) (q (q (q (w 0x63c35f859d0d12 0xc343fd8a630452 0x237c31082850d22 0x1bf438088dd125a) (w 0x23941c5836b0df6 0x1864171800303de 0x2162021c33f0272 0xb64336877b09da)) (q (w 0x9a416080430f2e 0x22dc46080a30796 0x224127800912ba 0x228c01f88c90f76) (w 0x5f418a8311021a 0x225424080e309be 0x1514457404781de 0x5f402383eb0133))) (q (q (w 0x1e4c2f18a30808f 0xfa42a283af0cda 0x151455c418387d6 0x1e4c13483af07da) (w 0x11c0c183d10146 0x228c01f80091046 0x225418a8311021a 0x19b2023c17d01de)) (q (w 0x24741f6811b147e 0xf441e58793075e 0x434451803f1046 0x3bc44a83150622) (w 0x1fd2051c04702fa 0x92413485750bc6 0xfac1f483af0f26 0x225400488230146))))))))) (q (q (q (q (q (q (q (q (w 0xe2a051c17d01de 0x237437e830d152a 0x7ac3fd86db125a 0x11c05188210fb2) (w 0x4e4464833f02fa 0x4344518619007e 0xc5404487bb05c6 0x3bc44a80090622)) (q (w 0x127c0888316808f 0x22ba051c4810baa 0x1fcc568816f03f6 0x228c36d88dd15ae) (w 0x1654153811105ea 0xc5c17186110446 0x120400688390112 0x216427688ae821b))) (q (q (w 0x2a4c04c83eb0796 0x28c240810d022e 0x244ae88b7008e 0x2b72086c0ef112a) (w 0x9842ba85df0566 0x164c0fc86748223 0x257445b88c70cda 0x232402388390012)) (q (w 0x3bc44a83130f76 0x191426f811b84ae 0x3bc44a80470146 0x231c572885882fb) (w 0x299433d84f30a06 0x5f4044835b06ba 0x28c00986451192 0x257445b80471072)))) (q (q (q (w 0x28e07788950012 0x5f617481170609 0x25e42bd85f5115d 0x16540428797059a) (w 0x20e44ae88b7062e 0x4340308481008e 0x24051817d0112 0x1c72051c0ef112a)) (q (w 0xc5a03fc07f00ea 0x43643984a50252 0xfa41e887930132 0x281204cc82307da) (w 0x15ec2c9854d038a 0x8c463852b0c12 0x22bc334866b08a6 0x1e4c1e883eb088e))) (q (q (w 0x208c04c839f075e 0x2254004895d116e 0x28c023883901de 0x151448e8a3e8047) (w 0x18044d6839a8133 0x63e24e810d0307 0x22541f18099115d 0x22ba04cc02301de)) (q (w 0x128423f885909ee 0x63c1f283cb00a6 0x11c07788951046 0x14e04c80a30046) (w 0x126c18286450235 0x11c18b800909be 0x1c7403b89ad0c06 0x3bc44a8053075e))))) (q (q (q (q (w 0x6a208dc0230146 0x1f643508703131a 0x18a407c812702ce 0x7bc45181390236) (w 0x13c3dd831713b2 0x14c1d7871d00ee 0x1fc3cb82cd0132 0x20e4051802300c2)) (q (w 0x8e0778895008e 0x5bc05880710735 0x14e26087ba808f 0x221449183131146) (w 0x1de07788950046 0x1fe01184c11109 0x19c1c08173066d 0x1ab44ce87030382))) (q (q (w 0x1a6c34f86a10482 0xdb445b81670096 0x14343f982a30262 0x219c117847b13fa) (w 0x7ac03f88a30d62 0x1c743ec806f007a 0x126401b81270242 0x15fc167807701f2)) (q (w 0xbbc18885d51072 0x221446088230006 0x22bc33588c70046 0x232201bc0ef112a) (w 0xa8c45b8a650cd2 0x208c358822f0a3a 0x224457866b118e 0x3bc44a8499006e)))) (q (q (q (w 0x22dc10b869280ef 0x43c000407f849e 0x15443348099862e 0x93c03b88a300fe) (w 0x22bc33588c70046 0xdc04480ef112a 0x1fcc43389ca80ef 0xbdc49686fd155a)) (q (w 0x1eec464860d067e 0x1dc41c83150cd2 0x3bc44a882301f2 0xb8c4578023110a) (w 0x14a03bc0370112 0x8c44280a3862a 0x225403b89231146 0x26403f410f81de))) (q (q (w 0x228c300810f1072 0x1dc491849f0cd2 0x19ac46380370112 0x8c0778895115e) (w 0x13b41178968806f 0x125424d88af00ef 0x3bc44a80370046 0x164c49f817080ff)) (q (w 0xb8c30888c9067e 0xc541888089007e 0x218201fc03709be 0x164c304873911be) (w 0x19b41a289bc8133 0x13ec000410f9192 0x85c26087bb0cda 0x22dc03f88a3007e)))))) (q (q (q (q (q (w 0x225401b8023110a 0x176201fc8c701de 0x1e5c08787bb03de 0x26b417680db0626) (w 0x225441c8a110026 0x232446384df01de 0x298445180a3021f 0x171c51180e10886)) (q (w 0x9cc1488a2b065a 0x190c1ce85af04de 0x15442f085630b22 0x8c4428009007e) (w 0x105c0778895092a 0x26f4457403f806e 0xc4c37e87bb131a 0xb3c53280890132))) (q (q (w 0x137c1cf80ef112a 0xfa04cc8c7006e 0x4043dd403f84ae 0x20e427d83150fb2) (w 0x231c3198a650cda 0x3bc44a80370352 0x2322051c257007e 0x1fc04c88a3042e)) (q (w 0x28c04483111072 0x22dc2bc80ef112a 0x8c4428257118e 0x19b408089bc80ff) (w 0xc5418887bb0112 0x288c2218a61021e 0xa44515832d0b8e 0xe742d7826f04e6)))) (q (q (q (w 0x17842b185910c86 0x1254004807f0aa2 0xdc20b80ef112a 0x1272004c257007e) (w 0x13dc42c403788fa 0xdc457822f09da 0x24077889508fa 0x19a400483ce807f)) (q (w 0x221402980ef112a 0x22bc01f88a30046 0x440f1814e8013 0xfe1b2821e8047) (w 0xdfc16381430049 0x9637880030596 0x14e2ba885f07d5 0x1e4124807f87d2))) (q (q (w 0xfc204cc1f507a2 0x28e5488903024a 0x1ca077c5370531 0x252c3b1823f11e6) (w 0xbd2039c61d12ee 0xe141c18197004a 0x9617187050dca 0x2a7c10885990b2d)) (q (w 0x1df42fd88e90c6e 0x180403980250ede 0x1834171800308ea 0xdbc057861d0c2e) (w 0x12ac40b4025867e 0x1d8c2a686f10ea6 0x25dc03986b50ede 0x9424f84df09f6))))) (q (q (q (q (w 0x187430b860d05c6 0xcfc1b780af01f2 0x13b437b40258112 0x11f411789231526) (w 0x2bc07c80250f5a 0x424004833f06de 0x19ac33486630f6e 0x1ecc3d580890f5e)) (q (w 0x9612783150622 0x298a087c66b0f6d 0x198c004411b920e 0x4961b780ae8243) (w 0x50e27784ff03a1 0x4c432886eb102d 0xdbc25984b70a1a 0x5ce47984d4829f))) (q (q (w 0x1ec20c7c5b3029d 0x65e2c8859314aa 0x63e1e6818f0ae9 0x25c4098823f0975) (w 0x18040c741a9902e 0x70633587ae836f 0xc5434641c5862a 0x25dc2a686f483a3)) (q (w 0x2bc247848d00e6 0x7443dc833f0c3a 0xdbc18a81c50f6e 0x9430982e30c2e) (w 0x1eba012c3110112 0x9400483150cc6 0x7160e98888804b 0x7463d386df0df9)))) (q (q (q (w 0x80c0fb81cd0f59 0x1e6427d842d0d9a 0x240dc8333068a 0x299404482cf0cc6) (w 0x1e8433587b70f62 0xd140dc41d3804a 0x7e433187990012 0x1ec4532808903a6)) (q (w 0x1e8433587b7059e 0x1c5c06f41d3804a 0x1a42b8826f047e 0x23cc4b3864d0b66) (w 0x185c2a886fb0dfe 0x199422d827a83b7 0xa8c39883d511b2 0x129439d8aa50c0a))) (q (q (w 0x20840d8849f036a 0x7843cc84fb024e 0xe0c1c48333068a 0x18743d4857f03b6) (w 0xc5c004819f06de 0x1ee40e985510cc6 0x19ac3db82cf0cd2 0x74e01287a1001e)) (q (w 0x8d418185d7158d 0x154452b85630df2 0x60413785f283b7 0x76e2a880bf03b6) (w 0x1544034832d0571 0x1bdc26b854a83c7 0x2b141d483df0362 0x284409d8a570796))))))) (q (q (q (q (q (q (w 0x9bc3a381810226 0x940ed8ae703c6 0x1c620c0c5c90aa2 0x14442bf84270ed2) (w 0x2a7c54087a90fb6 0x23cc4b383550552 0x1bec37f87010f5a 0x7dc1c481cd0f36)) (q (w 0x154400181e10406 0x943d082cf0b92 0x185c1a287990672 0x19240c0861d06de) (w 0x22419987af03a6 0x1ee41a28799067e 0x65a0e6c7af0242 0x6ec34281f98436))) (q (q (w 0x1dfc0ad879b06da 0x17240f0820303ee 0x1e843d4857f059e 0x7e438c415b804a) (w 0x17242a887db156e 0x1e843d4857f059e 0xd5437f8967004a 0x18415841bb8e02)) (q (w 0x1be41dd840f04ba 0x295c10d82350466 0xb3c2e48591032e 0x943d087a90afe) (w 0x6ee0dd86ff12ce 0x91430e85b30bc1 0x237c1aa81bb0c6e 0x1eac30586fd0e02)))) (q (q (q (w 0x1e843d4857f0b92 0xdbc09041bb804a 0x74c0dd838303f3 0x56c01287a1059e) (w 0x56e01283170f72 0x56c3cc81930241 0x1e8416781d30f56 0x6020adc7b9004a)) (q (w 0x18dc0fb819705fe 0x1bf40a088df0f36 0x64c45487990df6 0x1eb456d836f0c3a) (w 0x56c16883170cc6 0x943d082cf039a 0x74c3d587b90c16 0x43e3d7810f0f5e))) (q (q (w 0x1edc16781b90241 0x16ea0a0c0250f42 0x7c20adc36f06d6 0x19cc35586b30a22) (w 0x11340908aab153e 0x1dd41a280030ebe 0x2814214815b0712 0x1d2c18f85930af6)) (q (w 0x1ec40a083430672 0xb3c3dc87b3021e 0x1e8437e81c10f6e 0x152a0c0c7af004a) (w 0x2a7c28682c914be 0x1ea42f686630012 0x56c1c4818103c2 0xc7c50284470852))))) (q (q (q (q (w 0x1ecc37e874b0eea 0x1edc2bd8593059e 0xce41a180250f42 0x7040a083450f32) (w 0x1ebc0e9810f0f62 0x16dc2e741418f72 0xc30b836f0cba 0x4840adc57b059e)) (q (w 0x7043db814111be 0x1ecc3dc810f0f62 0x74c3d580250f42 0x284183410f8f5e) (w 0x43a050c0030616 0x1a2087c7af0cd2 0x220a0c26f0b8e 0x1d443af418186de))) (q (q (w 0x3d40ec412f825e 0x3143bb814b023a 0x2c447040c584a2 0x53407781dd0016) (w 0x7641c980f4829b 0xec3c940f5804e 0xd4c07a816b028e 0x215a01dc551018a)) (q (w 0xec3ad814b0a2a 0x1954499814d018a 0x42c2f080010cb2 0xcfc25788a50aa2) (w 0x1fac418864905de 0x1984455865f0212 0x198c1b682df0077 0x3c01283630302)))) (q (q (q (w 0x197c08440c5821e 0x198445588a514ca 0x3d618980891062 0x21ec2c8857f0ba1) (w 0x225c10d82d10ac6 0x24b41aa8ad705ea 0x1bec37e870111ba 0xec155833f0c1a)) (q (w 0x197c2d9865b0212 0xb8c07a85510bc2 0x22ac16783130112 0x3c32488310cc2) (w 0xee01280c5021e 0xa5c2cf40f583da 0x16e43a0826b0586 0x131c206842b0dae))) (q (q (w 0x18dc0a3ca9f0c9a 0x2043b7877d12ee 0xc4c04482e30c1a 0x229c062810f0006) (w 0x187430b80251062 0x3d607a803b0012 0x43c07a833f05bd 0x7c0c1816e81eb)) (q (w 0x47428283671542 0x1f3c42581310fd6 0xcec40b897115ae 0xc4c044833d066a) (w 0xc018813d1112 0x1c6209ec333114e 0x94c2a885630b22 0xbe4452821b04aa)))))) (q (q (q (q (q (w 0x222430980ff0192 0x1f3c02486cf1546 0xcec40b897106ea 0x224171833d066a) (w 0xc09e88970626 0x1b2c3788617114e 0x7843bc83550dca 0x1df438282cf0712)) (q (w 0x2b5c50140499062 0xc4c044833d027a 0x11c02d80e6827b 0x219401980a90736) (w 0x1bec1c481e1036a 0x2a1c20c813d11ba 0x2a8425285ff0c02 0x1f3c08e85051042))) (q (q (w 0x22241898089067a 0xc619988310062 0x9cc42a863f0561 0x141c0d688570516) (w 0x1e440ff809b09ea 0x20040a487eb03d2 0x7840b4816b068e 0x20c445582cf0712)) (q (w 0x9d452b88a4808f 0x5bc321806d005a 0x464544887b0f22 0xf72013c0270162) (w 0x15fc1d0803d078e 0x8ac227887b011a 0x225c45588310f22 0xf0c1ee405b80c2)))) (q (q (q (w 0x15fc1d0844d0906 0x214038887b0a36 0x22ac418806100b6 0x1804332405b912e) (w 0xd4c036c9fd07ae 0x1c1c355805b02de 0x159c31185b70b6a 0x1314286864f0ca2)) (q (w 0x2a8c4448047004e 0xcf419a833b0f9e 0x229c00183130112 0x225c02483330c2e) (w 0x1c3c4ce80090062 0x1bec1c481e10dda 0x199c45582cf11ba 0x205c16f40479062))) (q (q (w 0x1b4262405b8262 0x7840b7802706a6 0x1bf412e838900c2 0x324370892d133a) (w 0x22ac167857b0446 0xc4c04482e30cce 0xe4400884c4804f 0x1944353850d0b4a)) (q (w 0x2bac1e985b304de 0x22942a886dd0ae2 0x2a8c44480ff004e 0x1f3c367823f0486) (w 0xcd419d897106ea 0x16c1898089067a 0x1240188897008e 0x185c45380030666))))) (q (q (q (q (w 0x199c45582cf0012 0x169452b40279062 0xe4426281b310ae 0x2240d4805b07a6) (w 0xc4c00340318626 0x14345298970800f 0x225c18980310112 0x23740048551000e)) (q (w 0xb3c1c186fb11e6 0x20c401386671156 0x229429d82de800f 0xe0c37e892d000e) (w 0x199c45582cf004e 0xec07a81091062 0x314087800f004a 0x3e3908382800f))) (q (q (w 0x25dc2c381471349 0x1874040876f0efa 0xcfc17180030c2e 0x19a408481210c1a) (w 0x20d2013c0c5000e 0x9400380270cd6 0x6e2013c10f05be 0x90c20440318666)) (q (w 0x2a7c26a89710b6a 0x3942c088dd125a 0x1bec37e876f0efa 0x8ec040880d0346) (w 0x187430b8003059e 0xcfc057860d05c6 0x410084648077 0x137c41985510ac6)))) (q (q (q (w 0x269431c88e90b22 0x224306833f0c3a 0xa0a000c1090626 0x205c4b882f51502) (w 0x1d8c37886e511e6 0x3e401d80010ede 0xb8c19f860d015e 0x185c30e83130112)) (q (w 0x19a408480270006 0x9408780c5000e 0x1aea000c0070242 0x1b9a003c3d30a6a) (w 0x153411f83050436 0x29b42e185750c06 0x11fc26940258796 0xee1e58538804f))) (q (q (w 0x20ca023c9ad13a9 0x4c44ac40498b26 0xaa202dc4b70aea 0x118c1f6406d851a) (w 0x72408989e880e3 0x25b43f581e1124a 0x235416786fb047a 0x199c33480011156)) (q (w 0x180c168865f0012 0x12cc286806d0262 0xf3418882a90c02 0xc44334883106ae) (w 0xb3c0f58a1e8103 0x22ac3e7836f11aa 0x12cc28680811062 0xf3403686010262)))))))) (q (q (q (q (w 0x19a418880010552 0x71432f80090cce 0xae44ef40818cd2 0x1bc445880a0810b) (w 0x82c32e8343011b 0x15ec0dc876f037e 0x22642a6815b0b26 0x400180850c76)) (q (w 0xb3c443860b1136 0xdbc30b882f113e 0x19c42540a18012 0x1b2c3fb894f0153) (w 0x1dbc0df83430de2 0x164c2bd81b902c2 0x182c44d800302b6 0x64c3e6836f0c2e))) (q (q (w 0xccc4d340b1859e 0x25b445487e903c2 0x3161b782cf047a 0x1fa4098817b03bd) (w 0xadc15a8671060e 0x14342d98571047e 0x237447988cf0c9a 0xe6456280c50df6)) (q (w 0x22642a881e315ce 0x23dc1e881130162 0xdbc0c987cd0142 0x2416786170c3a) (w 0x20bc3358663113e 0x44058897110e 0x20408483db0622 0x154419989e88143)))) (q (q (q (w 0x100c0fb85e50c6e 0x20443f387690ae2 0xb9411f85b30b06 0x143c289817705c2) (w 0xc1c3268a81097e 0x235446f85e70616 0x1bec37e88dd11e6 0x187409c86190006)) (q (w 0xe62058c11306de 0x1f9a062c2a5158a 0xfda064c24d097e 0x17940bd845f014a) (w 0x6d40d8839d0192 0x22a40f08333018a 0xf4408980b112da 0x9341b782150796))) (w 0xa5859e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,24),(1,67),(2,16913277052),(3,118211795869855),(4,2080894),(7,11806672891083932287036),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,8302021238599640678559),(17,8043739796118229385349),(18,2843626800013131922874078331449945903579136041),(19,120410818715796),(20,402913099930017104501769043850836849082376),(23,1013427027636887685),(24,6973441285741947428912),(27,120960709206212),(29,1148531717923135633),(31,563014828567035926),(32,114852565098909483380678705),(33,170158797780164559099142649633458425577489),(34,28319894894207681254730259436176232775344137093128),(35,124258774229127),(36,8412471971076014710824),(37,279796514062316369574277357590),(41,65893873651935960517116039),(45,11438053300622830649406),(49,9224385467181551575197),(50,111225787599531549271654441),(51,89464348029139843910148101),(52,130857051734184),(53,1441221707330428945),(54,118210990243990),(56,923348437684068488),(57,68308994844235001867239474),(59,564568668145915999856667197588),(61,1031448024424554697),(62,5131994374424140835061297017135237),(63,8043685748525258309767),(64,139102449639605),(66,1144040212923990184),(68,1474612),(70,39553304318219721702190054238139902188830628978692),(71,68914638489795267929342052),(72,900812294652559497),(73,131953274978448),(74,37783433354946639397535773),(75,1396185707030241305),(76,66498963818597974864535665),(78,34156213174242234534854688),(79,1013427027905249413),(80,963886881980194902),(81,9335020892325443321969),(82,1544935115068742118152760427813884556223132009966841700377),(84,3300654586388119334855286322788039440675840018),(86,959382182841000069),(87,38388006967723750465118228),(89,1031437028100194473),(90,231232853102056455236566296939597602934991143907532844),(92,4686035996356250951705),(95,628949711139077497543670153384),(97,68009715161149553970987158),(99,1013427027905683604),(100,64078898182728516469391385),(101,69219083815232833781391492),(102,72845418376549429549342860),(104,1135037413527888044),(105,118211460276357),(111,9298240002968559911076),(112,124259244064975),(115,124258102870167),(119,1148536113352401028),(120,132506520756425),(121,12081062043),(123,345766766479609963153302793467989981167729),(126,4686036002953320726557),(129,10330559503190271901704),(131,86871082541081),(132,2064508),(133,17114636495),(134,8117526769666905931909),(136,891816641947828358),(137,1080963426908545158),(141,1391681011582730293),(143,564564738398974839183360843925),(144,1843326),(146,4686036006802081357844),(150,8449626711988192723080),(151,4612194980715517157393),(157,815231805896556657),(159,1071978771534889126),(160,9372026977613660922024),(161,41875550212574577000914307440315007133),(162,118211594215559),(167,7933045816477029875765),(171,117658348617879),(173,940872817863856756865807065129),(182,1085478024403820679),(184,1711436585126035516),(185,227057674961006),(186,1148538315798208669),(187,14020088513050675388461),(188,1270082716897075218),(190,959370086870974611),(196,1416267480898621015867271360878663429039325213),(197,963886874261790745),(198,4686035995257209094166),(199,7933045818128914702389),(200,68916963040793621295284356),(201,572025877857435677),(202,1013428127752880263),(205,8191322731717166416004),(207,9298190454575760580770),(208,1017931727379955847),(210,8338856175002692501651),(211,1135039062862372997),(217,1031444175261311109),(219,8375790193896080793653),(220,4686036006804832878640),(222,8302003196160296272004),(223,4686036008454570074160),(225,96722920763009624313397273),(227,125908376952965),(229,139102583685272),(231,76776087735986277737447597),(232,2535581007550171806198802703261728),(235,1031445825401086130),(237,2832537684720730547430017848277033644281036957),(242,35062058781549237331238932),(249,114362699358343),(250,8117526769664288407665),(252,1843263),(258,4237311749177358828784596970818876761342066732),(262,1067465825119142024),(263,8818561598410118725766),(265,15839568035),(266,1966243),(267,9335079439123485098071),(270,1622179),(272,140201625698470),(274,76775645009629307463172297),(275,114859316620751259287593005),(278,123709488226472),(279,123709488251087),(284,1026915284316102788),(301,732933046185504256289761730598),(304,11879637126),(310,1017935026518900883),(312,8302034753246612160657),(315,1441214007192264721),(318,102266259734690),(319,521331861957220994496963768412722857918470),(320,114859759342613977125863469),(323,132506520559789),(324,4686036006804832878633),(327,66800826099900788803485832),(329,1387177408733814804),(330,117111143178387),(332,999917325649174660),(333,8265100726105208406161),(337,1031444175731146949),(340,124259243991208),(341,1441220604396478512),(342,8892402629996858441896),(344,594274089346039146732810502280),(349,123709487833235),(350,959382183176544389),(354,8080633278769633886343),(356,8302034745000006516893),(360,125908511432872),(362,210015244501051),(363,391846156487090201),(366,1026937826452086931),(374,102266662445202),(376,238052790673430),(377,881451091183207300280309284900),(387,170428463366166),(388,35061062616831361401741332),(391,122060220833942),(397,118211594494102),(404,76774980683611986398986382),(416,8191322759755786788996),(423,851279847053607069),(426,3481969),(428,1842008532686258180),(431,138551150108828),(441,4685968438513214160927),(443,113812943544456),(451,314474553264204520835401515040),(454,124804368744580),(458,1022661787384861841762042921010),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(466,11953940561512800755716),(469,125908511170695),(478,1026932878649892996),(480,1026937276964839556),(503,125907571646597),(507,923326993851793540),(509,932334193106534532),(511,986377388634980484),(512,65894242622850078675615876),(527,123709756727446),(528,15369609357),(535,1080989819751219366),(540,1085497815814668424),(556,1144037465621373086),(560,1085487370991116421),(564,981901280825409620),(566,1085478024403624071),(572,309519165702320281748706156561),(580,9224371956382870790301),(584,124809201172684),(593,1080989268317118505),(610,999917325649100932),(613,1013428127752511638),(616,140202431144137),(618,210015244730478),(645,1135030266232430748),(652,122060220833927),(661,1144046261915730118),(662,140202431144134),(665,140202162667727),(670,1144046262788145329),(679,77077839562030470518947975),(685,14020097521898996146268),(687,71637304308265030409142420),(693,89464347903039054343880729),(699,15973761201),(707,1711506404651393084),(710,8855419053362740609158),(711,1144052860663316666),(721,1085493419445690537),(725,1135039063399366860),(726,1080994217999302828),(727,1135039063399170220),(732,277332120402534598015944507438),(734,1085498916467212414),(739,1144046262788145326),(746,120960574726291),(748,37783101313557161385992224),(754,72543150154257864512987270),(755,170432154550294),(756,37783101313557160110825497),(758,1026937277233357001),(760,1720444882952634419),(781,4279923881266418786329),(788,990909029970157716),(789,76171182104318444939321492),(792,210015244730462),(797,76775645009629307261755590),(798,120960574595205),(805,14093884498194169970782),(808,1720444884026638398),(809,4685968442362444513312),(811,138555311251631),(814,2576175540341064627155385100779568),(818,9372026977614801977479),(823,1751936540138848260),(827,8855464086055177527368),(828,1085493418909008007),(829,95668787273862),(831,4611965270744698748960),(833,3514653),(835,3137845),(837,7674732831760427630725),(839,564563529583925776382690467982),(846,3449113),(848,3514649),(849,3547417),(852,125908377051269),(853,262470492037476332793191841836),(856,999920077985456290),(861,122060220833990),(865,16980279380),(867,123159665246233),(869,3547433),(874,8302034753246813462673),(878,15369552038),(879,126035128867289459990233148),(882,3547445),(885,3137847),(888,3547447),(889,1144046262788145343),(898,3547457),(902,8191075032088595030158),(904,1013429776953188487),(905,125907571646601),(906,623993416993490973888334823560),(911,131951194325124),(912,92368641335345),(913,3514709),(914,123709756727497),(917,963850593599782998),(919,954848891298807869),(920,8449626698792509481108),(921,123155101302916),(924,3416421),(925,594280438199043157025853948038),(926,3481957),(930,4422080338314117699579800034803847),(932,59244043621148172366184581),(935,8707894651365021622478),(939,131952670801969),(942,14020088513050473963580),(944,98966516506685),(947,72239811764105944402854024),(948,309519165997544756919495245870),(949,12483715221),(953,1787965337627713540),(957,1013427028241260745),(961,76776087835077566113988807),(962,116011966996615),(963,1441220602986995729),(965,1022440824767094985),(966,900799093062967305),(969,7416320781044350500996),(978,139103053717710),(991,959377234837176453),(994,940942028867007175288410374204),(1008,130857253396681),(1009,14020088509750731038780),(1019,1396180759831846931),(1021,11363757328498918924313),(1025,1148549311787319474),(1028,125908511432870),(1035,170432825565206),(1036,4686022494353931608089),(1040,120960574529683),(1043,1085498366040055973),(1054,990909030104211589),(1067,123159933731020),(1071,1076480171736342663),(1073,954873083439939609),(1077,936859236700594343),(1078,122060220833993),(1080,124259915194503),(1095,1396163717401845785),(1108,1441214007326769193),(1113,1080989261941514281),(1117,1441220607819104301),(1126,175925887229981),(1130,227057674731542),(1133,1387155418501259289),(1134,3383607),(1135,3416445),(1136,131401304367238),(1137,15973376166),(1139,544759509646406076895413289100),(1140,14020097521898996146236),(1141,940910600596194861120471334972),(1145,3383679),(1149,959382182841196677),(1153,139102516387987),(1154,15033417852),(1155,3121461),(1156,279249567726436374),(1157,124259243991206),(1159,8781668101464861769862),(1162,68009604521225754697244822),(1163,8412674679794329354372),(1165,571984643688284192),(1166,120960977641668),(1169,120960709206164),(1173,112713432350856),(1174,3416373),(1175,15973761159),(1176,238052790648870),(1180,139649251532840),(1182,1031445275242373253),(1184,1017935026519163058),(1185,1720444885033213983),(1186,959379434061930644),(1187,108312969494662),(1192,132506319446217),(1202,9298240002969432588484),(1203,3449129),(1204,68916815457832183499653268),(1206,175930383663136),(1214,4686035995257209143328),(1217,37783433390988081404280864),(1218,4612235516959112167456),(1222,1441220603456757785),(1223,95668787273879),(1224,1148555359906676799),(1227,7379454324941129851014),(1229,1013429776953188485),(1236,123159530102809),(1238,15167725703),(1241,125909249663140),(1242,2548009),(1245,345766766479607484551960406334024570699908),(1249,11275534389),(1252,123159665344537),(1259,131951059410985),(1263,15973785798),(1264,1135017067729715261),(1266,125355601207437),(1267,76170591758968490734878868),(1268,4624854909797813294788254985568404),(1270,15973638342),(1271,31434358922440823179313160),(1272,59847953106111429574983815),(1273,4686036008453496340512),(1274,8412697195593711812805),(1275,557137400726875964603970633879),(1279,118211594150023),(1284,112713431916677),(1286,8412670171246765342852),(1287,154489907298326),(1288,124258102870150),(1289,72543814246074809807143048),(1293,114362699792517),(1294,8412670175095459225798),(1297,1144052860663341242),(1300,963857187447447575),(1301,1144046262788169902),(1303,1396180759026589721),(1306,7674638256168252850309),(1307,170426852696089),(1309,15973761150),(1310,17114710242),(1312,7859218307238809895077),(1319,124258706907271),(1322,15839568036),(1323,15839568068),(1325,118211460276420),(1328,137454323122354),(1331,120960574963845),(1334,140202900840649),(1335,756690507694317608),(1337,981897982155915292),(1344,115457101795695841719599151),(1346,118210990473352),(1350,8892407096758819389576),(1351,118211594543254),(1355,4353710857561055690774),(1358,118211258949768),(1359,210015244755038),(1363,1441220604396281881),(1369,15369535652),(1374,8892348559309915103394),(1377,71939277558301698171330695),(1378,1013431426018943123),(1379,623994323798635252136325742724),(1390,1080967826297438376),(1391,1076474121133744278),(1394,132505044328614),(1397,1144046261915467942),(1400,15168315599),(1404,65894242622850079749456006),(1405,1396185709312122905),(1406,108863665012870),(1410,517249969382001811664936694590546565816366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562335 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e3a058c99b1435 0x143432984bf03de 0x28742ba82c90b66 0x2834388807500a2) (w 0x7dc0bf80b10276 0x32203ac36f0002 0x5ec03a40c5859e 0x754379857480eb)) (q (w 0x13c02680510bda 0x1360588a0d0e22 0x22c4f48031011d 0x28340268113071a) (w 0x7dc03a80630162 0x17f43018601018a 0x57405280850c76 0x28408483110002))) (q (q (w 0x224040866d0012 0x1cbc4544031859e 0x4e446a86fb097e 0x2a04582404d86de) (w 0x23cc46f85e70616 0xe0c37d86fd11ba 0x18e1b7861d0006 0x144c03184bf0e5d)) (q (w 0xb3c018804d0a1e 0x4e430c80810212 0x2400080890142 0xc425f88908063) (w 0xc604480010142 0xc4401884bf1059 0xc600080890142 0x26a2026c0851439)))) (q (q (q (w 0x22405080310cd6 0x198c4d440318002 0x22400080a10062 0x1ccc23080d28063) (w 0x54c0a8852f0cda 0x1bc402d40758a6e 0x2a7c026877d0bba 0x1434004866d08b2)) (q (w 0x1d43f5836d0212 0xf3415486010966 0x8fc484405b80da 0x19644558575059e) (w 0xdb40f3805b0cc2 0x441880750fd6 0x1804259806d0262 0x37202dc3cd0552))) (q (q (w 0x21629e85c7057e 0x263c13082b701b9 0x13c04580850aea 0x296c1f5804d0836) (w 0x8b42a085430162 0x16c33586630e4a 0xf3403686010966 0x57404080310552)) (q (w 0xc604483110002 0x149c0ca801b02a9 0x21b4392822d0f16 0x574154847d00da) (w 0x4e4514404d8002 0x1df4351816700b7 0x41c2ba85b30c96 0xfac010806100a2))))) (q (q (q (q (w 0x3e41e881f3002e 0x150c2ea849f0e3e 0x185c286853f0a82 0x2422010c8fb0ef6) (w 0x16c040c36f0eae 0x11ac042c10700b7 0x15d411f805107d6 0x4c0c282790b8e)) (q (w 0x1524194408f87a2 0x144125805507d6 0x1e0202ac3d100b2 0x1ae390806b131a) (w 0x1ac3ea83450385 0x11ac26a877d0e0a 0x5cc34d406b8c3a 0x15ec32e40a18c3a))) (q (q (w 0x227c44c836f13ae 0x2840b38139105e 0x7cc1f581e100c2 0x15d42d9806b0a96) (w 0x3e4093808f00aa 0x13b42fe849f09ba 0x67c1e880170a56 0x843bd8617042a)) (q (w 0x198c0048311009a 0xc43358669000a 0x6a010c0010112 0x8438f85d509da) (w 0xc447d877b0cd6 0xd1445440218112 0x237c2ad88330fa2 0x1563be87750e0a)))) (q (q (q (w 0x15d422280bd0cf5 0x23e1a2881880d7 0xdbc26a80550faa 0x1ac2d980558c3a) (w 0x175426f853f09f6 0x40ae871f0116 0x19a40cf80050622 0x198c004866b042a)) (q (w 0x22e1e5845307d6 0x16cc26f84fb00a9 0x1543048188814b 0x227c44c87cd0632) (w 0xa7c09c827d1136 0x49c0f080a702ce 0x152c07c83030602 0x10fc05080a5093e))) (q (q (w 0x24c2ba85b30b8a 0x18404581f300a2 0x109422983cb07d6 0x1dec47d85ab0042) (w 0x67c00280010006 0x185c33582150cd2 0xc402686630012 0xe6a010c0890622)) (q (w 0x180402386290252 0x1c4457c404d8902 0x42045c45f08a6 0xe6c50884f70796) (w 0x12040458047009a 0x854010860108fe 0xc404483110cd6 0x12403288a48043)))))) (q (q (q (q (q (w 0x1c0446f835502e2 0x22ac390838b0dfa 0x77419981070212 0x196c32c88e1060a) (w 0xfb451e802b0b66 0x2824208866d0412 0xf2c01180110a02 0xe6c50881590e76)) (q (w 0x137c188800102ba 0x11f423f86010c0a 0x85424a84970902 0xf444d683e88047) (w 0x12600884008057 0x4e41a281eb0319 0x140c08488970f9e 0x199c33080090092))) (q (q (w 0xac50880230796 0x11fc23e8481092a 0x137c18880010c02 0xae14a87328047) (w 0x22ac026c5930bd1 0xd144f980090cc2 0x1963e7860903d6 0x13cc0848831114a)) (q (w 0xeb4399801b09e2 0xf2c1e8802b074e 0x23ec26f83110002 0x194084402b8046) (w 0x137c00084f109e6 0x1ce42f3855880cb 0x25b437d86fd11ba 0xdbc167857b0436)))) (q (q (q (w 0x7ac48288ab02fa 0x1f3c31986670c8a 0x15341cf80010a16 0x6c01580131422) (w 0x20c41d688a500ca 0x22e14a83a70622 0x16fc0be88271481 0x634336833308aa)) (q (w 0xccc2ec40938c92 0xb3c2c9857b004a 0x24c00486611156 0x18241888831022e) (w 0xa541d688a50212 0x4440d580cc804b 0x5ec01d89e90cda 0x79c0f787eb0f22))) (q (q (w 0x22c282802503c2 0x4c01584df0002 0x19400d811705d2 0xc4441883ad114a) (w 0x225a012c295074e 0xee098813900da 0x961888001004a 0x215a045ca6f106d)) (q (w 0x9c281829b08ae 0x7bc3e78791024e 0x2644004409383d6 0x4e404080a19212) (w 0x15d444b85fd047e 0x10d443689d70ade 0x5c219845708aa 0x29e41880010822))))) (q (q (q (q (w 0x14143f5820915bd 0x170c004866d06e6 0x15d457288970b66 0x14400b82cd00da) (w 0xfac1d38791009e 0x57405383e503e6 0x2292053c8310002 0x29c2788065033e)) (q (w 0x9441887330126 0x8c47d802b043a 0xc404483110002 0x4e40b340238042) (w 0x1b437f88970d3a 0x1e44030804f0f0e 0x20c400081f307d6 0x12a444b402587a2))) (q (q (w 0x8fc0a283871212 0x242ba861706de 0x1e4433085dd059a 0x164c0e8402b88e6) (w 0xac23688ab0af6 0xf444188345004a 0x8fc2f5891a804b 0x171c39c85750aaa)) (q (w 0x16b44b6826f0dfa 0xb3c2bd854d0b22 0x189c455852b0c8e 0x42448286670cbe) (w 0x22941e887cf004a 0xe5c07c8301024e 0x23ec24f839f075a 0xff41fc847f123a)))) (q (q (q (w 0xc44418880f0baa 0xae01d8000804b 0x51401b804f00a5 0x1fa01dc47d00da) (w 0x1faa029c04f00b2 0x275c194800906e6 0x17142e184430412 0x5c0f9843f15ca)) (q (w 0x127c1d3885f024e 0x15d430085b3093a 0x20c4000815d0ae6 0x14c188803b112e) (w 0x17f4050403b804a 0xddc2b7808113ae 0x5c42f84550866 0x1441f5892b07d2))) (q (q (w 0xac418803b047e 0x23ea012c0250622 0x9450887330c02 0x432012c5d50622) (w 0x9c00b402b875e 0x49c4a2829b08ae 0x7ac0f787cf0f22 0x439983d1004a)) (q (w 0x8c188802b0baa 0x8604480310042 0x1b1a011c4c1112d 0x4399883d08fa) (w 0x196422c40258baa 0x2018c3bd0057 0xc42ba403b8d8e 0x1aec0a289ff006e))))))) (q (q (q (q (q (q (w 0x94005803b08fa 0x19042ed866c8063 0xc0c4018a610ac6 0x1462a8849f05fa) (w 0x14e2df82a30cf1 0x18630284990abd 0x19625283031565 0x19b41a880610c8d)) (q (w 0xecc398854f04fa 0x11fc02980650932 0x92c02885ff0c0a 0xc42a889df0dba) (w 0xea00ac025002a 0x5600a802507ae 0x9bc24f830301bd 0x174151842f08fe))) (q (q (w 0x17542a8873b07aa 0x19a4032866b042a 0xbf40e780de804b 0x1f32018c49f0606) (w 0x202028c61d011e 0x1463a280510272 0x1440fb820300b5 0x181424c873105b6)) (q (w 0x8fc2a581e10062 0xff452784350b66 0x14ac4ef86dd0cca 0x198c0848009004a) (w 0xecc43889ad0cd2 0x42a8873b00ca 0x19ac10a83110baa 0x3c0e14025802a)))) (q (q (q (w 0x13541b7877d0e0a 0x36c11c83050666 0x2bac2d9853d04de 0x14ac02b805d0ae2) (w 0x2c0048001135a 0xef41fa840f0836 0x245c25286050c02 0x1874012866b024e)) (q (w 0xc4433481090012 0x15d2007c00b002a 0x2a2018c5b307ae 0x23a4167856b0672) (w 0x1f043e888b31176 0xc3e487d30faa 0x237c3fb8aa706de 0x1dd438286f10d96))) (q (q (w 0x130444f40538efa 0x237c36f875d0cee 0x21f4260889880af 0x15c251883480b7) (w 0x1bf446f805b0eba 0xdbc30e8345070a 0x1f2426087cc80af 0x152c0f0805700b7)) (q (w 0x22044f088a880bb 0x235426086fb1056 0x2030c13906de 0x185c029405d80ba) (w 0x1804497405386de 0x13542d9839f093a 0x42400480530c3a 0x19633580010cd2))))) (q (q (q (q (w 0x14340c881eb00ad 0x4240048053153e 0x85400580010cd2 0x64402d80650cd6) (w 0x240298a9f0a1a 0x2c00086690212 0x94007866b042a 0x22401080150622)) (q (w 0x10343b485b8801f 0x161c4c187e309aa 0x17ac47988d511be 0xfc54b86fb0dfa) (w 0x185c0018385031a 0x239a02bc36f0c3a 0x15c0f0854b0a52 0x1094199834f0542))) (q (q (w 0x174286806080af 0xc44000813900ae 0x15e084866b042a 0x16e44c8289113d) (w 0x19ac1888057105e 0x2bc419980090212 0xc141cf80330092 0x11fc23e84a5013e)) (q (w 0x4a431e86050c02 0x1754007871f107a 0x5433480250cd6 0x52007c0890042) (w 0x224010800f0cc6 0x164c0f58982801f 0x24e441a87c10c12 0xd143e640159066)))) (q (q (q (w 0x560458014804b 0x2782024cac30f79 0x13e423e80250982 0x16cc024405789f6) (w 0x14c1a280551286 0x1c7c012801707aa 0x85400081290682 0xc344da825a8093)) (q (w 0x10f411f80d700a7 0x180c57e88e30aee 0x4e418280a505c2 0x2c01c802d0066) (w 0x245c2508969004a 0x57402b804900ee 0x151427b84ed09be 0xb7430b853f0a8e))) (q (q (w 0x2430e80150946 0x13e427d81090cc6 0xccc33580010622 0x238c11f8052804b) (w 0x251c347830505c2 0xce251800102ba 0x61c06181070101 0x36c13c823f056a)) (q (w 0x265c03485770ae2 0x1814300830513ca 0x57421e80330942 0x198c00486170622) (w 0x19ac16e871f0022 0x1da019c0010272 0x41c0c6404988fa 0x111405b80c100a7)))))) (q (q (q (q (q (w 0xf5402d8139014a 0x13b426f80170a32 0x5429f854509ee 0x42433180090c3a) (w 0x418884f909f6 0x1f5202ac0250cd6 0x63428781eb00c6 0x4e430b806113ae)) (q (w 0xc4421e806a80af 0x425080570d16 0xb7438f81290622 0xd7c56e4057884a) (w 0x542228a350066 0x42433180090c3a 0x4409480010622 0x17633582dd0e3e))) (q (q (w 0x17421e80bd121d 0xb7438f80110622 0xca4029405d8cd6 0x27b421e803306be) (w 0x29402b860100ba 0x12402d81590272 0x15438f81290022 0x57416e8015004a)) (q (w 0x19ac18884df0002 0x151427d84f709da 0x2430e853f0a8e 0x9627c81090cc6) (w 0x1a453082791445 0x154438f820f05d2 0xac408380508067 0x26b400082db0156)))) (q (q (q (w 0x1262a8892f0b66 0x158c14e80d90109 0x8fc56f80490466 0xf54217844301ce) (w 0xcc527892f135a 0x259424a82a3045e 0x240128551034e 0x433185450a8e)) (q (w 0x13dc276866b0622 0x9627c810909f6 0x42200bc0170b19 0x22ac45287cf009a) (w 0x59a019c8310002 0x41c418878d141e 0x13c48b828f01f2 0x14d410381550016))) (q (q (w 0x2428684330882 0x2a3c29986bb0262 0x225c00b847d07a6 0xcc10b84f10a02) (w 0x9426f815d05ba 0x28f2019c3110002 0x1ccc33682e91006 0x11f407081a10f4a)) (q (w 0x21ec35480230622 0xcc2a88001004a 0x9f417d81d68047 0x176c1098a550e9e) (w 0xce14385510b82 0x8fc0f5834512f9 0xcc2b887cf0212 0x142c26f80010aa2))))) (q (q (q (q (w 0x27ca019c6610012 0x4240f583450c12 0x12600088a50f9e 0x199c33080090066) (w 0x3c01284df0046 0x1cca011c0890042 0x18042bb892f146a 0x117405d868f0942)) (q (w 0x79c0f787eb0f22 0xab2019c5bf03c2 0x1a4218826f01a2 0x1282026c5bf0ade) (w 0x180418289170072 0x27cc199804d0c06 0x42442b86090066 0x9426f82dd114a))) (q (q (w 0x198400483110002 0x12045118a608067 0x1a4399827905d2 0x1aa442b85bf125e) (w 0xc4433080330aa2 0x42c1514033804a 0xe62a889650cda 0x28f430085330075)) (q (w 0xb7400b866d0b86 0x13cc28180330072 0x940118505024e 0x3e0108089001e) (w 0x2224011c4c310f5 0xce2608000804b 0x19741a1808d0edd 0xdbc0dc815b037e)))) (q (q (q (w 0xb3c30780030c2e 0x1dbc36580668073 0x198c004815b0072 0x21fc43e80010cee) (w 0xe644082cf10ee 0x149c2f88a2f0fc9 0xee1b786170a1a 0xe4026c6690211)) (q (w 0x13fc2f487ca8073 0x137c44584690b26 0x13bc00b40518986 0x5a029c4ff158a) (w 0x14400240178036 0x1b52028c00109fa 0x17940d7405588ce 0x4261803880af))) (q (q (w 0x7f4028827080b7 0x107c3f3850d08d2 0xa4098813505aa 0x23cc4b387f7008a) (w 0x27bc37d86ff11ba 0x4037800312da 0x222c446836f0c2e 0x26c02b4029859e)) (q (w 0xa6402a800b0246 0x1f2c3f380530a4e 0xa40f081eb03ce 0xa644882150002) (w 0x4fc2d9865d0099 0x12e4098804b047e 0x401483d30a46 0xb3c445836f0c2e)))))))) (q (q (q (q (q (q (q (w 0xcc44340299122 0xce00084c3001e 0xcc43c84bf10ed 0xce000800f0042) (w 0x20ac251803910f5 0x6cc55940398622 0x7840ed4045846a 0xb3c45483890666)) (q (w 0x2452025c00906de 0x96c09887e500aa 0x8fc15a8307146e 0x19342d9857100d2) (w 0x237447989670076 0x50c02586fb0dfe 0x18741b781930f92 0x8b400480bf0c2e))) (q (q (w 0x21dc0ae887b0cc6 0x20ac44082cf1106 0xc4400080390aa2 0x172c0df82048077) (w 0x193454081770b6a 0x1bec37e88f311be 0xdbc0c987c90096 0x2433686170c3a)) (q (w 0x2204167887f0006 0x220c43b860b1056 0x12c331887a8097 0xe618880390076) (w 0x198c01dc4c31111 0x13601c80010097 0x298432b878300d1 0x1c7c26282e9090a)))) (q (q (q (w 0x8b410a841f008a 0x1462a888710622 0x1e0c2c7827900d1 0x2b1c17483f914c2) (w 0x15e05f85510e3e 0x158c1fc81410b5d 0x12c402b8235008a 0x2fc116887100a2)) (q (w 0xc442a8804d0cda 0x222c09787ca808b 0x16c44880290f1e 0x187400a88b30012) (w 0x418881090012 0x6bc04d8470802b 0x1d22026c00b0bca 0x105404881b505fe))) (q (q (w 0x152c0268055081e 0x54029811303ee 0x574331822d0a4e 0x11401c83110002) (w 0x149c0cd40158016 0x85415d8153002a 0x13600080390076 0x1e3c3f384791115)) (q (w 0x241b7805b0052 0xa6188800110c6 0xa441a805b1121 0x15e441940298622) (w 0xa2028c4a3106a 0x42401d8663009a 0xe402280510002 0xc44010800f0066))))) (q (q (q (q (w 0x540de404d8112 0x42410a866d0052 0xc4401c804500a2 0x8401c804d0096) (w 0xcc0448001001e 0x21ec01d8000802b 0x54010800f0cd2 0x43358024802b)) (q (w 0x3e00a800f0042 0x135200ac5511365 0xcf430d40218dd6 0x13d42838016804b) (w 0x19440a280308053 0xdc533850d072e 0x199c10a847d0d62 0x140400b40318012))) (q (q (w 0x1bc404b403389e2 0x27fc01887eb0efa 0x1f3c05189030a0a 0x2423e836f004a) (w 0x19a432f81cb1156 0x40ae86110d86 0xc6333800f05de 0xdc39980cb0545)) (q (w 0xc5c01983ab038e 0x229423e855101c2 0x40ae86690396 0x199c10a800f05de) (w 0x8a018c0310d86 0x8e01880010cd2 0x11cc0aa802900f9 0x28341f5800d0866)))) (q (q (q (w 0x47c12482631256 0x180418d818f0966 0x197c2458667044a 0x943e783cd062e) (w 0x5740e5890506de 0x18cc018861305de 0x8c3348001001e 0x4b407b83e88053)) (q (w 0x154438983ef0fc2 0x22ac18b83cd0052 0x8c334865f0396 0x57433380310916) (w 0x8e00782ef0002 0x10d4515852d002d 0x1c4c12383eb0bba 0xb443f088090166))) (q (q (w 0xeb44e44029879a 0x1544014802312ca 0x83452b40318002 0xc5c38980310752) (w 0x3c177800102ba 0x1c4c21c8a568063 0x57400782ef062e 0x17744ef40338002)) (q (w 0xbac0d2403987be 0x1ccc00c8abd008b 0x168c0198039008e 0x3c44a8831707de) (w 0xbbc0ae85510062 0x12200cc001001e 0x8c013849f09be 0x3f2018c6610012)))))) (q (q (q (q (q (w 0x229c3e7803383d6 0xc408a81090073 0x640118001001e 0xc63308009090e) (w 0x225c3f5876105ad 0x3c17780010212 0x241c0b840478046 0x1f3c3b085930ff6)) (q (w 0x137c08488ab114a 0x3cc07684dd004e 0x28f432a88030cb2 0x3c17182ef0cda) (w 0x12e24380230002 0x12a013c115004d 0x3400c83c10062 0x1dac13640318036))) (q (q (w 0x12e243849d0942 0x272448582631509 0xbbc000815d062e 0xc4025804d801e) (w 0x299a018c01b008a 0x2022c47f1282 0x146268804b9392 0x14e2b785dd1439)) (q (w 0x19b402983cd1391 0x1341e0801100a2 0x13600080190046 0x9a406a81d9008d) (w 0x1462ee856d08e6 0x14451e80490011 0x2b426f84cd006a 0x128407982ed064e)))) (q (q (q (w 0x1141f6847f093a 0x1ccc0418011075e 0x8c1e683d102b2 0xbbc18b80310032) (w 0x134000815d001e 0x98c3df87928023 0x4410e85730492 0x5740188317009a)) (q (w 0x4600782ef0002 0x444a88a6d0cd9 0x2e43f540118046 0x215c296852f0012) (w 0x8c00780010212 0x12cc50e84330a1a 0x180400c804b079a 0x98c18b40318022))) (q (q (w 0x10fc219857507d6 0x400782ef02ba 0x63a01ac3cd0966 0x299c0748397028a) (w 0x13340048923006e 0x12cc01a84910a5a 0x86400783cd0636 0x1e454640458c02)) (q (w 0xbe410d83170cda 0x16cc325877d0dca 0xb8c177815d0aea 0x3c30680230002) (w 0x13630b864907a2 0x5740268249062d 0x1434000800f05de 0xc5c1248574809b))))) (q (q (q (q (w 0x3e402680090cb2 0x40ae84cd093e 0xc4300800f05de 0x1361e880110922) (w 0x22aa028c4f3008d 0x1b8439e88a505e6 0x14424f80f905f2 0x33c4f882690436)) (q (w 0x1e41f5805f1426 0xb8c33083170492 0x64022854d0c02 0xb141cf83d10c1a) (w 0x1244018800102ba 0x14e008800f05de 0xf4418b816d0cd9 0x40ae802300a6))) (q (q (w 0x1fea029c00f05de 0x22ac3e785930236 0x127c26f8055914a 0xfac2ba812b0bba) (w 0x55c02780590912 0x2c1e8804d00a6 0xb8c177815d0026 0x18042fe8001001e)) (q (w 0x124400c8031008a 0xb8c02a40138022 0xe5a026c001001e 0x127c53384dd01d6) (w 0x5d402684df093a 0x13e00486610a62 0x299c1cb8027008d 0x13e0278051093a)))) (q (q (q (w 0x8c26f84f30091 0xe5c01380388093 0x3c024849d14ce 0x1244009804f0002) (w 0x11430082190bfa 0x4e00c80110062 0x22943c882d30085 0x98c1bb8897114e)) (q (w 0x19b412785c30aea 0x7d407184df062e 0x3c177815d07f6 0x11410c80230002) (w 0x2b400983cb0032 0x172400886010062 0x19b41248220804f 0x5742e48027062e))) (q (q (w 0x8c00782ef0002 0x21aa013c0130796 0x22ac1e58ae508aa 0xbbc000815d062e) (w 0x11a01cc013001e 0x10cc21b82090e1a 0x15d413183eb06ee 0x11418b866d0b86)) (q (w 0x279c09585c90796 0x299c000815d07fa 0x8c01c80270a16 0xc400886010026) (w 0x8c084800f05de 0x4e01181088023 0xe9c01b841114b5 0x242c1318a9c804f))))))) (q (q (q (q (q (q (w 0x24330804c8063 0x187401088168073 0x10e04380708043 0x24b446f82270d55) (w 0x27437e861f0896 0x164c1698277130a 0x8400486611156 0x3c19f88a70006)) (q (w 0x28ea022c00103de 0xdac022836f0b66 0x1e440f78a97007e 0x27241d3833f0086) (w 0x44201800f05c6 0x186400c88a50026 0xc400088970272 0xac2ba40318022))) (q (q (w 0xc6c259826300ea 0x4401183cd153a 0xe2015c0310c02 0x137c28181ef13e6) (w 0xe9c021849d0f22 0x180419f802b0096 0x4400c80010062 0x4600780130c1a)) (q (w 0x57400889c3001d 0x19ac44840118002 0x183400081e5020a 0x8c002836f067e) (w 0x19ac44f4013801e 0x227a009c0110026 0x243308891097e 0x82009c0010026)))) (q (q (q (w 0x198c004861d0082 0x237446f86fb0556 0x4e40fc888f0dd2 0x1400780010033) (w 0x22010c0230022 0x4140fc8663015e 0xcfc0098021110e 0x440028001001e)) (q (w 0x26ec2e340138046 0x1e41fe807b0aea 0x7d404c83d10492 0x23a2010c4fb005e) (w 0x18ac37487d111be 0x1f3407c8afb018e 0x19ac1778021015e 0x241b78025067e))) (q (q (w 0x44002860d0cc6 0x86000800f0046 0x3e424f87850e3d 0x79427d802f1042) (w 0x94010889f0faa 0xc5c004833f06de 0x574009866b0cc6 0x1430682ef0002)) (q (w 0x1600780230022 0x11f401a866b002d 0x4e0088725004e 0x18ec0048263036d) (w 0x5743358663062e 0x283400782ef0002 0x1c9405880290026 0x1600283cd0022))))) (q (q (q (q (w 0x2224008c8170241 0x4e0008165001e 0x1fec36d88dd0021 0x21ec000800f05c6) (w 0x140b280130986 0x4243fd86db11ba 0x400782e30046 0x1b8c35081028023)) (q (w 0x400782e30ff6 0xe942c980948027 0x1c24440840b02f2 0x19bc33584930d4a) (w 0x132c00f84750ee6 0x6640ce85270532 0x4cc09b81630fca 0x20140098131026a))) (q (q (w 0x139c261887910f6 0x183408080050006 0x1b8c39186830692 0xb8c01181090ff6) (w 0x4e0088001001e 0x185c30e88e90729 0x19ac44886630012 0x132c00f847506b2)) (q (w 0x4dc3f385270532 0xc09881350266 0x3c30682e30002 0x7ac0b3401f900e) (w 0x4c4448887003e 0x1b94350876f0022 0x1fec1a486db0dc6 0x40401182e30212)))) (q (q (q (w 0x27d2008c00f0002 0x27dc27684f70546 0x1435d830f0d62 0x11f4117866b042a) (w 0xecc47487ec8027 0x13dc04b849d0fde 0x147429280170012 0x11f411780130a4e)) (q (w 0x5e335800f0002 0x1dbc00b889b0065 0x1fec36d88dd0dca 0x3c1a4800105c6) (w 0xda00bc1210022 0x5c43e2839f09be 0x1cf41a485930af2 0x1fec372876f0dc2))) (q (q (w 0x3c17180230212 0x7e002887b0002 0x69c07788cd0fd5 0x1984455801f114a) (w 0x1fec49686fd0692 0x3c17180230212 0x2200fc80f0002 0x229c44b801f0066)) (q (w 0x440078001002e 0x552008c0230212 0x2c15e8a8f000e 0x11f4000815d001a) (w 0x2084281801a800f 0x53c2de400b8196 0x1c7c1cc83f707fe 0x2e23e85b30016)))))) (q (q (q (q (q (w 0x3610a85db0425 0x29cc3a7841d006d 0x2c00e80cb0546 0x11f40e380e1001a) (w 0x361d58551001e 0x14943de80b90011 0x4009850d0a4e 0x130c3e54017801e)) (q (w 0x1400087c9002e 0x2bc26188808037 0x761b7833f020a 0x260c3b7815f05e1) (w 0x164c05788eb003f 0xdbc00e888b1122 0x430e866b067e 0x8c084860d000a))) (q (q (w 0x49200ec121001e 0x2405c87ef067e 0x1434293852501f2 0x13ec009866b1246) (w 0x4007801b003a 0xa4a009c0230212 0x143407c86310d0e 0x11f40038191122e)) (q (w 0x1874007833f000a 0x21ec00080090076 0x8c084880f000a 0x21ec26180008037) (w 0x79c184401d800a 0x245c07780f90fd6 0x74444847d000e 0x203c3e7833f0036)))) (q (q (q (w 0x1400082e30026 0x3c01181090c1a 0x340d0800a8027 0x1544007847d000e) (w 0x40858a3d0076 0x1443d80130aa2 0xa02005c7cf101e 0x1b9405a86fd0ede)) (q (w 0x236c27284e1125a 0x185c19f860d0006 0xe5a006c36f0c3a 0xdc41083170756) (w 0x137c0068889000e 0xcfc005800900e6 0x57440788a70f9e 0x183400082e305de))) (q (q (w 0x154c00780230212 0x1c7a003c0130aa2 0x19ac00b81c71042 0xcfc03984df10e2) (w 0x198c00485510c1a 0x41a005c00f05c6 0x10bc2b881e10ece 0x99412f82670cfe)) (q (w 0x5421082bb0436 0x3c1718ac70e3e 0x19ac00280230002 0x241b7855110e2) (w 0x24c43b7400d8cc6 0x164438a8637047e 0x2acc00a8563005a 0xcfc005800d0462))))) (q (q (q (w 0x3c306802305c6 0x198c004861d0aa2 0x4240098007062e 0x3c177800102ba) (w 0x2003c0110046 0x1c00288790316 0x23a400f80ae8017 0x198c004861d06de)) (q (w 0xcfc30680010b26 0x2284335889f001e 0x9fa006c0070046 0x16cc057864d01f6) (w 0x93c30b861d06de 0xc5c004803d125e 0x154449e86630e56 0x19ac44f800d1132))) (q (q (w 0xcfc00584fb1042 0xb8c177815d0006 0x183400887cd0002 0x3c01180071142) (w 0x1304001c007112e 0x6443d40078002 0x14001800f0002 0x60118109000e)) (q (w 0x1c440866b10f5 0x1000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h48 h64 h115 h116 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562335 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,Z816,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z182,Z4110,Z182,Z182⟩,(R u21 Z1080 21),(R u121 Z2100 121),Z3333⟩,⟨Z471,(R u92 Z1326 92),Z2372,Z3617⟩,⟨Z651,(R u32 (R Z1627 u28 28) 32),(R u37 (R u21 Z2710 21) 37),Z3896⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4015,(R u1 Z36 1),(R u1 Z36 1)⟩,Z897,(R u101 Z1941 101),(R u57 Z3112 57)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,Z1129,(R (R Z2167 u108 108) u122 122),Z3437⟩,⟨Z501,(R u85 Z1478 85),Z2412,Z3708⟩,⟨Z705,Z1723,Z2791,Z3922⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4039,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u27 Z941 27),(R u101 Z1999 101),(R u128 Z3186 128)⟩,⟨⟨Z344,Z4160,Z344,Z344⟩,Z1182,(R u44 Z2232 44),Z3508⟩,⟨(R u27 Z531 27),(R u32 Z1514 32),(R u128 Z2469 128),Z3816⟩,⟨Z747,Z1763,(R u115 Z2839 115),Z3943⟩⟩,⟨⟨⟨Z141,(R Z4086 u48 48),Z141,Z141⟩,(R u92 Z1020 92),Z2049,(R u128 (R u124 Z3295 124) 128)⟩,⟨Z405,Z1235,Z2335,Z3568⟩,⟨Z570,(R Z1552 u96 96),(R (R Z2588 u116 116) u122 122),Z3868⟩,⟨Z777,Z1848,(R u128 Z2899 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z829 u96 96),(R u37 Z1911 37),(R u57 Z2951 57)⟩,⟨⟨Z187,(R Z4115 u48 48),Z187,Z187⟩,Z1102,Z2112,Z3378⟩,⟨Z478,(R (R u27 Z1363 27) u28 28),Z2376,Z3632⟩,⟨(R Z670 u69 69),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4021,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨⟨(R Z296 u69 69),(R Z4136 u48 48),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),(R u44 Z2177 44),Z3447⟩,⟨Z505,(R u85 Z1487 85),Z2417,Z3724⟩,⟨Z716,Z1750,Z2798,Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z972 115),Z2017,Z3211⟩,⟨⟨Z358,Z4167,Z358,Z358⟩,(R u32 Z1193 32),(R u37 Z2281 37),Z3514⟩,⟨Z542,Z1519,(R u128 Z2481 128),Z3826⟩,⟨Z763,Z1796,Z2859,Z3949⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,(R Z1038 u116 116),Z2054,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),Z2349,Z3574⟩,⟨(R u92 Z594 92),(R u32 Z1557 32),(R (R Z2593 u116 116) u122 122),Z3876⟩,⟨(R u32 Z785 32),(R (R Z1868 u108 108) u116 116),(R u57 Z2915 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1933 101),(R u57 Z2955 57)⟩,⟨⟨Z192,Z4120,Z192,Z192⟩,(R u85 Z1106 85),(R u44 Z2132 44),Z3395⟩,⟨Z489,(R u124 (R u92 Z1435 92) 124),Z2398,Z3658⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),Z2753,(R Z3909 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4025 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z925,(R u101 Z1985 101),Z3155⟩,⟨⟨(R Z322 u5 5),Z4143,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1158 85),Z2211,Z3467⟩,⟨Z512,Z1496,Z2424,Z3756⟩,⟨Z720,Z1754,Z2804,Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,Z990,Z2030,(R Z3235 u64 64)⟩,⟨Z392,Z1201,(R u101 Z2310 101),Z3522⟩,⟨Z551,Z1533,(R u121 (R u115 Z2516 115) 121),Z3832⟩,⟨Z769,(R u115 Z1801 115),(R Z2881 u64 64),Z3953⟩⟩,⟨⟨⟨Z172,Z4100,Z172,Z172⟩,(R u85 Z1061 85),Z2060,Z3318⟩,⟨(R u65 Z446 65),Z1305,Z2361,Z3579⟩,⟨Z618,(R u32 Z1562 32),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3880⟩,⟨(R Z799 u48 48),(R u37 Z1882 37),(R u57 Z2922 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1110 85),Z2152,Z3424⟩,⟨Z496,Z1447,(R Z2404 u48 48),Z3665⟩,⟨Z694,(R u101 (R u65 Z1698 65) 101),Z2767,Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u101 Z1995 101),(R Z3181 u64 64)⟩,⟨⟨Z334,Z4154,Z334,Z334⟩,(R u85 Z1168 85),(R (R Z2221 u108 108) u123 123),Z3495⟩,⟨(R u27 Z522 27),(R u32 Z1504 32),Z2428,Z3776⟩,⟨Z735,Z1758,(R Z2829 u51 51),Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1011 u28 28),Z2045,(R u128 Z3245 128)⟩,⟨Z401,Z1227,(R u101 Z2320 101),Z3540⟩,⟨(R Z562 u91 91),Z1546,Z2565,Z3841⟩,⟨Z773,Z1813,(R Z2885 u64 64),Z3960⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,(R u85 Z1066 85),(R u57 Z2074 57),Z3325⟩,⟨Z459,(R Z1312 u28 28),Z2367,Z3602⟩,⟨(R Z644 u5 5),Z1595,Z2659,Z3884⟩,⟨Z808,(R u101 Z1891 101),(R u57 Z2927 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3993,(R u1 Z7 1),(R u1 Z7 1)⟩,Z818,Z1905,(R u121 Z2943 121)⟩,⟨⟨Z183,Z4112,Z183,Z183⟩,(R u21 Z1081 21),(R u121 Z2102 121),Z3337⟩,⟨Z472,(R u92 Z1328 92),Z2373,Z3618⟩,⟨Z657,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3897⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,Z898,Z1957,(R u57 Z3117 57)⟩,⟨⟨Z289,Z4132,Z289,Z289⟩,(R u21 Z1131 21),(R Z2168 u122 122),Z3439⟩,⟨Z502,(R u85 Z1481 85),Z2413,Z3713⟩,⟨Z708,Z1726,Z2792,Z3923⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u27 Z944 27),(R u101 Z2000 101),(R u128 Z3198 128)⟩,⟨⟨Z346,Z4161,Z346,Z346⟩,(R u32 Z1187 32),(R u44 Z2238 44),Z3509⟩,⟨(R u27 Z532 27),(R u32 Z1515 32),(R u128 Z2471 128),Z3820⟩,⟨Z748,Z1765,(R u115 Z2849 115),Z3944⟩⟩,⟨⟨⟨Z147,Z4087,Z147,Z147⟩,(R u92 Z1023 92),Z2050,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z406,(R u57 (R u27 Z1239 27) 57),Z2339,Z3569⟩,⟨(R u44 Z572 44),Z1553,(R (R Z2589 u116 116) u122 122),Z3873⟩,⟨Z778,Z1857,(R u128 Z2905 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),(R u37 Z1912 37),(R u57 Z2952 57)⟩,⟨⟨Z188,Z4116,Z188,Z188⟩,(R u85 Z1103 85),Z2117,Z3384⟩,⟨Z479,(R (R u27 Z1364 27) u28 28),Z2379,Z3649⟩,⟨Z671,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,Z906,(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),(R Z4137 u48 48),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1154,Z2183,Z3456⟩,⟨Z506,(R u85 Z1488 85),Z2418,Z3727⟩,⟨Z717,Z1751,Z2800,Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u115 Z981 115),Z2021,(R Z3232 u64 64)⟩,⟨Z359,(R u32 Z1197 32),(R u37 Z2296 37),Z3515⟩,⟨Z543,Z1520,(R Z2483 u108 108),Z3827⟩,⟨Z764,(R u115 Z1797 115),Z2860,Z3950⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,(R u21 Z1044 21),Z2055,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R Z2351 u48 48),Z3575⟩,⟨(R u92 Z599 92),(R u32 (R u27 Z1558 27) 32),(R u115 Z2636 115),Z3877⟩,⟨(R u32 Z789 32),(R (R Z1869 u108 108) u116 116),(R u57 Z2918 57),(R Z3972 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),(R u57 Z2956 57)⟩,⟨⟨Z193,Z4122,Z193,Z193⟩,(R u85 Z1107 85),Z2142,Z3408⟩,⟨Z491,(R u124 (R u92 Z1436 92) 124),Z2399,Z3660⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),Z2764,Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R u101 Z1986 101),Z3158⟩,⟨⟨(R Z323 u5 5),Z4144,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1159 85),(R (R Z2217 u108 108) u123 123),Z3470⟩,⟨(R u27 Z515 27),Z1500,Z2425,Z3763⟩,⟨Z721,Z1755,Z2806,Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,Z992,Z2042,(R Z3236 u64 64)⟩,⟨Z395,(R u32 Z1202 32),(R u101 Z2311 101),Z3524⟩,⟨Z556,Z1536,Z2541,Z3833⟩,⟨Z770,(R u115 Z1808 115),Z2882,Z3955⟩⟩,⟨⟨⟨Z173,Z4101,Z173,Z173⟩,(R u85 Z1062 85),Z2061,Z3319⟩,⟨(R u65 Z449 65),(R Z1309 u28 28),Z2362,Z3589⟩,⟨Z619,(R u32 Z1563 32),(R (R (R u115 Z2644 115) u116 116) u123 123),Z3881⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R u101 Z1938 101),Z3105⟩,⟨⟨Z284,Z4127,Z284,Z284⟩,(R u85 Z1111 85),Z2161,Z3432⟩,⟨Z497,(R u21 Z1467 21),(R Z2405 u48 48),Z3668⟩,⟨Z696,(R u101 (R u65 Z1703 65) 101),Z2768,Z3919⟩⟩,⟨⟨⟨Z87,Z4036,Z87,Z87⟩,Z933,(R u101 Z1996 101),(R Z3182 u64 64)⟩,⟨⟨Z335,Z4155,Z335,Z335⟩,(R u85 Z1169 85),(R Z2222 u123 123),Z3500⟩,⟨(R u27 Z524 27),(R u32 Z1511 32),Z2429,Z3778⟩,⟨Z737,Z1760,(R Z2832 u51 51),Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4083,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1014 u28 28),Z2046,(R u128 Z3246 128)⟩,⟨Z402,(R Z1230 u96 96),(R u101 Z2322 101),Z3563⟩,⟨(R Z563 u91 91),(R Z1548 u96 96),Z2566,Z3854⟩,⟨Z774,Z1818,(R u128 Z2887 128),Z3961⟩⟩,⟨⟨⟨Z178,(R Z4105 u48 48),Z178,Z178⟩,(R u85 Z1068 85),(R u57 Z2080 57),Z3327⟩,⟨Z462,(R u92 Z1316 92),Z2368,Z3614⟩,⟨Z645,Z1599,Z2660,Z3885⟩,⟨Z810,(R u101 Z1894 101),(R u57 Z2929 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3994,(R u1 Z11 1),(R u1 Z11 1)⟩,Z821,(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨⟨Z185,Z4113,Z185,Z185⟩,(R u21 Z1083 21),(R u121 Z2106 121),Z3339⟩,⟨Z475,(R Z1339 u122 122),Z2374,Z3619⟩,⟨(R Z665 u69 69),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3898⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,Z1958,(R u57 Z3118 57)⟩,⟨⟨Z291,(R Z4133 u48 48),Z291,Z291⟩,(R u21 Z1133 21),(R (R Z2169 u108 108) u122 122),Z3445⟩,⟨Z503,(R u85 Z1482 85),Z2414,Z3719⟩,⟨Z714,Z1735,Z2796,Z3926⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4041 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z959 u51 51),Z2009,(R u128 Z3200 128)⟩,⟨⟨(R Z349 u69 69),Z4163,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,(R (R (R u44 Z2244 44) u48 48) u60 60),Z3510⟩,⟨Z534,(R u32 Z1516 32),(R u128 Z2475 128),Z3823⟩,⟨Z749,Z1774,(R u115 Z2851 115),Z3947⟩⟩,⟨⟨⟨Z151,Z4088,Z151,Z151⟩,(R u92 Z1026 92),Z2051,(R u128 Z3298 128)⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1248 27) 57),Z2346,Z3570⟩,⟨(R u44 Z574 44),(R u32 (R u27 Z1554 27) 32),(R (R Z2591 u116 116) u122 122),Z3874⟩,⟨(R u32 Z780 32),(R (R Z1865 u108 108) u116 116),(R Z2908 u116 116),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3999 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u57 Z2953 57)⟩,⟨⟨Z190,Z4118,Z190,Z190⟩,(R u85 Z1104 85),(R u44 Z2121 44),Z3385⟩,⟨Z481,(R (R u27 Z1365 27) u28 28),Z2382,Z3653⟩,⟨Z672,Z1659,(R u101 (R u85 Z2745 85) 101),Z3906⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,(R u37 Z1974 37),(R u121 Z3144 121)⟩,⟨⟨Z300,(R Z4139 u48 48),Z300,Z300⟩,(R u85 Z1156 85),Z2196,Z3460⟩,⟨Z509,(R u85 Z1490 85),Z2420,Z3742⟩,⟨Z718,Z1752,Z2802,Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z983 u91 91),Z2023,(R Z3233 u64 64)⟩,⟨Z374,(R u32 Z1199 32),(R u101 Z2304 101),Z3519⟩,⟨Z545,Z1525,Z2488,Z3829⟩,⟨Z767,(R u115 Z1799 115),Z2863,Z3951⟩⟩,⟨⟨⟨Z160,Z4096,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),Z2056,(R u128 (R Z3314 u96 96) 128)⟩,⟨(R u65 Z440 65),(R Z1282 u91 91),Z2356,Z3577⟩,⟨(R u92 Z605 92),(R u32 (R u27 Z1559 27) 32),(R u115 Z2639 115),Z3878⟩,⟨(R u32 Z791 32),(R (R Z1870 u108 108) u116 116),(R u57 Z2919 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),(R u57 Z3011 57)⟩,⟨⟨Z264,Z4123,Z264,Z264⟩,(R u85 Z1108 85),Z2148,Z3412⟩,⟨Z492,(R u124 (R u92 Z1440 92) 124),Z2401,Z3661⟩,⟨Z686,(R u37 (R u1 Z1678 1) 37),Z2765,Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,Z929,(R u101 Z1987 101),(R Z3179 u64 64)⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,(R u85 Z1166 85),(R (R Z2219 u108 108) u123 123),Z3488⟩,⟨(R u27 Z518 27),(R u32 Z1501 32),Z2426,Z3769⟩,⟨Z723,Z1756,Z2814,Z3935⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,Z993,Z2043,(R u128 Z3239 128)⟩,⟨Z399,Z1214,(R u101 Z2316 101),Z3525⟩,⟨(R Z559 u91 91),Z1543,Z2562,Z3835⟩,⟨Z771,(R u115 Z1810 115),(R Z2883 u64 64),Z3957⟩⟩,⟨⟨⟨Z174,Z4102,Z174,Z174⟩,(R u85 Z1064 85),Z2064,Z3321⟩,⟨(R u65 Z450 65),(R Z1310 u28 28),Z2365,Z3591⟩,⟨Z621,(R u27 Z1571 27),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3882⟩,⟨Z805,(R u101 Z1889 101),(R u57 Z2924 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u101 Z1939 101),(R u57 Z3106 57)⟩,⟨⟨Z286,Z4128,Z286,Z286⟩,(R u85 Z1112 85),(R (R Z2164 u108 108) u122 122),Z3434⟩,⟨Z498,Z1470,Z2409,Z3670⟩,⟨Z697,(R u101 (R u65 Z1704 65) 101),Z2770,Z3920⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z934,(R u101 Z1997 101),Z3183⟩,⟨⟨Z336,Z4158,Z336,Z336⟩,(R u85 Z1170 85),(R u44 Z2225 44),Z3501⟩,⟨(R u27 Z528 27),(R u32 Z1512 32),Z2432,Z3780⟩,⟨Z742,Z1761,(R u115 Z2837 115),Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1015 u28 28),Z2047,(R Z3263 u123 123)⟩,⟨Z403,(R Z1233 u96 96),Z2325,Z3564⟩,⟨Z565,(R Z1549 u96 96),Z2567,Z3861⟩,⟨Z775,Z1841,(R u128 Z2893 128),Z3962⟩⟩,⟨⟨⟨Z179,Z4106,Z179,Z179⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3328⟩,⟨Z465,(R u92 Z1317 92),Z2369,Z3615⟩,⟨Z647,(R (R Z1601 u91 91) u96 96),Z2663,Z3886⟩,⟨Z812,(R u101 Z1895 101),(R u121 Z2939 121),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z826 u96 96),(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z186,Z4114,Z186,Z186⟩,(R u21 Z1085 21),(R u121 Z2109 121),Z3341⟩,⟨Z476,(R (R u27 Z1362 27) u28 28),Z2375,Z3620⟩,⟨(R Z669 u69 69),(R (R u32 Z1630 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨⟨(R Z295 u69 69),(R Z4135 u48 48),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1141 21),Z2170,Z3446⟩,⟨Z504,(R u85 Z1484 85),Z2415,Z3722⟩,⟨Z715,Z1749,Z2797,Z3927⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z969 115),Z2011,(R Z3209 u122 122)⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,(R u32 Z1191 32),(R u37 Z2278 37),Z3512⟩,⟨Z539,Z1518,(R u128 Z2477 128),Z3825⟩,⟨Z761,(R Z1791 u51 51),Z2856,Z3948⟩⟩,⟨⟨⟨Z155,Z4091,Z155,Z155⟩,(R u92 Z1029 92),Z2052,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z429,(R u57 (R u27 Z1251 27) 57),Z2348,Z3572⟩,⟨(R Z586 u28 28),(R u32 Z1556 32),(R Z2592 u122 122),Z3875⟩,⟨(R u32 Z783 32),(R Z1867 u116 116),(R u57 Z2914 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4000 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),(R u57 Z2954 57)⟩,⟨⟨Z191,Z4119,Z191,Z191⟩,(R u85 Z1105 85),(R u44 Z2130 44),Z3388⟩,⟨Z486,(R (R u27 Z1366 27) u28 28),Z2394,Z3656⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3907⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,Z1983,(R u121 Z3150 121)⟩,⟨⟨Z320,(R Z4140 u48 48),Z320,Z320⟩,(R u85 Z1157 85),Z2207,Z3465⟩,⟨Z510,(R u85 Z1493 85),Z2421,Z3752⟩,⟨Z719,Z1753,Z2803,(R Z3931 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,Z989,Z2027,(R Z3234 u64 64)⟩,⟨Z389,(R u32 Z1200 32),(R u101 Z2307 101),Z3521⟩,⟨Z547,Z1532,(R Z2511 u51 51),Z3830⟩,⟨Z768,Z1800,Z2871,(R Z3952 u48 48)⟩⟩,⟨⟨⟨Z161,Z4099,Z161,Z161⟩,(R u85 Z1060 85),Z2058,Z3317⟩,⟨(R u65 Z443 65),Z1288,Z2359,Z3578⟩,⟨(R Z613 u108 108),(R u32 (R u27 Z1560 27) 32),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3879⟩,⟨(R u32 Z794 32),(R u37 Z1878 37),(R u57 Z2921 57),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z270 u5 5),(R Z4124 u48 48),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),Z2150,Z3418⟩,⟨Z495,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2402,Z3663⟩,⟨Z690,(R u101 (R u65 Z1692 65) 101),Z2766,Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,Z930,(R u101 Z1988 101),(R Z3180 u64 64)⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,(R u85 Z1167 85),(R (R Z2220 u108 108) u123 123),Z3491⟩,⟨(R u27 Z520 27),(R u32 Z1503 32),Z2427,Z3774⟩,⟨Z724,Z1757,Z2815,Z3936⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1010 u28 28),Z2044,(R u128 Z3240 128)⟩,⟨Z400,Z1220,(R u101 Z2317 101),Z3531⟩,⟨(R Z561 u91 91),Z1545,Z2563,Z3837⟩,⟨Z772,(R u115 Z1811 115),(R Z2884 u64 64),Z3959⟩⟩,⟨⟨⟨Z176,Z4103,Z176,Z176⟩,(R u85 Z1065 85),(R u57 Z2067 57),Z3322⟩,⟨Z455,(R Z1311 u28 28),Z2366,Z3596⟩,⟨(R Z643 u5 5),(R u27 Z1572 27),(R (R u115 Z2646 115) u123 123),Z3883⟩,⟨Z807,(R u101 Z1890 101),(R u57 Z2925 57),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,Z896,(R u101 Z1940 101),(R u57 Z3111 57)⟩,⟨⟨Z287,Z4129,Z287,Z287⟩,Z1128,(R (R Z2166 u108 108) u122 122),Z3436⟩,⟨Z500,(R u85 Z1475 85),Z2411,Z3680⟩,⟨Z702,Z1712,Z2776,Z3921⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4038,(R u1 Z89 1),(R u1 Z89 1)⟩,Z936,(R u101 Z1998 101),(R Z3184 u64 64)⟩,⟨⟨Z343,Z4159,Z343,Z343⟩,(R u85 Z1171 85),(R u44 Z2227 44),Z3505⟩,⟨(R u27 Z529 27),(R u32 Z1513 32),(R u128 Z2464 128),Z3783⟩,⟨Z745,Z1762,(R u115 Z2838 115),Z3942⟩⟩,⟨⟨⟨Z139,(R Z4085 u48 48),Z139,Z139⟩,(R u92 Z1017 92),Z2048,(R u128 (R u124 Z3291 124) 128)⟩,⟨Z404,(R Z1234 u96 96),Z2329,Z3566⟩,⟨Z566,(R Z1550 u96 96),Z2586,Z3866⟩,⟨Z776,Z1845,(R u128 Z2894 128),Z3964⟩⟩,⟨⟨⟨Z180,Z4108,Z180,Z180⟩,(R u21 Z1077 21),(R u121 Z2096 121),Z3331⟩,⟨Z469,(R u92 Z1325 92),Z2370,Z3616⟩,⟨Z648,(R u32 Z1614 32),Z2666,Z3895⟩,⟨Z814,(R u101 Z1898 101),(R u121 Z2940 121),Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
