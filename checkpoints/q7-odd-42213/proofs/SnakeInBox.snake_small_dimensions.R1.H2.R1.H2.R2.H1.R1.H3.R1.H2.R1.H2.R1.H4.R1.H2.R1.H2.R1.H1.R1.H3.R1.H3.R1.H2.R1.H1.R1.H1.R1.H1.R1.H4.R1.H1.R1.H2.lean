import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 105014166282395) (lf 123156577386536) (lf 105014166282395) (lf 105014166282395)) (lf 12550824091) (lf 16711950551)) (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466531) (lf 126458065109076) (lf 1466531) (lf 1466531)) (lf 141300197744829) (lf 53332690034775)) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094009381) (lf 14027399367) (lf 66527500509225)) (node (node (lf 1261021641035644936) (lf 13087506460) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 132504104607889) (lf 53331750412305) (lf 2056371))) (node (node (node (lf 872488965) (lf 3522833) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 12080472116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570745373) (lf 1117015867118911640)) (node (node (lf 7379454317793297612932) (lf 3162443) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6641602578041397330052) (lf 15033262176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1614019) (lf 122610245099679)) (node (node (lf 46732801122309) (lf 3408255) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 1695939) (lf 139104396091597)) (node (node (lf 102814874558611) (lf 13087522846) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995749) (lf 132505178579145) (lf 16980598971))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 35736342732817) (lf 138551351017536) (lf 35736342732817) (lf 35736342732817)) (lf 139100905906333) (lf 53332555817045)) (node (node (lf 113810124972175) (lf 3359067) (lf 113810124972175) (lf 113810124972175)) (node (lf 57727112224777) (lf 16912449643) (lf 57727112224777) (lf 57727112224777)) (lf 14295801989) (lf 17248821469)) (node (node (lf 7822122132367603810436) (lf 126453501706256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452239) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 85837127537679366701088780) (lf 12886237248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819259543) (lf 14698602707) (lf 141304224653501))) (node (node (node (lf 13355835527) (lf 3244331) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454623) (lf 16912449603) (lf 123708011454623) (lf 123708011454623)) (lf 12953575611) (lf 121510733455517)) (node (node (lf 6493974569610265067656) (lf 3178861) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 385069) (lf 118211393151111) (lf 61029808136231)) (node (node (lf 10268893319) (lf 116558433779736) (lf 10268893319) (lf 10268893319)) (lf 91882494649641645491191824) (lf 100949364644900102929432590) (lf 13577312605488242360368)) (node (node (lf 8117414157133615939724) (lf 1335403) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16711622825) (lf 1761367) (lf 141303956250817)))) (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105014166282383) (lf 131952670539816) (lf 105014166282383) (lf 105014166282383)) (lf 35738222026805) (lf 16711868569)) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 29139809902597) (lf 136353669906516) (lf 29139809902597) (lf 29139809902597)) (lf 141300197744801) (lf 69825498701911)) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (lf 11879686309) (lf 14027399305) (lf 1941739)) (node (node (lf 10268893321) (lf 123155772080156) (lf 10268893321) (lf 10268893321)) (lf 1482931) (lf 53331750395921) (lf 137454121795762))) (node (node (node (lf 2483134469) (lf 3277079) (lf 2483134469) (lf 2483134469)) (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (lf 103916399665309) (lf 1558297154291458074)) (node (node (lf 86321394720901) (lf 3293515) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005338443943) (lf 138553498501216) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 1843297)) (node (node (lf 99516339626131) (lf 85771570872336) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 120409073901723) (lf 123155906297886) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 132505178579089) (lf 68726792364093))) (node (node (node (lf 1543577607) (lf 3293473) (lf 1543577607) (lf 1543577607)) (node (lf 53328528744465) (lf 14228676692) (lf 53328528744465) (lf 53328528744465)) (lf 9298023808194401632412) (lf 53332555767885)) (node (node (lf 927828394321764486) (lf 3293533) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 10920940888539839889416) (lf 136355548954736) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 56630687899719) (lf 17248821409)) (node (node (lf 7822230220957885309060) (lf 138548129792016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62125695688745) (lf 15906480325) (lf 131407143362735)) (node (node (lf 86322065875085) (lf 13422362659) (lf 86322065875085) (lf 86322065875085)) (lf 104465954128022) (lf 1744981) (lf 1153060609606779068))) (node (node (node (lf 7305658333200028598407) (lf 3178801) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123705863938193) (lf 116561655005256) (lf 123705863938193) (lf 123705863938193)) (lf 106115691307167) (lf 139103322218701)) (node (node (lf 7674638256168252850312) (lf 3211631) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 10994736881380318609442) (lf 1646665) (lf 130857387704486)) (node (node (lf 118208171532435) (lf 10201423896) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783057) (lf 14027448463) (lf 132507192107185)) (node (node (lf 18144022454295) (lf 16643981347) (lf 18144022454295) (lf 18144022454295)) (lf 136901614280873) (lf 14430134471) (lf 1157563659344281792)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 105565196386356) (lf 105014032031887) (lf 105014032031887)) (lf 35738221977645) (lf 16711852233)) (node (node (lf 92918464454789) (lf 3293511) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119098552453) (lf 126458199326806) (lf 95119098552453) (lf 95119098552453)) (lf 7121298999747529801888) (lf 69825498701855)) (node (node (lf 15944596496389) (lf 3391869) (lf 15944596496389) (lf 15944596496389)) (lf 11611185293) (lf 745551) (lf 1941613)) (node (node (lf 17044376608787) (lf 136349911810076) (lf 17044376608787) (lf 17044376608787)) (lf 12550824083) (lf 62128917192721) (lf 1040487))) (node (node (node (lf 9463472261) (lf 3408153) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749209) (lf 116561118134336) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138589) (lf 14832853147)) (node (node (lf 95118293049477) (lf 3293521) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419399) (lf 131956831289446) (lf 11745419399) (lf 11745419399)) (lf 11953868503918561476612) (lf 1585320401457348688)) (node (node (lf 99516339658901) (lf 92368640737296) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 7315529805) (lf 69826572574823)) (node (node (lf 981886983952629915) (lf 136350046027806) (lf 981886983952629915) (lf 981886983952629915)) (lf 846776247694688404) (lf 8855446076609906966728) (lf 1711436585126035516))) (node (node (node (lf 4764917767) (lf 3326247) (lf 4764917767) (lf 4764917767)) (node (lf 88521357631641) (lf 15435874371) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244511) (lf 53332555702301)) (node (node (lf 26939175837705) (lf 3375457) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716168319113) (lf 16644030584) (lf 101716168319113) (lf 101716168319113)) (lf 98531217785703672605851654) (lf 15235326117)) (node (node (lf 17044108140551) (lf 10200834072) (lf 17044108140551) (lf 17044108140551)) (lf 62125695672361) (lf 8707854109071898083468) (lf 1076488969238724782)) (node (node (lf 121506572230797) (lf 14362001443) (lf 121506572230797) (lf 121506572230797)) (lf 12953526453) (lf 186923151433748) (lf 1720444884026638398))) (node (node (node (lf 40133852209159) (lf 3473717) (lf 40133852209159) (lf 40133852209159)) (node (lf 123708011454609) (lf 13422649416) (lf 123708011454609) (lf 123708011454609)) (lf 1581121) (lf 121510330736797)) (node (node (lf 1812127763) (lf 3408241) (lf 1812127763) (lf 1812127763)) (lf 1532079) (lf 57729259970569) (lf 62129454243913)) (node (node (lf 14429708439) (lf 138548666662936) (lf 14429708439) (lf 14429708439)) (lf 97318390276241) (lf 16040845519) (lf 1153054011731837136)) (node (node (lf 52228882915351) (lf 1032227) (lf 52228882915351) (lf 52228882915351)) (lf 136901614182553) (lf 14430036119) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 122608365592727) (lf 116560312827956) (lf 122608365592727) (lf 122608365592727)) (lf 68723839311901) (lf 16711950489)) (node (node (lf 92919001391241) (lf 3424585) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749829) (lf 136353804124246) (lf 11342749829) (lf 11342749829)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 46730922074117) (lf 3506557) (lf 46730922074117) (lf 46730922074117)) (lf 15906218125) (lf 1695949) (lf 13429788191944845393964)) (node (node (lf 10404369013426501148690) (lf 10940039198) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328817643540) (lf 114912858284177) (lf 25233924200))) (node (node (node (lf 10000375941) (lf 3522841) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293663) (lf 12885778496) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 14698569883)) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 8486285992611741450374) (lf 16107044971) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13490495621) (lf 1585320401323032608)) (node (node (lf 117108525670533) (lf 109960827043856) (lf 117108525670533) (lf 117108525670533)) (lf 11745419407) (lf 5167947789) (lf 69826572574767)) (node (node (lf 51129237069845) (lf 11275624488) (lf 51129237069845) (lf 51129237069845)) (lf 12819308711) (lf 8855446076609772716176) (lf 141304224768189))) (node (node (node (lf 11208302727) (lf 3506473) (lf 11208302727) (lf 11208302727)) (node (lf 88521357598865) (lf 16107044931) (lf 88521357598865) (lf 88521357598865)) (lf 69823350956063) (lf 105181121517887267174711324)) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 792726454291169416) (lf 127008023060679) (lf 15168209060)) (node (node (lf 87421443301523) (lf 105563317338136) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 7449747535) (lf 13577312605488510992464)) (node (node (lf 103914386137229) (lf 15435874339) (lf 103914386137229) (lf 103914386137229)) (lf 12953526441) (lf 14832804037) (lf 141304224686305))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 40133852209157) (lf 40133852209157)) (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (lf 11806208975238779502624) (lf 8265136760400524181660)) (node (node (lf 10403111059) (lf 3506545) (lf 10403111059) (lf 10403111059)) (lf 3288703013) (lf 12101532530700077023240) (lf 57731273269289)) (node (node (lf 18143619751945) (lf 10940022812) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833297) (lf 1712209) (lf 1153054011731607728)) (node (node (lf 52231030431767) (lf 13087604776) (lf 52231030431767) (lf 52231030431767)) (lf 12685107355) (lf 14430150857) (lf 3227907))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 88521357582479) (lf 126455112319016) (lf 88521357582479) (lf 88521357582479)) (lf 16845856923) (lf 15101255833)) (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1859747) (lf 14227955796) (lf 1859747) (lf 1859747)) (lf 106115691389105) (lf 69825498701915)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (lf 3020201997) (lf 13490512009) (lf 108807751488355205487591464)) (node (node (lf 1261025489527685128) (lf 109961632350236) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 7084346957107568115856) (lf 53331750395977) (lf 1859795))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 15772057652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187765) (lf 1794139)) (node (node (lf 15944059559941) (lf 3195211) (lf 15944059559941) (lf 15944059559941)) (node (lf 1368103) (lf 15772418144) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 122609976598687)) (node (node (lf 83418980840616371454885892) (lf 3473791) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719375) (lf 1794255) (lf 139104396091565)) (node (node (lf 120407060603027) (lf 109961766567966) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 114912724066449) (lf 16846119099))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 53328528777233) (lf 12885934144) (lf 53328528777233) (lf 53328528777233)) (lf 7084401006900703232156) (lf 68725987057755)) (node (node (lf 96217938911367) (lf 3391835) (lf 96217938911367) (lf 96217938911367)) (node (lf 57727649128457) (lf 16913358972) (lf 57727649128457) (lf 57727649128457)) (lf 7822338331541218279556) (lf 15101304993)) (node (node (lf 7822230220957885309074) (lf 9664552976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8781505959783715618958) (lf 15906513101) (lf 132507192058063)) (node (node (lf 85837127663781805736280084) (lf 548899) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12013854871) (lf 14430134419) (lf 139104127525053))) (node (node (node (lf 11208417415) (lf 3260715) (lf 11208417415) (lf 11208417415)) (node (lf 88521223381137) (lf 16913031292) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 139103053766813)) (node (node (lf 7674566190327676371080) (lf 3244397) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 483373) (lf 127008023044231) (lf 127008828350631)) (node (node (lf 118207768879239) (lf 117657945423896) (lf 118207768879239) (lf 118207768879239)) (lf 106114751783081) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 8117414155484147122316) (lf 1925283) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16711622809) (lf 52232641372183) (lf 141303956119745)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 87421577519247) (lf 136350717116456) (lf 87421577519247) (lf 87421577519247)) (lf 68723839311931) (lf 15101239497)) (node (node (lf 92919001325703) (lf 3178821) (lf 92919001325703) (lf 92919001325703)) (node (lf 29140078338053) (lf 138552693194836) (lf 29140078338053) (lf 29140078338053)) (lf 106115557171361) (lf 53332690001951)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (lf 12685025453) (lf 936859236700815496) (lf 1958123)) (node (node (lf 10268876937) (lf 126454307012636) (lf 10268876937) (lf 10268876937)) (lf 12148170899) (lf 62128917192777) (lf 1040505))) (node (node (node (lf 2483200005) (lf 3293463) (lf 2483200005) (lf 2483200005)) (node (lf 35736342749213) (lf 12080627764) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 14967087323)) (node (node (lf 95117487743109) (lf 3342667) (lf 95117487743109) (lf 95117487743109)) (node (lf 11342766215) (lf 15033417824) (lf 11342766215) (lf 11342766215)) (lf 46734412161093) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 86871082516496) (lf 117108525670547) (lf 117108525670547)) (lf 4228243471) (lf 1679437) (lf 139104127393965)) (node (node (lf 120409073868947) (lf 126454441230366) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 123709085524113) (lf 208915598770268))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 53330676293657) (lf 14362001475) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 68725987057749)) (node (node (lf 927837190414786694) (lf 3342685) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 10920940892388331929608) (lf 138554572243056) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 47833655336967) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 9664708624) (lf 1237015) (lf 1237015)) (lf 35737416622097) (lf 13758931085) (lf 1080995317913796814)) (node (node (lf 103914386186389) (lf 13423108168) (lf 103914386186389) (lf 103914386186389)) (lf 101167016493206) (lf 51132995510293) (lf 1139548160517701820))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 12819325087) (lf 123709890863261)) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433773) (lf 44535120453701) (lf 127008761233574)) (node (node (lf 14429642899) (lf 15771828248) (lf 14429642899) (lf 14429642899)) (lf 132504104607919) (lf 14966972615) (lf 141303419363537)) (node (node (lf 34636831121431) (lf 16644333688) (lf 34636831121431) (lf 34636831121431)) (lf 106115288604825) (lf 14430134423) (lf 1157563659344150720)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 122606218076303) (lf 12080144436) (lf 122606218076303) (lf 122606218076303)) (lf 35738221977629) (lf 16711852185)) (node (node (lf 110510650499205) (lf 3342663) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611218085) (lf 14362173526) (lf 11611218085) (lf 11611218085)) (lf 9445602264933595545776) (lf 105784551419033653416149022)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 876623) (lf 68727060930637)) (node (node (lf 32437673631771) (lf 138548935098396) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 101553901283135817486237712) (lf 1040471))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 53328528793625) (lf 117660629778496) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472885) (lf 14967070931)) (node (node (lf 112710479093893) (lf 3375445) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503581351) (lf 136354877866086) (lf 15503581351) (lf 15503581351)) (lf 13758963909) (lf 12986944728738600452128)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (lf 11879702671) (lf 5436448781) (lf 62129856897103)) (node (node (lf 981886983818403986) (lf 138549069316126) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 1711436585126035516))) (node (node (node (lf 4765048839) (lf 3408169) (lf 4765048839) (lf 4765048839)) (node (lf 88521357631633) (lf 15436636262) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956091) (lf 68725987057693)) (node (node (lf 44533509398537) (lf 3408225) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716705222793) (lf 16912466044) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 15906414757)) (node (node (lf 47830836387863) (lf 10939990040) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605713) (lf 1695823) (lf 1974385)) (node (node (lf 121508719730843) (lf 14362632278) (lf 121508719730843) (lf 121508719730843)) (lf 12416622761) (lf 186922681532436) (lf 141304224751857))) (node (node (node (lf 40134925950983) (lf 3506485) (lf 40134925950983) (lf 40134925950983)) (node (lf 8264866511433774596240) (lf 15772221512) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11806208975238779502624) (lf 139103053717661)) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (lf 1532067) (lf 12101532530700077023300) (lf 62129454243881)) (node (node (lf 14429642887) (lf 10201579544) (lf 14429642887) (lf 14429642887)) (lf 132503030833321) (lf 14966972559) (lf 1153054011731837104)) (node (node (lf 52231030431771) (lf 1335422) (lf 52231030431771) (lf 52231030431771)) (lf 9150449853405299277976) (lf 122609976533143) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 7010483411371519295630) (lf 117659824472116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 33538661785629) (lf 16711753881)) (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148121765) (lf 138552827412566) (lf 12148121765) (lf 12148121765)) (lf 9445602263833815416992) (lf 123710025162959)) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 1679555) (lf 16980517101)) (node (node (lf 87421711769747) (lf 92369580261406) (lf 87421711769747) (lf 87421711769747)) (lf 169328347742228) (lf 132506252353743) (lf 17249018041))) (node (node (node (lf 11074117765) (lf 3277083) (lf 11074117765) (lf 11074117765)) (node (lf 18143888220177) (lf 15772155968) (lf 18143888220177) (lf 18143888220177)) (lf 103915996946589) (lf 16846119067)) (node (node (lf 25840603766799) (lf 3490133) (lf 25840603766799) (lf 25840603766799)) (node (lf 1384489) (lf 16108052592) (lf 1384489) (lf 1384489)) (lf 14295867589) (lf 15101321437)) (node (node (lf 117110136348821) (lf 116557896908816) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 7315628109) (lf 69826438291535)) (node (node (lf 33537050976269) (lf 12080021539) (lf 33537050976269) (lf 33537050976269)) (lf 12819308695) (lf 14430150867) (lf 139105067180221))) (node (node (node (lf 13355786375) (lf 3522857) (lf 13355786375) (lf 13355786375)) (node (lf 106113677910169) (lf 16107724912) (lf 106113677910169) (lf 106113677910169)) (lf 69823216607263) (lf 139103322218715)) (node (node (lf 97316511015053) (lf 3514795) (lf 97316511015053) (lf 97316511015053)) (lf 828755251310133384) (lf 118210990497927) (lf 129757540286628)) (node (node (lf 10268893331) (lf 10201096216) (lf 10268893331) (lf 10268893331)) (lf 62125695639569) (lf 5436465167) (lf 13577312605488510992432)) (node (node (lf 6936696433977169445004) (lf 15436374118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953526425) (lf 14832803989) (lf 141304224686273))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 22541666230281) (lf 22541666230281)) (node (lf 319523) (lf 13422805064) (lf 319523) (lf 319523)) (lf 1441187619047604256) (lf 9298167940976811278492)) (node (node (lf 14161207443) (lf 3539313) (lf 14161207443) (lf 14161207443)) (lf 4094042157) (lf 12101532530700077006856) (lf 66528037642313)) (node (node (lf 10330320810210796666888) (lf 92369446043676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751733905) (lf 53331750412361) (lf 1153054011597390000)) (node (node (lf 86441664369572614550798358) (lf 109962437656616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16845873339) (lf 16711868629) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 105014166282391) (lf 11275165736) (lf 105014166282391) (lf 105014166282391)) (lf 9224227824150620029082) (lf 16711868617)) (node (node (lf 84122371432583) (lf 3506497) (lf 84122371432583) (lf 84122371432583)) (node (lf 1351717) (lf 15772319828) (lf 1351717) (lf 1351717)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 15944596496403) (lf 3473785) (lf 15944596496403) (lf 15944596496403)) (lf 7315365933) (lf 14027399365) (lf 893035)) (node (node (lf 1261025489527668744) (lf 116558702215196) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8855301943827497320616) (lf 62127843418185) (lf 1859763))) (node (node (node (lf 4630585349) (lf 3211543) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 131953475846196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557187741) (lf 6376104027)) (node (node (lf 9887797121270329483268) (lf 3244363) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 10847144907794593103878) (lf 131956428636256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1728707) (lf 1008928926708973774)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 1925327) (lf 132507057627309)) (node (node (lf 120409073885339) (lf 116558836432926) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447589) (lf 132506252353741) (lf 1135045110511911098))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293661) (lf 13422362691) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 53332555816989)) (node (node (lf 113810124955783) (lf 3178845) (lf 113810124955783) (lf 113810124955783)) (node (lf 10920688686960707141640) (lf 1032299) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630279) (lf 17248821457)) (node (node (lf 7822230218758660702340) (lf 131951059927056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 14027432077) (lf 132507192058031)) (node (node (lf 85837127663781805736230924) (lf 1597475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819161239) (lf 14698569875) (lf 1153060609606910172))) (node (node (node (lf 13355901063) (lf 3309867) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893785) (lf 1032259) (lf 106113677893785) (lf 106113677893785)) (lf 12953575599) (lf 139103322218709)) (node (node (lf 7674638247921714299016) (lf 3309933) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 483375) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 14429659287) (lf 123155503644696) (lf 14429659287) (lf 14429659287)) (lf 97318524493969) (lf 14966989007) (lf 141303419363565)) (node (node (lf 8117414157133615890572) (lf 16107044899) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184565) (lf 6376054807) (lf 141303419248833)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 105014032031895) (lf 138549740404776) (lf 105014032031895) (lf 105014032031895)) (lf 68723570860085) (lf 16711950549)) (node (node (lf 110512261111943) (lf 3227973) (lf 110512261111943) (lf 110512261111943)) (node (lf 10773096719422698307588) (lf 14228111444) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 15906250925) (lf 647245) (lf 1925347)) (node (node (lf 12416393365) (lf 10469859356) (lf 12416393365) (lf 12416393365)) (lf 1532083) (lf 53331750363153) (lf 991335))) (node (node (node (lf 4630683653) (lf 3326231) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793629) (lf 13087801408) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 14832853203)) (node (node (lf 95118293082253) (lf 3359055) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503532199) (lf 15435915366) (lf 15503532199) (lf 15503532199)) (lf 46734143692805) (lf 53332690051105)) (node (node (lf 117110136283283) (lf 9663963152) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 837756402579759250) (lf 10604077086) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 132505178546321) (lf 208915598770236))) (node (node (node (lf 1543626759) (lf 3309861) (lf 1543626759) (lf 1543626759)) (node (lf 53330676293649) (lf 14362894422) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808193998979228) (lf 53332555767837)) (node (node (lf 927837191354310790) (lf 3211615) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 10920940892388331913224) (lf 16107159664) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56629748359175) (lf 1892579)) (node (node (lf 17044108140563) (lf 85772107743256) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446959) (lf 15906611405) (lf 1080995317913796782)) (node (node (lf 121506572230805) (lf 14227767331) (lf 121506572230805) (lf 121506572230805)) (lf 104465954029718) (lf 186923151433796) (lf 1153060608667254972))) (node (node (node (lf 13745036271623) (lf 3391797) (lf 13745036271623) (lf 13745036271623)) (node (lf 106113677861009) (lf 123158724870216) (lf 106113677861009) (lf 106113677861009)) (lf 12819226783) (lf 139103322218653)) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (lf 1532077) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 10671546503) (lf 131951596797976) (lf 10671546503) (lf 10671546503)) (lf 132503030849681) (lf 16040714439) (lf 141303419363505)) (node (node (lf 52229017165847) (lf 16912449571) (lf 52229017165847) (lf 52229017165847)) (lf 136902151184553) (lf 14967038151) (lf 1157563658807279808)))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 122608365592731) (lf 13087703092) (lf 122608365592731) (lf 122608365592731)) (lf 68723839311925) (lf 16711950537)) (node (node (lf 92919001325701) (lf 3375433) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517145063557) (lf 15772336214) (lf 99517145063557) (lf 99517145063557)) (lf 9445602264933595545760) (lf 105785658223678075989245982)) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (lf 12684992653) (lf 876635) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 10470015004) (lf 50031738724379) (lf 50031738724379)) (lf 33538661720085) (lf 101553901350691461298487312) (lf 843863))) (node (node (node (lf 11074084997) (lf 3473689) (lf 11074084997) (lf 11074084997)) (node (lf 35736342749201) (lf 123158187999296) (lf 35736342749201) (lf 35736342749201)) (lf 106115557073053) (lf 16846151899)) (node (node (lf 112711552966797) (lf 3391829) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338427527) (lf 138553901154406) (lf 127005338427527) (lf 127005338427527)) (lf 112713432342661) (lf 1585320401457348640)) (node (node (lf 117110136316053) (lf 105562780467216) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 6241755205) (lf 62129856897071)) (node (node (lf 981886983952621714) (lf 10604232734) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416606375) (lf 8855378520966094717072) (lf 141304224768237))) (node (node (node (lf 9597689991) (lf 3424553) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910173) (lf 876611) (lf 106113677910173) (lf 106113677910173)) (lf 35738356146207) (lf 68725718556749)) (node (node (lf 82209907356971112272592904) (lf 3440993) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 6789194545579406164104) (lf 118211393167559) (lf 15839543492)) (node (node (lf 47830433718279) (lf 92369177608216) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446957) (lf 5436465223) (lf 62129856946225)) (node (node (lf 121506840682645) (lf 15033172003) (lf 121506840682645) (lf 121506840682645)) (lf 12416622745) (lf 1531274456545656852) (lf 141304224751841))) (node (node (node (lf 13745036271621) (lf 3522869) (lf 13745036271621) (lf 13745036271621)) (node (lf 8265006124671490523280) (lf 131954818023496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1441187619047702576) (lf 139103053652125)) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (lf 1053944579064430754) (lf 12101424440460528091144) (lf 66527500755017)) (node (node (lf 7895918115861830975622) (lf 86871887822876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766673) (lf 16040714383) (lf 1085498367919390896)) (node (node (lf 34636696838159) (lf 98967321215016) (lf 34636696838159) (lf 34636696838159)) (lf 4228341787) (lf 999917328870719638) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8191075032088930599054) (lf 123157382692916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570810925) (lf 1008923978503880856)) (node (node (lf 7379382255801213173892) (lf 3490121) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 14362329174) (lf 11611185285) (lf 11611185285)) (lf 565315) (lf 123710025162911)) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 1794253) (lf 16175177933)) (node (node (lf 102815008792731) (lf 98966650126366) (lf 102815008792731) (lf 102815008792731)) (lf 1387141674136010772) (lf 123709085573265) (lf 17181909176))) (node (node (node (lf 13221601413) (lf 3326235) (lf 13221601413) (lf 13221601413)) (node (lf 35736342732825) (lf 131954281152576) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971885) (lf 9224371956933029675162)) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 26940786647049) (lf 16643981419) (lf 26940786647049) (lf 26940786647049)) (lf 117111747289221) (lf 15101321425)) (node (node (lf 117110136283269) (lf 117657408552976) (lf 117110136283269) (lf 117110136283269)) (lf 12819226767) (lf 7315496973) (lf 69826438291503)) (node (node (lf 51131384569869) (lf 12080930868) (lf 51131384569869) (lf 51131384569869)) (lf 12416508055) (lf 14698586323) (lf 139105067049149))) (node (node (node (lf 10134610055) (lf 3162411) (lf 10134610055) (lf 10134610055)) (node (lf 106113677910161) (lf 16643981379) (lf 106113677910161) (lf 106113677910161)) (lf 11732417495893935505438) (lf 123709890977949)) (node (node (lf 114910844559503) (lf 3539297) (lf 114910844559503) (lf 114910844559503)) (lf 828759099802173576) (lf 127007083520135) (lf 15839297700)) (node (node (lf 10671562903) (lf 13087473688) (lf 10671562903) (lf 10671562903)) (lf 62126769446929) (lf 6375989319) (lf 111225344864161882050265136)) (node (node (lf 8117288054694580748428) (lf 876579) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711688377) (lf 14295802005) (lf 141304224555201))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351843) (lf 117661971955796) (lf 1351843) (lf 1351843)) (lf 1441187618913386528) (lf 9298154428528259072156)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 3288702989) (lf 114912455614661) (lf 66528037642281)) (node (node (lf 10330320810210796666888) (lf 98966515908636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132504104607913) (lf 62127843434569) (lf 2056419)) (node (node (lf 86441664369572614550798350) (lf 116559507521576) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819325107) (lf 14430150809) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 122606352326807) (lf 15771959336) (lf 122606352326807) (lf 122606352326807)) (lf 1548349) (lf 14430052505)) (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744817) (lf 53332690001999)) (node (node (lf 29138736029715) (lf 3506553) (lf 29138736029715) (lf 29138736029715)) (lf 7315234829) (lf 13490495625) (lf 909419)) (node (node (lf 10268893333) (lf 117658213859356) (lf 10268893333) (lf 10268893333)) (lf 8855234388183685070992) (lf 62128917192781) (lf 1728691))) (node (node (node (lf 1409392645) (lf 3227927) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 6376087579)) (node (node (lf 9887797121271134789636) (lf 3260747) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11745435815) (lf 136354475212896) (lf 11745435815) (lf 11745435815)) (lf 1859779) (lf 1008928926708908190)) (node (node (lf 99516071190675) (lf 83572547584016) (lf 99516071190675) (lf 99516071190675)) (lf 4228243495) (lf 1794243) (lf 16980484301)) (node (node (lf 102815008776339) (lf 117658348077086) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 123709085556881) (lf 2072701))) (node (node (node (lf 1105927) (lf 3522847) (lf 1105927) (lf 1105927)) (node (lf 35736342700049) (lf 14227767363) (lf 35736342700049) (lf 35736342700049)) (lf 9298023808194401697948) (lf 68725718605909)) (node (node (lf 113811198828687) (lf 3277149) (lf 113811198828687) (lf 113811198828687)) (node (lf 10920940892388331929636) (lf 1925246) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 47834058006599) (lf 15101206689)) (node (node (lf 7822230220957683957892) (lf 136349106503696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622121) (lf 14832738501) (lf 132507191861423)) (node (node (lf 121506840682651) (lf 1597603) (lf 121506840682651) (lf 121506840682651)) (lf 104465954128038) (lf 8043744303020015894674) (lf 1153060609606910140))) (node (node (node (lf 13356032135) (lf 3326251) (lf 13356032135) (lf 13356032135)) (node (lf 106113677893777) (lf 1597566) (lf 106113677893777) (lf 106113677893777)) (lf 12953575583) (lf 123709890928797)) (node (node (lf 7674638256168252850316) (lf 3342701) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 876591) (lf 8486430125394151096454) (lf 130857387704518)) (node (node (lf 10671546515) (lf 126454038577176) (lf 10671546515) (lf 10671546515)) (lf 132503030849705) (lf 16040730831) (lf 132507192107217)) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1540282755446259734) (lf 1157563659344281824)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 122606218076311) (lf 11275321384) (lf 122606218076311) (lf 122606218076311)) (lf 68723570860061) (lf 15101239449)) (node (node (lf 84122371432581) (lf 3227975) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 106115557105825) (lf 53332689936415)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 876621) (lf 2056427)) (node (node (lf 6789122479188201341064) (lf 131951865233436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466515) (lf 62127843385361) (lf 991319))) (node (node (node (lf 4630814725) (lf 3375385) (lf 4630814725) (lf 4630814725)) (node (lf 18144022437905) (lf 109964048269376) (lf 18144022437905) (lf 18144022437905)) (lf 106115557138605) (lf 16846135515)) (node (node (lf 112710479126669) (lf 3178833) (lf 112710479126669) (lf 112710479126669)) (node (lf 127004935774343) (lf 15772467302) (lf 127004935774343) (lf 127004935774343)) (lf 11953832472922519257092) (lf 53332689952801)) (node (node (lf 86321931657349) (lf 10939924496) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 6241787981) (lf 1957999)) (node (node (lf 981871590655615122) (lf 131951999451166) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 132506252353681) (lf 208915598639164))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 87046201075363972919820304) (lf 15033983072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1564735) (lf 68725987057741)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 101716168335525) (lf 138555109113976) (lf 101716168335525) (lf 101716168335525)) (lf 47834057990151) (lf 15906660549)) (node (node (lf 47830433718291) (lf 86871619387416) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 15906480269) (lf 1080995317913600174)) (node (node (lf 103914386186381) (lf 14228414548) (lf 103914386186381) (lf 103914386186381)) (lf 104465551376534) (lf 1531274456545656852) (lf 69826438225983))) (node (node (node (lf 22541666164743) (lf 3424565) (lf 22541666164743) (lf 22541666164743)) (node (lf 123708011454617) (lf 126457259802696) (lf 123708011454617) (lf 123708011454617)) (lf 864796144299262110) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (lf 1433763) (lf 57729796874311) (lf 1071983720075411622)) (node (node (lf 118208171532423) (lf 136349643374616) (lf 118208171532423) (lf 118208171532423)) (lf 106114751766697) (lf 13893165199) (lf 141303419347121)) (node (node (lf 34636696870935) (lf 16912769148) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184537) (lf 14967038103) (lf 1157561459784024256)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 105014031999119) (lf 109963242962996) (lf 105014031999119) (lf 105014031999119)) (lf 68723839311917) (lf 15101141145)) (node (node (lf 110512261111941) (lf 3408201) (lf 110512261111941) (lf 110512261111941)) (node (lf 12148088997) (lf 131955757547606) (lf 12148088997) (lf 12148088997)) (lf 9445602264933595480224) (lf 123710025195735)) (node (node (lf 29138736029701) (lf 3473789) (lf 29138736029701) (lf 29138736029701)) (lf 15906349229) (lf 12175328519692063703106) (lf 13429734148749316948012)) (node (node (lf 10404369013426366930962) (lf 10603487262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 169328817643556) (lf 132505178595529) (lf 2039929))) (node (node (node (lf 13221568645) (lf 3490073) (lf 13221568645) (lf 13221568645)) (node (lf 53328528793617) (lf 126456722931776) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472877) (lf 14967070875)) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15503515783) (lf 15436071014) (lf 15503515783) (lf 15503515783)) (lf 14295834821) (lf 1585320401457250336)) (node (node (lf 99516339626117) (lf 13087408144) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 7315497029) (lf 69826572574799)) (node (node (lf 1286173) (lf 11274616867) (lf 1286173) (lf 1286173)) (lf 12416606359) (lf 8855446076609906933904) (lf 141304224768221))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 123705863954589) (lf 1597547) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956079) (lf 68725718556701)) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 828759099802173604) (lf 127007486189767) (lf 15839543460)) (node (node (lf 10256777031044682629126) (lf 98966247473176) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737416572945) (lf 6376005711) (lf 62129722499121)) (node (node (lf 121506840682637) (lf 15033720928) (lf 121506840682637) (lf 121506840682637)) (lf 16711622837) (lf 14295916741) (lf 141304224751809))) (node (node (node (lf 22541666164741) (lf 3211583) (lf 22541666164741) (lf 22541666164741)) (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (lf 1441187619047702560) (lf 9298167940976811344076)) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (lf 1417261) (lf 12101532526851584983048) (lf 66527500754985)) (node (node (lf 1253401) (lf 10469269532) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 8781650092566125265038) (lf 9445818464107209818288)) (node (node (lf 52228882882575) (lf 105564391079976) (lf 52228882882575) (lf 52228882882575)) (lf 12819341499) (lf 15101255893) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3457297) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 1117010369560772760)) (node (node (lf 7379454313395251101828) (lf 3539273) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12148056197) (lf 126458870415456) (lf 12148056197) (lf 12148056197)) (lf 581699) (lf 123710025097375)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 1925325) (lf 16175177901)) (node (node (lf 120407194837147) (lf 105563719991326) (lf 120407194837147) (lf 120407194837147)) (lf 1387141674136010772) (lf 132505178595473) (lf 16980599003))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 53328528777241) (lf 136352327729216) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 1810525)) (node (node (lf 96217938927759) (lf 3359063) (lf 96217938927759) (lf 96217938927759)) (node (lf 57727649128485) (lf 16644923512) (lf 57727649128485) (lf 57727649128485)) (lf 13758931077) (lf 15101305041)) (node (node (lf 6641530511650192507012) (lf 123154966773776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 14027432133) (lf 69826438094895)) (node (node (lf 85835946946058649289785356) (lf 12885426211) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12819259559) (lf 14295916691) (lf 141304224653533))) (node (node (node (lf 11208351879) (lf 3195179) (lf 11208351879) (lf 11208351879)) (node (lf 123705863954577) (lf 16644595832) (lf 123705863954577) (lf 123705863954577)) (lf 11732696719070832476190) (lf 139103053766869)) (node (node (lf 97317584773261) (lf 3342697) (lf 97317584773261) (lf 97317584773261)) (lf 828759099802157192) (lf 127008023109831) (lf 1892455)) (node (node (lf 118208171548823) (lf 109961363914776) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 8117414157133615939732) (lf 1925155) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416524441) (lf 990909030104334484) (lf 141303956250849))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368227) (lf 123159530176596) (lf 1368227) (lf 1368227)) (lf 106115691421857) (lf 1826911)) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (lf 7315267629) (lf 13490512069) (lf 62129453998121)) (node (node (lf 1261025489527685140) (lf 105563585773596) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 132503030800529) (lf 62128917192783) (lf 2056403)) (node (node (lf 86441664369572614550765582) (lf 117659019165736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845889723) (lf 15101255881) (lf 3293443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b56419890311a9 0xe241e44ad78d6a 0xc3c18881da95b3 0x204445f85e695b7) (w 0x1a2c56ec183105e 0x2b8634585e695bf 0x22fa571c11b0731 0x244c4884ae5923e)) (q (w 0x1eac574c8d315cf 0x22576c6b515d7 0x32a577c06f00ee 0x1e143744af18682) (w 0x2bd638d87c495e7 0xfe40da4af78f3e 0x14a257cc1dd03ca 0x7257dc69f0d32))) (q (q (w 0x247257ec1270266 0x44c1cc4aff923e 0xe3c1c681b29603 0x2b860a98ae09607) (w 0x2c1651f83f113ed 0x2c1e512871b1451 0x2c263eb87d51469 0x2c2455487e31481)) (q (w 0x118c23482f49613 0x285c3088a189617 0x18445184b0d944e 0x29b2587ca3f145e) (w 0x29da588c61b0c32 0x2c465888aa70c2e 0x25bc4af861512c9 0x240c41f4b119622)))) (q (q (q (w 0x244c43f483f90de 0xfbe1f78b049627 0x2c5656987d71485 0x282a58bc90d1145) (w 0xfae58283ef07d6 0x24741f7c91f11a1 0x240c4374b058d6e 0x2c6e58a8ad09633)) (q (w 0x234c58ec9131169 0xfbe1f788be963f 0x1baa590c2ad0dd5 0x236c46c4b2389b2) (w 0x1adc593c885164b 0x2cae589886c9653 0x201c596c86d0735 0x2cc648188b6965f))) (q (q (w 0x25d2599c91f10f9 0xdbc17a4b3584ca 0x2ce6128821c966f 0x23ba59dc0b503c1) (w 0x1c6c3e64b3d923e 0x2006400882a967f 0x2102415c7810f8d 0x4d45464841901a)) (q (w 0x233c4544b419456 0x2d0e174851710ca 0x725a2c38b0759 0x136c00e4b47825a) (w 0x2d2e21987c89693 0x219e174880510cd 0x1f225a6c38f0791 0x1e4c5684b4f887e))))) (q (q (q (q (w 0x2d4e3d082f496a3 0x209a5aac44f08f5 0x9444d8482791fa 0x2d661c483ac96af) (w 0x7d435b8b2708f5 0x201441641f583ee 0x20b618482f483ef 0x725adc91310d9)) (q (w 0x1f3252fc9eb14be 0x21ca5aec6750e42 0x2d8645d8b5f91b6 0x2a625b1c5d30736) (w 0x29aa5b2c6070c36 0x2d965b28a770c12 0xeb25b3cb1f0d71 0xa9c1e64b69887e))) (q (q (w 0x201c45a85d296d7 0x2cce599891c96db 0x22ea5b7cb670ba9 0x2d842e94b7191b6) (w 0x2dd61f4879c96e7 0xb6a5a4c4a31691 0x1f325bbc27d04fe 0x240c4804b798e22)) (q (w 0x1dc25bdc8811203 0x1e1c1e54b7d8e36 0x2e063cf863c96ff 0xba25c1c6630a51) (w 0x2cf448e486590ca 0x2cf63368b4e923b 0x18f25c2c56d0ea1 0x725c3c5c50346)))) (q (q (q (w 0xf2a4ccc9991342 0x2da24d0c27f0502 0x56c00e4b698712 0xdf416e4b8982c2) (w 0x2e265338b889717 0x2e3626f84d714d5 0x1b625c7c4c10039 0x24525c8c041007e)) (q (w 0x1ebc1cc8b199632 0x2e56329841f1727 0x2c643d74b978226 0x2d1a5cdc39f1733) (w 0x194c3d74b47827a 0x2a6c3eb8a32973b 0x1fb25cfc41f0826 0x2cac1cc4ba18eea))) (q (q (w 0x2e9638886d69747 0x150c36a4ba7850a 0x16c45d5c53f1753 0xf8c1eb8956975b) (w 0x2ec63db8788975f 0x2e9e1638ba70ec5 0x2ece19b832f0921 0x24425dac2ad12a9)) (q (w 0x2ee623b8bb79626 0x2eee436891310a5 0x22025decb19072d 0x11f45dfc8551206) (w 0x15ac31b86a49783 0x11f25e1c2230436 0x12dc36c4ba39746 0x2f163d18788896f)))))) (q (q (q (q (q (w 0x107c3298b99072d 0x2f263c98972978f 0x258a5e5c3b50f11 0x2f3e26c8bcd9792) (w 0x1b5a5e8c239129d 0x104c23e4bd3850a 0x88c1298227129a 0x2f5e22c847a97ab)) (q (w 0x2f544a78bd98472 0x215447a8ba697ab 0x220444188091016 0x2f6e4818898974f) (w 0x2f7e27c8bdd91aa 0x93403f8be18d6e 0x2f9603f892697c7 0x2f9e38884a90da9))) (q (q (w 0x22645f4c7ab09e6 0x2fae40388091222 0x1b5436c83130e59 0x2fbe21e82f497db) (w 0x23cc5f8c90310a9 0x2fd631f85de97e7 0xeb45f7c42b17dd 0x17ec3c9896297ef)) (q (w 0x2fee38887ac97f3 0x1e241e483ff0f49 0x2bac3584bfd871e 0x201c48887ae95d7) (w 0x300657487ae97ff 0x13045f64c038d72 0x301e20a8396980b 0x25ca604c389075d)))) (q (q (q (w 0x1c4436a4bf997f2 0x22d448988969817 0x255c5d38bd4981b 0xa8c1df83c30712) (w 0x162c3718bb506b2 0x18f40cf894c97ab 0x235435c863f0c9a 0x1a4444c894f1012)) (q (w 0x255403f8be309f2 0x2f54493824d055a 0x25645fc8961098a 0x25b42c589730fae) (w 0x17043cf87890fa6 0x128c4b584df0a52 0x2f563718bc912c6 0x2f8e0cf86630c79))) (q (q (w 0x25b45ea86ff1769 0x2f9c3b14bb58fa6 0x255437f835909e6 0x226447a8bd5855a) (w 0x235446b88091016 0x162c4ac86e3098a 0x1c9c36a4c0f92da 0x1b5a609c4a91823)) (q (w 0x1e843c44c158e4e 0x7417a8c178722 0x1b5436b84bf0526 0x9fc25182a90e4e) (w 0x3066371896b00ce 0x249c4a680af01c5 0x89c126824500d6 0x88a60dc47b0596))))) (q (q (q (q (w 0x253c35b8171044e 0x306c22784590f9e 0x235447988590ec2 0x2274404880d1102) (w 0x1bfc1ac84f31132 0x304c2f48c1912aa 0x1b8c15184c5176a 0x1f5c4ac8bc912c6)) (q (w 0x1f4c4b6858b12e6 0x13a437186a9175a 0x1f4c5e4896309be 0x10b422082f4976b) (w 0x13a43548bac885b 0x2e0e33a8b829827 0x7439580410aa1 0x67407a852905ea))) (q (q (w 0x10b40f281e1033e 0x1e7c5c34c199706 0x2bc0548529003a 0x1ae260dcb831832) (w 0x25643268245181e 0x306a607c96d0b16 0x303c4a68c1d84a6 0xce406580cd1826)) (q (w 0x19c13f84a3176a 0x2fe44b0896b0dc6 0x1f5c5e4896309be 0xfc18d4bb58fa6) (w 0x3d417a801d181f 0x1f2c0f281e10f42 0x16c42a1854501ba 0x32c066842d1836)))) (q (q (q (w 0x3765c1827f0672 0x402401c8051005 0x22d42e648058716 0xc3c17a4c13900e) (w 0x2b641d783ad08d6 0x4a400e4c1b8712 0xe241d68137183f 0x10644ab8baf129a)) (q (w 0x1e22610c407082a 0x17043d18c23871a 0x1c7c29482f5184b 0x25ac25486d50e3a) (w 0x202445b85cd184f 0x308661087af122a 0x1b8c033827f0946 0x2584325896309be))) (q (q (w 0x1f844ac8bc917f2 0x30a61598bb512e2 0x1b625d2c29d1749 0x225c27984a9053a) (w 0x2e943d58911100e 0xe3c1c6801d05ea 0x2e964b584c50946 0x1ac44698beb11a9)) (q (w 0x119c4a7869117d7 0xf742f88ba50792 0x1aa426289730fda 0x25b42c589710c96) (w 0x30a44b686ff0566 0x258c371806704fe 0xab44aa8bf912c2 0x12ba5d2cbc9176a))))))) (q (q (q (q (q (q (w 0x22845dac7f31116 0x1aa43f64c298a2e 0x2f3e5e7895e9857 0x4a45a24ba5974a) (w 0x30b60948b68968b 0x2da2617c38d05e9 0xacc6104b69826e 0x25c4325879312c6)) (q (w 0x1f843e9895912e6 0x1b8c033827f0946 0x2e942b58bf912c2 0x255437f8be89843) (w 0x1b8c2628971055a 0x226446988071222 0x162c35888d51012 0x2e9433f8c2112da))) (q (q (w 0x1f5c5ea895897d3 0x202c44c88f517d2 0x1ac446a88d71012 0x19fc37184c50b16) (w 0x2f3c610896d174a 0x2f5614286d8979f 0x17b45d24be9872e 0x140c27f80449843)) (q (w 0x1f2c5c880b10626 0xe34216801d05ea 0x1e7c3c482b3071e 0x308427286a50c66) (w 0x1934325894d12e2 0x2e942b58bcf0c7e 0x19c13f86a90946 0x2fe44b0896b0dc6)))) (q (q (q (w 0x2e463cf87888c67 0x2e96326811f0ba1 0x1e84294872b05e9 0x10b43e687c90f3e) (w 0x2ebc3ce4bcf9706 0x30c625486d89843 0x2532610c6331841 0x10542098971179e)) (q (w 0xa141cd4c3392d6 0x201c43686d9186b 0x1bfc5d3847c986f 0x1ae25d3c3590b16) (w 0x25c432587ab15d2 0x150c38885290f3e 0x25ac3bc87730af2 0x13d416083969873))) (q (q (w 0x25c261dc4c509e6 0xc343d682f50f42 0x30ec2bc87710e22 0x202443689111132) (w 0x11f443f8881100e 0x25b46138c39068a 0x25ac37282a3174e 0x2fe44b084d912be)) (q (w 0x256461982ad12aa 0x137c61082b307ba 0xed43c484a304fe 0x258c31985e90f3a) (w 0x1e925d3c6e30f26 0x87c5e7819f033a 0x91411c894d129e 0x25643c48ba7044e))))) (q (q (q (q (w 0xacc1ee83b9076a 0x1e742f485f10bda 0x25ac371827f0946 0x1e4c4b184df0c66) (w 0x118424a463392e6 0x2c7e58f86b4974f 0x22dc40489150f55 0x2ee43d74bf98ba2)) (q (w 0x2cae59584769773 0x46c2e84c218732 0x30ce2c586b8984f 0x1dcc2b187250a51) (w 0x1ad2392c4a30ef2 0xc343b84c399802 0xfbc35a4c3b8ef2 0x1eb261ec23315c2))) (q (q (w 0x21fc40389111816 0x14043bc8a869817 0x2edc3d64c3f8c22 0x310e20a847d1883) (w 0x28cc50d8c458496 0xd1438883dd07ae 0xb2a623c7790ee2 0x92c1ac84151782)) (q (w 0x28cc50d80810dfe 0xab41ee83d713fe 0x158c1518c47152e 0x29f430884e514d6) (w 0x2f0637280670946 0x1de4623c7931599 0x30fe61f84e50ac6 0x89c1198bc3133d)))) (q (q (q (w 0x54c56f4c498d52 0x312e3c98bc095bf 0x6143d98ae71061 0x44c3298419189b) (w 0x6741eb89951456 0x1dc419782f50e22 0x2b1c13f87791876 0x236c44e4c4f8496)) (q (w 0x13e4629c85918a3 0xd6437f858b0596 0xef41dc822498ab 0x26d462a8acd189e) (w 0x158c2b5808115be 0x92c2728a7b0ade 0x283c5468a430c22 0x131425183dd1896))) (q (q (w 0x2f0437280670546 0x2f4c1cb4bc1855a 0x1c4443f880710da 0x312e20a8c4308fa) (w 0xc5c0c2810303c5 0x201c17a8831015a 0x24443d1863b0c5e 0x1c442a187ad0a52)) (q (w 0xd5c3bc87731276 0x2e5c4c28c4b068a 0x18be20a824b150a 0x61441cc80f1071) (w 0x1e243178a189897 0x2a1c15983b507ae 0x9fc26284a318aa 0x20437186e50546)))))) (q (q (q (q (q (w 0x18be53482ad13fa 0x17a431783dd1461 0x2f0426c84df0bf6 0x10d4585462f8c66) (w 0x2f0612a849b0932 0x3a2627c5910d6d 0x18bc3ce4c57819a 0x316608a897c8c5f)) (q (w 0x173c62dcb311229 0x1b6438884a90f56 0x2e645714c5d8dae 0x317e5218b99882a) (w 0x1fec630c7f90011 0x31961428c5c98c7 0x192c633c4151725 0x31ae1ee879c98d3))) (q (q (w 0x22ec3d58be70ba9 0x21cc404880d122a 0x46c632839b10de 0x173c60684f48bab) (w 0x89c418818497cf 0x1b8c2ea4c65900e 0x18bc2eac6330c96 0x14a43d182f498db)) (q (w 0x1de43b985430e3e 0xcdc197849298df 0xcdc197849698e3 0x2b5e56b818498e7) (w 0x27d263ac63b0201 0x215c1624c7787ae 0x20d4637880b068a 0x92c62a8185144a)))) (q (q (q (w 0xf5c50887891446 0x20415983dd076a 0x18742f484df18ee 0x1aa426284a30f3a) (w 0x1b8c37282a304fe 0x18cc31782ad0b92 0x1e72637c4e918da 0x192c62e4c7987ae)) (q (w 0x18bc3718c6f050a 0x31ee17687a498df 0x1e2451182a10a3a 0x10c1da83d70986) (w 0x1eac38886d70daa 0x1eaa63ec7a704fe 0xf5c5154c7f8e22 0x17244888c7c9903))) (q (q (w 0x67410f4c7d8c96 0x267417a82531907 0x16343488c3b1266 0x1ae435a8a250af2) (w 0x28444be824b18aa 0xf741eb83b91446 0x9fc0408c810566 0x31bc08a864b0546)) (q (w 0x17c463e880711a6 0x172430e85e90bda 0x31b427484c50d52 0x1b8c3178633055a) (w 0x31b463b84a30dca 0x1eba317c79d055a 0x1e4c50d4a23880e 0x31de50b84d918df))))) (q (q (q (q (w 0x1e7263ec07b0305 0xf5c63b4c819902 0x31b4317879d1902 0x31b629f84c28c5f) (w 0x245440488b70b99 0x31b60218c6c98ef 0x2f12640c6d70eea 0xbd42948c858b82)) (q (w 0x321e384871f0e3a 0x321c640cc810da9 0x172413f82b3076a 0xc2402182a09913) (w 0x1dbc36b86d507ae 0x11c43f6827f1912 0x1b9425186a90f4e 0x18bc26f84d90dc6))) (q (q (w 0x14dc3d54c89855a 0x1fcc47087169917 0x260a470c5171142 0xf22646c97b0102) (w 0x323e13f82b3185e 0xacc64783bf190d 0x3246384871f04fe 0x130c28e851f17f9)) (q (w 0x1b5436b8043003a 0x17a4649cc9117fb 0x19c13f84a30be2 0x172426f84d90dc6) (w 0x1aa43d384710fda 0x325e08185ce992b 0x1e2264cc3890755 0x323c1c68c9b87fe)))) (q (q (q (w 0x3276159827f05ea 0xb2c42dc80f10b5 0x32861c5801c993f 0x3252651c2a905e9) (w 0x2ff2644c62f1912 0x325625185f10bd2 0x202448a87ab0e22 0x19c13f85cd116e)) (q (w 0x172426c87a70dc6 0x162c37f84f8994b 0x3272654c081194f 0x1c2418985f10bd2) (w 0x329425486d50db2 0x782652c64b0dc6 0x46c1cd4cab833a 0x203e4078874995b))) (q (q (w 0x32b25f3c58b17cd 0x1eac48a880910de 0xb141a28c80995f 0xacc1da8081190e) (w 0xf743f68a2f13ee 0xb3c596880710a6 0x9fc08d8c5d050a 0x32c62e487a70546)) (q (w 0x329465883dd1421 0x1b8c37286a90946 0x137c26c862f0c66 0x3282644cc890c96) (w 0x32961d983ad053e 0x1204658c29b1931 0x3252240cad9193a 0x32ce033827f07ae)))))))) (q (q (q (q (q (q (q (w 0x327265ac3d71811 0x742e183d702d6 0x9fc36c829b053e 0x173c0818cb4996f) (w 0x22dc65b84a90da6 0x1c443d589151012 0x1b8c03384a30e12 0x32246598c890c96)) (q (w 0x1e9c26c85c90dc6 0x32ce5ee86b89913 0x2f9c44b84a9186d 0x290c3f08acd194e) (w 0x28ac040811b18d2 0x30de3258a7b141e 0x2892634c11b1659 0x32de0408a1118aa))) (q (q (w 0x31a42e782851861 0x1742634c11b116a 0x234c65cc807116a 0x32f62c584f29977) (w 0x27ea430c86105d1 0x20427b4cbf855a 0x330e45285169983 0xbd2211c42305e9)) (q (w 0x3282214c43b0852 0x32861d983ad052a 0x235c47ac8f711e9 0x2b4c3e98acc998b) (w 0x33263d08c22998f 0x1de461d832f05ea 0x10e46394ccb84fe 0x8fc5218995179e)))) (q (q (q (w 0x2b1c13f82270496 0x333e0cf863c999b 0x3282668c08118a9 0x40c08d8a2b07d2) (w 0xbd42e18c1687d3 0x305e14c8293003a 0x78c4ca864d16dd 0x10401e87890802)) (q (w 0xbd429484c30b82 0x1ca439384a907d2 0x1b643e087bf0f6a 0x283c1548c170dae) (w 0x2b1c53d858b19a2 0x128c58a8cc70496 0x19c151827f098a 0x2b4c26f84d90dc6))) (q (q (w 0x162c5b743e98b92 0x1c6c254864d159a 0x1b5c36c89950236 0x2dd41678bcf1456) (w 0x2b1c3ce827f0552 0xf745214b75999a 0x1b5c38d8acd19a2 0x20c2650c2a3098a)) (q (w 0x614669c86d1226 0x28ac66ac11b195a 0x31b436a4cd787ca 0x33445668ccb0e36) (w 0x32841428cd71486 0x33345ba8a0f0102 0x29ec3ce85e9158e 0x13142518ad307d2))))) (q (q (q (q (w 0x172437186e50546 0xa821f4c4df09b2 0x151c3e683a5061e 0x9fc36a80430986) (w 0x2f2a5bac2cf0b92 0x1c2439385290f3e 0x17a43ce84a316ea 0x2dd626f84d90dc6)) (q (w 0x329c44f885b0591 0x27dc51e80810dfe 0x335465b4bcb945e 0x2840724c6d8102) (w 0x3286021853f0a96 0x327265bc79b16e9 0x72666ca730626 0x9fc64e838f053a))) (q (q (w 0x8240754cd594e6 0x24e436a853f1942 0x2154162806b00f6 0x11bc23d88811012) (w 0xf241848311089e 0xa1415182b3193a 0x28bc4fd835914e6 0x1e243cf87a10a52)) (q (w 0x28bc1258ccd19aa 0xeb2104c7d714e6 0xd40504ca1807e 0x193408a8be6999b) (w 0x30642a8897b0952 0x1edc3cf846f0a52 0x741c787890792 0x16dc498807d053a)))) (q (q (q (w 0x1aa426284a301c2 0xc4418482ed140e 0xa6c0a447b78626 0x2c4c5964be78b92) (w 0x27d41ae847b19ab 0x2f9c1298c2d1262 0x11bc10081010206 0x741c783c9089e)) (q (w 0x80617682850946 0x3341088be70201 0xe3c3db83c901ba 0x327414e801d0402) (w 0x92c6688a070566 0x9fc35484c51796 0x1f4c3eb82850546 0x17a41048ccd0bda))) (q (q (w 0x137c5ba8cb70be2 0x19c371863309b2 0xc3c1d642018946 0x1ede14d8c9c8413) (w 0x92c3db828518d9 0x29d451e8a091576 0x1b8c15184c50402 0x1f4c3eb84d90c66)) (q (w 0x32dc2f485f116ea 0x1c2426186d48403 0x9fc2518c170a3e 0x13642e486e300ce) (w 0x80610082990552 0x147e1d587b90f11 0x28bc2c58c3109e9 0x2f2e47b889a96eb)))))) (q (q (q (q (q (w 0x6145ba8be7906a 0x305e08d8c5896eb 0x1e2420083fd0449 0x1ed436b43fd8f42) (w 0x612636c78918b3 0x30542944cb797ce 0x336660685d299af 0x24e266dcbdd0d6d)) (q (w 0x2dba66ec58b0b22 0x2a40f24cdf9862 0x193408a8cde99c3 0x162c1258cd112f6) (w 0x338e1eb8c9899bf 0x2e0c672c7290f95 0x327462c84a3140e 0x137c5e785f10bd2))) (q (q (w 0x337c159842d0946 0x334413f8a070dc6 0x335a5c1c4c50546 0x281c2518c598b82) (w 0x2e0c5e783b518da 0x137c13f84a30566 0x334450386e319be 0x3aa503c4c50546)) (q (w 0x130c01b803d0b62 0xd1449a86d9182a 0x2dd416582270492 0x172435484a30236) (w 0x203442c86ff0ea6 0x27dc0408ca7113a 0x17a428f4b75898a 0x28441eb83890f3a)))) (q (q (q (w 0x1b8c1518a0716ea 0x80431984df09b2 0x1f4498451f855a 0x32dc6534a078102) (w 0x1f5c6354b758102 0x1ae228fc51f1707 0x335a636c18515aa 0xf5c56c4cb78f3e)) (q (w 0x339e39486d699bf 0xff41598ce985ea 0x128c62c8a7304fe 0x29cc10084df0dc6) (w 0x3721fec51f09b2 0x37619c80cb04a6 0x11f443f891318d1 0x260c62cc64d0826))) (q (q (w 0xff466f8a1701ba 0x1b8c03386a90946 0x92c539875309be 0x18cc5c18a2f06b2) (w 0xab426c851f13f6 0xcdc2358ce881bb 0x335a1feca7304fe 0x5c41fe80dd0d42)) (q (w 0x80426f86e30946 0x37626c851f14e6 0x1b641fec4a90ba5 0x338a539ca170236) (w 0x19344c18a73087e 0x203445a88d90d6a 0x11ec43f8885100e 0x3744d184590d22))))) (q (q (q (q (w 0x2e0c517824b06b2 0x1364371851f13f6 0x8043198c8907d2 0xc2c3e640dd855a) (w 0x1cac66585410e4a 0x1e243878cb687d3 0x327228fc4a3076a 0x1e743e98abb19ce)) (q (w 0x17c426f86e30a3e 0x8fc4bf451f8bd2 0x37428f47258496 0x2c7441840dd8402) (w 0x2228fc5d30403 0x1b5a46cc7f30fe2 0x128c5968285190e 0x61441888070236))) (q (q (w 0xf5c1da8a290236 0x324a539c08104fe 0x2aee2f885e904fe 0xab41598a0d14e6) (w 0x1b8c03384a30496 0x136453c84df0b92 0x1f846354a739596 0x2b2c5398a41165b)) (q (w 0xc5c233849094e7 0x89c1198bfd1366 0x2042e4811b030a 0x338a5fec3dd14f2) (w 0x32745fe8a29085e 0xa141a285f10bd2 0x20d442c82c90596 0x22741ee880b101a)))) (q (q (q (w 0x2046538a411136 0xab45068cd10dfe 0x37453c8ac314e6 0x131425184d91912) (w 0x1b8c03382a304fe 0xfc60f40dd8c66 0xf5c2148ce3075a 0x3cc3db489b8712)) (q (w 0xeb401f801d01ee 0xf5c1c486e319c6 0x128c13f80671586 0x337c07d87888f6f) (w 0x7417a83f707f6 0x1edc36c829f0536 0xacc1c4861d09fe 0x19c13f86a90946))) (q (q (w 0x2b0c06e85c90dc6 0x29ce47b88568f6f 0x2ed43f84bfd906a 0x53c32487f18012) (w 0x174c040806f00ee 0x22ec0c2817f0ba2 0x21cc403880d1062 0x29844f68cad10da)) (q (w 0x1fc25dac24b0236 0x2ed45204c1f829e 0x322615683dd141a 0x94c3c48635043d) (w 0x744c985c50346 0x135c25c84130a52 0xaf453c894908fa 0x6144d9808100f6))))))) (q (q (q (q (q (q (w 0x22fc418887f15c2 0x22cc45a8811100e 0x1b5c25485490ba6 0xee41da8a0d0db2) (w 0x128c12582ad077a 0x1b8c033827f098a 0x3224142811b1586 0x37454d87b71452)) (q (w 0xf7452049498c66 0x1e4c58a49499292 0x307a644c79d1587 0x5fc2e9806f00ee) (w 0x46c41788b3030a 0x283260fc6490496 0x32245ea82ad176a 0x28a44a4861d09fe))) (q (q (w 0x18cc37186a90f6e 0x1ede06e8a9b0b92 0x11dc0a5844f19bd 0x201c418887f02fe) (w 0x30f24a4c5d1116a 0x10644a44bb58d16 0xacc44d8995022a 0x128c1258ac71456)) (q (w 0x2526325806704fe 0x30f62e8820102fd 0x8fc08a8c898296 0x226c233899519be) (w 0x2b1c5218a2b136a 0x8042e84c938c96 0x9fc1598c92996f 0x2ed403384a31292)))) (q (q (q (w 0x25263c984c50c96 0x30da649c2791959 0x131438886d509fe 0x1eac15683930dc6) (w 0x174445b8809122a 0x192c4a4811b0f26 0x12242438c56916f 0x106423b494988ce)) (q (w 0x24f422789491466 0x6140a5807b19be 0x32e4418887f02fe 0x1404281823f09ae) (w 0x226c4ff89870c3a 0x1aa425182ad0566 0x192c2e4806704fe 0x22dc2ea8a1b152a))) (q (q (w 0x18cc06e87b70c5e 0x9fc159889a9293 0x252408a889b930e 0x22dc54a85d51436) (w 0x37431980670946 0x2b0a2eac7b70c5e 0x1f5c06e8a330f4e 0x8cc56f47b78baa)) (q (w 0x24f460e8986916f 0x2e7c33f8579134e 0x1ad435c81f900f6 0x5fc0c2847d08f6) (w 0x201c418887f11a6 0xd646688b8d18d2 0x128c15682b313fe 0x19c151827f098a))))) (q (q (q (q (w 0x2a5408d824b0dc6 0x7e63c987d3152e 0x135c4a58c1d1329 0x1ec209867f0af2) (w 0x11f435a86b914f6 0x234c1ac8cd1030a 0x201c507883110fe 0x26d445a82ad0566)) (q (w 0x331c5638bb50ba2 0x131425181f9153a 0x1e9c03382a304fe 0x15820fcc11b0496) (w 0x145c19686870afe 0x21dc45280b908be 0x94c3fb87fb1786 0x2bbc4a587f50ff2))) (q (q (w 0x53c03d8409089e 0x61423e847b0296 0x1314418887f02fe 0x27c4562824b0d52) (w 0x25264da835914ca 0x174c2548bd51959 0x2524403886d116a 0x204445688bf15c2)) (q (w 0xab45078cd1183e 0x331c4f88a65132a 0x19343d386e30546 0x46c0fc86410c92) (w 0x174a4a4c793098a 0x21743f9888b095e 0x114c22b841105d2 0x21f4459847b08fa)))) (q (q (q (w 0x12be03b83590236 0x168c3f9c19f0a51 0x10b41298c1903c2 0x2b0e48188329117) (w 0x2f560bf8b9f9102 0x11640a68c1988f6 0x74054888b134e 0x55a445ca9501da)) (q (w 0x2024419817f03ea 0x15fc2b086b711aa 0x229428b868d0e6e 0x1fe43fb87fb104a) (w 0x22b44458aef0fea 0x1ec49e84af1022 0x2a4c08d84a300de 0xd641258a4b13a2))) (q (q (w 0x7d62628cd114d6 0x67c257c38d0809 0x339c3da852905ea 0xa144d386d7182a) (w 0x11ec162844f08b2 0x2024405888110ae 0x7d40c28833106a 0x10b46688359171a)) (q (w 0x261c15682b313fe 0x252454a8a9d152e 0x18fc32686490c82 0x1314251811b03f2) (w 0x1b8c03382a304fe 0x28aa0fac24b0fa6 0x158650d81f98f26 0x1fde6168b690039)))))) (q (q (q (q (q (w 0xf5c3fb87931329 0x1584033827f0946 0x3742ea87b703ea 0xa6c67147f78c66) (w 0x337c23582f5087a 0x26d41598c3d0296 0x4545da8793158e 0x9fc26287f70c9a)) (q (w 0x1edc0fa85610496 0x10f631980dd0baa 0xd6423d8cb910fd 0xab466f89ff089e) (w 0x1edc0fa85610496 0x1f4c06e843d152e 0x18cc08a864d0baa 0x19343db824b1912))) (q (q (w 0x2a5444d8633022a 0x1edc0fa8561087a 0x3742ea80670946 0x2c7c5d241f58c66) (w 0x311c54b443d8c9a 0xd6462c89868f6f 0x92c54a89ff179e 0x11f458988b48fef)) (q (w 0xd644ca8413174a 0x1e4c5638a0f179e 0x128c3db85610fee 0x1ede12586e304fe) (w 0x1fde54e8ae11369 0xacc1eb8b7d0f6d 0x14043ce86e5055a 0x17540fa861d09ae)))) (q (q (q (w 0x18cc35485c901ba 0x1ede3c989868bab 0x290a405c3dd1465 0x1e4c405482598d6) (w 0x7d42ea88250f3a 0x184427240dd81ba 0x17562518a7d03eb 0x110a405ccd114f5)) (q (w 0x128c61f4825862e 0x1b9403385e101ba 0x226e03c81849117 0x202e50786111015) (w 0x13144458793151a 0x222e06e86330546 0x22b62c58cdb194d 0x158c6248779147a))) (q (q (w 0x20434484e50ade 0x2c3c4fb8a430c22 0x128c3cb888b1462 0x178406e8633098a) (w 0x1e7403383b9077a 0xc24673488b8dca 0x13942b18b7d070a 0x252603385e10946)) (q (w 0x1844587c7931519 0x37437189491627 0xab444586e50566 0x13643088a7c9117) (w 0x14a41f482f49293 0x1e24543879f0f42 0x29a426f85e919a2 0x2a1451889fd0c3a))))) (q (q (q (q (w 0xa8c35484c50946 0x9fc1da86e30dca 0x33445be8a9687d3 0x27fc2ea8a6b0ac6) (w 0xab41f485fb1466 0x1314159888b1292 0x18cc37280670546 0x1e741ee879d01ba)) (q (w 0x17563c98a7c87d3 0x27f46688a6909b2 0x2a3415184c5055a 0x1f5c51887d3150e) (w 0x222e31980dd07d2 0x2a5c4ff8cd114d5 0x1ed461149499466 0x1e4c4a44b7d85ea))) (q (q (w 0xa8c26285fb0c22 0xfa444587d30fae 0x2a5a4a4c2ad0c66 0x1e4c5194bcf8b16) (w 0x331c156880a983b 0xa8c2628949162a 0x222c1f487a70c66 0x9fc1c48bf687d3)) (q (w 0x222e3c98a0e9017 0x1e242df829f0039 0x2fde26086d89293 0x149417a83fb1291) (w 0xc3c2fd861109ca 0xf5c1c48cb5075a 0x9fc2518b470566 0x2aea4a4c6e300ce)))) (q (q (q (w 0x1b8c03384a307ae 0x334454384df09b2 0x2c3c53e84d914d2 0x252431982a3098a) (w 0x27f255dc3e901ba 0x252455d8b47855a 0x25245874abb81ba 0x24443d54c1f81ba)) (q (w 0x17a42404c37900e 0x2a143718a7d0be2 0x18bc55d8a3107ca 0x3744a483e91516) (w 0x3745874481983e 0x92c1ac8c428bd3 0x2aee08b81849293 0x1044c2826703c9))) (q (q (w 0x101c20f863f0156 0x1eb43d5872d0986 0x325436c87110a92 0xb2c142835b1276) (w 0x244442c83dd0592 0x225c44e8807101a 0x334465386ff1462 0x2a1426284a30ea6)) (q (w 0x203653480811516 0x321a60fc4a31901 0x60c0a58c91076a 0x1eb448888071062) (w 0x1054040827f0e22 0x30fe15987e11462 0x202442a8bd30589 0x307c1a2847d1102))))))))) (q (q (q (q (q (q (q (q (w 0x28c41258415187e 0x2044068a870fc2 0x19c151827f0946 0x286431986e30dca) (w 0xfa4545862f0902 0x29f426c8a6909be 0x3745a380dd0bd2 0x17a63c98a9a81bb)) (q (w 0x7d2406c19b03bd 0x7242ac0670946 0xdc40754b47980a 0x39a5e9c253015a) (w 0x21b41cc4c1f815a 0x17ec42a4c3f900e 0x137c5e78b8c9893 0x2d7e5af8398979f))) (q (q (w 0x31660bf8c57906e 0xdd40734c6b8296 0x67400e82f50162 0x119c5e1822102ce) (w 0x26544da894b1903 0x321e033827f0946 0x261c4d38c811279 0x3206033827f0946)) (q (w 0x3202644c4671785 0x8cc1248c870f26 0x158c2b58227047e 0x128c27285250ade) (w 0x2b72640c6a900ce 0x282453a86890102 0x1ada643ca97159a 0x1a241f7c5e707de)))) (q (q (q (w 0x322407c8b469923 0x9fc35484670442 0x15bc29285190dc6 0x19c25184e50ad6) (w 0x162c5da89a2968f 0x27fa5dac4c5179e 0x1fdc6488b8d1952 0x204440488bf1132)) (q (w 0x2ed435c88d111aa 0x2f9c0c14bb5898a 0xfba648c0811952 0x32444cd89ff0d16) (w 0x41c0bf4c918b16 0x20443fc882f15de 0x2b7c45288bf0ff6 0x2e344d1851715c2))) (q (q (w 0x27ec4e48a71148a 0x2ed432786431922 0x268a3fcc553098a 0x336a3fdcb8d02a6) (w 0x266c4da8ca90d12 0x336a56fc58b02a6 0x27fc4d38ca90d22 0x1fec2c58adf153a)) (q (w 0x321a3fcc4c50ff2 0x1fe454b89af02a6 0x2e5c4c747f9898a 0x162c3298cb28ff7) (w 0x283c53d89951952 0x1e4c5cb898695bf 0x2d1c12a87fb15be 0x18442728c810ff2))))) (q (q (q (q (w 0x131425187e10bf6 0x3741f4863300ce 0x39a3fcc2b3055a 0x1e4c52147fb86f2) (w 0x1fe4577ca3315bf 0x2d1e5ff88308ff3 0x1fe606e85fb0ff1 0x52c11384670445)) (q (w 0x2b842f386b71366 0x204440488bf11aa 0x162c65488951132 0x29e4344856f0ad6) (w 0x17ec3088a9b09ca 0x290450687e11596 0x131425187f9162a 0x3741f4863300ce))) (q (q (w 0x1e4c66347f9855a 0x135c53c8cd1112b 0x18cc3fc82a3098a 0xfa454d82ad141a) (w 0x3742fd80dd1892 0x31262fd80dc976b 0x1dfc3878c7b1939 0x1b8c3cd8c6b18f7)) (q (w 0x215429184150496 0x3743fc8bb51892 0x25d2635c63307d2 0xd145d04c8183c6) (w 0x20cc404888108fa 0x20ce12584710d52 0x32340f180df03bd 0xbb420183fb0706)))) (q (q (q (w 0x60c61587750f4a 0x1eb431f87111066 0x1c3c12584710f5e 0x2044cd40df8296) (w 0x11643fb48339346 0xa141cb48339066 0x742608be89743 0x60c23b883302ce)) (q (w 0x22fc418887f10de 0x245440888071012 0x52c06f890f1222 0x105412584c50946) (w 0x37c3cd8c7a81bf 0x158c26b8c6b0206 0x19c13f88550a46 0x3741f486e30dca))) (q (q (w 0x2ed431982b3055a 0x2fa206fcc490ff2 0x11dc43f880710da 0x92c37189a708b2) (w 0x22fc3fb8793082a 0x2fec3ba4807898a 0x21f4487847d068a 0x1b9440388111013)) (q (w 0x201e2b184150496 0x252a404c4151011 0x113c1ab822304a6 0x302a408c47708fa) (w 0xc400e4833882a 0x94c0b380e701d2 0xd5c4a583451022 0x194c626481188fa)))))) (q (q (q (q (q (w 0x1c4440889950226 0x20cc23e83450eea 0x283c53d87f70102 0x247c45f841504fe) (w 0x88a3fbc24b1012 0x20412981830296 0x201c535893d130e 0x15bc2b58357172e)) (q (w 0x18cc12584d709be 0x1eb448889131062 0x1fb41a287750e22 0x158c35483e908e2) (w 0x27fc5da84150dca 0x11dc23e844f0f26 0x1fb43fb824b082a 0x135c35483e908e2))) (q (q (w 0x15ac2b1856f09be 0x19c37186e50c66 0x302c5da84c50946 0x1fde5da84150dc6) (w 0x201e4ff8689141d 0x135c5c6868914f5 0x13dc15f83969013 0x21d440388090102)) (q (w 0x1c443d9891b1112 0x1ad41a287ed0eea 0x21fc44b88d308fa 0xfa435486e5098a) (w 0x92c23884df0ac6 0x12a45da84150c66 0x2ed420a8bff0fee 0x16fc1c78788857f)))) (q (q (q (w 0x194c06f8b8f0c67 0x9fc5da87f7057e 0x37437180670946 0x4ac0cd810081bf) (w 0x120406f8560857f 0x1fe42b040df89be 0xab426f848101be 0x89412a8b0281bf)) (q (w 0x1fde3c98ad28903 0x37c31787f99536 0x7d206fc3e909be 0x23720fac4a30bf6) (w 0x37c0fa43e99896 0x184c06ec06701ba 0x7d659386b881bf 0x18be06e8177175d))) (q (q (w 0x374403c6090ac1 0x1e240ad85c69013 0xbd41fb83fb15b2 0xacc65a83ad061e) (w 0x148c4048afd0712 0x182430d84e50a4a 0x19c251827f0c5e 0x204606f80dd0dc6)) (q (w 0x1fe2419c58b07dd 0x182406e48558f42 0x1e4c2c58cc690db 0x3182437c89709e6) (w 0x229462a88fd00e6 0x1e4c28b8b15198e 0x1904324810f0242 0x244c45a85cd0ba6))))) (q (q (q (q (w 0x1bfc44a486f90de 0x2b0453089ed10de 0x171c42a878890df 0xbd4150838d001a) (w 0x2fb436a86d90e3e 0x9fc151886f0952 0xe4c37184a3098a 0x283454d82b31022)) (q (w 0x148c28c8a79055a 0x19c25184e50aa6 0x171c5be485590da 0x10c00686d719ce) (w 0x171c3c4486f8986 0xa841c6800d10eb 0x1b643da872905ea 0x2154437c86f0daa))) (q (q (w 0x1464159839304fe 0x19c25184e50a46 0x204415686e310da 0x21544378a8a90ab) (w 0x21b427285190a46 0xe4c03384a304fe 0x1b8c40882ad0566 0x204606e83e30f3a)) (q (w 0x139242ac61b01b9 0x215440885250c12 0x37403384a30c26 0x3842a285b09023) (w 0x1f4c3bc454581d2 0x21be0cf81de90ab 0x193444acb671749 0x107c08f8b92914b)))) (q (q (q (w 0x244611c8c38921f 0x2cac1cb4b03882a 0x30e2595c239164f 0x21d25b3c41f045a) (w 0x2ce45e1819b077e 0x261a43ac4a304a2 0x15bc63d8875121e 0x186c4d384e50a46)) (q (w 0x19c25183e30c12 0x1e9c06e86a90dc6 0x2df6408864b0b92 0x15ac304861b09c9) (w 0x19c251879316fa 0x32245184b7d81ba 0x107c61c8227048a 0x31ec43a89850ca6))) (q (q (w 0x1394291856b0ade 0x184c4d286090c36 0x1b8c03384a307c6 0x20443d380dd0d52) (w 0x182453e4b8d96fa 0x2e3434480df171f 0x1e2206fc0dd16fa 0x269a200c4030802)) (q (w 0x374304879302ba 0x10743d640df81be 0x1bfc5f544038e2a 0x28cc3f08a97179e) (w 0x29ac4ff864b1606 0x186c272879314fa 0x128c26282ad0c26 0x204406e86e300ce))))))) (q (q (q (q (q (q (w 0x37430480df0d22 0x2df61f180dc81bf 0x2e9408f8b5f1175 0x31ec43a8995083e) (w 0x1e9c35486e302ba 0x1ac0c74875951a 0x179c65381030296 0x22d445f88990ba2)) (q (w 0x2354489891f1206 0x162c35888d311a2 0x22fe3458b029177 0x89c13288a51329) (w 0x1f84566858b1176 0x26d434588bf1486 0x15bc1568a0f10ea 0x29ec27285230ad6))) (q (q (w 0x182430d864b153a 0x37c5be8613151a 0x37403384a3098a 0x2c5c46640df9022) (w 0x1a5634a88118a2e 0x32a222c3f90889 0xd5c23e48758672 0x18be06f862e9177)) (q (w 0x108a06fc0df1011 0xc3c2244423885e 0x22fe14f83ae9013 0x171a466c27f1949) (w 0xfdc3c48c8f01f6 0x32d418782f507f6 0x1b8c251827f0712 0x149429188cd0566)))) (q (q (q (w 0x37c57e861b09ca 0x9fc436862f0c26 0x37e06e80670946 0x111e22382ed0899) (w 0x374226c3e30f39 0x89c36540dd81be 0x319407140df8c7e 0x174c01b803d116a)) (q (w 0xb12317c4a90986 0x1b64142839f1776 0x1c6c56984150c5e 0x30ec3b883450706) (w 0x2a3408d8a430ef2 0x18be5078a7b0102 0x20d463480df0309 0x215c42988f71226))) (q (q (w 0x2b341ac86ff0596 0x15bc08d80810c5e 0x29ec28c856b0ac6 0x183430a84e5151a) (w 0x1e741ee8a430c02 0xacc5078c791456 0x11344b98aab055a 0x1b8c03384a30546)) (q (w 0x2fb206fc0dd0dca 0x13dc27284a90a32 0x113625184c50c02 0x88c10f856f0fe5) (w 0x1132317c4a315f6 0xb2c42c88db113a 0x19c53d80810dfe 0x290c5078359158e))))) (q (q (q (q (w 0x1b8c30a82a3159a 0x2aac3ea87e30fbe 0x37e15680df01ba 0x113636c85490dad) (w 0x37c371c61912e5 0x11f206fc0dd1556 0x195c48747f397aa 0x59c0d3822490af)) (q (w 0x5741e4485988d6 0x316c3d7486d87c6 0x61244ec6570ba2 0x20437f82cb17fa) (w 0x137c26b861c916b 0x243e04082ca919b 0x32c417a4afb8dfe 0x540ba4afd8846))) (q (q (w 0x195c2e84b038032 0x2d7e05f80e8962f 0xbd248ec91d0ec1 0x1f7c3ce4b7d8536) (w 0x2ebe36686ea971b 0x338a5dacc0d09f5 0x297a5ddc3891942 0x1ec49c4bcf82d6)) (q (w 0x10d417a4be98102 0x32dc0be4beb884a 0x303608a889c9817 0x2f9e27c8be702f9) (w 0xf1c230846515f9 0x2df62308b7c95fb 0x30ae03280670795 0x79261dc56d0e9d)))) (q (q (q (w 0x1cf45a14c498622 0x1b343744c4d8e76 0x240e48188f298ab 0x126424d846517d5) (w 0xbd45f58ba698b7 0x2e9e62d837706d6 0x1bba630c1651341 0xfdc4044c65898a)) (q (w 0x2262404c3af075a 0x13ec3b188999206 0x2c2a481c07f0b1e 0x31a624a849b06ea) (w 0x1184232837705e9 0xf1a635c4950936 0x118417a4c7b8566 0x32260ce8404990f))) (q (q (w 0x323601980350765 0x29ba648c19d03bd 0x1f1a37bc7010dee 0xcc44164c958e36) (w 0x328602d86ea905b 0x13ea652c0370db1 0x163c27d4ccb8952 0x200e401800899a3)) (q (w 0x13ea66bc30d0db5 0xadc1e54cdb80fe 0x33ae3c78a9a99d3 0x33b6566835b1295) (w 0x3a2677c0bf0445 0xfdc2374cf1817a 0x1126178844899e7 0xf2a67ac33b078d)))))) (q (q (q (q (q (w 0x33de1c48ad9066e 0x13e267cc7a105ea 0x1cc43b08cfb9132 0x33dc6794cfd8b1e) (w 0x8241d74cf395b2 0xd641ab89448413 0x33fe09988be928b 0x88a443c889110d)) (q (w 0x340623683cd0672 0x3aa681c32f0799 0xec0f24d058b5e 0x342618483849a0f) (w 0xeb467b8c1b19e5 0xd6c4b64cf38712 0xd6c5434d0b924e 0x17c0704d0d9276))) (q (q (w 0x2c0a04d0f80b2 0x18c1e34d118026 0x1c7425986d49a27 0x10dc21382f49a2b) (w 0xbac178844a9a2f 0x346636686e68897 0x340e2328d030931 0x346e49a835b1479)) (q (w 0x2d42423c889108d 0x2dec23d4d1d8f1e 0x1c0437e8a749a3f 0x348e3be86da9a43) (w 0x15d45784d258f8a 0x21d602f887495e3 0x1d42387c70f0f49 0x1c2c3a547518e16)))) (q (q (q (w 0x1d36385874c8e97 0x1392273c4a309cd 0x12942e344e58946 0x130e25084c28b8f) (w 0x1d3a15cc27f0571 0x1c24396474f8e16 0xa8613e82a08e13 0x20b2396c70b1709)) (q (w 0x1c2c61d47a584fa 0x1c663828718905b 0xa9238bc7050e2d 0x127425842a584f6) (w 0x134e24f84d28963 0x1d02268c49f09a1 0x9e414647418e0e 0x2e164f98b88851b))) (q (q (w 0x18ba5c4c3d71775 0x974634462f84ae 0x2d9e3298b669777 0x3132481c35b1205) (w 0x33dc60d4c3b8e0e 0x31363788cfc9837 0x223ffc7ff0011 0x1ff400447f58fea)) (q (w 0x1ff642e82e88013 0xba242ec85f05d1 0x228428b42e990c6 0x218e451851690bf) (w 0x145a450c8a70a2d 0x22ac28b48a39152 0x229e46086288a2f 0x2112314c8c30c51))))) (q (q (q (q (w 0x247c4534845923e 0x18a64898628914f 0x20da40fc8f7103d 0x2224421483791b6) (w 0x208644488209087 0x217a3fec90b0ff9 0x24343fa485f9216 0x2176486885c8feb)) (q (w 0x212a431c90d10c5 0x23f4427484b91fa 0x222647e888c909f 0x22446c8fd111d) (w 0x23ac174400991d6 0x223e47588a085d3 0x206a40ac8cf1029 0x233c424481b919e))) (q (q (w 0x224646788909093 0x2322450c8cf1161 0x233c3ff48a9919e 0x228e46788a28fff) (w 0x214241ec87b1079 0x21ec40e485190f6 0x1486290801c903b 0x72252c4a50039)) (q (w 0x271400e44a18942 0x22ae52b801c90f7 0x72251c4a30039 0x146c00e44a7894e) (w 0x149e293801c8a37 0x72458c9f90039 0x28b400e48c19492 0x2326531801c9187)))) (q (q (q (w 0x72467ca670039 0x293400e48db94b6 0x23de529801c91d7 0x7247ec95d0039) (w 0x285400e490b949e 0x244e49b801c921b 0x14a200ec9810039 0x271c294401b8036)) (q (w 0x460088528923f 0x247a00bc0170a51 0x9dc43d452993c6 0x22ae4f088aa90f7) (w 0x22c2253c283094d 0x273c46048b19372 0x230e4e088c29183 0x233a464c9ef1191))) (q (q (w 0x279c46d48cf93e6 0x23ae4e988ea91b7 0x23f247bc9db11ed 0x275c48548fd92a6) (w 0x24364de890c9217 0x72489c92f1225 0x323c1e6401d92f2 0x240e37f8902923f)) (q (w 0x24be0b0815b1185 0x4400b801b14bd 0x56c2504937957e 0xe2c1d7495d82c2) (w 0x2dec23b4981852e 0x271614a83ae9373 0x10644be49c78712 0xaac25249e3882a)))))))) (q (q (q (q (q (q (q (w 0x2fcc3b149f996fe 0xd6c03d8591059a 0x28b633987cc942b 0x12541b48375190d) (w 0x119424c4a498936 0x292468b8369149b 0x294e1258c32949f 0x13ea52bc03f0755)) (q (w 0x4545b74a5b8b16 0x61410085ce94c7 0x2fce65984fa94cf 0x1f343e4830d16a5) (w 0x31a6397875a96a7 0x321e1ba836905e9 0x323e2bf85870a2d 0x1ad2659c1110309))) (q (q (w 0x1f3c35b4cfd8d0a 0xd6423e47cf8ec2 0x9ec13c82c69a4f 0x1a842e08be2858f) (w 0x20e447d4be38f3e 0x170c0b481009a53 0x4a40cd838b1a57 0x2afc64389469a5b)) (q (w 0x23ec3e74d2f93d6 0x2441447cf91ba 0x239438c482982ae 0x119c1e447199146) (w 0x1732699c1711a63 0x1a0c35a4d358c82 0x26d269cc6411a6f 0x190467e4d3b88ce)))) (q (q (q (w 0x4240a6817e9a7b 0x35061e88c989a7f 0x1d826a1ccbb0d69 0xcd46844d458e5e) (w 0x352606080e69a8f 0x34da411c0091045 0x1a8449b46458c8a 0x4143ff4d378d46)) (q (w 0x5c00d88c2820b 0x5c4674d4b8022 0x3aa6a6cac70022 0x33c26a7c0a90126) (w 0x18fc2e84cf18112 0x354e05680e09aa3 0x1ae26aac3d10791 0x5440c14d578b0e))) (q (q (w 0x2040c14d5980de 0x2fd60818bf49ab7 0x1ae26aec173119d 0x103c3d74d5f8c96) (w 0x353c6788a5e881f 0x5a40b78a5e9ac3 0x2f3e0b98bce9ac7 0xec26b2c1030309)) (q (w 0x1ff44344d678712 0x217c457436186c2 0xeb26b4c593115f 0x1eca6b5c38907a2) (w 0x102c3d742fb85f6 0x48e41181229adb 0x208e03b81190309 0x24226b7c4331ad5))))) (q (q (q (q (w 0x2041644d719072 0xf442198c989ae7 0x35de3c087c89aeb 0x1f6c5664d798762) (w 0x7fa6bdcad31486 0x1e626bec3210646 0x13643734d719ae2 0x36062dd85de9aff)) (q (w 0x35526c1c45308ed 0x3bc0914d558712 0x48e02184a081df 0x11da6c2c0810309) (w 0x13ea6c3c40b08a2 0xacc1e74d898b1a 0x363608183b09b17 0xbea6c7c1090ba1))) (q (q (w 0x12a46c042fb85fe 0x364e5fe82cc9b23 0x31444834d95830a 0x36660818d909b2f) (w 0x1e62091c27d0245 0xf3a5bdc47d16f6 0x28ec6a54d9b82e2 0x252c1c08acc9477)) (q (w 0x367622a847a9a97 0x39a413c82702ad 0x15da6cfc0c10b3e 0x3042cf874309be) (w 0x6c2514da18d46 0x369629887aa9b47 0x60a476c8ed0e81 0x102c6c14da795aa)))) (q (q (q (w 0xd1c1a788649b07 0x1d1415986e89b53 0x4400b88ea9b57 0x13ea54aca950036) (w 0x1d025eec6b717ba 0x35823a0c7d10f22 0x2edc6c34d6184a6 0x21e422f4d879ada)) (q (w 0x21e6443847688bf 0xb225efcbdf0d71 0x35946c04dad8546 0x2f7446e84a91072) (w 0x114c3a04d658d6e 0x1d064318b4311d2 0x218e561888108ed 0x1f42474cb9f0309))) (q (q (w 0x2ccc3e84daf95fe 0x198c49b4b3388f6 0x1e843e54db18cea 0x36d60b889b09b67) (w 0x36de41a8bcb09f5 0x36e61c0825d092d 0x16862cb85a1126d 0x38a6ddc0a901cd)) (q (w 0x3042cf867b04a6 0x1e843e3467b8a46 0x36fe474847a9b7b 0x318a5fecbfd0591) (w 0x35666ac8d3f1046 0x30e26e0c4a909ed 0x5c0914dc38d22 0x194c20c8bb89b8b)))))) (q (q (q (q (q (w 0x310662084769b8f 0x372634686831145 0x372e34686831985 0x3536563801b1a99) (w 0x2f726d7cdaf11a1 0x8140714dcd8952 0x192c35a4205842e 0xddc1b582f49b9f)) (q (w 0xa0413e83aa9ba3 0x375656a86b69ba7 0x1e0c3754dd7830a 0x4f400e4dd98bea) (w 0x10c46e94ddb8276 0x136c6d1497992f2 0xdb407344db89aa 0x376e0968dda9b47))) (q (q (w 0x79252bca570759 0x2fc0734ddd815e 0x31ea6f0c36d1bbf 0x10a41d64de388da) (w 0xa8c5fe4de58276 0x379e05e80e097fb 0x37a634884591665 0x36226f5c5670e9d)) (q (w 0xd2c6ce4d8980fa 0x5fc2038d8c9bdb 0x3a401880e69b1b 0x37c61a9847c9bdf) (w 0xf1a6f9c68f0d6d 0x37c3744df5854e 0x10543d640df8dce 0x15ac2f984e49bef)))) (q (q (q (w 0x3e40da45f380ca 0x37ee1ff870e9bf3 0x241a6fec58b0d61 0x163435b4dff964a) (w 0x4c41d64e018492 0x87419e80ca9c07 0x38162918699043e 0x109c68b8dd11499)) (q (w 0x23d43b04c6b98d6 0x31362648c4c9c0f 0x3282704c7110db9 0x107c61c4ca180b2) (w 0x37fc35b4e0b8ca6 0x2d9e3488b669c1b 0xae2707c7290f99 0x3846033833b0dca))) (q (q (w 0x86a635c7db18d5 0x1cc43e84e13817e 0x1ae270ac4590d22 0x280a70bc761198a) (w 0x1f2a70cc9fb0dea 0xdd42484e1b861a 0x1c7c14d86d69c3b 0x38862bc80e89c3f)) (q (w 0x2292711c6d30bbd 0x37437448a5848a 0x1a2c35b4e258dce 0x11b44364e278472) (w 0x38a636686d690db 0x38ae097808f031d 0x1c44716c6cd0da9 0xcbc0704e2f8952))))) (q (q (q (q (w 0xcfc67a4e31817e 0x38ce15b8bae99eb 0x344e1c48d1319bd 0xae271ac7d30f39) (w 0x321c5e04e3780c6 0x1b347124425884a 0x10962128bba9783 0x12425ddc137117d)) (q (w 0x293a71cc25d190e 0x10ec6584a4f84e2 0x81c10781dc9963 0x105c17d847c840f) (w 0xbee31285d0841f 0x1ae271dc6cd0f11 0x19342e74e3d847e 0x1e4c5324e3f822a))) (q (q (w 0x390e3978bc09c83 0x39163ec85af0d95 0x292723c6571771 0x135c3734e49902e) (w 0x31e063822289af 0xe62725cd9709ed 0x1c0427b4e4d823e 0xa82727c49d093e)) (q (w 0x10e43e64e518626 0x395621c87c89ca7 0x1c047278d970f31 0x1a7c0634d978102) (w 0x46c5b98ae29c9f 0x395e3ea8b3c96e7 0x20fe1cc883f0385 0xeb272cc5a90ef5)))) (q (q (q (w 0x2640c74e5b87ca 0x8e435a4e5d84b2 0x398611986b49cbf 0xe6a731c35708f5) (w 0x127c65e4e65901e 0x1054571449f893a 0x39a60b785f49ccf 0x1b62735c71b0dad)) (q (w 0x46c2e94e6d8986 0xe9436b4e6f893a 0x39ce03e81829ce3 0x88a73ac4130731) (w 0x17d205cc44f0172 0x2c2c2484e7789c2 0x39ee1fc87c89cf3 0x5fa73ec23108ed))) (q (q (w 0x36f228fc49d0a3e 0xc643844dbd8e36 0x3a0636686d89cff 0x1bb2741c6971701) (w 0x163c3b04e8589b2 0xd643b04e8786ba 0x2c1658287d09d13 0x16a4745c0af01d5)) (q (w 0x80610081809d1b 0x11da1f2c3e50f39 0x1a2c35a4e8f848a 0x29743c58a649d23) (w 0x3a5638e86d49d27 0x394636c8e510da9 0xab416d4e978f06 0x29443c88a649d33))))))) (q (q (q (q (q (w 0x2d565aa83ce9d37 0x292a74ec2990db1 0x390674986091c82 0xf2a74fc7d9167d) (w 0x14743534ea1855a 0x3a9642782a49d47 0x402753c3110541 0x3aae2e28ea98346)) (q (w 0x3ab63ba871b0fd5 0x3abe1e982971811 0x365e7208d9712b5 0x11da758c09705b5) (w 0x6c4604eb3882a 0x2a1654280170022 0x3ad609381331181 0x3ade33580af03b9))) (q (q (w 0x2cda75cc3350e9d 0x8b458f4b3786c6 0x2bb275dc64d174a 0x10c1504ebd8c96) (w 0x3b0636a830f1d7f 0x2cfc3e2877d0dae 0x2c82761c7d30e36 0x92c5e84ec58d9a)) (q (w 0xbd42168db297a3 0x43c09088029b67 0x3b263258c129d8f 0x23f2765c6fb0f31) (w 0x25ac00880170036 0x196c2e08e8292d7 0x3b361fb82f49d07 0x3b3e01f803305a9)))) (q (q (q (w 0x17d25cec41f1739 0x32e06584df0ae6 0x3b463be84390f8d 0x2742769c279180d) (w 0x3b5e3048ed58f26 0x27c2053c53d014d 0x1e4c4f8453d9dae 0x26da76dc9d11db3)) (q (w 0x22fc43d4edd9d5e 0xe244e8817302d6 0x106461c4edf87ae 0x3cc43d4ee18ca6) (w 0x2fbc771cb89075a 0x337c68983c7054e 0xf5c1c489df04ee 0x271e76789c69dcb))) (q (q (w 0x2602773c05705b9 0x271c773887b01e6 0x33fc43d498187ae 0x271e1c4816102b6) (w 0xb1c3798c5513b1 0x8c423d888117e2 0x27941ac89c712a2 0x26044db83d71c6a)) (q (w 0xcdc19889bf132e 0x119467b8cf508da 0x260622783d70712 0x38cc6f4873113b1) (w 0x21ec4ea82311856 0x4c46168e5712a2 0x265c1ff83ad1712 0x26fc1ac89f108d6))))) (q (q (q (q (w 0x26dc14d82f508c2 0x26045f783ab052e 0x27941c4827713be 0x50267fc3d71c6a) (w 0x27643088e3b01ee 0xb1c57d86f31392 0x254423d888117e2 0x3852163c35904f6)) (q (w 0x1ad44ec88d115fe 0x2734348864d056e 0x4d44ea887b0796 0xb1c30c8127138e) (w 0x26fc67f89770456 0x11841ff89f1132e 0x279417a89b708d6 0xeac71a829b052e))) (q (q (w 0x26045f78b89075a 0xe244ef8277089e 0xd643f9498187ae 0x10cc4bb89bf047a) (w 0x21ec5c48b69080e 0x52c689810301e6 0x38d44f28ee5136e 0x260466f89c712a2)) (q (w 0x1e5476f49c787ae 0x271c40582b313b2 0x337c1c483c713be 0x21ea405c3d71302) (w 0x265c4bb816d026e 0x26060798231047a 0x4dc43d81731db5 0x218c0bf49c781e6)))) (q (q (q (w 0x10644c081030296 0x202c4f689c712ee 0x218e1eb8d13089e 0x2c5a67fc30b1d9d) (w 0x27340bf8831163a 0x25dc431887b027a 0x40c0798981138e 0x218e0a5880b13da)) (q (w 0x3b524c0c79113e1 0x27424e3c9f10c02 0xfec6114b178f2a 0xacc43d82f501f6) (w 0x344c1e3829f0d9a 0x11dc37c844f13b2 0x20dc53988850592 0x9ec0408183106a))) (q (w 0x82413c89df04ee 0x101c4e389d50496 0xf5c65a8389075a 0x218c76e814b10c6) (w 0x10c7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(83,9887945740058838016004),(92,8191075032088661450767),(99,67103020796438582157107350),(101,571993285661066193087746924678),(110,1121523314164293729),(111,1121527164602957950),(119,1703885830509216145508482672541700),(130,1002751380351690879196421210116),(145,108312969494662),(250,1445708812874547232),(251,3350807),(252,12080308276),(256,1535741218305245192),(258,62871189992352237745176712),(259,67405731727066671241920652),(260,828761849185280148),(263,114859759342597481028755488),(326,1315075283132653572),(336,810742502202318980),(338,1324114368627269638),(348,1035923583082487942),(351,64383048328718116948459667),(355,22838739768379543436434894339043463605612523577376),(372,14794766160564486242338),(381,1531276106215890964),(432,2271892338242268744948661323317264),(498,140754200043701),(500,1589788262325714952),(501,833250051756654632),(503,29319919505397767626555414),(510,186930197864468),(512,124258908332187),(513,1711436585461260333),(519,1711436584052023325),(529,8633945525140149616802),(530,633896029395834120409508454545),(532,8633927506343123763357),(534,9335106447525364908189),(542,3579091735397427052573),(546,9298023808193998979227),(547,1135012671898681500),(548,9298023808193663434908),(549,1135011022027219100),(550,15168282788),(559,14757962747159198941214),(576,4503234732205480625302867769737358),(591,12101573076292473528387),(592,887298196832829572),(593,896305396087570564),(594,950348591616016516),(595,124804368744580),(599,1126004373065261210),(600,1459212463857246212),(603,124259109773476),(609,954875284611965060),(616,12027736546106405347334),(617,12027736550504854511622),(619,1071983720075485385),(621,579421832775745762476176982148),(626,963883583378350214),(627,1035941177416278150),(651,15053020595190753755202),(653,923326993851793540),(655,3136248251299521544212),(656,932334193106534532),(659,986377388634980484),(660,119860593524899),(670,16711360547),(674,4868332964281059952614886513688712),(688,14362771508),(720,9150670547930928717944),(739,981902380739747986),(746,117661972291668),(756,138552827437180),(761,122608969900183),(788,1878052727834763290),(791,579423947990079194407487381654),(793,137454121820307),(802,12987079838376621506589),(829,41875570482603268438297033363745243272),(842,2555846082063747991168796903096350),(881,136904298184728),(891,1035937873579024425),(900,1135039063399170220),(903,138555311210682),(907,1639371844329504812),(908,307042076882473917298936135724),(914,864776896871931929),(918,131407076188334),(928,34894767841059528424976400193305442996530736103458),(933,131957436235982),(934,131957436235950),(935,131957436039342),(936,131407076245678),(978,1053947328648847525),(987,117658214195228),(999,8762315419703491873508791253598240),(1016,188188649182078803550041849860),(1017,19647258394216945212899348),(1018,14499438098204019703812),(1019,16912449623),(1020,16913186940),(1021,72845455256526777146785932),(1022,14352044302795457003554),(1023,14942159955973048942596),(1024,3318039),(1025,15089733908562725355524),(1026,7748447747163028619411),(1027,136901278507060),(1028,623979815286658158755778363540),(1029,139104932503587),(1030,66497856775239681491239059),(1031,3547445),(1032,12950091770787864870978),(1034,3318025),(1037,3318029),(1038,3350797),(1039,3481873),(1040,3547409),(1041,10330559509787811454981),(1042,8744621485983115149468),(1043,14647102120587555913734),(1044,212945635287622766310694371332),(1045,1153060608666992819),(1046,131957435981998),(1049,279803768798001336046537932822),(1051,3514649),(1052,3547417),(1054,3350811),(1055,27807507699133690547486740),(1056,3514653),(1057,3547421),(1058,3383583),(1059,3547423),(1060,3318049),(1061,3252517),(1063,3252519),(1064,3350823),(1066,9335174030111373131952),(1067,68725181423645),(1068,999901932284960910),(1069,3547433),(1070,14499618255385133416482),(1071,14352044320389790793794),(1072,14610298719827390726178),(1073,75262310672449029252866073),(1074,14905446625006743552034),(1075,15089914065743839068194),(1078,1121494175495479449),(1079,66499000599473590939918484),(1082,113260906021007),(1084,1950094376940568608),(1085,80273342496803),(1091,3547457),(1092,3252549),(1093,11275001896),(1094,3252551),(1095,14794766178158820032578),(1096,3318087),(1098,29319845709414272392757277),(1100,3023177),(1101,10330505461644010881029),(1102,562996686692261908),(1104,3318097),(1105,14942340130748496445506),(1106,3579051200252807127069),(1107,1860038329325281306),(1108,3318109),(1109,80273342496875),(1110,279803768797938284000541147144),(1111,12433582936723997425730),(1112,756685010740740136),(1114,279796513545776008663348224020),(1115,3579060201952221798408),(1117,11806208974137992675345),(1119,828761849185075333),(1120,954843394345042004),(1121,864771401797632064),(1124,1134987379439861884),(1126,8523404684932469547160),(1127,80273342496894),(1132,14351864145614343290884),(1133,1080944183911415920),(1136,277331515939624790701357154348),(1140,1445673074249859080),(1141,963850593599782998),(1142,15053047628335000698926),(1146,3481969),(1147,1035908187637710950),(1150,684627416702812184),(1152,3449209),(1153,4169450589554852831249),(1157,1008886589873487968),(1158,810728206269186100),(1159,89464347903039054343880729),(1160,37782510954696408232853535),(1161,657604719426961424),(1166,14130714927699528908848),(1167,8634116662475946819734),(1175,864775251229179968),(1179,1117012568181407864),(1186,1080943079768596521),(1188,309519165960682786821769601049),(1198,887298197302730884),(1205,981897982155882520),(1212,869295895300300828),(1216,843811),(1228,711649014467035166),(1232,12349366422),(1244,1697892797807820832),(1250,6789217068525546537093),(1265,810733703222796349),(1276,63777626147688221615734916),(1283,756683907134595081),(1290,279807093712985176152765308945),(1297,208919893876828),(1302,9445872506201682968733),(1309,981897982156210240),(1316,633896029395852146902847193233),(1318,9445602261634255282336),(1319,633901773306294968571101724817),(1321,106389641527147772022104089),(1323,846777897163571333),(1325,99136086640987943144554504),(1327,1116972980930379896),(1329,240188176051521727687804821529),(1331,27808430103891370167140360),(1337,3481897),(1346,981901280825409620),(1354,981902380337037398),(1373,10330415389651463372805),(1377,3449113),(1386,2892057),(1387,29319919527889374464344072),(1388,104465954152598),(1389,6383316631413488566420),(1390,28412966809682178847457288),(1391,12885614656),(1392,12618009843414641926169),(1393,1387155418501259289),(1394,3383639),(1395,3416445),(1396,3121505),(1397,4612172460519766851664),(1398,4612172460519766851616),(1399,14362869824),(1400,131401304367238),(1401,130857387319462),(1402,1153060609606951132),(1403,1153060609002799323),(1404,544759509646406076895413289100),(1405,89464679944432381115809817),(1406,70729281719430107792457890),(1407,3383679),(1408,1387141674135953433),(1409,963859941059395735),(1410,38387453493361538668937248),(1411,1067452076055724084),(1412,1157562001754161216),(1413,8633945526239057166495),(1414,810713909262090292),(1415,14227791956),(1416,65977140707352),(1417,136902687252564),(1418,1157562001888608320),(1419,14362140707),(1420,3121461),(1421,1157494381789249600),(1422,3416405),(1423,1535780805556273184),(1424,127008761233577),(1425,1040455773166575782),(1426,3514721),(1427,2398355985748044578848),(1428,1445708813008764960),(1429,29318849481640505531203615),(1430,16712081601),(1431,229251731456020),(1432,3449173),(1433,38387453479834795660148768),(1434,7121168378863580069916),(1435,8633945523490613698722),(1436,67101249760377172994998414),(1437,66498484090646673965162650),(1438,9445872513899069612189),(1439,1153060609002799292),(1440,689132665060360244),(1441,2150158270771006118241827568320546),(1442,846777897163399315),(1443,154489773064252),(1444,7933005284632488460420),(1445,9445872513898734166197),(1446,104465953898643),(1447,9445872513898734067869),(1448,16643981399),(1449,633901773306272447823716139170),(1450,96720633357740580454924320),(1451,9150310226421875671070),(1452,103366442524820),(1453,3416373),(1454,9445872508949925167261),(1455,62870636662092569238446216),(1456,2793781),(1457,382843355278901268),(1458,84120693293128),(1459,4686035998005518393373),(1460,1139511872942481541),(1461,855785096015585430),(1462,229253879201812),(1463,29319845709414273399390228),(1464,3514709),(1465,382843355748802585),(1466,279803768023161506162335227924),(1467,101166412488840),(1468,1153060607593250925),(1469,4464580475937112850464),(1470,70729281750955304915607714),(1471,116010826121366),(1472,9335052421375286984858),(1473,16980582593),(1474,84122774044798),(1475,9224371956933029240979),(1476,136901815607429),(1477,8892199939422498898056),(1478,136905372737720),(1479,1121512865716158548),(1480,1139534965237235890),(1481,563000534983155732),(1482,563003283292266516),(1483,563003283292266521),(1484,4612100396326712680473),(1485,4612100382582011887636),(1486,1711436584387518493),(1487,2629913),(1488,169335864131637),(1489,2398346974700163563540),(1490,1531277205324603421),(1491,633898146528692004546223014045),(1492,124258841370820),(1493,15168315597),(1494,8855455092055700259016),(1495,15503769766),(1496,9482765988852080984242),(1497,7121289990348647751840),(1498,12581147876616525348872),(1499,3121473),(1500,4612100385331395133472),(1501,828761849185149061),(1502,209460992057380),(1503,2629929),(1504,136905171460193),(1505,554661822473859659052858130574),(1506,1017933926403367090),(1507,563003283292323869),(1508,10201260056),(1509,3481929),(1510,14362542104),(1511,1117010915222388856),(1512,711652310518341665),(1513,62870525954605979326881928),(1514,1445673074249875476),(1515,11806488200064138477599),(1516,11806488217657465503775),(1517,3449161),(1518,257520848090832965900827885576),(1519,257520848017045989606123896840),(1520,257520848090832965900962103304),(1521,1139531116677685405),(1522,5608458756888971116553),(1523,2109568691251538281200733216997384),(1524,900799093062967305),(1525,8633945525139679756445),(1526,9298240005718211657924),(1527,9335106447525834768546),(1528,3449129),(1529,257520848017045989605989679112),(1530,959382182504931349),(1531,124259109470341),(1532,563009333223923732),(1533,208923115102268),(1534,10367822327739895283720),(1535,229256563753020),(1536,194072191664188),(1537,4612122918174146920480),(1538,76171182126843590505758853),(1539,1387177409069359140),(1540,101167217803412),(1541,27808429941757935089778696),(1542,562996686692261913),(1543,71333560125763488272449669),(1544,139103389196484),(1545,229254349103172),(1546,139103389196452),(1547,810733700538114069),(1548,19647332181193240051105812),(1549,70728949664515535502753940),(1550,117660630114368),(1551,62870636653085369849487502),(1552,2398355985748044546068),(1553,137454121795771),(1554,124259512541371),(1555,1531274456545533977),(1556,262470492037476336092465086468),(1557,109413756452999),(1558,1139511872942481555),(1559,1053940730773733538),(1560,15167946821),(1561,12987016787981905764384),(1562,169335864074260),(1563,229256563884124),(1564,4612122919274463854624),(1565,2576140873485644109582156943425570),(1566,3394583733124747935764),(1567,229252201357332),(1568,4612172442925433061408),(1569,4612172442924828983328),(1570,37782916796561984512720921),(1571,16107044951),(1572,66497856833789775383339156),(1573,1950076232515354632),(1574,314470925933311835585707646984),(1575,12987016787982039646225),(1576,3514697),(1577,2695465),(1578,15973802150),(1579,154485410668564),(1580,2213847997219260776468),(1581,633896029395834128106291200157),(1582,8338666980381257539604),(1583,58033088484009311853781017),(1584,118209849352345),(1585,14647012050793696116740),(1586,1071983720075149383),(1587,563000535318700052),(1588,13577880060690827116592),(1589,76473450475217251330179232),(1590,29319845686869884097691656),(1591,117659824807988),(1592,9445602263833815408807),(1593,9445602263833211363488),(1594,75868175800576053846638739),(1595,209463139803204),(1596,17181909173),(1597,1040435979876712623),(1598,10330361346455935041553),(1599,208923115102300),(1600,544750442628953971534915158044),(1601,67102393593621030745907350),(1602,1017933926738911410),(1603,8633945523490613641361),(1604,75564874335441879278280861),(1605,1711436584052170821),(1606,846777897163235461),(1607,123314603042287727034376258),(1608,66497856896837421320347796),(1609,1387155418031349785),(1610,1153060609606951100),(1611,1531305793096949828),(1612,103366442524836),(1613,1017928977325973682),(1614,579425762190514891892708401302),(1615,15975348768584749072392),(1616,127008760733831),(1617,70730683680981960566825122),(1618,124255820914821),(1619,99136086609449551411879944),(1620,99136086609449551411879961),(1621,66497856896837421320347788),(1622,1387155418031357977),(1623,37782916774054981492047897),(1624,101167217877149),(1625,10330320812410021150725),(1626,136901345706132),(1627,154487558414356),(1628,229254349103124),(1629,194069977014292),(1630,99136086640987943144570948),(1631,1040441476293132328),(1632,99135754459968184181399577),(1633,14610298737421724516418),(1634,3023201),(1635,1157562001888608368),(1636,139103389237435),(1637,12101951378660031799304),(1638,7379454324941129851014),(1639,75566055071195379098968221),(1640,99136086640974748669059080),(1641,2531609),(1642,176475173322772),(1643,1017921279804940452),(1644,180875367579668),(1645,99135754491495030840434705),(1646,900799097895395409),(1647,136901949825174),(1648,66497856775238581375606917),(1649,136901815607460),(1650,1139548159443697837),(1651,139103388934308),(1652,1040432680938946695),(1653,138552827412601),(1654,1080943083862237225),(1655,67102393539577835217404049),(1656,62871559003799854343397511),(1657,70729244825941959299481748),(1658,131403989008559),(1659,101167217893526),(1660,626473528607488225424522363030),(1661,13614165544744260255752),(1662,12986944727639021322271),(1663,57128534157826009028796549),(1664,8191183127276483240086),(1665,9445602261634188050582),(1666,72846082459336082153635976),(1667,66497856797758229383905413),(1668,8855301943827497287845),(1669,8855121781692070961176),(1670,8855391997672062066729),(1671,6494006103054195196039),(1672,954848893111279751),(1673,1121500773169406087),(1674,132506319429833),(1675,9335106449725394895010),(1676,15973802182),(1677,8855301925678172479529),(1678,2031703),(1679,1697892797807722528),(1680,1080973869852729385),(1681,138004548583588),(1682,9445872506202152796324),(1683,11806425149670160670752),(1684,3023129),(1685,7932901679850289528979),(1686,968373436358566035),(1687,9150454357554480742416),(1688,869295895098941590),(1689,968380035106226335),(1690,1531277205727518788),(1691,9150589481488032718968),(1692,12987079838376621940768),(1693,106115690905630),(1694,12986944727088862855199),(1695,10330559504839942021139),(1696,106115490029732),(1697,3579091739247865233428),(1698,13577880060690558484528),(1699,8855513621256522236069),(1700,62871780364728738858016908),(1701,869292043318198288),(1702,119860593524862),(1703,62871559003799854209179781),(1704,186931808477204),(1705,53199119357155448965939336),(1706,106115624247446),(1707,12987016787981905797152),(1708,8052809884763821792955880461033497),(1709,10330505466592283009046),(1710,968356942811529342),(1711,12987070831176964505632),(1712,5030552625516973389041000359534712),(1713,9150553421901131186296),(1714,299484210213223333887750577621363996172296),(1715,103366241058964),(1716,2271892346101135253292025345753104),(1717,106115490029716),(1718,1711436584052072507),(1719,139101174407316),(1720,18858582120),(1721,89464347903035205851840537),(1722,139101174407332),(1723,1153060607593250995),(1724,77380587498732848476881044),(1725,1157494381789184064),(1726,86441664311034065799340054),(1727,1071983720075550921),(1728,990910129817288852),(1729,11806488233050628382752),(1730,10330505466592283009044),(1731,4612100385331193577503),(1732,99135754568056224505602065),(1733,1040435979474034838),(1734,693301132460930030030406492182),(1735,1531274456545304595),(1736,990910129816895557),(1737,10367538570177045364744),(1738,257506036793989633953746812936),(1739,66525352976425),(1740,990910129816248341),(1741,968378385436033183),(1742,11806208967541325561887),(1743,72845418376549429549342860),(1744,8892371093253319286929),(1745,72845455265533976401526924),(1746,1711436584052203597),(1747,1589788262325731336),(1748,122105418783587037975224354),(1749,132506655146159),(1750,10921224649951181832200),(1751,1589840494832894014),(1752,9335169515514481582200),(1753,626468995135826796303411855517),(1754,1117010915222290462),(1755,10367538587771379154952),(1756,77380144655278989489987729),(1757,62870636594536924620898437),(1758,1153060609002537147),(1759,19647332181193240051089416),(1760,12101951378659562012680),(1761,38388006895682649101434911),(1762,70730204155725630730969234),(1763,4612122903329531756573),(1764,122408425186410819356295234),(1765,119688342092277903713206338),(1766,487779811128841541318787465224),(1767,12987070831177568526368),(1768,8892384591956164354210),(1769,103366442524835),(1770,1265564827913945120),(1771,29319919473846178935898120),(1772,8523395679381877997718),(1773,959366236432547868),(1774,66498484090639526938181777),(1775,62870636662092569238446220),(1776,72845455265533977341075596),(1777,1040432680939151519),(1778,579420320474669516182225436829),(1779,53198639737299335484866695),(1780,38387453493345593602605087),(1781,131957436063918),(1782,11806208966990563106833),(1783,7674638256168252850309),(1784,11806208974138261110801),(1785,12986944721041146249247),(1786,855785096216961193),(1787,1711436585125814325),(1788,981886983952621719),(1789,138555311210687),(1790,12987016787982040137801),(1791,3088737),(1792,12986944728737324933137),(1793,6936804533563976556697),(1794,557139212270719285252192338054),(1795,15680241429891131244592),(1796,13154680941),(1797,4612122919271846379549),(1798,1697910392141512736),(1799,1153060607593250989),(1800,131404995559591),(1801,57430433512784046031290513),(1803,279807698175895011507852148768),(1804,8486403086198965608488),(1805,9335178522162772713645),(1806,58337681405931763935740049),(1807,132506319233197),(1808,6493974569610265034833),(1809,8744747599968431546516),(1810,1121527164602957921),(1811,12986944724889504325663),(1812,15839584420),(1813,55616491367525793297211525),(1814,15839584452),(1815,15503040581),(1816,52896666541324006669254792),(1817,15503769735),(1818,139104932995256),(1819,1035923583082487959),(1820,4746561749540568281227065086435473),(1821,137454457340082),(1822,12986944727638283100185),(1823,12544222866020157857817),(1824,1253443),(1825,136904700715105),(1826,76473450434700800018350225),(1827,37782068102217756999680029),(1828,14315015698960621871108),(1829,13909313446075121041416),(1830,1387155418501259293),(1831,68009715161149554038136982),(1832,1017921280006226052),(1833,9445872506202152771741),(1834,9445872513898734166173),(1836,9445818463005617553553),(1837,9187347846801680384148),(1838,55616823417926319323906193),(1839,12986944728738600329247),(1840,12986944728738600050713),(1841,11806208975237504303121),(1842,238047824478228),(1843,11363757346092111798297),(1844,8191322758108935348359),(1845,139104396001444),(1846,8338883196601329025156),(1847,1531270607046877209),(1848,1062973769558466741),(1849,10330505461644010897425),(1850,1387144422915022868),(1851,8191322758109539254407),(1852,4746561748935957752424567479206047),(1853,9445872513898734117019),(1854,11806208975238779363353),(1855,1135039063399170189),(1856,15503753380),(1857,1139534415481462938),(1858,1071983719337238694),(1859,111225344864159680946511889),(1860,111225344864159681416273961),(1861,62871706577752443885592712),(1862,72845344589573134576918664),(1863,11806353092076257116189),(1864,12986944727638752886815),(1865,2031683),(1866,132506319429828),(1867,950367285595668612),(1868,1040432680335081608),(1869,1884227),(1870,124257968660613),(1871,1139543211977179324),(1872,1040432680939102358),(1873,1008928925903593630),(1874,1787985130246430726),(1875,810740302977540228),(1876,66196437058138960729112723),(1877,8080475631340185878675),(1878,636376142485904191705562218672),(1879,12148088980),(1880,7416419872882549883013),(1881,11806479192865823432736),(1882,7822234722908043788372),(1883,68009641239055374371422353),(1884,131957436039345),(1885,3579091735397427044381),(1886,4612172460519766794272),(1887,887308094182588581),(1888,8707881120222623891621),(1889,9335174030110164943016),(1890,15503769769),(1891,123615801299355078483943430),(1892,1878069770600489028),(1893,206716307120201),(1894,8633936517940425097378),(1896,9445872506202622533789),(1897,1387177409069359139),(1899,136899466354723),(1900,712739),(1901,1753123),(1904,4612122919272651685917),(1905,616550965866858332995313516579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c4e486051db5 0x20426488b690c7 0x38563488d42938f 0x27625efc58b17bd) (w 0x9dc21182b31302 0x3b8c43189bf13be 0x2bf41eb838900c6 0xf5c1c489df04ee)) (q (w 0x37d2031c863137e 0x12a436e486388ca 0x113c72389ec9303 0x10a44bb823d080e) (w 0x108c4df880b19be 0xf5c0318cf713be 0x17ec58b4afd84ee 0x4f443d82b713b2))) (q (q (w 0x202457e89cd025a 0x277c13b84230852 0xe241e58cf71016 0x2bf60318cdf07ae) (w 0x1e9443d83111a1d 0x24b4235812905ea 0x8f4123899712ee 0x277c13b82270462)) (q (w 0x1ec1ab8dbe925b 0xadc3c889d8962f 0x2e241e5812910f6 0x27c41c48afd075a) (w 0x1ad243dc06307ae 0x2c9432989d98d22 0x11dc3ef888513aa 0x25dc163841913ca)))) (q (q (q (w 0x11ac1ff899710f6 0x9dc14d82f513e2 0x24b43ce817713be 0x26dc40589ed089e) (w 0x2e241d583cb052e 0x33dc1c48afd075a 0xb1e0318cdf07ae 0x337c1638b7d137d)) (q (w 0x277c0318cf704ee 0xf5c1c48afd0756 0x18c76b895080c7 0x1e2c4f4406393e2) (w 0x9ec6b9406380c6 0x4f44e2427784f2 0x18e03189f084f3 0x9ee4f4878b13e1))) (q (q (w 0x33d4163c2b318a9 0x21ee6b8817e9017 0x339a496c07b0309 0x1b346bf49778536) (w 0x277e2a484c2932f 0x1ae24f4c64b0ba1 0x52c2fa4afd8b1a 0x315612d8e7896fb)) (q (w 0x13926b9c23b0309 0x63a6dfc6e90ada 0x26ea723c1610116 0x3a4272bc0631da6) (w 0xe341e34e798466 0x3b3e2628ec49d23 0x1e726abc6491aad 0x14f44a84ed387c2))))) (q (q (q (q (w 0x14f603189bb1926 0x38b276ac66d0f91 0x2cbc4294ed78bb2 0x2d7e1b28b5e9db7) (w 0x322276ec52f0cb1 0x12a47164c89871a 0x3b8e5b085d09dbf 0x1ebc48d880f1cad)) (q (w 0x1f4c4f684150c96 0x18044ea80631376 0x395e7698ed913a2 0x272408d824b1b09) (w 0x182430289d512a2 0x26ec76c89d10c02 0x26dc439883700c6 0x18244a84e579cae))) (q (q (w 0x3b644e88e571926 0x1eba649c0631376 0x17ec4e64e579236 0x324e76c89d11926) (w 0x26fc772c7e10f39 0xf744df4ee79926 0x2742649cee71926 0x2e4a773ced90bf6)) (q (w 0x209c6e54ee98c96 0x1adc32489f10d22 0x46c2c58a5302fe 0x27544a889c90496) (w 0x1430086090c0a 0x26ec4ee89c3000e 0x279476c89d100c6 0x20dc77389cd1926)))) (q (q (q (w 0x2542002c873164a 0x27543258609184e 0x1e743eb87e313da 0x273476c89d107da) (w 0x2dc403189bb1dce 0x1600289bf10e6 0x25444e486ff04ed 0x3b644e886090c0a)) (q (w 0x21c45398c9313ca 0x2732002c005136e 0x9ec0028ee70a7a 0x1dec2b38750800b) (w 0x10c26140078ee6 0x1c842d2877a80c7 0x21cc5b88ba484ef 0x14f621c8b5c84f7))) (q (q (w 0x256a413c3db174d 0x153c73f49519c82 0x26de1eb8d1292b7 0x3ad24ddce6f12a1) (w 0x1f6c29e49bf826a 0x270e1348eb68a7b 0x37b24e4c3df1c8d 0x1c1438c49cd846a)) (q (w 0x27461228dc68e33 0x25424eac2391bd1 0x1f74527451f8a3e 0x27961238b1693bb) (w 0x16da33dc5190cf5 0x5222dbc5b90a32 0x36920a1c143001a 0x26c4a341498caa)))))) (q (q (q (q (q (w 0xa3c6ba45b99416 0x1904324851693db 0x14088810493e3 0x35e43bf8e22820b) (w 0x10fc33987c90f9a 0x6c6e241118276 0x1bde37b8e18949f 0x2c5e5f48be512bd)) (q (w 0x1fc25dacbb50b99 0x2d841cf47f1800a 0x18fc20385d117cb 0x6d2649c7c50f8e) (w 0x198c5a74d1384ae 0x22844724b4f8f3e 0x35e62a487cc91cb 0x1b5c6d2c54700c5))) (q (q (w 0x24be099892e9b8b 0xb6a1f3c3e71c05 0x6ca6e3c08b0556 0x6ce111822504a2) (w 0x37a6348868b1539 0x37a44d386891369 0x24ac12189749bd3 0x8b411b89289bdb)) (q (w 0x19ac3654ded9bda 0xca43b04e038b4a 0xbfc38c4e19863e 0x1eba711c7590ec2) (w 0x91c6f84e41882e 0xcf418a8ecc9be3 0x87c59c81dd03be 0x247648e87d09c8f)))) (q (q (q (w 0x42737c25f0439 0x1f1273fc5a70b3a 0x1e0c2ef4eb58e52 0x54c11881829d6f) (w 0x1adc29786b49d9b 0x30ee0028c3a8a5f 0x2246cc00511b1 0x143fa4009800a)) (q (w 0x200e00288028feb 0x1ffa631c00518c5 0x1443247ff800a 0x219e002886690cb) (w 0x1ff2430c00510c1 0x1442e47fd800a 0xba600282e890bb 0x1d02414c0051051))) (q (q (w 0x145a14741800a 0x36a60028da89687 0x35621b0c00506c1 0x140774d59800a) (w 0x160028ec681df 0x39f2763c57b1685 0x17f454c4e7d88b2 0x184c4b14ed992de)) (q (w 0x258276cced90bf6 0x3b4a773ca7d0c12 0x4bc52f4eeb8fa6 0x223c4634eed824a) (w 0x7f40268802911f 0x4740dc810b03f6 0x7ec02681fc8217 0x3b740878005032e))))) (q (q (q (q (w 0x217c41e88c50216 0x1adc29785590a2e 0x21f442287070d6a 0x2192026c885164a) (w 0xd4c5a1410b8ffe 0x3b64773411d9ad2 0x2f0454041b98f2e 0x2f0454841fb8bf6)) (q (w 0x11643e8872f03f6 0x7ee3c887930d22 0x1de21a9c4591655 0x251c564837f1d5a) (w 0x17e453b8e010b16 0x15e454c86a91db2 0x1b5c38f8c9c90fb 0x60c564814b0dd2))) (q (q (w 0x17f4040858b07e6 0x265c3668a771db2 0x2c9435b887d1416 0x11dc44088851586) (w 0x2a242dd8353050a 0x7ec54c8ab3157e 0x1cbc11c839308e2 0x1e4c34884590fa2)) (q (w 0xf2a0fdc78b0f22 0x46c610435395e6 0x259c30d8a6e90fb 0xb943a0858b1782) (w 0x192c2ac804d05c6 0x34f435a86b70a5e 0x11dc6108885164a 0x1e443e887070e5e)))) (q (q (q (w 0x1a440fd887d12a2 0x2a62171c4590472 0xab437448c5932e 0xb943a048c78d9a) (w 0x192c2ac858b009a 0x34f435a86b70a5e 0x2c9c1438885164a 0x231c50584771842)) (q (w 0xb8c55988c514ee 0x8e40fd887d12a2 0x11643e887070e5e 0x1e2c3c887930d22) (w 0x7ee0028516809b 0x2492171c7510ee9 0x8e422c804d10f2 0x1e0415383ca809b))) (q (q (w 0x78a172c7cb1b66 0xc243ba4741836a 0x236440948798626 0x162c3b048138106) (w 0x2cae3448d42918b 0x327634086411a85 0x6c00880171215 0x200c28b4ead9546)) (q (w 0x15ec26384f29dbb 0x3bbe13384969dcf 0x35e2480c9010f31 0x1e7c33c4d798a8e) (w 0xb5a778c7c70f9a 0x1f12779c2dd006a 0x1e3455b4ef58f02 0x261277cc78b1def))))))) (q (q (q (q (q (q (w 0x3bf608d8efb8226 0x3bfe18c831703c9 0x33da651c27f1945 0xf6c1e44f0187aa) (w 0x1b72781c78702ca 0xbc42214f05853a 0xf4c64c4f0785d6 0xabc27186ea9e13)) (q (w 0x1a1c3408cc29e17 0xf241538c2e9e1b 0x22fa617c3e1079a 0x3932787c13307aa) (w 0x12ac76e4e4d8826 0x9e61e982789e23 0x1012789c13d0bbd 0x319278ac77d0f0a))) (q (q (w 0x39944844c658546 0x2afc3c58ac69ccb 0x3c5e02d84e4957f 0x1c2c37480670dcd) (w 0x22342684f198e1a 0x138c73444d19986 0x39a60b283ca911b 0x2b1a78dc22f0309)) (q (w 0x46c0c04ac78f22 0x3c7e38a8b429e3b 0x38de1e38e370791 0xe7a790c6151545) (w 0x18045514f238226 0x1b9c78c8e2509ca 0x2abc38685250e16 0x38947904525958e)))) (q (q (q (w 0x2abc386870b0a4a 0x130a292cabf158e 0x3afc36a470b8082 0x4bc0c7470d8dae) (w 0x2abe68f87989547 0x2afe300861509c9 0x219a563c15f031d 0x27c468fc4090822)) (q (w 0x3c863258b989e33 0x11ea792c4b90a15 0x191c3d54f278496 0x3cae0b283cc9e53) (w 0x38a796c0810599 0x19c2734f2f8152 0x1cd639a8b429e63 0xe7a799c39508f9))) (q (q (w 0x46c61f4f35850a 0x23a6474847c9e6f 0x30ca5dfcbbf0599 0x33144624f3987d2) (w 0x1f3e44387ce9e77 0xe6279ec06109cd 0xb40774f3f880e 0x3be4578594805b)) (q (w 0x16fc1c78167057d 0x13ec29a86b8857f 0x1fd443545958b06 0x1fd61af807900e2) (w 0x20a2457c2a3078d 0x20427d4f419b1e 0x3d161ac84749e87 0x3d1e0a781551005))))) (q (q (q (q (w 0x1eb27a4c2890591 0x3d365a18f4b881a 0x11d27a7c06509c9 0x92c7594f5186aa) (w 0x3d4e1ec84989d67 0x1a527aac6490d71 0x16ac30f4f578abe 0x3aba7adc6cb1eb3)) (q (w 0x15742794f5d8206 0x114c4324f5f8aae 0x119c7a94f6188ae 0x1f743368e529ea7) (w 0x3d962d787769ec7 0x1e62551c0951545 0xdc26149b99372 0x398e1268e629ecf))) (q (q (w 0x2e927b4c63f0d71 0x4846314f6b963a 0x157c2ab87608243 0x2cf63ec8b3c8abf) (w 0xb24166831f0549 0x19743358a3a9edb 0x35d401f81409477 0x1ec1664f6f9ade)) (q (w 0x3dce3ac8ab89ee3 0x3dd612a826b1351 0x86a7bbc3590595 0x31cc1e74f79833a) (w 0x14943ee849716a6 0x12b42638edc98e7 0x3a9675288609ef7 0x1baa67cc52519f1)))) (q (q (q (w 0x9fc17a4f7d856e 0xf241e5846108ca 0x10441cf4f7f8a4a 0x35dc6394f81850e) (w 0x3e0e39c87d098e7 0x21827c2c0bd00d1 0x330a7c3c3510692 0x260a7c4c6550c8e)) (q (w 0x21827c5ca6d0cda 0xa927c6c45108aa 0x14d43f842a590a2 0x25d27c7c5d10ba6) (w 0x28aa4d9c9b30cda 0x9944134f919ade 0x25cc4f98995159a 0x3e4456948278a4a))) (q (q (w 0x101c79a8d249f23 0x3dea79ac71b167e 0x3a9a255c4ab0996 0x9fc1e34ea78076) (w 0x1cc27b4f7b8502 0x2940df4f938996 0x3e563be86d4837f 0x1d8a7cbc7290541)) (q (w 0x2c1c7164f9986b2 0x149417a4f9b943e 0x2c2e2928b0a85eb 0x247a602c5251809) (w 0x149460d491f8a4a 0x10b6292842c9837 0x2fb2214c5250851 0x14942114bed8a4a)))))) (q (q (q (q (q (w 0x2fae2928bea8847 0x316a317c5250c5d 0x14943d24c5b8a4a 0x345e2928d168f4b) (w 0x33ca5f7c52517dd 0x14940084cf38a4a 0x29262928a488023 0x321a5a9c52516a5)) (q (w 0x149400b4c878a4a 0x6e292801a802f 0x37426f2c5251bc9 0x14946354dd18a4a) (w 0x2e9e2928ba698d7 0x38e226dc52509b5 0x14942124e398a4a 0x277629289dc884b))) (q (q (w 0x36ca59bc525166d 0x149473f4db38a4a 0x391e2928e469cff 0x293a62ac52518a9) (w 0x14946174a4f8a4a 0xb9629282e4985f 0x1ae2292c5251945 0x10c46b542438486)) (q (w 0x99413789889947 0x3e761a284909ad7 0xf32486c0111219 0x9844ba4f9f82da) (w 0x26527bacf751312 0x5c4864fa18862 0x1c7c36b490d8036 0x9f41d74fa38526)))) (q (q (q (w 0x109c59b4fa58502 0x2cd612d8b349f4f 0x126c24a8461166d 0x345c59b8a4c9f53) (w 0x2672526cfa9084e 0x1127d5c94f0236 0x10543d94fad8152 0x102420888648f67)) (q (w 0x259408d8a1c9f5f 0x25b408d8a249f63 0x253408f89569f67 0xca43ad4fb5982e) (w 0x94412c89289f6f 0x25d4131892a9f73 0xa5c7844fb99f72 0x9fc58183ca9f77))) (q (q (w 0x494097890a9607 0xd9c1b982f49f7b 0x2cd4128899e9f7f 0x2b40ce82f4966b) (w 0x3f0621681e503be 0x267a7e1c4551685 0x3eea7e2c25704d6 0x11ac17a4fc78862)) (q (w 0x3b1455b4fc988da 0x3d4e7d38f529f97 0x3c22017c02f1f1d 0xc3c3e64f09851e) (w 0x391e0cd8e469f1f 0x2534094813711f9 0x174c017839a9f4f 0x3f3602b82d4805f))))) (q (q (q (q (w 0x26527e7c46105e9 0x13247e54fd18c9a 0xe247504fd3898a 0x10b464882f49fab) (w 0x3a843c28b209923 0x3f6615683c69faf 0x3f6e13e8d7513dd 0xb727a9cf531f51)) (q (w 0x9847a94fdd9f7e 0x5647234f538fba 0x391e2328fce82b3 0x242a788c4ad1e21) (w 0x200a7e7c16702da 0x30a27efc1090232 0x640ac4fe1893a 0x3f8e2368b6a82b3))) (q (q (w 0x3f96762882d118d 0x3a84281838d1fb9 0x1b2a7eec2ad1fae 0x2e9a7f3c7d90b36) (w 0x320c17a4ba78fca 0x345c24a4c839f92 0xa0475089da9fd3 0x3fb62cb87509fd7)) (q (w 0x125a180c3010519 0x3b145564fef9ba2 0x316c1b18bea9fe3 0x32d44f54fa99f52) (w 0x297a7f9c27d137a 0x287a7fac16d02ce 0x36fc3754ff78f2a 0x3fe641686e89b7f)))) (q (q (q (w 0x25ba7fdc6eb171a 0x3b4a7fec991022a 0x33143b04fff8faa 0x265408a8972a003) (w 0x1e4c7ae8a2aa007 0x262408a89649ebb 0x8247bf8cf2a00b 0x10c452150078712)) (q (w 0x218e4318422a013 0x11b47e484291e11 0x402e20c889c9e13 0x584806c793119d) (w 0x10a414a8cf702b6 0x4c41f38ff3196a 0x192c59542958712 0x5d2595c24b07cf))) (q (q (w 0xf1c78483311f9a 0x32d61c48429054e 0x242c7fd879513b5 0xa0c13f80151656) (w 0x32d44a989ef05de 0x4a42f0843f0752 0x3d747578fbb026e 0x276e3c78d1d052a)) (q (w 0x11bc4fc84a71935 0x401c7848129026e 0x33dc1e5827f0556 0x11c41c489db19be) (w 0xea465a49db9a3a 0x27e62f08fbb0252 0xaac4674b2b93e6 0x4a409b8b2b0796)))))))) (q (q (q (q (q (q (q (w 0x1e3c14a89db1d5e 0x3f2214acd1d0712 0x3b4a4edc3c519fe 0x4cc4674b2b8fbe) (w 0x276c0ba4c9b81e6 0x326e0798c9b0282 0xf1c64d8b89119d 0x23da64dc0f30712)) (q (w 0x1e5455b4cb58f2a 0x1e5444e898a99ff 0x1e5455a4f09880e 0xab41538bef1e12) (w 0x1e4c7ae8eaf1936 0x17242f08d1d052a 0x3c245c48cb49e13 0x17842e48c9b055a))) (q (q (w 0xa543c98eaf01e6 0x5840a04c9b9a3a 0x326a784c0f30016 0x17247578f0913e6) (w 0x202214ac793052a 0x33fa404c3ad17de 0xa563c982951faa 0x28fa64dc28f1c8d)) (q (w 0x40227aec78f1f8e 0x3f1e1c483ad0f26 0x27024fcc13113f1 0x326c461497992f2) (w 0xf2c21482ab19c6 0x25e44fc8cdf19ee 0x3d747e38129026e 0x25e614a8389036e)))) (q (q (q (w 0xab44fcc795146d 0x5045c489db078e 0x24bc0798f0902ea 0xe242f085c91d5e) (w 0x391c6fa492f9a3a 0xe2472d82090846 0x218e1c4886293b7 0x2e240c3c1870281)) (q (w 0x24bc4ed80f310c6 0x3e92497cd1d0b92 0x24bc00c800f030e 0x3f544fc41878b92) (w 0x3dfc1478ce2925f 0xf2c13f892f10c6 0xa544bc8d1d030e 0x27220c3c1f90712))) (q (q (w 0x1f5476a428f84a2 0x218e78b82dc852b 0x15b417a83731fba 0x2bcc590833f105a) (w 0xf2c1c68785079a 0x25e61498ce6925f 0x61c1f083d3144d 0x1d1437441878f1e)) (q (w 0x276e32e89369393 0x24da100c2010ba5 0x2bf24fcc59d0b4e 0x1a7c49b4afd849a) (w 0x37d634f8fe69937 0x297a757c7470eed 0x12a46094ed58116 0x3d7639482f49e13))))) (q (q (q (q (w 0x1b5a7e3c2670921 0xeca7e6c6d913be 0x3c327eac1310852 0x221c47d4f0d98c6) (w 0x3fee60a84c29fbb 0x1b6436b804113bd 0x40263258c3c93bf 0x6a78fc7131e3d)) (q (w 0x11ea807c65d0cd6 0x15643ad50119fba 0x36dc0c150138ec6 0x40562618bec9b6f) (w 0x3ea280bcbcb09f1 0x19ac4ed501984d6 0x1c7425986dc93b7 0x15b47df8862a037))) (q (q (w 0x3a847eb838d15e6 0xab44974863855a 0x38262548e089f7f 0x36fa7ebc19b14bd) (w 0x407e366901d855a 0x2adc810cec500ca 0x18543c985e10f2a 0x30be7e48c2ea047)) (q (w 0x33fa812c79114a1 0x409e3c989f31f7e 0x347481185e107c2 0x408c23887eaa047) (w 0x24463458910a053 0x397a813c5e1204d 0x9345f04e5f8d16 0x2e945b08e4ca057)))) (q (q (q (w 0x40be3c98aaaa05b 0x407c4d55023a046 0x40c630d815d02c2 0x5b43668e9d11f9) (w 0x40c44a7896702ce 0x245459885cd0952 0x178448887950f5e 0x2446790864b082a)) (q (w 0x409a551c2511545 0x40a41f090231222 0xa146564911830e 0x244648887f69d3b) (w 0x408e81787e315bd 0x290c814c791146d 0x40ce3c88a9ea063 0x408e48890231a39))) (q (q (w 0x2d0a81ac7371685 0x1ae281bc6550c8e 0x2c7a81cc2490b22 0x2c7e5d2864d047e) (w 0x2e9659b84871d21 0x46c60582331369 0x2e14467897302ce 0xb74779806b00ae)) (q (w 0x409c156814b174a 0x192c52183ed13e6 0x1e4c3ca8b15156e 0x24440c390231a3a) (w 0x2e162d284c29223 0x23a25d2cc631f19 0x23a6123807d06ba 0x4062748c46d079d)))))) (q (q (q (q (q (w 0x312c45e501987b2 0x40ee6698ae2a047 0x393262cc15318b1 0x40fe418903d96b6) (w 0x244668e89111da5 0x410613e827f05ad 0xab4590850305b9 0x3dd67ba8494a087)) (q (w 0x1f2c172877d12f1 0x2d6c58e802e85cb 0x9341ae847a805f 0x16441268b29208b) (w 0x3c366ab8f0ca08f 0x24da58dc7931635 0x792824c65b0cd2 0x3b8c726504b880e))) (q (q (w 0x413e75d8990a09b 0x1e141c689c905e9 0x3cfa828cfc9079e 0x3e543e24f3f96b6) (w 0x407a7cac7270966 0x1f54817501f82c2 0x130a829c9111a3a 0x110436e82e50cea)) (q (w 0x265414987291546 0x30bc53d858b114a 0x17244b9815d0c36 0x331c58a85e11bd2) (w 0x1a241f089f30f4e 0x3ac45ad8e9c85cb 0xab446788310c3a 0x2adc0b6816702fe)))) (q (q (q (w 0x92c3ca90270bca 0xf8417281770236 0x37a43ea81870b92 0x414c3448b150bc2) (w 0xb9648887a71a3a 0x371a2f2c3e11f7d 0x12ac5f04dc78526 0x9340768bdd193a)) (q (w 0x63c4a088f700d6 0xb948298e5d051e 0x17847f585e514de 0xf8455182510c36) (w 0x371c47b428f9a3a 0x2a8c2c5828f024a 0x1794617898b14de 0xf8482985e11fd6))) (q (q (w 0xfba147cd1d0c36 0x40aa551c2391fa6 0x2adc4a5806b0992 0x9442f28e5d031e) (w 0x40c55189b502ba 0xfc44f982e50bc2 0x29ec2c588a5132a 0x1e9c58a8cc70c36)) (q (w 0x3474488818720a6 0x5743ca828e87e3 0xb941f88aa3136a 0x29ec2c588a512a2) (w 0x2c5466389730c36 0x1e4c0c390530f4e 0x33fa147cd1d1222 0x27cc147814b0bca))))) (q (q (q (q (w 0xa3e68e85e10f26 0x17842e484e90c39 0x252c5e98c2e87e3 0x1ac2bc8591136a) (w 0x61435b814b02a6 0x2c7441c88d302fe 0x1342551c9f3117a 0x23742f386b70afe)) (q (w 0x1e54417883915ca 0x52c81344d182fe 0x179e1f08a6509a2 0x164474c809b1295) (w 0x237465686b7050a 0x20c441c8ab716b6 0x179c0aa817f0f2a 0x29ec55185d10c92))) (q (q (w 0x331c4ca83e107e2 0x1e9c1258c9d0f26 0x5dc68e89110faa 0xb941478b1f0236) (w 0x1e3c58d818720a6 0x347204dc9110f4e 0x265204dc09b1da6 0x331435b428f823e)) (q (w 0xcc45a942e58eb2 0x15ac2b186ca87e3 0xd045e18bae8ad7 0x24462548bb48bcf) (w 0x336a551c07f19a1 0xcec5d74b1b8b1a 0x2f4e3a784e5176b 0x31f2662c8f51189)))) (q (q (q (w 0x9244964c7d8492 0x9246278ad51b8f 0x13141518bae989f 0x2fa44e589dc9cbb) (w 0x109c6434e9d8102 0x119c12e8a490932 0x364e6c981809d63 0x3c427dfcf7b1fd1)) (q (w 0x2e0c56f4fd3893a 0x1efc76f85cc9fd3 0x15c464147bf8c7e 0x179e15985e69dbf) (w 0x3f242f38edf0e9d 0x3b7e3a187788bcf 0x2f0a813c0c305e9 0x10dc6bc4bc38682))) (q (q (w 0x1b5c0218ebf0986 0x40ae366871b0daa 0x2d0a7f4cfe91a39 0x3e5c36c50538e72) (w 0xa7c36c4f978daa 0x345c24b50558972 0x293c2cb877aa0af 0x1b543cf8dd10966)) (q (w 0x36f46e850598dae 0x2ddc59b82dca0b7 0x36f43be905896ef 0x3a026dec71b192a) (w 0x29ea82cc4b90532 0xcd4163505d8f26 0x3fe67fc86eaa0bf 0x1baa830ce47078d))))))) (q (q (q (q (q (q (w 0xed457982f51786 0xf647a94bc3871a 0x418e5858fee9ea7 0xe7a832c4671ef5) (w 0x1d1468b4cd399a6 0x12cc60850678ee6 0x165e2cb8ede9823 0x1f2276fc357177d)) (q (w 0x1d0c6a650698cc6 0x17442098be4a0d7 0xbd25f2c63f1f16 0x2d449b4f8b8e46) (w 0x41b60ef81e5033e 0x1dca26bc74309ad 0x322417a506f865e 0x29ec30a8aaa9913))) (q (q (w 0x41ce30a8a9ea0e3 0x41d608d824b1a85 0x41ba839d07314dd 0xc243bd506f8676) (w 0x1c3436b850520ef 0x41e63668e2d0a0b 0x17842e4861d156e 0x1f4c3ce83e30e36)) (q (w 0x41ec30a8a7aa0f7 0x41d483c8966a0f7 0x172435486890c3a 0x41f63ce83e30bc2) (w 0x41e436b828517c9 0x41ec83e90730d9a 0x3b0c31f871b1fd2 0x41e44af4be58fa6)))) (q (q (q (w 0xf8c5f2811b12ce 0x2f963e9871b0f3a 0x1b3471690791b89 0x141628286d49b8b) (w 0x2f92839c23d1311 0x3b0c6e28ff70f2a 0x2f9638d85c90fa6 0x41de38690770dad)) (q (w 0x41e638683090dad 0x41ee3cf86630f95 0x18725f2cbe51a39 0x389283ec79d07c6) (w 0x35e4031507fa0d6 0x32543be86d50dae 0x38a840c71b0fa6 0xf401b80110aea))) (q (q (w 0xe0c14286dd0986 0x1dc43bd8c930616 0x1afc3618fb51e0e 0xf8c334865b0cda) (w 0x3fa423885e120fa 0x1ef43e9879d0e36 0x13a476185c92102 0x1ef67e482228707)) (q (w 0x3b0c6e283831fed 0x1f4c5f285c90e36 0x186c4b943839a3a 0x38a649ca7b17cb) (w 0x3f246c54ff78b32 0x38c1998384a107 0x54c268508581d6 0x29942f089b51bd2))))) (q (q (q (q (w 0x3f2448f5087958a 0x3f243c28bc2a113 0x91c6ca4bc3a112 0x1ce481a508b80f6) (w 0x423643f8474a06b 0xbd42a9831d1685 0x1e7c3d087291a9a 0x104420487c90f9a)) (q (w 0x29945628ba3080e 0x423e7ca8fe913e6 0x41d431f864914f6 0x42467f4824b193a) (w 0x20e446988231e19 0x22f458e8155029e 0x3d72786c5d1187a 0x19248474f5d8f42))) (q (q (w 0x29945628f0d0c7e 0x3fa41258c9d06b2 0x29ec7f483592122 0xe0c8388acd1926) (w 0xbc4188dc6a11f 0x2f042f382531296 0x27cc5328aab0bc2 0xbe0a781550296)) (q (w 0x8043af85551851 0x403788f515ba 0x1cbc0bf84d1106a 0x2b145328bc1005e) (w 0x2aac58f8995193a 0x1f2c388872919fe 0x192431f824b06b2 0xbe5558fe920ea)))) (q (q (q (w 0x2b7410084cf1851 0x421c0a9800100de 0x32745628a65136a 0x208c7a3817e829f) (w 0x154c45e89f11072 0x12a42598a4f0ba6 0x1e7c3da86d50dae 0x19240a7802f0efa)) (q (w 0x29ec5628a6520ea 0x2aac1258ba3080e 0x1e9c66383590faa 0x3f24644402f9fd2) (w 0x1d7a0a7c7cb0e52 0x221c47a8f27065a 0x12a42e988bd1172 0x53c3be87b50daa))) (q (q (w 0x1aac4338719063a 0x26544f8863f0c92 0x104c3438de91e1a 0x101c2088409005e) (w 0x17841258c9d1746 0x29944f987d51556 0x1e9c6638359158a 0x423c53d8be51fd2)) (q (w 0x19d43e2402f8706 0x46c64941558e4e 0x1c32017ca0f005e 0xba100c7c50efa) (w 0xbe3c98a2b0f26 0x13a42f085c920f9 0x2046eb44cf8d52 0x92c5ba44d18496)))))) (q (q (q (q (q (w 0xbd43a482c68aab 0x1e8439387291a9a 0x27cc3e487cd0f3e 0x2c7e4f9866d085a) (w 0x1c442628cfb0eb9 0xb1c3868baf0e5e 0x1d7636682eb0566 0x8f45d1d03b0309)) (q (w 0x3a25f2c0810826 0x163c78b894b04d2 0x2ebc3a483410af2 0xacc163905f0eba) (w 0x2045f28995163e 0x13a42f0861912e6 0x1d767f483590dfe 0x2aac3ae811b0dc5))) (q (q (w 0x3a5a267cacd099e 0xa040078e3b0986 0x1f247ae87cc8dc7 0x133c67f475d885a) (w 0x1c447cc44cf941e 0x2f4c032862e963f 0x3a42317c749175e 0x18bc1634be58566)) (q (w 0x3ad42168fc90566 0x19b40aa87c90dc6 0x1d240b68bd28c5f 0xacc23682c7079e) (w 0x9f47fd8f968dc7 0x130c7cb4c29801e 0x1b9c15b84e49913 0x339a649c74f0dd2)))) (q (q (q (w 0x133a64ec7291f1e 0x2ebc55b44cf8f26 0x22d426284c90546 0x3c361ac824b0aaa) (w 0x9443e0812f1a0d 0x26d47168f970db2 0x174c3df8e270952 0x23c447c8b1d164a)) (q (w 0x1b345e0872f1d12 0x2aac3d38cc71fd2 0x3c344b98cff0faa 0x162c45289950dfe) (w 0x2aac7f487a7198e 0x3b9c0fd47bf8faa 0x172c32486411f26 0x12ac0398ca683f7))) (q (q (w 0x1ac434386811e22 0x2f6c59281fb0b9a 0x23c447988f9163a 0x7ee087858b0dfe) (w 0x23143978bc119fd 0x1bfc1ac87bf03f6 0x331c5558a65158a 0x1e4c3ea8fe90f4e)) (q (w 0xa7467341fb899e 0x133e1a68fae8957 0xe0c51581fb1115 0x314c52d402f805e) (w 0xe0e336875c83f7 0xba3dfc7810dc5 0x1ccc39a402f8f26 0x168c05785508e67))))) (q (q (q (q (w 0x1cd639384b30cea 0x9343e0cb2908f9 0x1d745e19082914b 0x33825e1c6cd193a) (w 0x18dc0da4c53825e 0x3fc31c85c699c3 0xe3461184050c73 0x9e61c482789a0f)) (q (w 0x2cd2713c3891e1d 0x1f6413b4b35836e 0x127624e87f084ef 0x2c0a3f8c7a71f35) (w 0x9ac5d34b038502 0x3b9e1ec8fa8974f 0x2932551c6ff1545 0x3e9460d4a4d87b2))) (q (q (w 0x3c363828f1e9837 0x33ca399c7070e65 0x3e944044cf39f4a 0x56609281589013) (w 0x38ca0a7c42d029d 0x30b44678f0f9856 0x2da61c483d716d2 0x50417a80f71991)) (q (w 0x29ec5e0861b19ea 0x374c366829b20e2 0x17241d68a571932 0x30b65b4838907ae) (w 0xe24616880b17dd 0x1ae2405c3d713e6 0x19342c5872f1e76 0x1bfc1ac82451782)))) (q (q (q (w 0x1f5466389951556 0x283c5b487a718f2 0x33fc0178fe91016 0x1bfc37c8ab0805f) (w 0xbe3c9802e9017 0x1b347f283352085 0x38d453d8b69918e 0x30b60178cff07c2)) (q (w 0x1f243e687a11f15 0xbd2664c42d1933 0x53c3be87a112f2 0x30b63c98c2c92f3) (w 0x17842e48fff0c39 0x17926e9c17709d2 0x26c3788ab7203e 0x27cc5628acd12e6))) (q (q (w 0xf8471a84e90bc2 0xbe0178c2d1ba6 0x26e123807d0309 0xf3a017c793005d) (w 0x1a6464d45e58f02 0x218c2b68f4e985b 0x33e2431c8c71d8a 0xe2464a83ab0536)) (q (w 0x3f246778c828757 0x2d561518b54992b 0x5fa1fec3fd0da9 0x67c10f4c9b847a) (w 0x33e63be8ce699df 0x374e122824b1299 0x41120fdc1fb0599 0x3c46126859103ea))))))))) (q (q (q (q (q (q (q (q (w 0x1b2a78fc0c11fed 0x16743654f3b84ae 0x3d3e39c8b329e8f 0x219a017c02f1a39) (w 0x130a7aec355069a 0x13f627e8f8b8a7e 0x38a27c7c7850791 0x18f2760c6cd1d82)) (q (w 0x5b44674f938352 0x3ea63be87c89f37 0x29b27f4c33f1fc9 0x3fde53b8a690c1a) (w 0x10447b08f4f10c9 0x29fa7a7c4cf0812 0x2a927fdca890c2a 0x2b247ffca870c1a))) (q (q (w 0x1f4c38d8504a03f 0xbc589503b8d9a 0x3b0c76b861c9627 0x397445a4ed78e36) (w 0x41741ac824b0aaa 0x1aa45898ed7188e 0x18447fd4b138bc2 0x3b5c3068dc4988f)) (q (w 0x37163e9871b1d86 0x1b646e0c4c51b81 0xa8c1428bcb175e 0x61445a8d95106a) (w 0x3b5e37f80810d9a 0x261431787bf0705 0x29fc61487d5134a 0xedc371462f8d9a)))) (q (q (q (w 0x1b8e3ce875d1786 0x8f4317860d205d 0x407c1ac8ed70462 0x2c4c6238ff71b8a) (w 0x3a7a317c02f0bc2 0x378a3dfc71b1d82 0x18bc68e4b138f0e 0x28c2317cbc91116)) (q (w 0x400435b4bc39706 0x18341ee8a349853 0x1e9c5848bc30f3a 0x28643068a1c988f) (w 0x3fde56a817e9daf 0x1f5c3ce4ffb8d6e 0x407e5c189f6a003 0x41166eb86891485))) (q (q (w 0x1c944cf86730dc5 0x178482282270466 0x162c4e08bc30c1a 0xbc6238a3d145e) (w 0x37ac83c8d488dc7 0xbac39480ad1926 0x1d245e94c938d9a 0x179c3da816d029e)) (q (w 0x267c3398c930e1a 0x24d411382330e4a 0x2c543448c4f1bae 0x2704040858b0dc6) (w 0x1e9c2f08a2f147a 0x2f0c308860d203e 0xbc6238bc10d9a 0x2f0c3088dc51706))))) (q (q (q (q (w 0x179e317802f0bc2 0x2562371c6731ca5 0x179e31785e71706 0x375a317c7450ef1) (w 0x2d4249ac0810b16 0xda45a945e78bce 0x1c44692499f892e 0x36543b184a9050a)) (q (w 0x2041ad858f1546 0x2041f44bc38dfe 0x1c046b8818487d3 0x2fc68b4bd38102) (w 0x324e2048da8988f 0xbd2589cb130bbd 0x133c23d4d258566 0x35267b084cf88ee))) (q (q (w 0x7926b8c9a12111 0x38a729c0a90272 0x39fe0cf820b1cfe 0x1a7c80fc0c10445) (w 0x196c3348a84a08b 0x41d636684b6a0e3 0x126a83ec7291c8d 0x179a1f8c49507e2)) (q (w 0xbc587449b8f1e 0xf847f5892e8bcf 0x2c82497c2ad0dbe 0x40827f5d01d00ca) (w 0x40762f0892f0c22 0x3472174c2e908bd 0x117e24d85e7203a 0x126e32f866f126d)))) (q (q (q (w 0x2aea32fc33105e9 0x1164610501d9072 0x163c80b8834a043 0x3b4a80bc09b00fa) (w 0xd547b050838fae 0x19943368984a10f 0x3fa67f488c6a113 0x39fe05482571cfd)) (q (w 0x421e23b908708f9 0x3eba581d0651605 0x35266a4908705c2 0x2032832c38d079d) (w 0x1674542480d8256 0xe7c17c847ca10f 0x1d2437742f98822 0x3f167e2897ea11f))) (q (q (w 0xb32722c2691c89 0x6c250509186ae 0x130425d8529002e 0x425612589b8a127) (w 0x2b7284bc0650799 0x3c9a265c0710996 0x9ac1f84add9ec2 0x2a40cd88c0a133)) (q (w 0x383284dc1df03ca 0x3dd2706cecb0b16 0x42627bac6a90fba 0xb3284cc4390fba) (w 0x29cc4428f339e66 0xd640c18835106e 0x120c60f8b0aa13b 0x91c739448384ce)))))) (q (q (q (q (q (w 0x428637f8f42a13f 0x11f423b84531b51 0x42965c3801aa147 0x4272853c78f1511) (w 0xbd284ec0810dfe 0xdc74c50a98e56 0x5b44678eb70086 0x24bc30881671fd6)) (q (w 0x216c79950ab87c2 0x178c35b4f33910e 0x3ccc44f88dd1952 0x162c1258359213a) (w 0xfc22f1c6ff0102 0x10e412a909d87ba 0x283c2f18b151486 0x2aac3d385e12156))) (q (q (w 0x19cc3088a7b0c1a 0x40c4f98113132a 0x2047628a0ea15b 0x42b46e28acca15f) (w 0x19cc30885e12156 0x40c68e8113132a 0x60a6e2c79308be 0x23742628839215e)) (q (w 0x17846f486b707de 0x42ae4da823302a6 0x33241b6874510a9 0x16346638acd1296) (w 0x371485585790b16 0x2aac3d3861114f6 0x19cc4f98d1d0c1a 0x117c0898793132a)))) (q (q (q (w 0x21566ea818288bf 0x294a22fc45f0bcd 0x289a2f3cecb1bfe 0x117c5154dc58f1e) (w 0x94c7e0445f8f26 0x117e22f8bc89bff 0x1f062c583590f81 0x24c61ac835d1261)) (q (w 0x1f243e2838d1049 0x38a412c5e5079e 0x25476a4fc1817a 0x23b643388ec9dab) (w 0x418a855ce47123d 0x1f243e687a10e46 0x117c3098d1ca0c7 0x3b02856c02f161e))) (q (q (w 0x95483150af8e36 0x36e44a550638ce6 0x1f453b50b19a76 0x271c53d50b3928e) (w 0x61285ac9b512e6 0x104c0898cd399a6 0x42e62ec86d4a16f 0x1d0c2ec8af72125)) (q (w 0x2bde38d8bc11c5a 0x3aba85dc5710eed 0x3abe2138d171ba2 0x24fa85ec0811d99) (w 0x345c64c50bf8b3e 0x3b0c3be8e709933 0x1c6c57a8e35167e 0x29d43798a6e9ce3))))) (q (q (q (q (w 0x166c75750c19016 0x1c6c738908120e2 0x14642615071939e 0x18411150c39f2e) (w 0x160c2bd8516a18b 0x418e21c9062a18f 0x43264c5823f12cd 0x432e2c186510d71)) (q (w 0x4242866c34708f5 0x115c866509180fe 0xdb61b682f4a19b 0x1962196c32d05d1) (w 0x1dc659488f911e 0x1de03b8aba9967 0x12a438882850db9 0x1fc66d8763059a))) (q (q (w 0x1e2c53d4abb86b6 0x116e22d87d099b7 0x3dce38287071ee5 0x13e427980250961) (w 0xe5c015828ca19f 0x41c401402b8732 0x1e444b350d1822e 0x43567d78b7aa1a7)) (q (w 0x2e2a7cdc1671f35 0x1bec53d4b8ba0de 0x435e3c98ab6a0df 0x39d2837d06f1599) (w 0x1bd453d4e758226 0xa0c25b46f5956e 0x132466044b784fa 0x43660b683ce9983)))) (q (q (q (w 0x88286dc13d11f9 0xd6c7b850dd8ade 0x12be23084ae9ee3 0x416082889b0ffd) (w 0x2aaa44dc2b721b1 0x1f6c51f50d98f16 0x178c2aa50df8fa6 0xd7c3fe8868a1c3)) (q (w 0x9141268928a1c7 0x22145aa8afaa1cb 0xd6441a883714e6 0x1afc318867696ab) (w 0x3ac0f281db0a82 0x43a61e982d6a1cf 0x3dca875c2690d95 0x31027b9cab90b16))) (q (q (w 0x192c5fc50ed882a 0x2f4a877c11b17f3 0x17ac5bf50f18496 0x20e4799818496ff) (w 0x28846fb8a38a1e7 0x43de3c88aaca1eb 0x182487cc78b1579 0x88c6238db8a1f7)) (q (w 0x1e2c5624c4788ce 0x43fe30090f8a1fb 0x2b12880c1712089 0x346287fca9321fe) (w 0x116487651038e86 0x5cc45550ed8462 0xd644ea510582d6 0x3f2451c89ad220f))))))) (q (q (q (q (q (q (w 0x3eec14d8a051efe 0x33dc55c8bef19c6 0x43e41eb8e3519be 0x2a841c4870713c2) (w 0x20e46c68e7ca1f3 0x11643e88925110e 0x8cc3488d751472 0x5c488289ad053e)) (q (w 0xe2438390f90296 0x36365498aa112d2 0x18fc2dd84c11e25 0x1a4475e8aed1506) (w 0x5c488289ad0466 0x40c5fc4e7d8e0a 0xf5c2fd90071506 0x2784382878b157a))) (q (q (w 0x2a846c68ac11cfa 0x18826c6c9691526 0x437c7384e7d8b76 0x2b0455c84590c7e) (w 0x3af449a87d10d6a 0x20e41198aff11ba 0x5c40c089ad105e 0x20438387050296)) (q (w 0x173a789cabd140a 0x13ac58e8ec30c7e 0x375c56088311572 0x1c1475e8185126a) (w 0x2884502811b0102 0x2b042038ee889d7 0x10941c687d71c72 0x28e41ee84670792)))) (q (q (q (w 0x92c4d68943131a 0x13ac1198249047e 0x46c55e89e11e26 0xf7469844eb9442) (w 0x2c746a88ec29a63 0x2b044188ab91e27 0x92c790818516aa 0x17d43c38d311472)) (q (w 0x19fc34889ad02e2 0x17ec541811b09d6 0x2af45108a050102 0xf8475090f689d7) (w 0x1e445908aac96ab 0x5c45aacb550f0a 0x2ae42c58ffaa1ef 0x46c75e8ac11dd6))) (q (q (w 0x2d540a585fb1506 0x43dc4d682330d22 0x2af4510870509d6 0x2d563c88ff089d7) (w 0x19fc325858b15d5 0x1f842fa8ac11572 0x34c421287870fae 0x263451c817107ba)) (q (w 0x8fc12589ad1286 0x278438282330492 0x192c7618ac09fe3 0x32a455c85d10c7e) (w 0x20c441a8b1d1796 0x2a0c08d8ff1030a 0x2d5450280810bf6 0x13ae55e8a2109d6))))) (q (q (q (q (w 0x2d5608d870517f1 0x2040c28f131061 0x46c5388eeb140a 0x2ab25fcca211506) (w 0x1bc41f08fe31fca 0x23d46548e23140a 0x30cc46a88d717b6 0x1c1c28a850f0a26)) (q (w 0x143e55c858b14aa 0x144e1f08fe312f1 0x26342898b751409 0x2ae4287863f0c9a) (w 0x46c5aa8ac117f2 0x26b40b885fb1506 0x29c451089e10d22 0x22b455c450f898a))) (q (q (w 0x144e5028ec30102 0xab47f485f10799 0xf8471a8791155a 0x22b63e98af68a2b) (w 0x32a408d8ab91506 0x2ab441c8bdb030a 0x1ad43c888dd11aa 0x281428980810c7e)) (q (w 0x144e2628a210a2a 0x2b0475e85fb1505 0x29c428787050a26 0x15bc2b18dee8a1f) (w 0x19c79888ab190e 0xf341c7838d01ba 0x5c41ee84671a62 0x92c4d689431472)))) (q (q (q (w 0x143c11382330492 0x2af44f08a7109d6 0x143e08d817e89d7 0x43f455e860509d5) (w 0x25a487f8aa11b1a 0x13ae5498ac521f6 0x1c5a289c6ff1189 0xe241e545158a6e)) (q (w 0x22ae12686b68a6f 0x1d0c2f88c2b09c9 0x250e37486eb0796 0x2a724b4cfdd0ebd) (w 0xbcc0d649798f16 0x26b60178978931b 0x2a324f0c78f1465 0x1e3c53e4a058f16))) (q (q (w 0x29563ca8a809473 0x145c0a681511005 0x2a4e3c68a909507 0x2a863c785f712f1) (w 0xf645b54af7940a 0x2dd63c7897896ab 0x2fe614082830f11 0x24ae12382311255)) (q (w 0x36363d3878b1f21 0x6b24c6c0191319 0x39ee3cf8e239cf6 0x362e7238d8b05e9) (w 0x139c6c584370f91 0x3e40d580fd0bea 0x9ac4c68e7b0026 0x3a0c32d852304c2)))))) (q (q (q (q (q (w 0x1a5c2ff85c10f3e 0x10dc3e6498d8fba 0x362c2734e7b8e46 0x148c00981ab01fa) (w 0x6b41fc8c7281fb 0x17c475a8e4701fa 0x1f7474185ff0f3e 0x5ac71140fd8cb6)) (q (w 0x3a0c3cf80fd0bea 0x1f7434b865b0b82 0x2fc643905681fb 0x2bc457983ce8357) (w 0x18427381ab10ea 0x119c0b882230bea 0x6a62e085230352 0x1e7c0d48e5501f9))) (q (q (w 0x196c3ee85ff1d06 0x17043cf8bf90d2e 0xbc50d40fd931a 0x2340ba41a99432) (w 0x2dac1e3838f05ba 0x11fc2478d17054e 0x315c0bd408d8f92 0x1ec54990ab0296)) (q (w 0x258c54c89ff0226 0x2d2c50d8987127a 0x23430a8271044e 0x101c07e826104de) (w 0x196c3ee87c9086e 0x182c544408d8f3e 0x1854046802f0f1e 0x5d662b8184811b)))) (q (q (q (w 0x44c03e87c9080e 0x261c49e896314d6 0x3f432d8b4b1436 0x9c411387dd0f3e) (w 0x18344c241ab84de 0x18344d241ad9322 0x44c62c498d9362 0x25bc306896097f3)) (q (w 0x2fe476b8a2698b3 0x101c0d6898d18b2 0x196c5a586a90f92 0x98411387dd0f3e) (w 0x1e3c0d5802f04de 0x1e3c4e941ab8356 0x6ac30a808d13d6 0x122c3e4408d81fa))) (q (q (w 0x1f743cf865b011a 0x6ae3c58a98811b 0x6b607e8a9d07ba 0x5d2245c0fd12f1) (w 0x101c7da81758476 0x1f2453e8b1712c6 0x2a6430686150c32 0x6b44ee893d0916)) (q (w 0x286c4c38a4d13fe 0x1e7c32d8b4b13a6 0x6b604680fd0fba 0x343458b8c4d14d1) (w 0x31ac30a893b1ffe 0x2a245408a8d13ba 0x122e01786a9139e 0x251c56483451899))))) (q (q (q (q (w 0x391c4ee8c6b0932 0x29dc5598ad11d3a 0x122c306860b13d6 0x2b42245c1770fba) (w 0x2fe6559898d8f22 0x10dc046848b07ba 0x2d2c0bb845f0f92 0x6b43ee879f0cb6)) (q (w 0x27ac5268a0a8917 0x2c0c52689fc9697 0x1f745a583dd0c1a 0x23407e81770916) (w 0x2a22046c1ad005e 0x316207ec96f0c1e 0xbc04680fd0c32 0x39540d6878f035a))) (q (q (w 0x2363ee879f0cb6 0x295207eced71b89 0x391c24a41ad88be 0x35d41e884330536) (w 0x1e3c3068bf88917 0x1f74245845f035a 0x1e3c30689ea835b 0x183468e448b939e)) (q (w 0x2c0e59b849294ab 0x29543ee8ed3214d 0x2f2c47a8bc29697 0x20d453486c3150e) (w 0x2a240bd861520e2 0x1aa407e878f0226 0x9ac4c282270fba 0x1ec13089a502a6)))) (q (q (q (w 0x9c449d8b4b13fa 0x29544b0848b035a 0x1bcc5398f7081fb 0x42ac54388351502) (w 0xa1414d83ab02f6 0xf44219810301e6 0x3f46b78f6f1aea 0x54c5a589fd00f6)) (q (w 0x29544b089a51276 0x89c130827104d6 0x3f63ee848b035a 0xe1c0bdcc71078d) (w 0xa6c723849320b6 0x35d41c484330fba 0x1e9c7ed83d113ba 0x28143008a88835b))) (q (q (w 0x2a621c3c0fd14fa 0x17dc30689790bee 0x2a2207ec0fd070e 0x5ac7bf4387940a) (w 0xf641c489ed1ede 0x40423081b08757 0xe3c2e1816b0792 0x122e3618e0e8363)) (q (w 0x3dfc23f87dd149a 0xf643ee8a4d0792 0x11fc5b58d1693db 0x1b0c3e44a5587b2) (w 0x29344f6878114aa 0xf0458149ed8fba 0x2cda1e0c3d9071a 0x1f1c83e8493080a)))))))) (q (q (q (q (q (q (q (w 0x3d4c80c81af07b2 0x6be3ee83c1011a 0x2cdc249848b1c8d 0x29341ec81af0f42) (w 0x40641ec81b10fba 0x27b40468f530fba 0x3bcc04e82dc835f 0x123c68b82a70bfe)) (q (w 0x50c4f68173035e 0x406452689dd0756 0xf6407e85c90fba 0x6be3c589f2813b) (w 0x180404e81b193d6 0xeae3c58972813b 0x25ba1e0c56d0eed 0x1f74769448b8756))) (q (q (w 0x3f40178a9d0356 0x305c0ba409d813a 0x10e421989871436 0x35da0d5c02f080e) (w 0x31c424a83c70d86 0x2d4a247c7dd08ca 0x1f742498fbf0d86 0x1f74707448f891e)) (q (w 0x20c458e8d5113db 0x6ac2478e47030a 0x185474e89dd127a 0xf7404e896313fe) (w 0x123e07e802f13a6 0x40c08d8d6f1435 0xc443864a55805e 0x25e454c4b038dae)))) (q (q (q (w 0x258c52a848f1697 0x3f2247c0fd005e 0x119c7ba49ad935a 0x8bc11d81ab134e) (w 0xf744ee8e9d127a 0x123c4d68a990c2a 0xbc4e9896313fe 0x26c20d5c09d01fa)) (q (w 0x8bc11d89b3213a 0x119c3ee87a7044e 0xe0a247c4651a2e 0x27b472343838fba) (w 0x289a4d6c4651a2e 0x1df40d686db186a 0x299c25487290f8e 0x20c45ad89ad0c7e))) (q (q (w 0x18041c18ffd030a 0x27407e87dd091e 0x119468b8e470356 0x32dc0c2438380f6) (w 0x19b44c8823b091f 0x26b608d807b0c7e 0x17fc53b8c3119a1 0xa147d48b3f1592)) (q (w 0x1ec1cc8cad080e 0x2f2c3ee811b16b6 0x10e463949b3935a 0x89c11d814b1322) (w 0x26cc41a81850302 0x46c1c1807b0fba 0x18041e88a27135a 0x17924d9c0fd0356))))) (q (q (q (q (w 0x88c3e4856910ea 0x264434e84390d96 0x8bc11d814b1362 0x20c40c28181044e) (w 0x289c08d89ad1366 0x1ec07e87dd07a2 0x6ac30089470706 0x1e040bd8b528303)) (q (w 0x5d20bdc7c90926 0x10cc513407b80f6 0x3ff40bd840700f6 0x3f43ee90991322) (w 0x1ee1c181ab0c02 0x1ec4d681ad144d 0x251c04e80fd0302 0x80203dc1ab0c02))) (q (q (w 0x24dc39387cd086e 0x2743ee86cb0d36 0xf4404689f904e2 0x18044f5807b13ba) (w 0x46c24741758356 0x44020c0c08102f7 0x60411489b108ce 0x41244c885ff14ee)) (q (w 0x289c0ba863f0cda 0x1ec13889dd07a2 0x6ac30089eb01fa 0x6ac300809d1416) (w 0x5d62ff8a7680f7 0x2b243ee81ad2055 0x29dc37c8ab30dfe 0x1ec07e85c90bfe)))) (q (q (q (w 0x180404e8a0b12de 0x1a74365407b8356 0x77c0b88df88303 0x44723814518e6) (w 0x172404685290036 0x3f404e81ad0356 0x3d8c394872704d6 0x1f7421c87c90f42)) (q (w 0x77c01c80b68403 0x17d40b88df903c2 0x1a6c365859d0ac6 0x1ca43bf87a10402) (w 0x3d8c13587c90e4e 0x6ac04687dd0872 0x9fc1de83f08073 0x1dfc2fa8ef90dde))) (q (q (w 0x349205bcfa90f92 0x3be436686ef04fe 0x158c05b8427086e 0x1ec3ee86cb0ace) (w 0x36205bc1ab0d36 0x207c1cc85d1037a 0x20c441a8b5b163a 0x252c58b858f030a)) (q (w 0x265453d8acd19da 0x1efc3c58973141e 0x2dc11382711df2 0x6b401c8fb500f6) (w 0x20c205bc0fd013a 0x1c9c0c287cd1e7e 0x25cc5078d4d162e 0x8ec4a540d98f16)))))) (q (q (q (q (q (w 0x1e2c06c8973132a 0x17bc6c540d99f6a 0x3bd43658427086e 0x353439385a70f9a) (w 0x1f743c58ef913e6 0x9c403d81ab011a 0x2343ee80b701b2 0x2740d6803900f6)) (q (w 0xe40a18d8d01fa 0x2740d6807b0b92 0x41144a5403981fa 0x614114823b136a) (w 0x353445e80811072 0x1e2c2e8899514f6 0x3663c58a0e816f 0x30f44ca82291369))) (q (q (w 0x50e0a581710f16 0x22f404082291895 0x17444ca8a7b136a 0x2dc23381bd8f16) (w 0x6ac04680d90286 0x3ed4334863f00f6 0x2740d680390cda 0x9840de408d81fa)) (q (w 0x3ed41d5808d01b2 0x6b401c863f0cda 0x17fc07e807b013a 0xbc54240398356) (w 0xbc5a5407b952a 0x27651c8a88811b 0x180c04680390c32 0xe430780390c32)))) (q (q (q (w 0x158c00b84e68073 0x2de77c8ab2811b 0x2a1207ec78b144d 0x173a0a1c5a70bee) (w 0x20e408c8185004a 0x6ae4698b1d11ba 0x6b60b9816b0941 0x11ba0dec41f1601)) (q (w 0xf2c198838d166e 0x1fbc3e64201879a 0xe0e321851684c3 0x109e1a5834d1ad1) (w 0x170c1c7816b0201 0x14a62c78aba88df 0x7922f7c4130099 0xcfc1a9460f97d6))) (q (q (w 0x1efe17582b3123e 0x1323eecb0f171d 0x1e5453e4875882a 0x26ce5878a7c935b) (w 0x11d24eec58d17c1 0x1e445404475882a 0x20ca51cca8d13db 0x2fac24a48338992)) (q (w 0x295612388ba892b 0xe62533c3e11d31 0x14fc1714a95882a 0xa0c37542e38a32) (w 0x184c2614abb84fe 0x1b5c2a4800f0c36 0x27ac141827d0db2 0x1c6c7144b0192a6))))) (q (q (q (q (w 0x2dae3c588ce961f 0xa0c13f80151b7d 0x1a4e4088692971f 0x2046141827d0dad) (w 0xa0c13e871b0db5 0x48608781209787 0x2c02618c5831685 0x1e444f94b01835e)) (q (w 0x30f627385f4986b 0x1ac2625c56309cd 0x9f42264c4d8d1e 0x4044462444d8506) (w 0x31666e48f60918b 0x541408ddb075d 0xf6c6304c7384fa 0x5e46658d8098c3))) (q (q (w 0x1e4447b4ccb8206 0x1c4e38987aa99a3 0x2752676c78f14bd 0x2fec36d4d0d8e62) (w 0x30d661a88f697f7 0x349612583591b29 0xa0c13f87531ff1 0x14fc07542ef85de)) (q (w 0x30d26b7c4c30a96 0x54007801905de 0x1ebc480891485df 0xd74123847c9203) (w 0x24b6123892c986b 0xf3a2b5c56b09c9 0x297a6bbc17108ce 0x5c464a41af835e)))) (q (q (q (w 0x36363c58a5e9b17 0x2f942164dbf919e 0x1c4a6e2cef50f9a 0x4643ff47138caa) (w 0xcec3a741098212 0x396a6edc6eb0dce 0x376a6fcc3890846 0x148425184a70ea6)) (q (w 0x3c72707ccd105de 0x192c3584e238102 0x383e70788ce9cab 0x23de47b8791119d) (w 0x3bfc36d830f1891 0x335e1848cd69893 0x39e429784c70705 0x6121c1c68b15c2))) (q (q (w 0x2a62016c183005a 0x2ea45f644c796a2 0x49c09988ea95c3 0x2ea60448fc096a3) (w 0x2ede3d88bb71a4d 0x1dd272dc419047a 0x93445d4e838ada 0x3a663258ad29177)) (q (w 0x30ba74ec6131519 0x28aa617c9f31f36 0xe943ce4eb5852e 0x26dc31988ce9daf) (w 0x379417a880907f6 0x1b345e08cf51bf2 0x27cc1d0830f053e 0x37e656883a50752))))))) (q (q (q (q (q (q (w 0x1bfc6938359177d 0x2e343f18acd1486 0xa1476b8df91556 0x184453d8081080e) (w 0x283c4b98ad1074a 0x8fc7d08a42977f 0x18345554df98496 0x2b445df8df91daf)) (q (w 0x1e5454e4bbf92e6 0x2adc77fc5fb1de7 0xf2a5dfcad1177e 0xe8c46782b71f36) (w 0x4f6096813d074e 0x2adc09e83d716b1 0x193c35c413d9dfe 0x20442a43a38b06))) (q (q (w 0x162c50781530466 0x3db242acaab159a 0xe0c35b885109de 0x20e45728a7311ba) (w 0x22dc265882f106a 0x2b4c3f08a431d9a 0x2b1442a8e350f3a 0x8cc507808114ca)) (q (w 0x37a41eb81531556 0x2a7477f813d136a 0x18342fd8a7b1556 0x4f64b982850c22) (w 0x1a1c1c4df2205 0x1e17583090626 0x4f2265c5fb1539 0x28ac74e8eb5177e)))) (q (q (q (w 0x42da09eca8d15a2 0x10545ff44ef847a 0x13bc4ca867315a6 0x178c69248518c7e) (w 0x92c20a8cd290ab 0x34ec7c786d495cb 0x331c3ae4b5987ba 0x1554572899515a6)) (q (w 0x3e6c5ac8a4309de 0x2adc26489c7216a 0xa8417583131c5a 0x40c01f85db0bba) (w 0x2aac1c9828513e6 0x2042fd8a9d0c1a 0x283c4b9861114f6 0x178c0038acc8bb7))) (q (q (w 0x26545168ad315ca 0xc4c040828509de 0x21fc7594007861e 0x3adc7c78851089e) (w 0x1e6c87086d5198e 0x132485a8f9b000e 0x2a741428e2d156e 0x184453d80810bf6)) (q (w 0x29524e3c31312e6 0x94c44f894b110e 0x25cc37c90b51982 0x13147194b5994f6) (w 0x67c46789b5116e 0x38945dfd06b0346 0x10543f68b59156e 0x29ec0408aab0f4e))))) (q (q (q (q (w 0x21525acca4312e6 0x2aac5ac8cc70dfe 0x20452184ef132a 0x2b325acc97314f6) (w 0x389457285e3177e 0x2d64516800715a6 0x1b4425d81e503c6 0xc444e384a90bb2)) (q (w 0xe4c1508313061e 0x17ec54e860d1556 0x290c27789950bb6 0x184453d8081050a) (w 0x2952003ca0f12e6 0x167c07149c79dbe 0x271c4a582530182 0x41fc55b86f9216a))) (q (q (w 0x16f436a871d0022 0x29ec04085df1d6e 0x26d24e3c4c112e6 0x22ec766894b0cf6) (w 0x19c443f88310022 0x2b344e388510cc2 0x1e9c57284150bc6 0x20427789951556)) (q (w 0x21522f1c97314f6 0x3b0c0408acd1016 0x178c569867308be 0xe4c00380350076) (w 0x17ec54e860d1556 0x290c27789950bb6 0x184453d8081050a 0x382003ca0f12e6)))) (q (q (q (w 0x99c2f1c0eb0ad2 0x2b3485889b48cf7 0x1ae46198e790b1a 0xe7c203841f162a) (w 0x20c441c8b5b11ba 0x204089823f030a 0x2b32428c47112e6 0x23746198855965a)) (q (w 0x3b945f649c79072 0x54c69d83dd1f1e 0x2044e381830296 0x28b66008c32938f) (w 0x214c3c288af0591 0x2b3437f8bff17da 0x2b4c1ee84671dca 0x1b348358bec915f))) (q (q (w 0x67478a4ae59782 0x3b942038e3917da 0x252c69d83dd115e 0x271c1198249136a) (w 0x21444ca86730ce2 0xa144f9863f0bb2 0x17ec54e860d1556 0x25cc3088a7b0102)) (q (w 0x3012457c007141e 0x34c41ee8f9b1dca 0x16f45728ab7216a 0x283c2ef8eb70f0e) (w 0x271e2fd8a9d0c22 0x1f8488185b30ef5 0x36dc26286ff159a 0x16340a988b7156e)))))) (q (q (q (w 0x9544a589b5216a 0xc440f2822704ce 0x3afc3698309061e 0x2a7455589c70952) (w 0x184453d80810bf6 0x2faa188ca0f12e6 0x394c07588b786d2 0x1c4450a894b04ce)) (q (w 0x1b545d680350076 0x2aac14289f31d2e 0x29ec5078acd0dfe 0x12ec2ef8eb71d2a) (w 0x18444b983110a32 0x214632988508623 0x2b4c42883111329 0x2aac5078393050a))) (q (q (w 0x2a743088a7b0c1a 0x22bc00385db0bf6 0x216c7b8894a8623 0x329c1ee889f1d62) (w 0x202c56684c9216a 0x1f5c22f8e71156e 0x20400388af0622 0x18442fd8a7b153a)) (w 0x27cc4b9860d1556 0x283c1c98ad1050a 0xf 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,64381498743665279818989621),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,11364509433485181943848),(22,46524683745734436907960492245091680262),(23,16979255381),(28,16980385985),(38,4685909879624235917343),(49,954875284611965093),(59,10330415394599735599109),(61,9335034403677772824780),(70,8486484173537817460935),(77,10330505479785952739345),(78,136353804877908),(83,9887945740058838016004),(91,16644882534),(92,8191075032088661450767),(99,67103020796438582157107350),(101,571993285661066193087746924678),(108,11275280424),(110,1121523314164293729),(111,1121527164602957950),(119,2271892347914856037619194541916176),(126,136351522480180),(130,8215069157966257656968425051930630),(132,14942245541958624911366),(133,262463237744553761983627837444),(136,1153060607123431581),(142,1248986025796747394734326425294449235749904430),(144,14647097636781151133702),(145,108312969494662),(158,743163215802433588),(161,68010121102127861117100116),(164,1711436583582441549),(167,76473782453549736482037917),(170,1153060609606656157),(172,67103500276667713489936531),(186,1117016417075396680),(189,3394583744670089814024),(192,77379554481079565960872095),(195,92914571714612),(212,1139528367697461300),(213,13023815693936053395461),(214,968382232652865668),(215,1116982327584538756),(216,2031779),(217,4503234731298638596562915014361230),(220,136894969708568),(222,1387177408263856153),(223,386605299501656585157741767432309592686596),(250,1445708812874547232),(251,3350807),(252,12080308276),(253,2292169806059954773563903186337800),(256,55617118610874642581405846),(258,62871189992352237745176712),(259,67405731727066671241920652),(260,828761849185280148),(263,114859759342597481028755488),(289,12986944727638283100177),(304,626472622134718654160500687036),(315,1139543211977056432),(316,117110136447109),(317,1391665616876118045),(326,1315075283132653572),(327,702630816807034901),(330,9335178538108174434461),(336,810742502202318980),(338,1842028325774876678),(348,1035923583082487942),(351,117108659953811),(355,15973802159),(369,72846488530924826143359150),(370,279807698323500492044639010848),(372,38085074311363110877102110),(375,1335409),(378,102266259734690),(380,96725429056282854917668884),(381,1531276106215890964),(384,1315084628981489668),(406,38085258972461381533925406),(425,1071983717256577174),(432,277330607695589446404865884176),(438,8892168410377017901201),(449,132506655056079),(451,16644735060),(465,12987070831176427577376),(469,10201538584),(480,77380144848943670346965168),(498,140754200043701),(499,38388006895679902000087060),(500,13023730101353877544980),(501,833250051756654632),(503,29319919505397767626555414),(504,633901772789642016570379354272),(510,1531353630845345812),(512,124258908332187),(513,1711436585461260333),(519,1711436584052023325),(529,869298644079460514),(530,77378373727300121617735825),(531,17614096561584327188257083269163917359),(532,851279847053607069),(534,1139514621251829917),(542,3579091735397427052573),(546,9298023808193998979227),(547,1135012671898681500),(548,9298023808193663434908),(549,1135011022027219100),(550,1679523),(557,14093884489946221633567),(559,1139537711398584407),(567,118207835963539),(570,11806479192865823432752),(576,4503234732205480625302867769737358),(577,4219219100147745516543516301467790),(581,16644243480),(583,3394583733124747919368),(586,633883637795502612615481524381),(589,9335169515514951745656),(590,2804229396311381688324),(591,12101573076292473528387),(592,887298196832829572),(593,896305396087570564),(594,950348591616016516),(595,124804368744580),(597,139103388934277),(599,1126006022332702874),(600,1459212463857246212),(603,14295834787),(609,954875284611965060),(611,16644751480),(613,136903492878422),(615,1000352269977598010409617891360),(616,240188780329932567419241570324),(617,12027736550504854511622),(619,1085494518957596873),(621,65894390187793823386845316),(626,963883583378350214),(627,1035941177416278150),(629,876630),(631,2398315440155648008200),(638,954878033323925636),(642,77380144848953565548806312),(647,10330559516384881221654),(649,111225344864155832655675433),(650,1639371844329447468),(651,15053020595190753755202),(653,923326993851793540),(655,382842804113686548),(656,932334193106534532),(658,1040433780048076967),(659,986377388634980484),(660,911223011752229737491532685329),(663,1585320401457225760),(667,101167217819798),(670,1139543210634780829),(674,4868332964281059952614886513688712),(682,279803768023161519357078741012),(687,13577312602189103489072),(688,14362771508),(693,633893310308999296356407574662),(714,871608923411475771952847912968),(715,9445818460256972906672),(720,9150670547930928717944),(731,1080987069898621072),(732,9150490359409638965264),(739,981902380739747986),(746,117661972291668),(753,7637744768020833730696),(754,138001461330070),(755,36574175444402937182822425),(756,138552827437180),(759,4685909879623765975069),(761,122608969900183),(775,544751954376560335575319740556),(788,1878052727834763290),(791,9445818460257039810735),(793,137454121820307),(796,117661972979867),(802,12987079838376621506589),(815,860289795288826018),(829,62569032400989367489888392),(841,2150173131189928875084353894891550),(842,2555846082063747991168796903096350),(881,9445872506201683009693),(890,1035937873914699881),(891,1035937876733272169),(900,1135039063399170220),(901,954875284611965077),(902,1062973768954380456),(903,138555311210682),(905,1711436585461522509),(907,1639371844329504812),(908,37480722203628425615786028),(914,864776896871931929),(918,131407076188334),(921,279808000370424893023302664236),(922,1139523419156750481),(928,4462669911486872341406305186103436),(933,131957436235982),(934,131957436235950),(935,131957436039342),(936,131407076245678),(942,9445872497402972487837),(978,105015844151461),(985,14020088505352482988085),(987,117658214195228),(990,67101729398244386517729422),(991,127005942472854),(992,279803768797938281253037219872),(999,6510967953698156456450646360850464),(1006,136903425990740),(1016,9334935305787561263156),(1017,19647258394216945212899348),(1018,152458630924802334858062705820768063848457),(1019,16912449623),(1020,16913186940),(1021,72845455256526777146785932),(1022,1751958533056086060),(1023,1823994134176776196),(1024,3318039),(1025,1842008532686258180),(1026,7748447747163028619411),(1027,136901278507060),(1028,475426708082689692630238068884),(1030,66498779238544706425299091),(1031,3547445),(1032,1933475),(1033,178283314408939000453610389508),(1034,3318025),(1037,3318029),(1038,3350797),(1039,3481873),(1040,3547409),(1041,10330559509787811454981),(1042,5192923322692710515261400750981270),(1043,9445602229744121905176),(1044,25994340227052891329839108),(1045,1153060608666992819),(1046,131957435981998),(1049,279805582297442755326731616278),(1051,3514649),(1052,3547417),(1054,3350811),(1055,27807507699133690547486740),(1056,3514653),(1057,3547421),(1058,3383583),(1059,3547423),(1060,3318049),(1061,3252517),(1063,3252519),(1066,136902150701168),(1067,68725181423645),(1068,999901932284960910),(1069,3547433),(1070,1769972931565568044),(1071,14352044320389790793794),(1072,1783483730447679532),(1073,72846303991423745358373026),(1074,1819512527466643500),(1075,1842030525603495980),(1078,1121494175495479449),(1079,66499000599473590939918484),(1082,4686035998006323879967),(1084,1085498366040055973),(1085,4464580457792821968916),(1086,25692072022796618007052313),(1091,3547457),(1092,3252549),(1093,11275001896),(1094,8523395679382683246727),(1095,2515281262251981731506388558430236),(1096,3318087),(1098,29319845709414272392757277),(1100,3023177),(1101,1040435979473903751),(1102,562996686692261908),(1104,3318097),(1105,14942340130748496445506),(1106,29319919473864323226796049),(1107,1860038329325281306),(1108,3318109),(1109,12986944728737795022865),(1110,9335174030110903410785),(1112,756685010740740136),(1114,279796513545776008663348224020),(1115,7121294490099111927953),(1117,11806353092076122742801),(1119,828761849185075333),(1120,954843394345042004),(1121,864771401797632064),(1122,2292184663456931848695686485114912),(1123,15973802153),(1124,1134987379439861884),(1126,8523404684932469547160),(1127,80273342496894),(1132,1751936540138848260),(1133,1080944183911415920),(1136,277331515939624790701357154348),(1138,2990417),(1140,34154847921514998585786385),(1141,963850593599782998),(1142,277332120402588641210264829996),(1146,3481969),(1147,126453636186244),(1150,684627416702812184),(1152,563016480854868028),(1153,4169450589554852831249),(1157,1008886589873487968),(1158,981897982156111924),(1159,89464347903039054343880729),(1160,59543433953165718772588552),(1161,657604719426961424),(1166,314470926191642825358326612016),(1167,1040435979876663446),(1173,711647910324084761),(1174,10330469437794794242065),(1175,1121523315170943126),(1176,756683909819277361),(1178,279803768797938268057018507284),(1179,1117012568181407864),(1185,72846304045466940886892710),(1186,1080943079768596521),(1188,309519165960682786821769601049),(1192,548888),(1197,138554573168781),(1198,887298197302730884),(1204,11843318662559812943920),(1205,981897982155882520),(1211,139103388999853),(1212,14362288214),(1216,15839035461),(1222,16643981415),(1227,130857387614409),(1228,711649014467035166),(1231,5192923322692747408753945948192913),(1232,12349366422),(1238,117661972095060),(1241,14363033684),(1243,136901949825159),(1244,4464580475937247166496),(1245,186922681524277),(1247,815235655193903188),(1249,8301958157414907936913),(1250,6789217068525546537093),(1252,1085494518957334694),(1254,1441187618040832017),(1256,563003284097843229),(1258,4685968444011913281567),(1260,12987079838376688615455),(1261,9150598491985956544632),(1262,257520848090801439051752808456),(1263,1017930077441392789),(1264,117660630065216),(1265,810733703222796349),(1266,2398355975300804935697),(1268,1531292599292960788),(1270,126458065313876),(1272,123314344747336099095494722),(1276,9150598490336890331256),(1282,14228070484),(1283,756683907134595081),(1297,208919893876828),(1302,37783101264017566357487648),(1308,15436775508),(1309,8302030241949530955840),(1316,77378373745326614956474513),(1318,9445872482559229968544),(1319,981897982156251301),(1321,106389641527147772022104089),(1322,11806208974137992618001),(1323,846777897163571333),(1325,99136086640987943144554504),(1327,1116972980930379896),(1329,240188176051521727687804821529),(1331,1121523312151003272),(1337,3481897),(1345,2150158270771006118226982751887364),(1346,981901280825409620),(1353,126458199482454),(1354,1387177409069359124),(1360,15101239417),(1361,12101573059248096878609),(1367,4464580475937247068192),(1373,15503769763),(1375,1121520016099434630),(1377,3449113),(1379,64986551926768805078007944),(1386,2892057),(1387,29319919527889374464344072),(1388,104465954152598),(1389,6383316631413488566420),(1390,8194885799887723414043628885344281),(1391,12885614656),(1392,1135039062661013700),(1393,1387155418501259289),(1395,3416445),(1396,3121505),(1397,4612172460519766851664),(1398,4612172460519766851616),(1399,14362869824),(1400,131401304367238),(1401,130857387319462),(1402,1153060609606951132),(1403,15100485716),(1404,544759509646406076895413289100),(1405,89464679944432381115809817),(1406,12986944727637813633041),(1407,3383679),(1408,1335320),(1409,1062973768954347661),(1410,38387453493361538668937248),(1411,1067452076055724084),(1412,1157562001754161216),(1413,869299742987010207),(1414,810713909262090292),(1415,139104396042404),(1416,65977140707352),(1417,571994796929120273702052946068),(1419,900803498021822473),(1420,3121461),(1421,99135754568056224505733137),(1422,3416405),(1423,111229919670200760267186217),(1424,127008761233577),(1425,1040455773166575782),(1426,3514721),(1427,2398355985748044578848),(1428,1445708813008764960),(1429,136905372737705),(1430,16712081601),(1431,229251731456020),(1432,3449173),(1433,38387453479834795660148768),(1434,725165861937610782),(1435,869296994543542434),(1436,67101249760377172994998414),(1437,66498484090646673965162650),(1438,9335178533710127866013),(1439,1153060609002799292),(1440,689132665060360244),(1441,262470492037476332793191841836),(1442,846777897163399315),(1443,154489773064252),(1444,7933005284632488460420),(1445,16644751446),(1446,104465953898643),(1447,1153060607526084765),(1448,7896021699202881994838),(1449,77380587498732848208527522),(1450,869299193432580246),(1451,9150310226421875671070),(1453,3416373),(1454,9445872508949925167261),(1455,62870599741582824055120008),(1456,2793781),(1457,382843355278901268),(1458,84120693293128),(1459,4686035998005518393373),(1460,1080990917652316329),(1461,80273342496889),(1462,229253879201812),(1463,29319845709414273399390228),(1464,3514709),(1465,382843355748802585),(1466,1753209),(1467,7121280983148990349448),(1468,1153060607593250925),(1469,4464580475937112850464),(1470,999917328870719511),(1471,118211661463718),(1472,9335052421375286984858),(1473,16980582593),(1474,72846082621492610465308804),(1475,9224371956933029240979),(1476,136901815607429),(1477,633898146602478980841933709448),(1478,136905372737720),(1479,127007955943587),(1480,1139534965237235890),(1481,563000534983155732),(1482,563003283292266516),(1483,563003283292266521),(1484,4612100396326712680473),(1485,4612100382582011887636),(1486,1711436584387518493),(1487,2629913),(1488,169335864131637),(1489,25691887514808089223266312),(1490,2150098845719631791801134055735300),(1491,8892344059559383679133),(1492,62871558931741709610090631),(1493,15168315597),(1494,8855455092055700259016),(1495,15503769766),(1496,9482765988852080984242),(1497,7121289990348647751840),(1498,131407143289007),(1499,309519165960660268824102510624),(1500,4612100385331395133472),(1501,828761849185149061),(1502,209460992057380),(1504,136905171460193),(1505,139104395755683),(1506,1017933926403367090),(1507,563003283292323869),(1508,10201260056),(1509,3481929),(1510,14362542104),(1511,1117010915222388856),(1512,711652310518341665),(1513,4464440851152645595156),(1514,1445673074249875476),(1515,11806488200064138477599),(1516,11806488217657465503775),(1517,3449161),(1518,257520848090832965900827885576),(1519,279805884528888644087987830792),(1520,257520848090832965900962103304),(1521,1139531116677685405),(1522,1040429382202810518),(1523,2109568691251538281200733216997384),(1524,900799093062967305),(1525,869298643609600157),(1526,1135039062660972740),(1527,1139514621721690274),(1528,3449129),(1529,257520848017045989605989679112),(1530,959382182504931349),(1531,124259109470341),(1532,16644882552),(1533,14020543417298191360060),(1534,10367822327739895283720),(1535,229256563753020),(1536,194072191664188),(1537,4612122918174146920480),(1538,9298240001319292731525),(1539,1387177409069359140),(1540,101167217803412),(1541,27808429941757935089778696),(1542,562996686692261913),(1543,71333560125763488272449669),(1544,139103389196489),(1545,229254349103172),(1546,139103389196452),(1547,810733700538114069),(1548,19647332181193240051105812),(1549,828761847910023316),(1550,117660630114368),(1551,62870636653085369849487502),(1552,2398355985748044546068),(1553,137454121795771),(1554,124259512541371),(1555,1531274456545533977),(1556,279807698175895012607363776544),(1557,109413756452999),(1558,9150598493085333971064),(1559,9187253260762668367998),(1560,17614238560735380225243086713983975468),(1561,12987016787981905764384),(1562,11806425149670160539665),(1563,229256563884124),(1564,4612122919274463854624),(1565,314470321470415540720478142508),(1566,569519521387309359252768997510),(1567,229252201357332),(1568,4612172442925433061408),(1569,4612172442924828983328),(1570,37782916796561984512720921),(1571,42540427911501233245253872567243161745),(1572,68312426258419626032734356),(1573,1035942826683719814),(1574,12986944727638283509791),(1575,34155733495824480477544465),(1576,3514697),(1577,66497856775238581711151237),(1578,477901681466873220910678270105),(1579,154485410668564),(1580,2576128492272046993798201755557932),(1581,77378373727307818400481437),(1582,8338666980381257539604),(1583,58033088484009311853781017),(1584,118210453332121),(1585,1787965337157812228),(1586,1071983720074371111),(1587,563000535318700052),(1588,13577880060690827116592),(1589,9335137974922450845856),(1590,29319845686869884097691656),(1591,117659824807988),(1592,9445602263833815408807),(1593,959367887847710748),(1594,75868175800576053846638739),(1595,209463139803204),(1596,17181909173),(1597,1040435979876712623),(1598,10330613552982870114321),(1599,208923115102300),(1600,544750442628953971534915158044),(1601,549697972062271710891632468118),(1602,1017933926738911410),(1603,869296994543485073),(1604,626465972009548977187404972164),(1605,1711436584052170821),(1606,846777897163235461),(1607,123314603042287727034376258),(1608,5131994375935777747448446611333268),(1609,122105418783588687511167017),(1610,549697367230418014353709252753),(1611,1531305793096949828),(1612,77380587593326033643094178),(1613,10330469431197724491796),(1614,1153060607996166317),(1615,15975348768584749072392),(1616,127008760733831),(1617,106115020071060),(1618,124255820914821),(1619,99136086609449551411879944),(1620,99136086609449551411879961),(1621,66497856896837421320347788),(1622,1387155418031357977),(1623,37782916774054981492047897),(1624,101167217877149),(1625,10330361346456203501573),(1626,1035908187637710935),(1627,154487558414356),(1628,229254349103124),(1629,194069977014292),(1630,99136086640987943144570948),(1631,1040441476293132328),(1633,14610298737421724516418),(1634,128452537793668148296753200),(1635,1157562001888608368),(1636,77380587593326032367927453),(1637,54502810489672950186440450513119158293),(1638,7379454324941129851014),(1639,75566055071195379098968221),(1640,1035908187637710975),(1641,18135842811238431282331656),(1642,176475173322772),(1643,124257968726189),(1644,180875367579668),(1645,13422764104),(1646,900799097895395409),(1647,136901949825174),(1648,1004404982089474194),(1649,136901815607460),(1650,1139548159443697837),(1651,139103388934308),(1652,1040432680938946695),(1653,138552827412601),(1654,1116972980930379863),(1655,67103463518288104782012566),(1656,62871559003799854343397511),(1657,864792295672823956),(1658,131403989008559),(1659,101167217893526),(1660,139105066655908),(1661,13614165544744260255752),(1662,12986944727639021322271),(1663,15436070999),(1664,8191183127276483240086),(1665,9445602261634188050582),(1666,72846082459336082153635976),(1667,75566202618122521378521275),(1668,8855301943827497287845),(1669,8855121781692070961176),(1670,38387564200849226951163935),(1671,6494006103054195196039),(1672,954848893111279751),(1673,68010120971497080356036754),(1674,132506319429833),(1675,1139516821281816738),(1676,15973802182),(1677,8855301925678172479529),(1678,2031703),(1679,15089914069593136472110),(1680,1080973869852729385),(1681,138004548583588),(1683,11806425149670160670752),(1684,3023129),(1685,7932901679850289528979),(1686,968373436358566035),(1687,9150454357554480742416),(1688,1121502422034014358),(1689,968380035106226335),(1690,1531277205727518788),(1691,9150589481488032718968),(1692,12987079838376621940768),(1693,106115690905630),(1694,12986944727088862855199),(1695,10330559504839942021139),(1696,106115490029732),(1697,3579091739247865233428),(1698,13577880060690558484528),(1699,8855513621256522236069),(1700,1000352270494138392211066626080),(1701,869292043318198288),(1702,119860593524862),(1703,62871559003799854209179781),(1704,186931808477204),(1705,53199119357155448965939336),(1706,106115624247446),(1707,12987016787981436035104),(1708,983009019136208714960300400665),(1709,10330505466592283009046),(1710,968356942811529342),(1711,12987070831176964505632),(1712,5030552625516973389041000359534712),(1713,9150553421901131186296),(1714,299484210213223333887750577621363996172296),(1715,103366241058964),(1716,2271892346101135253292025345753104),(1717,869283249036984348),(1718,1711436584052072507),(1719,524947030216791854562606645380),(1720,1040432680536367254),(1721,10330307299411780313096),(1722,139101174407332),(1723,968380034703474847),(1724,1153060606586691772),(1725,1157494381789184064),(1726,86441664311034065799340054),(1727,1071983720075550921),(1728,990910129817288852),(1729,11806488233050628382752),(1730,10330505466592283009044),(1731,4612100385331193577503),(1732,99135754568056224505602065),(1733,549710363551922760840673206417),(1734,1116972980930379903),(1735,1531274456545304595),(1736,990910129816895557),(1737,257506036793989630105254789128),(1738,257506036793989633953746812936),(1739,66525352976425),(1740,990910129816248341),(1741,968378385436033183),(1742,11806208967541325561887),(1743,72845418376549429549342860),(1744,8892371093253319286929),(1745,72845455265533976401526924),(1746,995412079304810661),(1747,1589788262325731336),(1748,14905446628855839596585),(1749,132506655146159),(1750,10921224649951181832200),(1751,1589840494832894014),(1752,9335169515514481582200),(1753,76473265944715673285705885),(1754,1117010915222290462),(1755,257515709381282286892631638024),(1756,77380144655278989489987729),(1757,62870636594536924620898437),(1758,77380587593315588282744994),(1759,136349240836228),(1760,12101960436988187844616),(1761,38388006895682649101434911),(1762,5192923327529852774855759541543062),(1763,10330613552982870097937),(1764,122408425186410819356295234),(1765,119688342092277903713206338),(1766,487779811128841541318787465224),(1767,12987070831177568526368),(1768,1085473625552068770),(1769,702645111263600673),(1770,1265564827913945120),(1771,29319919473846178935898120),(1772,8523395679381877997718),(1773,1080990919330218182),(1774,66498484090639526938181777),(1775,62870636662092569238446220),(1776,72845455265533977341075596),(1777,1040432680939151519),(1778,64382089111547529435299997),(1779,53198639737299335484866695),(1780,117658348167263),(1781,131957436063918),(1782,711654512695975969),(1783,7674638256168252850309),(1784,11806208974138261053457),(1785,12986944721041146249247),(1786,76473450434699699634307231),(1787,1711436585125814325),(1788,6973684480670506950681),(1789,138555311210687),(1790,12987016787982040137801),(1791,626464157218677831915835392145),(1792,12986944728737324933137),(1793,77380144799411770892746909),(1794,557139212270719285252192338054),(1795,15680241429891131244592),(1796,11006746693),(1797,4612122919271846379549),(1798,4464621025928227135520),(1799,80273342496881),(1800,131404995559591),(1801,57430433512784046031290513),(1802,38386973855492673059938324),(1803,279807698175895011507852148768),(1804,13577312602188096593959),(1805,9335178522162772713645),(1806,58337681405931763935740049),(1807,132506319233197),(1808,6493974569610265034833),(1809,84627943648308485461057558),(1810,1121527164602957921),(1811,12147957893),(1812,15839584420),(1813,55616491367525793297211525),(1814,15839584452),(1815,15503040581),(1816,52896666541324006669254792),(1817,15503769735),(1818,139104932995256),(1819,8486358059002610696360),(1820,477902286077402023408285507729),(1821,137454457340082),(1822,12986944727638283100185),(1823,12544222866020157857817),(1824,1711436584052072493),(1825,136904700715105),(1826,76473450434700800018325649),(1827,106115691282594),(1828,14315015698960621871108),(1829,13909313446075121041416),(1830,1387155418836803613),(1831,68009715161149554038136982),(1832,1017921280006226052),(1833,66498779238544706290983045),(1834,12987070831177568526416),(1835,237502900961340),(1836,9445818463005617553553),(1837,309519165960660268822827343897),(1838,15502729255),(1839,12986944727638753157151),(1840,12986944728738600050713),(1841,11806353092076256960529),(1842,207261498900500),(1843,11363757346092111798297),(1844,968375086901149849),(1845,139104396001444),(1846,8338883196601329025156),(1847,68010268423848631332905102),(1848,9445872513350387859624),(1849,10330505461644010897425),(1850,1387144422915022873),(1851,8191322758109539254407),(1853,9445872508950931841197),(1854,9150593985088130187416),(1855,557121078272726585324201902213),(1856,15503753380),(1857,8892393607403165769904),(1858,1071983719337238694),(1859,111225344864159680946511889),(1860,111225344864159681416273961),(1861,62871706577752443885592712),(1862,72845344589573134576918664),(1863,11806353092076257116189),(1864,801736952080752790),(1865,2031683),(1866,132506319429828),(1867,950367285595668612),(1868,1134976381840236629),(1869,1884227),(1871,1139543211977179324),(1872,1040432680939102358),(1873,1008928925903593630),(1874,32040297616812779986280454),(1875,98967322140813),(1876,66196437058138960729112723),(1877,8080475631340185878675),(1878,1008926177124515936),(1879,5192923329041194462796328870584482),(1880,77380587377133458239512721),(1884,131957436039345),(1885,3579091735397427044381),(1886,4612172460519766794272),(1887,887308094182588581),(1888,1062976518337495208),(1890,15503769769),(1891,17614238560735380151456110419145769004),(1892,1878069770600489028),(1893,206716307120201),(1895,15503532103),(1896,9445872506202622533789),(1897,17181909161),(1898,9150346253019401756792),(1899,136903492878432),(1900,117106042126360),(1901,163281033789460),(1902,262470492037476332790507159556),(1904,4612122919272651685917),(1905,169880721203220),(1906,136905372475576),(1907,9445602253386978427037),(1908,4612122914324513988628),(1909,139104932995241),(1910,9150292209824074612856),(1911,77378373754336014173970577),(1912,633901773380077451713015414940),(1913,14362329191),(1914,1153060608667254963),(1915,15436071033),(1916,1884281),(1917,7822122094977765023765),(1918,954848886466486293),(1920,99517547618454),(1921,968389931314954393),(1922,129755526832261),(1923,864795044384989340),(1924,229261395591253),(1925,1040455773166313607),(1926,309519165997544756919495245870),(1927,127005942497415),(1928,4169401060404111065105),(1931,963883583378350217),(1932,17614238568164229386743457245607403566),(1933,10330316306611035054088),(1934,10330559516384411435016),(1935,62569327476838052316414088),(1936,4612122914324849532953),(1937,11363464594522200317977),(1938,936859236700323973),(1939,11806353092076257017881),(1940,1711436585126027349),(1941,968378385838686361),(1942,89464347903039054343864345),(1943,62870046285209169761992837),(1944,1035941177416278183),(1945,8782540869556344792471200375939080),(1946,762648444787387575371703951380),(1947,1878047777884643353),(1948,279803768724151286813908172808),(1949,77379554490089513994674333),(1950,1035941177416278159),(1952,56494056015493839417948360825565659140),(1953,99135754491495030840434713),(1954,11806425149670295044137),(1955,77379554490089513927573649),(1956,89464347812963213304201221),(1957,1711436585125765173),(1958,517249969098023311461261407400700556984364),(1959,8194407950801318875095517702299680),(1960,11806425149670295044141),(1962,12986944723789992796192),(1963,2555858464788871334371309776289822),(1964,74961702814827060646838417),(1965,42540326459839134726127979782523256977),(1966,15089945617330784911409),(1967,12101532538946816909380),(1968,14905541226988472623148),(1970,77380144857966263972266129),(1971,954875284611965065),(1972,1585388571379499040),(1973,1878054376632131613),(1974,732949363142068955020605325318),(1977,13577884560991651110985),(1979,89464680084053315413131272),(1980,57430876234641815261855886),(1981,12752191651),(1982,127008761233543),(1983,869295895099048086),(1984,11363487112520941248532),(1985,14093884491595489198127),(1986,59847953106111429574983815),(1987,14610330271413866733609),(1988,119688268305299409180672066),(1989,954878033391034500),(1990,14610298723676822274079),(1991,124807321944214),(1993,75566055071195379099197599),(1994,1153060607593390281),(1995,9335070422577039343748),(1996,111225344855152482161532969),(1998,7121298999747529670705),(1999,855785095411523719),(2001,132506319167657),(2002,101167217795220),(2003,6678405983748827086872),(2004,1153060608063275196),(2005,6641539518845151330325),(2006,59243416400319521383055493),(2007,14905446628856040955950),(2008,8264952076524132671509),(2009,8855247886883912065045),(2010,810733705034899477),(2011,111225344855152480013901863),(2012,725163654659670032),(2013,12617949353),(2014,8264848494286016135264),(2016,62870046294216368882516103),(2017,17614096554156082120668585983861948447),(2018,8301899612812734611484),(2019,58337681405931764137042065),(2020,105014904504479),(2021,108862993580134),(2022,1017930077441392772),(2023,1008893737839919200),(2024,702630817612669013),(2025,262470492295739760873408970758),(2026,55617266207344130883035289),(2027,74959267587872811111186552),(2028,1040435979876712617),(2031,15089819494548301324294),(2032,32039854985043498058162180),(2035,76473450434700800018735264),(2036,131956899045545),(2037,8523413693230765908119),(2038,8892407130296810021038),(2039,633898145016045481903791554720),(2041,89620130758708),(2042,1116980128896811128),(2043,1589788262325731348),(2044,1080990919329956006),(2046,9150287705672744869909),(2048,139104932602040),(2049,702645113209921557),(2050,8264843990133075779605),(2051,828761848111349908),(2052,37782510914131023553019924),(2053,562996687027806228),(2054,80273342496855),(2055,1013431426018943123),(2057,13577312604388730724400),(2058,76171182090807096301387908),(2059,279805883643345844957060694033),(2061,132504910110884),(2062,15975119076206586167301),(2063,67103020796430335752716433),(2064,38385793119739175386734612),(2065,1535745066797269000),(2066,15436079171),(2067,6862963503626974257287),(2068,126456723136576),(2070,436895897461628957),(2071,15033172055),(2072,15436611648),(2073,126458870620256),(2074,2576145827664243249198766473297964),(2075,2535563671855448907461402672087084),(2076,12987016787981905371153),(2077,76473745654668519936524456),(2078,1878047778220187677),(2079,1265558228897800221),(2080,101166882300067),(2081,8523413686082866643113),(2082,68009715161141307633746065),(2083,4169401061503622692881),(2084,9335169517714511872120),(2085,8117288054694178029629),(2086,3394583751268568899604),(2087,614065412020169065424677675039),(2088,72846303802253867834663062),(2089,21103786620225480697445307646606786604),(2090,124258304303237),(2092,127007083274373),(2093,77380587593311189900599458),(2094,13422485576),(2095,15503597743),(2096,7121271972651402051746),(2097,633901773564495342406030581917),(2098,104466155356310),(2099,5192923329041194566371423450169506),(2100,9445872513898667016349),(2101,8892407130847169839230),(2102,41210530509533317509903960959219826808),(2103,1080973870188404841),(2105,8264843959344669401113),(2106,127007888842916),(2107,77380144848953566018568360),(2108,1062973768954421416),(2109,1139540462795194525),(2112,9335174030109628235964),(2113,139104932602025),(2114,4868293345967529398097962876371080),(2115,68010121088617062100770900),(2116,1139534415614607388),(2117,257511174986999933356833144849),(2118,1873533183275270192),(2119,8523413689382341042342),(2120,89464347903048400192700433),(2121,119861063303365),(2122,36573843402994766265679897),(2123,896320791800758407),(2125,36558070220434978329843901458767986772),(2127,10330505479785952755729),(2128,99136086532888357612363801),(2129,1000352270494106844473351020576),(2130,75566055071188231870718099),(2132,9335119967121145446562),(2133,8523265057948509159574),(2134,139103724535895),(2135,9335137995813507465384),(2137,9150485859658302169097),(2140,129757540491477),(2141,77380144848951916751347888),(2142,84628017435291377369079833),(2143,8892339564757392293904),(2144,1080990367828746281),(2145,626465972009562487986287083652),(2146,67102725648525156399890567),(2147,123314344747334449559576642),(2148,8486204919017993150497),(2149,12986944719391476154397),(2150,11806488200064071442464),(2151,812186592599899358982828531782),(2152,15089733919008555704326),(2153,126454038781976),(2154,8194393093405153348619335882883104),(2155,15435874391),(2156,15033376864),(2157,64381978300462753186365464),(2158,67103020836979225140650138),(2159,1157564208629350464),(2161,277330607474187983474303238160),(2162,702640713217089569),(2163,41874982203579477561631076364007342216),(2164,815248300920062116),(2165,77379554490089513994657937),(2166,38388006945207401125765145),(2167,4612172460519162552345),(2168,36573585040491341865492500),(2169,8782540869556344792471200375971848),(2170,14020390286112150356075),(2174,991339),(2177,132506654990534),(2179,38387564232374424342700063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9a188c25103c9 0x7d445d44c9882a 0xd6423a41f58b1a 0x2b44309800688eb) (w 0x176e3458832800f 0x30ba405c61315a1 0x4f400382990526 0xfba419cad1151a)) (q (w 0x1a2c2ed8ab71d9e 0x162c4b9823302a6 0x26d43088a7b0996 0x2a744318cfe82a7) (w 0x2b341f085fb0c22 0x2b4476b89f302a6 0x4f4419880b000e 0xa644674007951a))) (q (q (w 0x3dfc1c682f4827b 0xfbe3c78a9c82a7 0x1c043668f0b141d 0x283a265ca7b0dea) (w 0x29ec38084cb027a 0xbd41ff83ce827b 0x36ac1c78633055a 0x1b34507829302d6)) (q (w 0x1bd4837813d0e02 0x1e642fc89f314f6 0x2a32265c007151a 0x2c2c7ce45db8bf2) (w 0x216c4da8a43059a 0x24241138229047a 0xa144f984cb17a6 0x176c53d8081000e)))) (q (q (q (w 0xea45078995027a 0xa6c09d812d074e 0x176c0818a8d052e 0x399426543a9800e) (w 0x25cc1d48a2b0d17 0x2d021d4c103050a 0xa1408183a90d16 0x1a2e2fe8a8c8753)) (q (w 0x1faa405ce0d1599 0x1d4c3ba87711a96 0x3b72419c94b0b3e 0x15ec2c1862301da) (w 0x293c467807100f2 0x137c27184f709e6 0x299456285f5098a 0x12ec77c80430952))) (q (q (w 0x1a2c4b985f71556 0x2a342dd85db14f6 0x3c8c4ca4851800e 0x101c21984391456) (w 0xe841cb8a2a90c7 0x1dec3dc83978f12 0x202c35b83450af2 0x218c521824b16f6)) (q (w 0xdb21d0c285080e 0x8cc405877510f2 0x15c42b286a3136a 0x1f2c3d0879f2126) (w 0x241c4078b250742 0x16ec4f984cb1212 0x1a2c4b985db14f6 0x1b442fb8aab000e))))) (q (q (q (q (w 0x19fc54685d90da6 0xdfc7968a0e8743 0x15c441947b9868a 0x77c13387ea9067) (w 0x194c2bc89950ef6 0x26d411986b50d6e 0x20cc52786370d42 0x252c55582850f72)) (q (w 0x283a31bcad30cfe 0x3d0c4ca8a431dce 0x162c113823f0496 0x18dc56687e71016) (w 0x3624369879713e6 0x18de555867f0952 0x5e46fc839f1455 0x101c566880b14b6))) (q (q (w 0x293c31a839682f3 0x18dc20381791066 0x241c42d880f164a 0x19fc1d084cb1212) (w 0xa146c4894b10a2 0x176c53d85bb0f2e 0x1c34589730752 0x1b4425485f71556)) (q (w 0x2a342ec86d30976 0x41ac1c88c8482f3 0xe5e5d786e70a4a 0x2e1c0d187810201) (w 0xe5c2f684df149e 0x28ac1cd8113132a 0x1c0450782970526 0x5e437a906f027a)))) (q (q (q (w 0x2424483880f18a2 0x1b4425d85d90996 0x176c53d85bb050a 0x1c34589730752) (w 0x30dc47f413d951a 0x1c4438d8ad30996 0x4f41d48d810c7e 0x13c0c14179951a)) (q (w 0x38b477c439780e2 0x5e6003813d02f2 0x3042b184830445 0x1f9c6a684250bea) (w 0x26d433986710cc2 0x8cc4a5867f132a 0x40e43588227047e 0x241c5218b250d72))) (q (q (w 0x2b34765858b0bce 0x4f46c0863f02f2 0xea42dd879713e6 0x1a2c4b985db14f6) (w 0x2a342fb8aab000e 0x5e60b58d5c827b 0x3f2a1d0c78d000d 0xea61d0813d0be2)) (q (w 0x8cc0c18bfd0dd5 0x1c040408171136a 0x2adc36683a9141e 0x4f40a585f10742) (w 0x1a2c4b985f71556 0x1c14285db14f6 0x1984008413d951a 0x18c40da43a18ce2)))))) (q (q (q (q (q (w 0x108438a87b08753 0x10963808f2c8843 0x1ae435a85570b25 0x1c09e83ee8907) (w 0x4f61288158800f 0x5660ee844503c9 0x1272222c6a12125 0x363c03780810a72)) (q (w 0x32cc0c281c50b9e 0x45441b884116e2 0x37e36680de893b 0x3672265cadb0541) (w 0x15ec4518b431b52 0x83c35c8d3d0b06 0x2b9c44288dd1ada 0x192c41888371072))) (q (q (w 0x1eac72087168a4b 0x238c32585830b16 0x3e3423d45db95ce 0x2374443820f0c6b) (w 0x35b46d485db0d72 0x431a107c64b15ce 0x83c46986b91a7a 0x356c0a887ff1006)) (q (w 0x14946ac8d3f1046 0x2192107c64b0496 0x28aa292d0cd1b92 0x135400845db8f22) (w 0xd0406644d589b6 0x18de39b903689b7 0x287a345c6631219 0x18140d446d18f22)))) (q (q (q (w 0x6a65148a170b92 0x2c32369c6d11455 0x255a0d4c7970352 0x1ee612586f58c12) (w 0x1d42405c5a91bc1 0x20b41a948339e0e 0x2c12420c5f10f7e 0x113c4ce88518d22)) (q (w 0x1cbc7508fd902e2 0x210459086ed0f0a 0x1ee43cd8a2b055a 0x287c51490831422) (w 0x162c0fc8a1b0bb6 0x218e76981a9144a 0x1fc671f84a90fe1 0x218e5148eeb10c5))) (q (q (w 0x20451490230fe1 0x8fc43189f50352 0x27d404090228fe3 0x20ca457c1a910c6) (w 0x1dcc3bd83dd0ace 0x1b741428d95068a 0x38fc2548e352102 0x1b7c37c8b07115e)) (q (w 0x28a43a987d30fe2 0x27d40d4808109d2 0x3ed42e4823f10c6 0x28923f8c97d02ee) (w 0x3ed432687f11e72 0x27d40d4808102ee 0x1fc64be823f10c6 0x286209fc00b027d))))) (q (q (q (q (w 0x7e450d87f10bf6 0x20ce7218e168fe3 0x7e450d87f10de9 0x27d437f88328deb) (w 0x6a4512858b10c6 0xd640fc8a1b0f72 0x1ee643189f5144a 0x243c2e583970059)) (q (w 0x2041258f43030a 0x162c37f8a1312ae 0x216c41c89f506b2 0x18244798bdb11f6) (w 0x6dc0fc8a1b1d12 0x6a42c586ff0dea 0x1ee4721886313ea 0x19d4345402d944a))) (q (q (w 0x26f43a187451992 0x1bd401687d31782 0x2e0c508402d9452 0xb63698a29005a) (w 0x117c0d4c6011435 0x287430c85db143e 0x396a016ca29005a 0x8c45eb45db8cae)) (q (w 0x234c7848e2c8d17 0x192c57586b10e22 0x1b46368858b005a 0x1ac237ac64b1a85) (w 0x37523dcc64b1802 0x1fc61248c7d0b22 0x1002419cbeb092d 0xfa461946398c72)))) (q (q (q (w 0x218e1ee8a2687d3 0x34c2222c6a30889 0x1b4450c48af82e2 0x285c3028c6e8da3) (w 0x218c7728a26921b 0x1bfc1a88762938f 0x24364868a2693eb 0x148c2b784810445)) (q (w 0xf342fa80dd1e62 0x22bc23381710f0e 0x1b4433f8691133a 0x271c5128a2b0bf6) (w 0x15842748a2710c6 0x292206eca2b121a 0x15aa240cc5b116e 0x1b3468c86e900ce))) (q (q (w 0x180450e40678c2a 0x1c3a06eca2701ba 0x218e20087890c76 0x37651580dd18dd) (w 0x419245bcd591985 0x345c82d446188c2 0x1604358490d86d6 0x4061c88100938f)) (q (w 0x424c509c71d1c59 0x286e7fb86b8942b 0x17d250fc23f17a5 0x15d426d4a2782e2) (w 0x1e40388c6289b7 0x5c412a821e9453 0x1f6c68b8dbc95cb 0x1f2c3b287c8960f))))))) (q (q (q (q (q (q (w 0x1e0c6bf877f161b 0x24363ed890c962b 0x2c9e34882330d6d 0x2d063c383c30be9) (w 0x1d2c3a784d91769 0x2d6628c8ea28e97 0x15425bdce1d123d 0x3bba059c4b50166)) (q (w 0x2147e044b58702 0x13ec02584d29707 0x94c6c54bb589e6 0x1a342bd86b0977f) (w 0x2f5e14982d48d63 0x2ff61c7816b0795 0x30061c087e51ec9 0x39820d3c1a71a55))) (q (q (w 0x19846674c2f8d22 0x4fe009813e986f 0x39ca258c8890961 0x17ec07e4c5b8492) (w 0x31f605e80e698df 0x32aa659cbeb03bd 0x32ae1b48c8717d6 0x2d0a660c4c11b01)) (q (w 0x31bc515455b8ab6 0x333e2bd8df298df 0x234a19ec33d0199 0xcfc3a74d199ed6) (w 0xf42a584c29a4b 0xcc02b88c09a57 0x1e041e34d4d81e6 0xfdc185865e9abb)))) (q (q (q (w 0x168e2d18ba88617 0x94c64384631ef1 0x197e380879888c7 0x3b824bccd1d12f1) (w 0x5445d24d6d848a 0x60c1a78ba5829a 0x2424443883908fa 0x1c04118865f1372)) (q (w 0x5340a88c629b13 0x115422887fc98c7 0x137626e8f7c8ffb 0x2a6c47a8c691afd) (w 0x1bf43cc878f120a 0x29045068acf06b2 0x35047dd8ce31596 0x1b5c38883170e3e))) (q (q (w 0x2f12634c6cd0536 0x34943744bc58b8a 0xe2468383ad0772 0xeb41de88049aff) (w 0x31a47e648058712 0xf3a634c6cd0536 0x362e15982c7067e 0x6c2728d151afd)) (q (w 0x1bac1e7856d07ee 0x1dfc00983890d9a 0x3ec07b85c30b7e 0xee41d64d7f8b8a) (w 0x6a6cec38907ee 0x130c26bc70909ae 0xe9436c86d70a92 0x1b346838ad90856))))) (q (q (q (q (w 0x16fc3bf82ed001a 0xe962e280fb0b86 0xe946ce8d7f0dd1 0x13921d2c6cd01ee) (w 0x20b40b5801b1a2a 0x1bac37483cf0ada 0x1e241ff87a30026 0xbc43668389074a)) (q (w 0x1b5c2a484d68b7f 0x2b641d389df0db2 0x16fc402812d01e6 0x1e841fd87a307fe) (w 0xbb41d287890802 0x1c3a1d2c3890d9a 0x176c56444018a46 0x264451f896f1416))) (q (q (w 0x1d3c4cb89791512 0x277c63487890802 0x49c094812d01ee 0x1c7c1d88d4119c6) (w 0x25dc36b8711062e 0xab415982f50536 0x6400683890d9a 0x1c7c6924401874a)) (q (w 0xf2c17a83a70dae 0xe240798d8b079e 0x1bac2b683a50032 0xe9e36684010dd2) (w 0xa6c36b83170761 0x16fe3c98a8e89af 0x25e426345c59556 0x362c1eb816b0bb7)))) (q (q (q (w 0xe9c26b82f519ea 0x641d284010dd2 0x22fa1d2c3890d9a 0xe9e14f905513be) (w 0x279a200d00d11d5 0x201613e82ef161e 0x23aa4bbc78b15a5 0x20144f7497999da)) (q (w 0x277c26e84a093df 0xa6c26b86d90082 0x135e1d283890d9a 0x30ac634c3d70bb5) (w 0xe2436682b70dd6 0xe9a200c3a50802 0xe24366840118d2 0x100625b8b8e874f))) (q (q (w 0x16f48498e95002d 0x1941e783ff0f12 0xbd41c486e509ca 0x10043668dab1c3e) (w 0x25e21ffc743074e 0x128225bc2b7053e 0x12da372c6d917ee 0xadc372876518f2)) (q (w 0x1b341d283ff0dd6 0x48c36a83a70802 0xffc37582b70dca 0xe9c20083a50d9a) (w 0x128c14f86e487ff 0x1b3437486e7056e 0x12de1d38401074a 0xa7c4bcce0f11b5)))))) (q (q (q (q (q (w 0x362c4164c2b8dca 0x30ac15b86eb00ca 0x10041d283890d9a 0x23aa634c4b7074e) (w 0x41d40038ced8f26 0x31a41ff84dd20aa 0x1b341d385c9096e 0xffe2fc83a7874a)) (q (w 0x41ac3b28c791b19 0x149c36a86e7096f 0xa7c09184a30a36 0x1b341d286e51856) (w 0x1c04725865e8dcb 0x43a44584c2b8102 0x31e44a989eb1856 0x1da426284a90bfa))) (q (q (w 0x272c36c86e90eca 0xbbc4f388111576 0x1b94007827d04fe 0xffc36683a7074a) (w 0x1b962718f7c87ff 0x4421587430e11 0x48c25f83b10dae 0x10ae36684a10082)) (q (w 0x383c28d84b711b5 0x10ac36c86d5053e 0xacc26b82f5190a 0xe2437586e71576) (w 0xe9c37283ff074a 0x1eec384442b8d9a 0xbd43c482b31392 0xec40088c850b82)))) (q (q (q (w 0x1b6436b89df097e 0xe2426b84a3053e 0x1b3437283ff074a 0xe9c21584df09b2) (w 0x9f42268e6c874b 0x10ac26c83a5001e 0x1b341d386e507fe 0xe9e17789e6874b)) (q (w 0x2b241ffc78b1599 0x11362e08b908857 0x39ba25bc78b1485 0x28fa26bc19f0d32) (w 0x148c3a747bb93c2 0x417453548118e1e 0x19be33787ca9163 0x236e4ff8f77152d))) (q (q (w 0x391c211829b1a81 0x272e118897492a7 0x33a225bc4b7147d 0x4dc4bc49e182e6) (w 0xbc4b14abb8252 0xbc4ff4b9192c2 0x251468d4c6993fa 0x14524a2cb170596)) (q (w 0x424c36a48e791ce 0x283442b897a9a2b 0x215c4c7497b93fa 0x2a6268dca871596) (w 0x38b26a0ca89005e 0x144a2a5c54f0a96 0x2c5c6858ca71132 0x3922a7c95f12da))))) (q (q (q (q (w 0x1cbc4aa854f1a8e 0x20b4178870e8a9f 0x18a63238628994f 0x436a685c38d0f49) (w 0x44c6b9412d825a 0x146428e86a49a8f 0x38b46d28b0e8d4b 0xe2c7074d738e36)) (q (w 0xece1d9829f075a 0x279c141827d1cd5 0x16bc875428385de 0x1adc3218ec685df) (w 0x26d24f3c52f0d6a 0x6741104d7f8f16 0x367665580ea9b1b 0x69a5e1cbc3074d))) (q (q (w 0x11945aa41a78722 0x4b609a812c8723 0x41125aac26318a5 0x19b47224c5384be) (w 0x30de2de8c369b4b 0x36f24a9c46512a5 0x1f6c64c4dbd8fb6 0x37563ed90629933)) (q (w 0x2b920a1c59d0285 0x1c1c4764ae588ce 0x23b67d290068e0f 0x3aba64ac2531929) (w 0x15241714df98fb6 0x32ae1338caa85c7 0x426a70ec3572115 0x26841004e1f84a6)))) (q (q (q (w 0xb9e17384268403 0x4720fac24d03e9 0x2046c4411d85ce 0x38c19980cc85cf) (w 0x172c5ff442781d6 0x41644bc4d89882a 0x6942574e41871e 0x43d20d2c7a317d6)) (q (w 0x12cc5094e438e0a 0x39161c78eaa9427 0x392e32e86991e75 0x66c72dc01112f1) (w 0xbac2244e61833e 0xf963f083e48893 0x30f2736c5831ea9 0x79261ec01302d6))) (q (q (w 0x4182739c66d087e 0x401453f4e7987a2 0x24fc2fd8267030a 0x29b40408afb06b6) (w 0x216c41c89650c0a 0x12e436c4e9d844e 0x2c8e3668b229d47 0x29ba2d1c0af0b45)) (q (w 0x16bc6d14eab8f22 0x3abe51488609b47 0x88c2bb833f0e99 0x39ba270c16f09c2) (w 0x1834559474d8336 0x2a440178a810f1e 0xbd205bc0b70c02 0x5cc1e74e6f9f46)))))))) (q (q (q (q (q (q (q (w 0x1e141c68e6e9d67 0x33be1288cee9cdf 0x1fe275ac79115a5 0x1e4455a4eb78c02) (w 0x3b1e2728dda9d87 0x2fb4006851d0b8d 0x271274bc7831d2e 0x18f24e2c38907a6)) (q (w 0x250a31ec19f0cba 0x3c5a4a1c2ad2086 0x2ddc2b690431082 0xe345798b21166e) (w 0x2bce15683e10f0a 0x32ca590c44b18e1 0x146429187490cee 0x2b402c80e0966f))) (q (q (w 0x3f2415c805f06f2 0x1b347c783cb10da 0xb8a436c3e30f0a 0x4f407581231942) (w 0x14fc83c86d71a02 0x130c2a485470d4a 0x38ac4368e511a56 0x182454d46a587c6)) (q (w 0x25dc567886d8fee 0x191c32a80ee9537 0x2dde1d28a9081df 0x357a56bc08115ad) (w 0x356431a4cb38496 0x3b366ac8f8c8c6b 0x31be3258c6f1431 0xa145d78dc11d01)))) (q (q (q (w 0x2fc41658f2d0546 0x37a6e0c08117b6 0x4242e84ecf8f26 0xdb61bc836c8213) (w 0x25f44f18fb51139 0x1e5c06e8a11005a 0x6a60fc81a892fb 0x6a450e8c6f0059)) (q (w 0x1464291867683f3 0x3a246e088f293c7 0xd642c58bc10e5e 0x219c4734bc18dfe) (w 0x1cbc3e884570b9a 0x105c58e8aff1c4a 0x30e446988d10816 0x28843688dcf1d7a))) (q (q (w 0x28440d48a1d0496 0xb450c879701ba 0x173471787aa8817 0x28640fc8b1d15ce) (w 0x1b5a20bc02d0bf6 0x3ac38f8fa3199a 0x2efc1298379015a 0x15e42c689330dca)) (q (w 0x234c5298cb3144a 0x28444de897d082e 0xb450c879701ba 0x102c348899d0cfe) (w 0x255c2b085fb03f2 0x28ac0d48a1d142e 0xb636988070d9a 0x3f401686050ac1))))) (q (q (q (q (w 0x2b43fd402d9456 0x3f601b8f0481bb 0x3f7a0d4c6531c79 0x28a40c2818302a2) (w 0x333c69f85171986 0x7e61198d3d1cda 0x33c2205c7db1fdd 0x27d220bc3810b5a)) (q (w 0x43408545618e2a 0x4362b78f3c8217 0x4564c7811512d9 0x1b4654c878d16ed) (w 0xb2369c4230059 0x14d464544338866 0x1fee3268a8a8e2b 0x94c11081cf1bc1))) (q (q (w 0xf546794807817e 0x21be330886e91a3 0x94c0e78e1317d5 0x24ce2348bea91cf) (w 0x15462d487210aa1 0x321c1ba8b0b1b19 0x6ec01380a692af 0x3fa41e34027860a)) (q (w 0xe9401640a7855a 0xc1632588948377 0x4524bec793152d 0x25f208ac1031946) (w 0x25f653a8acd0c0a 0x25e24cec7911561 0x1aca4dec1390256 0x46c77446b39a32)))) (q (q (q (w 0x1da63b4907893eb 0x25f2508c3ed1c69 0x46c65b497d965a 0x286608d9008942f) (w 0x28763bd8fed0ee5 0x1dec50e85091715 0x1a6431e450986fa 0x287620683988c7b)) (q (w 0x27a2215c97d0855 0x28964188a21963a 0x3aea515c11b13d1 0x2b640164b778d22) (w 0x87c2b9821a95b3 0x31be1e885369717 0x322e0b9816b12f1 0x35541e68b2102a5))) (q (q (w 0x3c745464b219c8e 0x305c77d4ca392e6 0x1e3c5494c17805a 0x33c63c789869527) (w 0x15e02c80570799 0x1242709c78f1521 0x119c0ae8d7106ee 0xe3c7544e2f87b6)) (q (w 0x164c47287169c7b 0x194c4c245318a62 0x1e3c54745938c96 0x3aa62c98c3891cb) (w 0x108c7238c7b1df1 0x10bc1c483d104fe 0x9fc4f98e7884ff 0x254a13fc389085e)))))) (q (q (q (q (q (w 0x295c0bc442393e6 0x1e3c54e84231aaa 0x1e2c13f838907a2 0x13542fa4179805a) (w 0x336c2328b0684ff 0x3221e8c2830856 0xf3c101805d0b5a 0x165c3c283430ef2)) (q (w 0x1766d587450566 0x3262158dbd19b5 0x5e41c990af1df1 0x14220bcc42b0192) (w 0xf64526805d0e36 0x32468b836b02f2 0xf4421587db19b6 0x21dc22e405d8506))) (q (q (w 0x1f843a740c990ba 0x1b5c25d870882f3 0xe7a101c6cd1d02 0x80a1a1cdf71632) (w 0x89c0ac42038542 0x256c3848bb70a9a 0xb420a870d0e22 0x349c24e888486d7)) (q (w 0x108e65d8c3287a3 0x2e1222ecd731ce1 0x194111449d8086 0x15364b4847c8a13) (w 0x1176456903b08b9 0x14945a1857b09a1 0x2b8a292c24b219a 0x34e429285978812)))) (q (q (q (w 0x221446e8f811cda 0x20c441b883916b6 0x204125811b030a 0x43347d790a28a4b) (w 0x2a2c2fd85e88e8b 0x17a65608a610a4a 0x29e443bc6050ff1 0x28341f189710bd2)) (q (w 0xe940168ed30f3a 0x17a456948ad95a6 0xe94016887714f2 0x39bc4a145e9941a) (w 0x25c42f483e110ef 0x27bc456876d10da 0x17a63668dab1c4a 0x3b4c3b6904110ed))) (q (q (w 0x1db63668dab07c2 0x21de15b90971c65 0xe3c2648123089e 0x22b614283a5005a) (w 0x26946b685d91901 0x3cc0b380f91bd2 0x113c26440f382d6 0x3c3c25080f30792)) (q (w 0xa140038875115a 0x1b5c7608b030086 0x1db43b2879b0daa 0x92c79086cd1c4a) (w 0x18ca07cc3a5005a 0x293c2ee85d718ea 0x14fc43a80f30986 0x2c0c00380430246))))) (q (q (q (q (w 0x1b5c282877b1d82 0x1db43b4802d0e86 0x3ce3668e25074a 0x1872264cbc50035) (w 0x130425c8011190a 0x1c7417a84c90942 0x36ac35480f30e3e 0x5dc3668e250e86)) (q (w 0x3ce1d2802d1e42 0x2c0c00381e30f6d 0x274438886d71d82 0x424c71d863b1882) (w 0x113c2ee85d90bae 0x38cc03283cf0c3a 0x3cc15b84dd0dca 0x1db420a87430d52))) (q (q (w 0x3c840bb86cd1c4a 0x3e41d2802d0496 0x1e242de85d481e7 0x4417a8c850f46) (w 0x394474a871f000e 0x36ac0798e2d1d02 0x1b34712876d0e86 0x3ce1d2802d1e42)) (q (w 0x13264c38253134d 0x1e4c43a8bc701c2 0x16cc3728ca100c2 0x48c14280070a7e) (w 0x1b5c282877b1606 0xbd45d7871f0daa 0x3cc1c7838d076a 0x36ac35480f90f3a)))) (q (q (q (w 0x38943b687690e86 0xe940168f210d9a 0x273c2fd840081e7 0xe940168f2101e6) (w 0x3e63098bc881e7 0x3e4200c7dd12c1 0xc444ca40f98372 0x151c72f8793136a)) (q (w 0x10c76484c311a6 0x1b5c7608b030952 0x186c3ce87650daa 0x17243668e2507c6) (w 0x192c5c9810310ae 0x2f241d2802d082a 0x2c0c66690e68623 0x141636686d71d82))) (q (q (w 0x1c745df86a112d5 0x249c12985050e3e 0x1b944a7895f03ea 0x25344b188750c0a) (w 0x1da43a1895512e6 0x40c42b85c91602 0xb420a864b1726 0x3cc1d280f90622)) (q (w 0x17a43668e250eda 0x10c10584ca8a0b 0x1c3460f89a70d4a 0x24f47dc86d50dae) (w 0x7d43b2876b10ea 0x1e7454e898713fe 0xf8c30d860916ca 0x2e4c08183110a0a))))))) (q (q (q (q (q (q (w 0x3e42e4864b10ae 0x1db43b480f31602 0x1b3471286a90f2e 0xe9401685e9082a) (w 0x162c1ac854c81e7 0x12e44fe8a8714d2 0x2f044ff420b8982 0x14166c48c128623)) (q (w 0x257c2898b9311e2 0x25843258359082a 0x3e62e480f88a27 0xf8c2d9c7ed0f39) (w 0x11c435480f90c3a 0x21b44b840f981e6 0x17567f5892e8b7b 0xbac36688110c65))) (q (q (w 0x17661d2820305da 0x17644bc882d1c65 0x5dc30e820305d6 0x1aa41d285d501f2) (w 0x3e607986cd1c4a 0x1ad2101c7090e19 0x78c2c987b315d2 0x17a6388895b062e)) (q (w 0x2c0c18781e31d51 0x2f4410185e90dae 0x15d41dc82251bd2 0x1d3c33b86eb0ae2) (w 0x3dc6c584b309fe 0x389407d80ff1d2e 0x10541c7861b0d9a 0x3b4c3ce86110ff2)))) (q (q (q (w 0x11c435480f30fda 0x80a259c3a5005a 0x329c1768ddb0a32 0xe9425987890e1e) (w 0x3b4c1c786cd1c4a 0x11c435480f30fda 0x376c27f8bec8967 0x25e425985230a3a)) (q (w 0x3cc36680f909ba 0x12ce28c874e81f3 0x25e41c78d8b202a 0x18142fd86e51916) (w 0x3cc3668e2501f2 0x2b2c7908a8681f3 0x28345e08a7889ff 0x13fc4988c450bd3))) (q (q (w 0xd0426280e50a9e 0x17ec3a78ddb1d72 0x152c2388e250c12 0x1b343548519175a) (w 0xd4716871101e6 0x3e425f8e810532 0x146476383a5005a 0x3e400580f30d9a)) (q (w 0x38942ba874e8a97 0x159c2d8454f8d9a 0x18cc2a780e48c67 0x153e35486cd1c4a) (w 0x255227fc4ff12d9 0x82a289c5bd0a26 0x92c2f484151e42 0x389439784ff0a26))))) (q (q (q (q (w 0x299c36b8711180a 0x152c5f68123006e 0x2c00680f30d9a 0x82e1d2802d01f2) (w 0x1f743258c770f65 0x1b5c388820b10da 0x2fb460284a90246 0x1b341d2802d0a96)) (q (w 0x3e4005800d01e6 0x25541b5894c8417 0x11c43258f2110ae 0x25244fe436b805a) (w 0xfc388836b12c2 0x13fc3fc8e2d053a 0x416430284b91d46 0x3e4105861b0c22))) (q (q (w 0xe9401686cd01e6 0x24b4694875e81e7 0x269a07cc3590b22 0x20e41298f271d9a) (w 0x104447d8987110e 0x292c2a6875f0826 0x3e449e824b06b2 0x3564264420b8236)) (q (w 0x292c41c880f1cea 0xdac45e85d286d7 0x161c2bf8fe11986 0x4431190850416) (w 0x11c435488cd0a02 0x92c525801f09d2 0x29f408d80f9127a 0x16643a7420b8e5e)))) (q (q (q (w 0x82c375850b0566 0x29f408d80f9127a 0x1c443028c691722 0x38b4753829d006a) (w 0x389439784b91d46 0x1b340798c1108be 0x261a105c3a5005a 0x39c035825309de)) (q (w 0x14ec38c436b81ca 0x164407c868316de 0xc241b5893d189e 0xbdc67382851d4e) (w 0x15c42ba885905ea 0x2f943a78deb0aa6 0x46c4ea89a702ce 0x292c54e83590496))) (q (q (w 0x1b346348b9114fa 0x117c40287a70e5e 0x18141c783a5005a 0x82c7cb89790952) (w 0x13740798e25074a 0xf845b440f98d9a 0x21042ea40f981f2 0x1b341f082ad1d8a)) (q (w 0xdae70888408417 0x220c47a8cdd0ebd 0x247c5e8844f08f6 0x153c2f589311ae2) (w 0x1ed41c284c99c76 0xf436b8ce70e22 0x38943978123006e 0x1874372879d08e2)))))) (q (q (q (q (q (w 0xe94644800d0d52 0x140636680f30416 0x3a9c01a8d090991 0x3a0438887290f6a) (w 0x32245a085011c5a 0x376c15985190ae2 0x1e7430e836b0dd6 0x1b34712872f0d52)) (q (w 0xe9410580f308e2 0x101c7b487c88993 0x1d7c47c8b250a9a 0x374c6418bd08a03) (w 0x24c466e8501044e 0xd468485138a9e 0x3a0438887291d4e 0x11c4712872f1c5a))) (q (q (w 0x82c1d28c89100a 0x144a29dc6cd01e6 0x1b5c6738711070a 0x14ec0918037007a) (w 0x32243cd877f0b86 0xef428c85710bea 0x1cbc3758ddb0566 0x3cc40284711c4a)) (q (w 0x1b9426483a50416 0x88c5e8403d8d9a 0x18c441243bd844e 0x2142112c22517c6) (w 0xd64507899b08b2 0x441c4d145018a02 0x14042c589fb14f6 0x1e6c2f683bd044a)))) (q (q (q (w 0x11341db879f08e2 0x1c443938c890022 0x349417583410e1a 0xf426f8e11105a) (w 0x3cc3668e250e5e 0xf626483a50416 0x31a45c88bc114d5 0x117c07c820b007a)) (q (w 0x282201ec3a501e6 0x29641058a750a4a 0x2b3430283a5005a 0xf454b896d150e) (w 0x3cc1d2845f09d6 0x1d3c14e90c2807b 0x5746b887bf19ce 0x2a741ac89d5134e))) (q (q (w 0x82c634802f152e 0xf8c30d86090fba 0x389439783a5007a 0x29aa01ec0f30d9a) (w 0x258c54b820b0622 0x17ec1d280f308be 0xf601e86130c22 0xf43e98eeb08b9)) (q (w 0x420201ec3a501e6 0x3ce1d28eeb215e 0x1c741c68c850021 0x3e638682f50542) (w 0xa7436a8f8b20ed 0x46c62e80f90e3e 0x1e741f189590c3a 0x27046d583a5005a))))) (q (q (q (q (w 0x1b340798a411462 0x170c71d40f9965a 0x1b343728123071e 0x14743878c1d044b) (w 0x1c3402184c305da 0x3e43b286d50dae 0x290c71287430d52 0x290432583a50d9a)) (q (w 0x3e65968a3101e6 0x3e452185fb1839 0xf43668e250eda 0x181460e40f9965a) (w 0xf45968a4301f2 0xc46325891081f3 0xede36684b31c49 0x28c4520831117d9))) (q (q (w 0xc4651e8a2f0b16 0x1bfc18884ab1911 0xc4651e8a2f13ee 0x25141138dbb0e49) (w 0xa8c41c885b030a 0x1d64375857511f6 0x1c44644882d0e9e 0xc443868203070a)) (q (w 0x1cbc35483b70c66 0x28c408d86cd1c4a 0x1bfc1d2802d0b16 0x82c4fb8081147a) (w 0x18244ac8605145e 0x32a2188cadf1466 0x1c4426287591132 0xbac3a4870d1bb6)))) (q (q (q (w 0x162c4fb86ff0622 0xe943028a2f0416 0x28f43668e250e5e 0x2b7c519860912b2) (w 0x28cc2fd803d01f2 0x148201ec03d15be 0x14647198c050bb2 0xe9c3668179105a)) (q (w 0xc461ee879d0fae 0x2ebc1dbc87709c9 0xc441598749067e 0xc461ee85fb0c22) (w 0x29f449e82491431 0x11363258cae877b 0x27f449d86890fe1 0x3941de844d151a))) (q (q (w 0x13a4281828512fa 0x21042728e810ff2 0x1c442a4854312b6 0x80c5d788770296) (w 0xcfc1a087bf0e1a 0xbac82f82b30e92 0xb41ee879d0fae 0x1b347128311074a)) (q (w 0x305c6a189b2877b 0x2cdc0748ded0b26 0x34c424484871bd2 0x3ec07f80f70792) (w 0x141c290838f0f12 0xe9430e87f90972 0xf743ce87d70d52 0x1b34712857502ee))))))))) (q (q (q (q (q (q (q (q (w 0x24ec4818a6881ef 0x32fa07dc9fd150e 0x20e40c28a07162e 0x305c07d85d3117a) (w 0xc342a781e31bda 0xdc0da8711062e 0x1c2c45786d7001a 0x2d0411290151a56)) (q (w 0x12a440880f70c0a 0x80c5f6867705da 0x148c2b886eb1c66 0x5e44168deb0a32) (w 0x1aa41d28311077a 0x3e41d386cd1c4a 0xf41ee879d0fae 0x2bcc05340f782ee))) (q (q (w 0x2baa07fc3dd074e 0x192c2c587110d22 0x25cc4af86d7129e 0x89445781b912da) (w 0x16f42f086090c0a 0x80c176881117da 0xe9407f81790a32 0x1f5c3668e2519ea)) (q (w 0x2f320dac3dd0f3a 0x3480a81b98c36 0x20443c481b50b8e 0x1464291820305da) (w 0xc441d28cf502f2 0x1f5c3668e2501fe 0x3b1a0dac3dd0f3a 0xc4c15085190016)))) (q (q (q (w 0x1b347168e8117da 0x89c6f48ebc844b 0xf0c1df818f0366 0x148c2b885750dd6) (w 0xbac3888179105a 0x10401b82030dae 0x38941d284bf0086 0xf743ce87d70d9a)) (q (w 0x5e61c6838f01fe 0x257428c87bf0e9d 0x18741128179202a 0xe9c35483a50372) (w 0x1b3471280ff0622 0xf743ce87d70b7a 0x15c45a04179836a 0x5e41b586eb1bb6))) (q (q (w 0xc4407b81b50802 0x3e401e83dd01fe 0x183a01ec6cd1c4a 0x148c3a4870b0cee) (w 0x376a07bcd2b0a32 0x1b3407b8d25076e 0x1f8c3eb8b2d074e 0x79207cc3dd0f3a)) (q (w 0xadc7de84e513c6 0xb1c37486e717d6 0x215c4c48d6b01f2 0x18243ee82251a56) (w 0x2c444b284e90c26 0xe9401686cd0f2e 0x1f8c3eb8b2d074e 0x11c41ee879d1612))))) (q (q (q (q (w 0x1e743f185c481f3 0x277c0f240ff87ba 0xb242e782850c7e 0x2fac42d8e9d163a) (w 0xa8c159889f112e 0x1b34262884109ee 0x2a9453686ff074e 0x29fc42b8989165a)) (q (w 0xe9401684711612 0x34ac254879d0fc6 0x5e61ee86050bf6 0x954176800d0e81) (w 0x80c80a870b0cee 0x146429180f717d6 0x1bac3738ddb0566 0xe9c3668d2b02f2))) (q (q (w 0x2040bb87d7165a 0x46c500860514da 0x17ec53f88571312 0x3e42388b0901fe) (w 0x1e743f183a5005a 0x17c46ed40f787ba 0x2fb418985192156 0x3fc07b8e2d1d02)) (q (w 0xf741d3879d0fae 0x245207bc6cd165a 0xd646fb86ff1b82 0x28d44b28a6d1552) (w 0x18243008a01154a 0x1814388802d01ee 0x24fa07cc3a51c5a 0x46c37f80e5202e)))) (q (q (q (w 0x259453f8a6d175a 0x18045008aa5146a 0xbd482f82c70682 0x443cf85c11846) (w 0x18241d386cd0e4e 0x17ec753802d01ee 0xc4c15080350c0a 0x131474083a51c5a)) (q (w 0x387207cc0f909be 0x29b449f811b0dfe 0x2a9451a896514fe 0x15d407286011402) (w 0xacc6848ddb1bd6 0x181407c86eb0dce 0xc4c15085fb006a 0x38b474082851d4e))) (q (q (w 0x3dc1d2802d0d9a 0x12fc00840f98c12 0x5e608d8cd881ff 0xa8c57d8b6d10a5) (w 0x5e427b84c50dd6 0xd6408d80810dfe 0x28d44b28a7f14da 0x18142fd8a01154a)) (q (w 0x3e425486cd0c02 0x3dc1d2802d0c12 0x10545b940f9807a 0x117c3ea8a8e82f3) (w 0x6e675b8aa8836b 0x24a44bd89031a35 0x88c57c885720ba 0x1e7436486c101f6)))))) (q (q (q (q (q (w 0xed41e183bf01ca 0x1b5c71d8711061a 0x10c01b88110b8e 0x405438582ed001a) (w 0x15c42b385750406 0x376c15985190a46 0x12a401686cd0dd6 0x18341d282251a56)) (q (w 0x152410140e58c2a 0x39441682eb0e1a 0xe943668615044a 0x140c842893e81cb) (w 0x310c1128227048e 0x1c444ad85490a86 0x20b4175870d0406 0x28041ac802d0d9a))) (q (q (w 0x3ee0dc8a35154a 0x204453f85d70f11 0x80c25482ed02f2 0xacc1da851917da) (w 0x1e7407d86eb1bb6 0x39451a89650fda 0x3dc0dc86cd1d9e 0xf407c83a5005a)) (q (w 0x236c72e84f681cb 0x20479b8853112e 0x3ee54b89ff0dfe 0x29ac07d84a90449) (w 0x1054306861514fa 0x3945198963151e 0x3e407b83a5005a 0x16ca072c03d0372)))) (q (q (q (w 0x3dc07283e30c32 0xbc54740e5807a 0x186430987dd02f3 0x1e7c3d08d128407) (w 0xa5400681e303ca 0x261c38584c30cda 0x3ec20384131af2 0x29ac53e84a91a56)) (q (w 0x19b4825839e81f7 0x214c113898716b6 0xfc1668d9509de 0x3a047cb82851d4e) (w 0x46c04086ff01f6 0x183430a8a7d14d6 0x27fc4b18a8f06b2 0x117c0da8a33152e))) (q (q (w 0x1b3407c80e50406 0xf407b83a5005a 0x40ec85c80f281cb 0x1b343e9871b1ce2) (w 0x17ec2e240f3874a 0x18242df40f98c1a 0x246c407839f1f62 0x2aac53f84151bee)) (q (w 0x25ca07dc02d146a 0x20dc4588793217a 0x6d6603888b10e6 0x6d44b190ed1539) (w 0x26947d58342836b 0x2bbc0168415036a 0x1aec86e9102836b 0x3f140ce81591476))))) (q (q (q (q (w 0xb4518885712fe 0x15bc88141e383ce 0x80e32e8d8d0022 0x19f4112c7a31a0d) (w 0x1b0c35d8203088e 0xd0a101c3a50d9a 0xb1e01684151f6a 0x13ba186c25702b1)) (q (w 0x25844fe8a690102 0x80c18682c7130a 0x18040da8fc903c6 0xbd407d86150c32) (w 0x9f41428ea7007e 0x394474a87110e3e 0xe940168e2d1d02 0x6e43668dab01ee))) (q (q (w 0x41da07dc0f901e6 0x19a0dac6d7093a 0x180435f86c70ece 0xee411241e38fbe) (w 0x111c2b886eb0022 0x56436580670ad6 0x19e00583a50d9a 0x20c40c28a071161)) (q (w 0x26cc5e6811b187e 0xb4203844704d2 0x310c60e4203844e 0x1d0c06f8779068a) (w 0xe9401687a301fe 0x148c55f8bae81bf 0x38ec20285c70772 0x19c113820301be)))) (q (q (q (w 0x34ac5c6861901e6 0x341c6870b0e22 0x78c38e84c30016 0x6d438f82f50c72) (w 0x2e3c6d583a50fbe 0x19e36686010c2a 0x37e3d1862d1c75 0x19f461183fb03b5)) (q (w 0x19c36180df0b8e 0x130c1c6800d0c72 0x1c7c38e82f50e16 0x1f7c6958b8f036a) (w 0x36ac1d286150c02 0x1eba033c0f30d9a 0x40ba06fc41518ee 0x3dc07981b900ce))) (q (q (w 0x19c54780fb01f2 0x6e407d80f701f2 0x1c7c0ac41b581e6 0x35ba0f1c6d713be) (w 0x3afc0218309199a 0x61449f822703c6 0x20443f883114aa 0x3ec45368d2b187e)) (q (w 0x1824372860512ca 0x262406f863f036a 0x28d453f841510ae 0x3ec25480671402) (w 0x3dc1d2802d01f2 0x39407981b90d9a 0x1374720403d807a 0x231c3b6820b014e))))))) (q (q (q (q (q (q (w 0xf6366803d07c2 0x383a033cbd51e4d 0x3522053ce53101a 0x3ccc44f40df9b92) (w 0x39603f824d1636 0x3ce3488b2917b1 0x4207bc3a903b5 0x408207cc66b0cba)) (q (w 0x10a40f240fb8462 0x78e3488ad6836b 0x80e3a184df0dd9 0x1fda105c1491685) (w 0x2292112c02f13d2 0x100c7a642c786ba 0x10542828b92861b 0x104481a43118c96))) (q (q (w 0x5e60bc8a7e8687 0x3ca1b5c2591705 0x19d457c40f38472 0xea620c8c0c874b) (w 0x19741dac0171cb5 0xed21dbc66b201e 0x2a42da43b58036 0xef60058e6103ba)) (q (w 0x3c321dfc7371609 0x221c79343c38e6e 0x10166d786b487c7 0xc7e18f83291189) (w 0x106633186750769 0x3082223c73f1609 0x2b5481c444d8812 0xf44ce445d9b8e)))) (q (q (q (w 0x127601e90d28913 0x27b2255c03d2051 0x1e4450144b3807a 0xdb46f744b9807a) (w 0x17043508f92897f 0x10c6218802c8993 0x283a277c59f1bf1 0xe0474544b98972)) (q (w 0x4e466044f784ce 0x141652b802c8a03 0x19c40578d0f014d 0x12e406c8a0a8a0f) (w 0x12e626290ce81b3 0x144e0748def0141 0xb21d0c3a11981 0x4c401645258276))) (q (q (w 0x14ee66f802c8263 0x30e21c5c38b0059 0xc2c07045498c86 0x2e24016454b8442) (w 0x4ee09d81b48a9b 0xbe20dac7db1cf5 0x10b22a7c23d0226 0x2a145ae80af1bc2)) (q (w 0x16bc3ec8df51c96 0x6dc844825f139e 0x29f43ea8d1c8ad7 0xe1a2c3cbe31c96) (w 0x2ea455d43878faa 0x11b47e48dff015a 0x6dc844825f139e 0x16d61c386ca8b67))))) (q (q (q (q (w 0x97c34e8be30286 0x421a0a1c1b72112 0xdac30f45bd8b4e 0xed454080af007a) (w 0x16fe2de869f0f22 0x422412f85bd0b6a 0x50c546856b036e 0x2d3c36285868287)) (q (w 0x387a0a1c02d0286 0x135c1da45c79576 0x168c2d9816d18a6 0x171c05e81430b56) (w 0x422412f802d087e 0x3e7a0a1c56b036e 0xda45af832f07e6 0x5140748dff0662))) (q (q (w 0x18542d586170112 0x6dc844825f139e 0x2c00981430726 0x16fc5464331817a) (w 0x161c1c386cb0d3a 0x15ac0db908904be 0x5b426b43318662 0xcc605e83310b7a)) (q (w 0x10b401980bf0a95 0x25e414a80a9077a 0x1e7c57b90a51512 0x16ac35e85bd1cc2) (w 0x97c4e785a70b3a 0xcc42b581b72112 0x422412f85b4852b 0x27b214ac295036e)))) (q (q (q (w 0x1a745468a7d215a 0x50e0a18393052a 0xa5638a858509f5 0x195c72b88430389) (w 0xe1e21d802c8663 0xb21d7c3af0059 0xf5c01643ad875a 0x10be217802c87af)) (q (w 0xb209ac1350059 0xe4c0a243b18762 0x4de09b802c828b 0xb20a3c393028d) (w 0x49c01641298252 0x4ce099802c824f 0xb21e9c3d30059 0xe2401643d587aa))) (q (q (w 0x10ee1c984428713 0xb214bc2970059 0xa7c016429b8536 0xfce1c983f2853f) (w 0xb2150c3930541 0x338c016443f887e 0x135e60d802c8887 0xb2214c4290059)) (q (w 0x3234016456b98f2 0x826104802c8b0b 0xb22c3cbef0059 0x33dc01645b399e6) (w 0x16f645f802c8b6b 0xb2225c3930895 0x355401645bf9a5a 0x17566ba802c8b8f)))))) (q (q (q (q (q (w 0xb22ebcd670059 0x26dc01645d99bca 0x17ae658802c8bd3 0xb2307cbbb0059) (w 0x30240164613937e 0x446088802c8c37 0xb213cc2790059 0x389c016462d9e02)) (q (w 0x18e61c98f068c67 0xb231dcb3d0059 0xe4c7d8467791da 0x1a261c98fb48cfb) (w 0xb2352cfa70059 0xe4c7d946bb9012 0x1afe5a2802c8d7b 0xb2360cfbb0059))) (q (q (w 0xe4c41246c39faa 0x1b1e639802c8d8b 0x56222fc39308bd 0xe4c26541598726) (w 0x1b264a9802c8997 0xb2376c3931c85 0x2aec016412d825a 0x4fe1c9813e8e13)) (q (w 0xb21c9c3b30059 0x39cc01643b39cf2 0x14de29b802c8e1b 0xb2387c9c50059) (w 0xf9401646d18da2 0x1c565a8802c87cb 0xb208ac1150059 0x31bc016474191a2)))) (q (q (q (w 0xb609d802c8e87 0x2a02012c0250ba5 0x125209dca89007a 0x335c24844959a06) (w 0x1d9636690ab086a 0xb2e1658c6509f1 0xe7a3b3c12f1f59 0x1e445484769850e)) (q (w 0x5b40b388ea8ed7 0x1de6081889c8edb 0x2f4a3cdc07d1a8d 0x19c41da47a18452) (w 0x14fc36e47b38cc2 0x2a723eac71d0ef6 0x24c07147dd8f22 0x1fc66c28a768fc7))) (q (q (w 0x2e606b80b908f5 0x24da402c433147d 0x18ae31585418a82 0x2b444d880fb12dd) (w 0x204612b8e029013 0x1fda412c19b12f1 0xf425b47f7805e 0x20b63a58996896f)) (q (w 0x2762420ccf11321 0x150460f4851845a 0x307a066c2eb019a 0x137c2fa85650ae6) (w 0x38f405681e5019a 0x170c0b2818b013e 0x3bb40c740cd94be 0x2ddc4c88435019a))))) (q (q (q (q (w 0x79c3018aa715a2 0x3dfc1758bfd0572 0x5941ed8a5f071e 0x63c776904e819b) (w 0x3dfc0668375013e 0x180c553869107b6 0x297c1c78ad109d2 0x1e44559409f82ca)) (q (w 0xf6c04f8ea1019b 0x59452f838f15a2 0x99421e8990813f 0x2a9c348809f044e) (w 0x1aca04fcad10c06 0x2b44326858d0d22 0x9b44a38227087b 0x9bc55382651322))) (q (q (w 0x21421e894684db 0x6dc1168147031e 0x51e00983db0b92 0x76c26183190db5) (w 0x17d46708b590996 0x13a42e4818b00b6 0x9be301801303ce 0x18fc3258ce5159d)) (q (w 0xc6634882371a86 0x17d4670862b03c1 0x384075867b00c2 0xc644a38d2f015a) (w 0x10d4137818f0206 0xf2c72387810f0a 0x79c2308b7f079a 0x180c553801302ca)))) (q (q (q (w 0x9be4f583db013e 0xbb44a38d2f1aa5 0x9bc15b80cc8633 0x180c55381471322) (w 0x2b440b2809f04da 0x54c1008bd6828f 0x51c1c882ab1daa 0x79c4f5809f0026)) (q (w 0x79204fc16507b6 0x3de176843501ee 0x2b3c3258dc315a1 0xf345d984070872) (w 0x8dc07b8e4702a6 0x38ac0c789470062 0xf6c4f581e71dda 0x2b42006c00b001a))) (q (q (w 0x385456840f796ce 0x264408f822d0c9a 0x5943018aa7001a 0x144a006c26d013e) (w 0x3454c409f8b5e 0x49428d400d9a3a 0xf43b54147825e 0x1f745484201953a)) (q (w 0x8de6e489e6845b 0x1e44548803d1695 0x9be1008a9884db 0xbb61ae824d1189) (w 0x1b42136c26d1539 0x30fa1c8c26f0f2e 0x1644121443d883e 0x11863c6898a8487)))))))) (q (q (q (q (q (q (w 0x2a4a265c5f916e9 0x17e426345138376 0x184630884cb0a83 0x16443b18d291b8d) (w 0x1c643b146b386b6 0x216664585c68da3 0x200a265c4cb0ded 0x1634455404b8096)) (q (w 0x11f417f8df68def 0x19c46ee42ff882a 0x21b60b78e769007 0x19cc21c82671ca5) (w 0x222e2c58b0490ef 0x46c04d48998496 0x24244078e66913b 0x22ae22b8f82914b))) (q (q (w 0x22b6054813703c9 0x3bd2458c58b1ca9 0x9842168be50fde 0x46c1fe48bf807a) (w 0x2140b1818e87fb 0xcde19b86ee82c7 0x1fda466cd291d0d 0x5ac2fa43a98752)) (q (w 0x2c7461348d18b86 0x23b609085d091b7 0x1f321d8cc970761 0x3d1a478c7d9087e) (w 0x1a5c49b48f98d3e 0x3bf434489608d2f 0x2e44306896e8d13 0x1dc3ff87449207)))) (q (q (q (w 0xe8609c83a0925f 0x24c60b982b11d21 0x362463c8c701b1 0x16b443c46c18d82) (w 0x13cc011804a9287 0x1fec4c9402389f6 0xbc54e404b8b26 0x38246fb402f951a)) (q (w 0x203c5b8891b0ba6 0x105408d839910e6 0x1b5c3be87c689f7 0x20a22c9c71b0fa6) (w 0xa5c06c47fb80a2 0x21ce77580d8852f 0x148e28c85230cf1 0x6143708cc51069))) (q (q (w 0x1bcc0408555116a 0x407a33cc24b06b2 0x1a344e3425984b2 0xb7e16f80d88dc3) (w 0x2aaa379c165031d 0x21624a2ca9f0f22 0x1e2c4ca48598d92 0x49c1c583ae9293)) (q (w 0x171e36485c68717 0x14da4a9cc6102ca 0x254c1c8495580b2 0x256e12d8ac692a7) (w 0x2576534864d1305 0x411c32086491ead 0x42a176c2ed1e22 0x4ea085c421081e))))) (q (q (q (q (w 0xf4819440f8f22 0x25a601e8cfe8843 0x3624b5c79512a5 0x34744a9408b8116) (w 0xf486b895292e3 0x435a4a9c96b12e2 0x26524b5c03d0f2a 0xf44b8c98b0f22)) (q (w 0x25ac304826e92f7 0xf4761426f8f2e 0xb6c06c497d95a6 0x264e1ed8f2a85b7) (w 0x11f4229834f10cd 0x266e8668d1f08ee 0x88c10f80bd1fad 0xdde1bb831a9367))) (q (q (w 0x222e568888b1591 0x2aca4dbc03d1521 0x10a24dfc6f10df6 0xe247bd83c7054e) (w 0x112471b49c187a6 0x26c24e2c3890a0a 0x251a4e3c9a70f1e 0x269a4e7c93d0f1e)) (q (w 0x253a4e8c9ab0f2a 0x25324ecc23d0456 0xed24e5c9d91396 0x8c44b249d989be) (w 0x724f1cbd11352 0x259200ec90b048a 0x271a4f3cdd320e6 0x186430188410456)))) (q (q (q (w 0x8ac0ae89548457 0x402c567495587aa 0x210404e85131a82 0x63c30c8103026a) (w 0xf54113860312aa 0x1c5204ec22b02ba 0x49c3018a5f0f1e 0xf540c786190266)) (q (w 0x62c3a0451382ba 0x8ac0ae809d0a26 0x1d0204ec471044e 0x274238818b8262) (w 0x1e3c30c89368457 0xe4428d85210a4e 0x5940bb8b010c66 0x8aa1c8c15b02c2))) (q (q (w 0xe440c741898312 0x27409882270312 0x8e44cc409d87aa 0x5840ad86331216) (w 0x26220aec09d02ba 0x1b0c872893f0482 0x63c04780350c5a 0x2c041ea82270266)) (q (w 0x4ce0ae809d02ee 0x6260ae83d50ced 0x29fc0bc900b1535 0x18243c68aa682f3) (w 0x746748a9f02f2 0x6240818135024e 0xf541c4818b1312 0x4cc0ae809d08e2)))))) (q (q (q (q (q (w 0xe246748460826b 0x1eda0bcc13107aa 0x740bc89910c12 0x2740988127132a) (w 0x1d04122813302ba 0x760ae8471026a 0xeaa04ec5bd11f9 0x26aa093c231003a)) (q (w 0x49c6bf41318f22 0x4ce2f58fc8824f 0x2a42c28e7f03b5 0x5761c4860e826b) (w 0x23ac0bcc0591f81 0x3f2421480ad0d7e 0x1db456c83cb0b6a 0xe243c789d302ba))) (q (q (w 0x1e5c11389cf1eb2 0x741d58247024e 0x3845f482c882bb 0x1294484803b10b6) (w 0xce419785df0f32 0x182c2658ccd0546 0x27041e3812301b2 0x378c236828502da)) (q (w 0xafc1d784d7075a 0x199c29286c70bb2 0x89c1c483ab02ba 0x57609381b7003a) (w 0x26840c4c13315b1 0x49c0ae818b82e2 0x249c125893e82bb 0x91c126896483b7)))) (q (q (q (w 0x5740c589e28457 0x92c472418b803a 0x740ae818b0756 0x110c3d28d0e82bb) (w 0x4a421480ad1216 0x16d47e4846b026e 0x2a9c29d86770796 0x14ea0c5c38913ae)) (q (w 0x92c580896f0266 0x278c0ae82270316 0x62e00e822b03b6 0x10a401a8e31078d) (w 0xeb41d780a91f92 0x1a9447e82098412 0xe460db83891602 0x275c7e781370411))) (q (q (w 0x5b40b383910496 0x278c11581db0316 0x62e00e82270712 0x169c2d583b70779) (w 0x2a46f78da30b3a 0x27a0edc0bf026e 0x76c7fa89790c2a 0x59c0b682a7065e)) (q (w 0xe2423683c7017e 0x4d609b8134813f 0x1e2403d8dfb1c6d 0x1484253803d1656) (w 0x149c4bc84a50a36 0x176421481351fea 0x59c0b681710712 0x38dc0508204826b))))) (q (q (q (q (w 0xf422181d91da6 0x3fcc2d786150fbe 0x3c13e83a713d6 0xe240b6809f026a) (w 0x26c4118896e813f 0x26ac3c889b4826b 0x4d4118803d03b3 0x574113818b013e)) (q (w 0x127409a41db803a 0x62c04f81db12e6 0x27e113801d02ba 0x5b40b386a50139) (w 0xe244938235129e 0x27604f81b7003a 0x5b40b3860f1225 0x27c04e82471256))) (q (q (w 0x2684099409d8712 0x91c49589470a76 0x253a04fc09d02ba 0x249c29d82350266) (w 0x7404f8b0112de 0x25ca04fc09d02ba 0x57400e896f093a 0x3f2430089d08267)) (q (w 0xaac68480e1015a 0x11c44bc805900be 0x4a409b803d044e 0x16d45c684290886) (w 0x14ec33b89a10796 0x27c04e818b0712 0x62204fc1330462 0x8c404f89b113d6)))) (q (w 0x2760ae809d0266 0x27e4c8823d12dd 0x262a070d0d312e5 0x8f44b841338f22) (w 0x5b41c48ce901c2 0x57600e809d1396 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089819494550180372486),(3,11073994836),(4,1805979735667294212),(6,614076595801589187452196003871),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,84117002027041),(17,8296317647994327530687072294838290),(18,1531270603892400133),(19,1207024627612819469),(21,11364509433485181943848),(22,544757999005658408721193205812),(23,139102583947390),(28,16980385985),(30,2040039),(37,1135023664799686749),(38,4685909879624235917343),(43,104465953792135),(46,1139516816717905992),(49,954875284611965093),(51,240180014953544966570481205268),(59,10330415394599735599109),(61,9335034403677772824780),(69,84121834545192),(70,8486484173537817460935),(77,10330505479785952739345),(78,828748647461453857),(79,9150287705672744706081),(83,4462657532085520261415322724122737),(89,71334740861516989435453573),(91,139103657795686),(92,3568489495869432145972232978303389259463270408),(99,67103020796438582157107350),(100,32038895686787773401235486),(101,571993285661066193087746924678),(102,136354877923448),(108,1376296),(110,72845455256526777952116878),(111,435582533445409076593525453312685498605600),(112,15436283928),(114,17281931519695260432695030251784413201),(119,20771459326487225480858085001590751248),(121,4685909887870908629023),(123,74958013042610721375117341),(124,1013431426018943109),(125,38385793119739175319576596),(126,129753983033477),(127,119860593467525),(128,7748474768760792842387),(130,8215069157966257656968425051930630),(132,122416283436329225825755142),(133,4237311747681774469810101278292298413587349508),(134,126457260597391),(136,1153060607123234868),(138,72542670304698924085444629),(142,152464114477142015958780081212701322723377),(144,14647097636781151133702),(145,108312969494662),(147,711635265940520993),(148,86321663205428),(150,959348643239198744),(152,126454441435166),(153,126454307217436),(154,9150296712871999447073),(155,86321663090740),(157,116556286443604),(158,8191345248066774179987),(159,702645114753835061),(161,76472860080309007312625748),(162,7822104116319625445429),(163,7563894739682481840262),(164,1711436583582441549),(167,76473782453549736482037917),(169,7121271970452378763414),(170,1153060609606656157),(172,5111711971772292256281481385705525),(174,828736552833548321),(177,64986551926765506207555719),(186,1117016417075396680),(188,62870304553144697360580743),(189,3394583744670089814024),(192,77379554481079565960872095),(195,92914571714612),(210,8080543201828881580189),(211,968376734893375635),(212,12987070831176628543513),(213,13023815693936053395461),(214,968382232652865668),(215,1116982327584538756),(216,2031779),(217,4503234731298638596562915014361230),(218,1139543211641413805),(220,138555176222816),(221,1892404),(222,1387177408263856153),(223,386605299501656585157741767432309592686596),(236,15436333086),(241,2576106207839370768051042945015828),(250,29319845655362830996938769),(251,3350807),(252,7140101458947501073167453675315225),(253,2292169806059954773563903186337800),(256,16711860310),(257,1085494518219399334),(259,67405731727066671241920652),(261,517249969057418876661654349337364661649452),(263,20771337609743357579739415999789916185),(274,1531277205459083284),(278,15436791894),(283,36998185298977635240150162691437845901240288247840),(289,12987016787981905403921),(300,67103020796429785594249361),(304,626472622134718654160500687036),(310,1753174),(311,2039961),(315,1139543211977056432),(316,117109330845748),(317,1391665616876118045),(319,549711271832923659125763883158),(321,2072739),(326,1315075283132653572),(327,702630816807034901),(330,940933566386292390880713711624),(331,11073388584),(333,11611185204),(335,11074052148),(336,774711505958502453),(338,1842028325774876678),(348,1035923583082487942),(351,117108659953811),(355,34155733495845923638968337),(357,446499651663900788226638423720145010892808),(365,828753601908244520),(367,828759099466383400),(369,8892366584155462828206),(370,279807698323500492044639010848),(371,20106723552424035064771149813984206852),(372,38085074311363110877102110),(374,11510585530381582967091310173878021704180199309329),(375,77380144799411771899355281),(378,102266259734690),(380,96725429056282854917668884),(381,1531276106215890964),(383,114859759342582636816474144),(384,1315084628981489668),(386,37782510914157413711216669),(389,105016045478050),(390,517249969199440316075822910370519823327278),(392,15385147560759206092853),(396,5030515478852723785504544193970192),(399,2292169806059954760060801288298528),(406,38085258972461381533925406),(408,37782068079683264107937804),(411,8781690634857772212399),(414,927846537203146886),(417,172882219992887137873398128228162129575989),(425,1071983717256577174),(432,277330607695589446404865884176),(437,7674561691126296838279),(438,1085469776657268881),(443,72846488364282292471103628),(449,132506655056079),(451,103915459944500),(452,1466420),(453,828752501658509364),(457,6936804515419081547828),(459,10330505465492771381255),(464,968391031698727045),(465,12987070831176427577376),(466,5131989433544352968066905574359180),(467,1966243),(468,391859901187727385),(469,10201538584),(471,828760198978109492),(472,841856052795360005665344487476),(473,7121244947754700259380),(474,131956026753228),(475,1080987620459790493),(478,326707630253518710233325391745822972084357),(479,314470925711982435748956061728),(480,77380144848943670346965168),(481,2576175538829833561149505236582446),(488,2292140091871939281655592816713753),(489,12416524340),(491,16711622708),(497,15975317252734615683097),(498,136905372475444),(499,38388006895679902000087060),(500,279803768724151291762180300820),(501,833250051756654632),(503,14362329209),(504,633901772789642016570379354272),(505,9150449853404493840437),(510,12544848943885073162265),(511,16107118704),(512,136903425425432),(513,1711436585461260333),(514,38387453493361539474243616),(517,626470504780333200254396809376),(519,116556756353108),(523,72845197092181738700021895),(524,1139542661952815261),(528,136904231084128),(529,34155733486841473699938324),(530,89464975092337560468619289),(531,515045321926098099812703469702),(532,851275997957562420),(533,131954348261448),(534,1139514621251829917),(535,106115557072948),(536,106115556941876),(537,139101174472756),(541,7084401006900166230069),(542,1878069767647240212),(543,139100905775156),(546,1004420928699408543),(547,314466089897960461844319952928),(548,1135012671898640540),(549,1135011021691519029),(550,2398355985198288732180),(557,14093884489946221633567),(558,34155733486817281222803473),(559,1139537709519003701),(561,477898356109135971996419629198),(567,118207835963539),(570,96718677764131257546350633),(576,77378373727300121684844689),(577,7140240110045289796707033200984080),(580,136905304825968),(581,16644243480),(583,3394583733124747919368),(586,633883637795502606018277515414),(589,9335169515514951745656),(590,136899399245848),(591,12101573076292473528387),(592,887298196832829572),(593,896305396087570564),(594,950348591616016516),(595,124804368744580),(597,136902083600448),(599,1126006022332702874),(600,1787975236655292420),(601,136903425777748),(602,77380144655278989489971345),(603,15503720512),(604,812186596104870807179482464329),(607,596749969941091719748711989381),(609,954875284611965060),(611,16644751480),(612,9224362949183750496415),(615,1000352269977598010409617891360),(616,240188780329932567419241570324),(617,12027736550504854511622),(618,8043748802220925706402),(619,828749752678121524),(621,131402243891334),(622,127008761258119),(624,39881505377466680951602715807198593159),(626,963883583378350214),(627,1035941177416278150),(629,876630),(631,626470506366829754536063942801),(635,72845455400660107969831048),(637,6051095052863760932889),(638,954878033323925636),(639,623994323171112632275012427829),(640,990910129816969349),(642,846777896961876020),(643,35394853747260787377799983193316794481),(644,67102725648525156399825031),(647,10330559516384881221654),(650,1639371844329447468),(651,15053020595190753755202),(653,923326993851793540),(655,382842804113686548),(656,932334193106534532),(657,1008927826794635420),(658,117108525670452),(659,986377388634980484),(660,911223011752229737491532685329),(663,1585320401457225760),(664,33853944704252141176717328),(667,101166211055668),(669,136901949571124),(670,1139543210634780829),(672,136353737678968),(674,4868332964281059952614886513688712),(676,4612122919274396745760),(677,36889910659587441266796815693953204360),(678,136901815214132),(679,96725429056282854917644313),(680,76473450412173454421926028),(682,279803768023161519357078741012),(685,2150158271677700482952799449350159),(687,13577312602189103489072),(688,111225787599515054718165033),(693,17181909044),(707,1139514621251829812),(713,1139547611097170084),(714,871608923411475771952847912968),(715,11363577191111498047513),(720,9150670547930928717944),(721,61964864567030738534408327),(729,864792293592432692),(730,101166815035444),(731,1080987069898621072),(732,9150490359409638965264),(734,828760197904244788),(735,968361341596360756),(738,15034138720),(739,106113744945204),(746,139101174267956),(747,103365100077108),(749,2031830),(753,7637744768020833730696),(754,138001461330070),(755,36574175444402937182822425),(756,136901949448244),(757,101166680875060),(759,4685909879623765975069),(761,122608969900183),(775,828760198508224564),(776,1745097),(777,689132665597231156),(781,101166076821556),(788,15385147559110341468186),(789,9150589484786903531640),(791,9445818460257039810735),(793,10268745780),(794,3568500365629846266118971612470086499058311193),(795,172884213875458018691234231915361341915180),(796,864795044049289269),(797,9335178533710127669300),(798,9224385467181551575197),(802,12987079838376621506589),(815,206716306792489),(823,9335178530960543686844),(827,101165137297460),(828,279805582297348167637781389332),(829,62569032400989367489888392),(830,8264825944947502260245),(836,954848893110493205),(837,11806488200064138469401),(841,2150173131189928875084353894891550),(842,2555846082063747991168796903096350),(843,74961702855361106359713912),(850,5608481308422950846488),(856,12987079838376689000521),(857,279807093712985176152027070481),(861,475426708082676179631124676660),(862,8855121764102300934165),(864,12616892456),(866,5192923322692710515253703498448949),(868,106115691200564),(872,500916249433725888358710319855722331242540),(873,869298643609600052),(880,12987079838376689000465),(881,9445872506201683009693),(882,127008761372807),(886,1711473419906539573),(889,7932928701997742456968),(890,4612122919273993863188),(891,12986944728737325260817),(899,33854018585804027250196524),(900,1080950232232017972),(901,954875284611965077),(902,76472859846120726573711412),(903,92918665748532),(905,1711436585461522509),(907,1639371844329504812),(908,37480722203628425615786028),(914,864776896871931929),(918,131407076188334),(921,279808000370424893023302664236),(922,1139523419156750481),(929,106114013380660),(930,1000352270494106844472881258528),(933,1080995316638531785),(934,557140118928181498678174949518),(935,131957436039342),(936,131407076245678),(942,9445872497402972487837),(946,4685721949276617124904845429678230),(947,59243416400322270162124933),(948,11363464594522804396052),(949,126458199531606),(950,963857741566214230),(956,671105069659684893),(973,10330505473189151449105),(976,36572699452641923228180500),(985,1080985420899664029),(988,4612122919273994256444),(989,136353804714048),(990,67101729398244386517729422),(991,127005942472854),(992,279803768797938281253037219872),(999,6510967953698156456450646360850464),(1002,1153054009516753060),(1006,14362140758),(1009,62871558931734012827369605),(1016,693321382779867144933582512148),(1017,19647258394216945212899348),(1018,152458630924802334858062705820768063848457),(1019,8322211925),(1020,16913186940),(1021,25994524856627063637032964),(1022,14352044306644888551455),(1023,1823994134176776196),(1024,3318039),(1025,64382863906313925882445969),(1026,9335169497916523413556),(1027,4888610422728648514998616997470353),(1028,614066017663774060303509528596),(1029,72845344585069535083765900),(1030,66498779238544706425299091),(1031,3547445),(1032,77380144799411770892738717),(1033,178283314408939000453610389508),(1034,3318025),(1037,3318029),(1038,3350797),(1039,3481873),(1040,3547409),(1041,10330559509787811454981),(1042,8855153314043402436740),(1043,9445602229744121905176),(1044,25994340227052891329839108),(1045,1153060608666992819),(1046,1080990918592020681),(1049,633883637795466583818462560413),(1051,3514649),(1052,3547417),(1054,3350811),(1055,27807507699133690547486740),(1057,3547421),(1058,3383583),(1059,3547423),(1060,3318049),(1061,3252517),(1063,3252519),(1064,12987079838376688607261),(1066,136902150701168),(1067,68725181423645),(1068,8855405535414214230068),(1069,3547433),(1070,1769972931565568044),(1071,14352044320389790793794),(1072,1783483730447679532),(1073,1135031365005623451),(1074,1819512527466643500),(1075,1842030525603495980),(1078,8191322758109539328135),(1079,66196547783641049131622548),(1081,139104932995112),(1082,4686035998006323879967),(1083,9335011874131072393349),(1084,1085498366040055973),(1085,4464580457792821968916),(1086,25692072022796618007052313),(1091,3547457),(1092,3252549),(1093,5030631829196304556706807041998880),(1094,8523395679382683246727),(1095,2515281262251981731506388558430236),(1096,3318087),(1098,29319845709414272392757277),(1100,2576145827361679770914531582656537),(1101,1040435979473903751),(1102,84627943648315083336130577),(1104,3318097),(1105,14942340130748496445506),(1106,13909408028264029921305),(1107,1860038329325281306),(1108,3318109),(1109,14093884491595489222703),(1110,66497856775238581174181940),(1111,1121514517668708511),(1112,106390084321065885277790281),(1114,279796513545776008663348224020),(1115,381133865048022566926482073413704879431705),(1117,11806353092076122742801),(1119,344405636951083934969029613263178094059670),(1120,954843394345042004),(1121,864771401797632064),(1122,2292184663456931848695686485114912),(1123,15973802024),(1124,1134987379439861884),(1126,84931208287541496396652561),(1127,80273342496894),(1128,122060220711059),(1132,1751936540138848260),(1133,1878051627853062169),(1136,277331515939624790701357154348),(1139,3914975527847423274356054047203469),(1140,34154847921514998585786385),(1141,963850593599782998),(1142,119998431797099967476572166),(1144,76473450484242045186842676),(1146,3481969),(1147,126453636186244),(1148,77379554481075164693127313),(1150,684627416702812184),(1152,563016480854868028),(1153,9335065928871137181720),(1157,1008886589873487968),(1158,1139543209829343394),(1159,89464347903039054343880729),(1160,59543433953165718772588552),(1161,657604719426961424),(1166,314470926191642825358326612016),(1167,1040435979876663446),(1174,10330469437794794242065),(1175,3568500369119495685656052648375407914512433158),(1176,968371788164882567),(1177,7121303503895436451997),(1178,279803768797938268057018507284),(1179,1117012568181407864),(1185,8892402610751847833745),(1186,15436873824),(1188,10469974044),(1192,548888),(1193,12953264180),(1195,4503172830366779974592985813885070),(1197,64986884076248522906828936),(1198,7822320292946741272648),(1204,16711139415),(1205,2039895),(1211,16912449657),(1212,131951194325124),(1213,16711385116),(1214,16913473660),(1216,15839035461),(1222,16643981415),(1225,968380035508781209),(1227,130857387614409),(1228,711649014467035166),(1229,1012731670886960647221872500768),(1230,131956831412336),(1231,5192923322692747408753945948192913),(1232,12349366422),(1238,117661972095060),(1241,41210571034729980558852987841370161272),(1243,136903559790678),(1244,4464580475937247166496),(1245,186922681524277),(1246,1080981019094589574),(1247,1117019159009239113),(1249,8301958157414907936913),(1250,5111736730573742154766071819706420),(1252,1085494518957334694),(1253,711654513232584737),(1254,1441187618040832017),(1258,4685968444011913281567),(1260,8855477606755704864967),(1261,9150598491985956544632),(1262,257520848090801439051752808456),(1263,1017930077441392789),(1264,1040449723772059783),(1265,1008893188150665249),(1266,2398355975300804935697),(1267,1008892088639037473),(1268,1531292599292960788),(1270,126458065313876),(1272,123314344747336099095494722),(1274,4612122914324513988633),(1276,9150598490336890331256),(1282,14228070484),(1288,1139547611097211049),(1289,132506654974153),(1290,8892371094902989766861),(1291,1265562078530674713),(1292,37782510914142568894898198),(1293,29319845686869884097708052),(1294,1387177408666705940),(1295,36573585040478146920652820),(1296,1878069770600488980),(1297,208919893876828),(1298,1265580221278101524),(1299,999917328870719647),(1300,14647043593583743614985),(1301,12544348973407935045657),(1302,37783101264017566357487648),(1308,15436775508),(1316,77378373745326614956474513),(1321,106389641527147772022104089),(1322,11806208974137992618001),(1325,99136086640987943144554504),(1327,1116972980930379896),(1329,240188176051521727687804821529),(1337,3481897),(1345,2150158270771006118226982751887364),(1354,1387177409069359124),(1360,15101239417),(1361,12101573059248096878609),(1367,4464580475937247068192),(1377,3449113),(1387,240188780772654411993527296020),(1389,6383316631413488566420),(1390,8194885799887723414043628885344281),(1392,1135039062661013700),(1393,1387155418501259289),(1394,8191322748760469250202),(1395,3416445),(1397,4612172460519766851664),(1398,4612172460519766851616),(1400,131401304367238),(1402,1153060609606951132),(1405,89464679944432381115809817),(1406,12986944727637813633041),(1407,3383679),(1408,1335320),(1410,38387453493361538668937248),(1413,869299742987010207),(1414,9335178533711067709628),(1415,139104396042404),(1417,571994796929120273702052946068),(1418,626470506182420872690228863164),(1420,3121461),(1422,3416405),(1423,111229919670200760267186217),(1424,633901469562022391738554089622),(1425,127008023060646),(1426,3514721),(1427,12987079838375883300889),(1430,16712081601),(1431,229251731456020),(1432,3449173),(1433,38387453479834795660148768),(1434,725165861937610782),(1436,67101249760377172994998414),(1437,66498484090646673965162650),(1439,1153060609002799292),(1441,262470492037476332793191841836),(1443,154489773064252),(1444,7933005284632488460420),(1446,104465953898643),(1449,77380587498732848208527522),(1450,8117414155484079988869),(1451,9150310226421875671070),(1452,123160269267102),(1453,3416373),(1456,2793781),(1457,382843355278901268),(1458,84120693293128),(1461,80273342496889),(1464,3514709),(1466,1753209),(1468,1153060607593250925),(1469,571986635831251618766458634385),(1470,999917328870719511),(1472,9335052421375286984858),(1475,9224371956933029240979),(1477,7637807818416556556438),(1480,1139528367697231896),(1481,563000534983155732),(1482,563003283292266516),(1483,563003283292266521),(1484,4612100396326712680473),(1485,4612100382582011887636),(1486,1711436584387518493),(1487,2629913),(1488,169335864131637),(1489,25691887514808089223266312),(1490,2150098845719631791801134525636612),(1491,8892344059559383679133),(1492,62871558931741709610090631),(1493,15168315597),(1495,15503769766),(1496,9482765988852080984242),(1498,6653437518339196800118881595760708),(1500,4612100385331395133472),(1502,209460992057380),(1503,67103315863271821324558481),(1505,16980148387),(1509,3481929),(1511,1117010915222388856),(1513,4464440851152645595156),(1517,3449161),(1518,257520848090832965900827885576),(1519,279805884528888644087987830792),(1520,257520848090832965900962103304),(1521,1139531116677685405),(1523,2109568691251538281200733216997384),(1525,869298643609600157),(1528,3449129),(1529,257520848017045989605989679112),(1530,959382182504931349),(1531,124259109470341),(1532,16644882552),(1533,14020543417298191360060),(1534,118209849376915),(1535,229256563753020),(1536,8892402629996791210129),(1537,4612122918174146920480),(1541,27808429941757935089778696),(1542,562996686692261913),(1543,71333560125763488272449669),(1546,139103389196452),(1548,19647332181193240051105812),(1552,2398355985748044546068),(1554,124259512541371),(1555,1531274456545533977),(1556,279807698175895012607363776544),(1557,4464440867097980248089),(1558,9150598493085333971064),(1559,12987079838376688607257),(1560,17614238560735380225243086713983975468),(1561,12987016787981905764384),(1562,11806425149670160539665),(1563,9224371956382870790301),(1564,4612122919274463854624),(1565,314470321470415540720478142508),(1566,69521425950599287018160275),(1567,229252201357332),(1568,4612172442925433061408),(1571,42540427911501233245253872567243161745),(1572,68312426258419626032734356),(1573,1035942826683719814),(1574,12986944727638283509791),(1575,34155733495824480477544465),(1576,3514697),(1577,8301967182756440096913),(1578,477901681466873220910678270105),(1579,154485410668564),(1580,2576128492272046993798201755557932),(1581,10330613570575056158737),(1582,8338666980381257539604),(1583,58033088484009311853781017),(1585,14647012049144898576388),(1587,563000535318700052),(1589,9335137974922450845856),(1590,29319845686869884097691656),(1592,9445602263833815408807),(1598,62870636594538024132509831),(1599,208923115102300),(1601,549697972062271710891632468118),(1603,869296994543485073),(1605,131955824976004),(1607,123314603042287727034376258),(1608,5131994375935777747448446611333268),(1609,122105418783588687511167017),(1610,67101729398243836627697809),(1612,9335137989766461898914),(1613,10330469431197724491796),(1614,1153060607996166317),(1615,15975348768584749072392),(1617,84632629477127711229132808),(1618,124255820914821),(1620,99136086609449551411879961),(1621,544751954487240799467821211788),(1622,1387155418031357977),(1625,106390084249001693230407705),(1626,1035908187637710935),(1627,154487558414356),(1628,229254349103124),(1630,99136086640987943144570948),(1632,990910129816895621),(1633,14610298737421724516418),(1635,1157562001888608368),(1636,77380587593326032367927453),(1637,54502810489672950186440450513119158293),(1639,12986944720490987782175),(1640,1035908187637710975),(1641,18135842811238431282331656),(1642,176475173322772),(1643,124257968726189),(1645,13422764104),(1650,1139548159443697837),(1651,139103388934308),(1653,138552827412601),(1654,963850593599783039),(1655,67103463518287554891948182),(1660,139105066655908),(1661,13614165544744260255752),(1662,12986944727639021322271),(1664,8191183127276483240086),(1666,72846082459336082153635976),(1669,105015374389413),(1670,38387564200849226951163935),(1671,6494006103054195196039),(1672,954848893111279751),(1674,1062973771504853198),(1675,1139516821281816738),(1676,1589824000480419869),(1679,15089914069593136472110),(1680,1080973869852729385),(1681,138004548583588),(1682,131957436039359),(1683,11806425149670160670752),(1685,116561655931021),(1687,9150454357554480742416),(1689,968380035106226335),(1690,1531277205727518788),(1691,9150589481488032718968),(1692,12987079838376621940768),(1693,106115690905630),(1694,12986944727088862855199),(1695,10330559504839942021139),(1696,1139547059529613432),(1697,3579091739247865233428),(1698,13577880060690558484528),(1700,1000352270494138392211066626080),(1701,869292043318198288),(1702,954846144130785364),(1703,62871559003799854209179781),(1704,186931808477204),(1707,12987016787981436035104),(1708,983009019136208714960300400665),(1709,10330505466592283009046),(1710,138001461477542),(1711,12987070831176964505632),(1712,5030552625516973389041000359534712),(1713,9150553421901131186296),(1714,299484210213223333887750577621363996172296),(1716,2271892346101135253292025345753104),(1719,524947030216791854562606645380),(1720,1040432680536367254),(1721,9335137995815655211208),(1723,968380034703474847),(1725,1157494381789184064),(1726,86441664311034065799340054),(1728,990910129817288852),(1729,11806488233050628382752),(1731,4612100385331193577503),(1733,127005539819670),(1734,67102393593621030745907342),(1735,1531274456545304595),(1736,990910129816895557),(1737,257506036793989630105254789128),(1739,66525352976425),(1740,990910129816248341),(1741,968378385436033183),(1742,36557989103176568615828316027817656456),(1743,72845418376549429549342860),(1744,8892371093253319286929),(1745,72846082454832482526281868),(1746,9335137992517186986129),(1747,1589788262325731336),(1748,14905446628855839596585),(1749,132506655146159),(1750,10921224649951181832200),(1752,9335169515514481582200),(1753,76473265944715673285705885),(1754,1117010915222290462),(1755,257515709381282286892631638024),(1756,77380144655278989489987729),(1758,9335137979321101549730),(1759,136349240836228),(1761,38388006895682649101434911),(1762,5192923327529852774855759541543062),(1763,10330613552982870097937),(1764,122408425186410819356295234),(1765,119688342092277903713206338),(1766,487779811128841541318787465224),(1767,12987070831177568526368),(1768,1085473625552068770),(1770,76473450380641657678979229),(1771,29319919473846178935898120),(1772,8523395679381877997718),(1773,1080990919330218182),(1774,66498484090639526938181777),(1775,62870636662092569238446220),(1776,72845455265533977341075596),(1779,53198639737299335484866695),(1784,11806208974138261053457),(1785,12986944721041146249247),(1786,76473450434699699634307231),(1788,626470506366834265832541364386),(1790,12987016787982040137801),(1791,626464157218677831915835392145),(1792,12986944728737324933137),(1793,77380144799411770892746909),(1794,557139212270719285252192338054),(1795,15680241429891131244592),(1797,4612122919271846379549),(1798,4464621025928227135520),(1801,126458199482470),(1802,38386973855492673059938324),(1803,279807698175895011507852148768),(1804,13577312602188096593959),(1805,9335178522162772713645),(1808,6493974569610265034833),(1809,84627943648308485461057558),(1812,15839584420),(1813,55616491367525793297211525),(1814,15839584452),(1815,72846303896841554503131289),(1818,139104932995256),(1820,477902286077402023408285507729),(1823,12544222866020157857817),(1826,986374640124461203),(1827,106115691282594),(1828,14315015698960621871108),(1829,9445746396065931976861),(1830,1387155418836803613),(1831,68009715161149554038136982),(1835,237502900961340),(1836,9445818463005617553553),(1838,15502729255),(1841,11806353092076256960529),(1842,207261498900500),(1844,968375086901149849),(1845,139104396001444),(1846,12986944723789791436832),(1850,1387144422915022873),(1854,9150593985088130187416),(1857,8892393607403165769904),(1858,1071983719337238694),(1860,111225344864159681416273961),(1862,72845344589573134576918664),(1863,11806353092076257116189),(1865,2031683),(1868,1134976381840236629),(1869,1884227),(1871,1139543211977179324),(1874,32040297616812779986280454),(1877,126457260007496),(1878,1008926177124515936),(1879,2150116177182228783602249391816713),(1880,77380587377133458239512721),(1881,968378385436033159),(1882,16912449639),(1883,138555177050236),(1884,131957436039345),(1886,4612172460519766794272),(1889,138553901179004),(1892,1878069770600489028),(1893,206716307120201),(1896,9445872506202622533789),(1900,117106042126360),(1901,163281033789460),(1905,169880721203220),(1910,9150292209824074612856),(1912,633901773380077451713015414940),(1913,14362329191),(1914,1153060608667254963),(1915,15436071033),(1916,1884281),(1918,954848886466486293),(1921,968389931314954393),(1922,129755526832261),(1932,17614238568164229386743457245607403566),(1933,10330316306611035054088),(1935,62569327476838052316414088),(1936,4612122914324849532953),(1938,936859236700323973),(1939,11806353092076257017881),(1940,1711436585126027349),(1942,89464347903039054343864345),(1943,62870046285209169761992837),(1945,8782540869556344792471200375939080),(1946,762648444787387575371703951380),(1947,1878047777884643353),(1948,279803768724151286813908172808),(1952,56494056015493839417948360825565659140),(1953,99135754491495030840434713),(1954,11806425149670295044137),(1956,89464347812963213304201221),(1957,1711436585125765173),(1959,8194407950801318875095517702299680),(1960,11806425149670295044141),(1965,42540326459839134726127979782523256977),(1966,15089945617330784911409),(1967,12101532538946816909380),(1968,14905541226988472623148),(1971,954875284611965065),(1974,732949363142068955020605325318),(1977,13577884560991651110985),(1984,11363487112520941248532),(1986,59847953106111429574983815),(1987,14610330271413866733609),(1988,119688268305299409180672066),(1990,14610298723676822274079),(1991,124807321944214),(1994,1153060607593390281),(1996,111225344855152482161532969),(2004,1153060608063275196),(2007,14905446628856040955950),(2011,111225344855152480013901863),(2017,17614096554156082120668585983861948447),(2019,58337681405931764137042065),(2020,105014904504479),(2024,702630817612669013),(2025,262470492295739760873408970758),(2032,32039854985043498058162180),(2035,76473450434700800018735264),(2042,1116980128896811128),(2044,1080990919329956006),(2046,9150287705672744869909),(2048,139104932602040),(2049,702645113209921557),(2053,562996687027806228),(2057,13577312604388730724400),(2061,132504910110884),(2062,15975119076206586167301),(2063,67103020796430335752716433),(2066,15436079171),(2067,6862963503626974257287),(2068,126456723136576),(2070,436895897461628957),(2072,15436611648),(2073,126458870620256),(2076,12987016787981905371153),(2078,1878047778220187677),(2079,1265558228897800221),(2084,9335169517714511872120),(2086,3394583751268568899604),(2088,72846303802253867834663062),(2089,21103786620225480697445307646606786604),(2095,15503597743),(2099,5192923329041194566371423450169506),(2100,9445872513898667016349),(2102,41210530509533317509903960959219826808),(2103,1080973870188404841),(2109,1139540462795194525),(2112,9335174030109628235964),(2118,1873533183275270192),(2119,8523413689382341042342),(2120,89464347903048400192700433),(2121,119861063303365),(2122,36573843402994766265679897),(2127,10330505479785952755729),(2128,99136086532888357612363801),(2132,9335119967121145446562),(2133,8523265057948509159574),(2137,9150485859658302169097),(2141,77380144848951916751347888),(2143,8892339564757392293904),(2144,1080990367828746281),(2146,67102725648525156399890567),(2148,8486204919017993150497),(2149,12986944719391476154397),(2150,11806488200064071442464),(2151,812186592599899358982828531782),(2152,15089733919008555704326),(2153,126454038781976),(2154,8194393093405153348619335882883104),(2155,15435874391),(2156,15033376864),(2159,1157564208629350464),(2161,277330607474187983474303238160),(2167,4612172460519162552345),(2168,36573585040491341865492500),(2169,8782540869556344792471200375971848),(2174,991339),(2177,132506654990534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2740c4c23d1291 0x10020c5c01d0756 0x16d409682b9030e 0xf41c486770796) (w 0x3adc3bc8400825b 0x101c48182790e1e 0x152a0c3c3890a0a 0x83410b80ab0066)) (q (w 0x11247e486bb0432 0x61c3068b91138a 0x4b40b388fd0a0a 0x904493860112c6) (w 0x11c41c48b01129a 0x5744f389cb044e 0x2740c5809f007a 0x8f44bd412d803a))) (q (q (w 0x2740c5809f025a 0x62404f409d803a 0xeac00e809d07ae 0x7404e83d7013e) (w 0xf5c00e848a825b 0xa6c67c415d813a 0x4b433682eb029e 0x61e5ba8d4082cf)) (q (w 0xed42f287270cdd 0x21bc6488e4f0562 0x19b421f81870a4a 0x20920c3cfc902da) (w 0x1c342eb81df0076 0x626336843f0e12 0x61c34e89311905 0x61e1c4818902da)))) (q (q (q (w 0x5c251869d144d 0x444008807b0036 0x37d43bf879f0e42 0x61c31d88f10fb2) (w 0x2741eb822702ce 0x369203dc12d0cda 0x1e3c48989d30d3a 0x3c00a83a713d6)) (q (w 0x2741eb807b0032 0x1ee0ae8247025a 0x4dc5df80ad03b9 0x19740cf85271c0a) (w 0x44634e85bf02e2 0x2f405080f91159 0xe1c06e80eb1b3e 0x2efc05685af06f2))) (q (q (w 0x251a07cc5ff0d3a 0x3e409bc94b0f16 0xf5c00e82270362 0x91c096809d07a6) (w 0xe1c45640f982ba 0x297a0b3c9b3192a 0x378421488ad02f2 0x276c0b38c2d015e)) (q (w 0x16bc1c483cf18a6 0x8444ed81e082cf 0x2b41bc80dd1b3e 0x16bc2368fc90852) (w 0x22b47fa816682f3 0x2bc616416782f2 0x10a440380bf1b46 0x363425f41878b5e))))) (q (q (q (q (w 0x30b462980c11fea 0x6262d7866b13b6 0x59c0cd812903bd 0x251c0bc81870312) (w 0x8841dd821c82cf 0x3f2405a802c82f3 0x2dd40b3418788da 0x4b404e83d7044e)) (q (w 0x6c407c815d048e 0xf3a07cc09d07ae 0x81c10980e7065e 0x2bc4e18187005a) (w 0xe243658e4b076a 0x199c47c8525074e 0x1ec3f4812d044e 0x3e404e83d708e2))) (q (q (w 0x1a6405e8178805b 0xef41da8979033e 0x182c47c802d0b4e 0x89c3338525057e) (w 0xf5c07c87e9025a 0xb6238807b013a 0x3d6c0bc80bd0221 0x4461eb819f0d32)) (q (w 0xed42d381810c3d 0xe9c1eb83b70222 0x2efc18485d68223 0x7440e6861f01ce) (w 0x23e42ce817903a6 0x89c088869f0182 0x1fa41d3812d003a 0xf5c238807b01f2)))) (q (q (q (w 0x1482016c02d013a 0x7440718ba90126 0x30447c81790336 0x146a088c5ab0d3e) (w 0x7740cd82130fc6 0x1b2c05785a30e12 0x392c08883b7076a 0x4b4113802d0b56)) (q (w 0xf5c07c87e9074e 0x4dc238807b013a 0x574123809d07ae 0xb486c8aa6805b) (w 0x574125809d07ae 0xb40938134805b 0x7600e809d07ae 0x2912016c1bb1df1))) (q (q (w 0x323c6f9407b9b2e 0x8e42088d1f1686 0x3e669187ca813b 0x36fa088c51d0749) (w 0x12844f98ced0c02 0x46c1eb83ae824f 0xa045808c5d0206 0x242c460864b0942)) (q (w 0x48c73588c9024e 0x32d2091c979094e 0x48c2fd88eb007a 0x2f0c091c4a1035e) (w 0x284406c41279192 0x49e00c8126825b 0x1db209bc7a30991 0x1594315415d82e2)))))) (q (q (q (q (q (w 0x5e61418dbc82cf 0x38aa0c0c2f30349 0x97420b418784c6 0x62e12985a28313) (w 0x28520d2c3e70fed 0x16a427b41af8a32 0x23e04787668363 0x12020e6cc0d0fed)) (q (w 0x1bd43fb41d184ce 0x76e1c483b283a7 0x38ba102c5c31879 0x26840a9420784b6) (w 0x82638288e082a7 0x29a08ac6bd0229 0x9544ab40a784a6 0x84649988e6841b))) (q (q (w 0x3672109c7390785 0x192c077421784ba 0x8662c882c681df 0x141a10ec327063d) (w 0x314270422184a6 0x19e12580668457 0x920fdc6ff03f5 0xd5c07240258232)) (q (w 0x4661b780d881cb 0x36211ac37101b1 0xa4406c424186e6 0xa061b180d884f3) (w 0x362141c37b01b1 0xf8406c429186fa 0xac61f680d88537 0x362163c3d901b1)))) (q (q (q (w 0xb4c06c42f386fe 0xc7e1b380d885a7 0x362197c36501b1 0x25406c40998132) (w 0x24604880d8812b 0x362043c08701b1 0xf4c06c436387be 0xa9e15380d886cb)) (q (w 0x362154c2a901b1 0xab406c42af855e 0xa4e14980d8855b 0x36214cc29901b1) (w 0xb3c06c4097812e 0xb4616880d8859f 0x362155c2ab01b1 0xb5406c42d785ae))) (q (q (w 0xb7616e80d885ab 0xae206cc2d901b1 0xaec15042b98576 0xb6615d83848543) (w 0xfca050c2bb0141 0x1c6c36a42bb8576 0x23244bc8123094e 0xdbe3218cfc86cf)) (q (w 0x230a1b8c2970db1 0x1eb21b9c8fd1e42 0x1f844618415177a 0x23021bdc36712f2) (w 0x17ec30482b106e6 0xd9c1b8837b0f3a 0x148429386011d5a 0xa1436a87110a36))))) (q (q (q (q (w 0x129c5b58a5f0db2 0x19fc51343738246 0x92c25284a31d7a 0x17ec460437b86ce) (w 0xf9447e88c306f6 0xc4c1b982a10c12 0x1b5436c8ead0e22 0x26645b58a5f0c02)) (q (w 0x146c4bc8123094e 0x33421b9c5210a4e 0xa821bdc8cf0376 0xc4e36a86d90626) (w 0xdee253812306f6 0x28a21bec29105b9 0x2864460437f829a 0xd9c2fa85fb0296))) (q (q (w 0x297c35384a50946 0x149c47e823316d6 0x1aa41b981e70a42 0xdec253812306e2) (w 0x148429386011d5a 0x297c3048a5f0a36 0xdc615686ea86cf 0xe7a1b3cb6b06cd)) (q (w 0x2fea1b9cbff17ea 0xdce5738373050a 0xdee52f803d11ed 0x48c189438596d6) (w 0xd9c13e86d8870f 0x2faa091c4a70246 0x26841e68491054e 0x9f6163817108ce)))) (q (q (q (w 0x3621b3c2691a09 0xe121c8c2410526 0xd416883a597fa 0xd8c04a83a4806b) (w 0xdf6163837c85a3 0x3aa1d2c3631cd1 0xe9e05582350122 0x203c2038ae3087d)) (q (w 0x14cc29c8a62875b 0xebe2038649038a 0x28fc43282fd08f9 0x2b8c2c38433063a) (w 0x221c4f58abd032a 0x71401087ff101e 0x101c42181c301e2 0x61402489910c9a))) (q (q (w 0x5dc1d68ffd02fe 0x11dc51f41959072 0x66457183f50866 0x2441d880f110e) (w 0x70c07881c50042 0x264432684071086 0x3ff40bf81850092 0x65441c8177075a)) (q (w 0x345c2398a3e8013 0x2194052831d01a2 0x844f58abd080e 0x11cc1cf880481a3) (w 0xebc06882fd0606 0x205c00481ef0326 0x8407888d90ffe 0x12432681c50386))))))) (q (q (q (q (q (q (w 0x26447fe818502fe 0x20e44078843075a 0x262038177110e 0x41a2010c27b15c5) (w 0x27c2068c79f0872 0x65635c86b70d1a 0x13746a788d1070d 0x265c3a585670ae2)) (q (w 0x259a0ccc4d90d9a 0xbd20f7c03d04de 0x7ea13dc241063e 0x22ac56841fb86b2) (w 0x2f6c66188611ebe 0x23bc479812115fe 0x162c0fd8f9900e6 0x3e4388871b1592))) (q (q (w 0x79469580ad0542 0x3944a3826316aa 0x34d455e817712a2 0x18fc81e8991163a) (w 0x4860818a890c92 0x2b24130858b163d 0x2cfa0fdc471154e 0x1a6c34b4261a1be)) (q (w 0x1adc6be855a85fb 0xc7e0ff8d3d1832 0x1adc18f857f1f85 0x237469e882f108a) (w 0xc7e119817f1072 0x16ec25e81390bbd 0x14646d88a89070f 0x1c7425d86dc873f)))) (q (q (q (w 0x1394032891e875b 0x1961b88e47058e 0x1c7414887e50ef5 0x32ac63e43af8b4a) (w 0xede1978dde8767 0x156075805501cd 0xeee15f83b30709 0x28201dc03b0541)) (q (w 0x15f466143bd8066 0xbd40d083848787 0xb5a1e9c2b3056e 0x9e416a43d58532) (w 0xaac0b983cc87b3 0xf863df8ff887bf 0x28da1f2c4111ea1 0x41c1cd43e7896e))) (q (q (w 0x4060d0810087db 0x686366829917ed 0x9ea1f9c6a304b1 0xd8c1d282dd071a) (w 0xb4615682d08803 0xf341e58d0b05b9 0x10ce15382f4882f 0x66c0ce902706f5)) (q (w 0x164a21fc21f0446 0xe6c5548407050a 0x186a1cdca950732 0xab416e4443852e) (w 0x118615683528893 0x2622235c2ad175d 0x21c6f34473a016 0x105e20b82da8903))))) (q (q (q (q (w 0x12861e3830b05ad 0x17d21e0c5630781 0x128e1e0859f2176 0x10bc36982a703b5) (w 0x3c00a812683b7 0x2cfc0bc8d72824f 0x2c3a217c71b20ce 0x243421744a7800e)) (q (w 0x17d2217c5c91dee 0xaa44e444bf8aca 0x5c00d83848993 0x19a432d80118022) (w 0x39ac13b8062802f 0xfec3be827b0daa 0x1e9c0938b3f15ea 0x10c150401b8e36))) (q (q (w 0x9de14b86dc824f 0x20ca13dc26b1c05 0x76c36043fb84d6 0xa4c38f8e288997) (w 0x2b411a831a89bb 0xa4c36b44e18526 0xe12282c72909ef 0xe3c045c08b012a)) (q (w 0x2e943ff84ce812b 0x144e7b98a708a0f 0xd9415581730a6d 0x14767ae85168a37) (w 0x8e08785cb0045 0x38e054809101c5 0x3132290c4a91d91 0x1e45d245258af6)))) (q (q (q (w 0x5c00d435586aa 0x149e0608010802f 0x2c94484883903f1 0x144c0fc4539920e) (w 0x156e2bf8df28a97 0x114404e851d08f9 0x156c45184cf08aa 0x26ec48488871aae)) (q (w 0x2c9469e88ff163a 0x2734430409d920e 0x34fc0a88c631026 0xbe42cb89bb004a) (w 0x8e404e45638236 0x138639484e0813b 0x3ca4809820b0ec5 0x12a43c283b08417))) (q (q (w 0xe121d8c6dd0dae 0x3e00c800f002a 0x561e2830b05a9 0x16c200cc2831f8d) (w 0x3ac2f1831b0a86 0xb4420b4567815a 0x1b94156816506c6 0x8d407542d18d9a)) (q (w 0x3e122c2c253015a 0x138c157808702de 0x3e34425802a82df 0x105411882ff1372) (w 0x242440788870df6 0xae76588ff15ce 0xabe5578c931371 0x114422a8da921a9)))))) (q (q (q (q (q (w 0x39b466788a3055e 0x27411c8a751a7a 0x1e644838b2500f6 0x79c4f18634813b) (w 0x48c28188d08b27 0xae2044c0930112 0x10543d740938672 0x1cc1a482cc8247)) (q (w 0x1a1466188ed1686 0x377219cc9bb0a4a 0xe5419c450384c6 0x15843d789e9081a) (w 0x216c38988b10b16 0x23fc5738b1d1212 0x241447a8907164a 0xce632586fd0f32))) (q (q (w 0x164a292d0a90f95 0x2722c9c3591f02 0x2e9423d409d9a42 0x8c417c887b1046) (w 0x203c41c888706b2 0x167637e87991212 0x355c2ad8d3d116d 0x1c241c9455b8466)) (q (w 0x17c04943938862 0x39b466788a280bf 0x406c00840939a7a 0x168e58e89ba8863) (w 0x16ae20a864b1201 0x42322dfc0731fa5 0x21922ebc311082a 0xaba2ecc4510126)))) (q (q (q (w 0x241c59282390126 0x1e6447f8b1d1376 0x177e20687ae855f 0x356c66783a31505) (w 0x8cc1b789091072 0x20480e8907164a 0x1fd21b7c2331212 0x2444bc460b80fa)) (q (w 0x534283460d810e 0x203c44382f910f6 0x54403c87991212 0x242441c887b030a) (w 0x2bc24045078f32 0x18561d08011070a 0x14044bc461984a6 0x43428484e68c37))) (q (q (w 0x12a40958d808a13 0x13142718cbd070a 0x187e2dd8c8b0bea 0x186a315c5530021) (w 0x3ccc5e9462d911a 0x1dc17346358102 0x18ee8498d8085cf 0x190e6458b4d0709)) (q (w 0x26c84f811718c5 0x3e343fe886906be 0x20e4573847d05fe 0x242447f8455110e) (w 0x8c420a87991372 0x7f4078819685ff 0xb4477c419783fe 0x2a34726899483fb))))) (q (q (q (q (w 0x7fe484880f1486 0xeaa32dcfd11519 0x4bc46741fd83fa 0xc041f64125824a) (w 0x946e5884b1452 0x197623383de8603 0x1e5c333c1770c41 0x22a0fec1fd0d52)) (q (w 0x1006156840117fa 0x3a2334c3630de5 0x149e1298e8d0a4e 0x12d63ed84390969) (w 0x42335c2f30a4d 0xbcc74685270b3e 0x2d4395831a8cdf 0x2d6007843918aa))) (q (q (w 0x22c1c2812f0cd1 0xd8c1ef83c9071e 0x77c0cd808a8cef 0x2ed234bc95b0d0b) (w 0x5c44a746999122 0x252c141827c8d3f 0x345a141c9b51486 0x10441cc46bb854e)) (q (w 0xddc69586dc8d7f 0xb5a1bbc71f0526 0x14146d946c3806a 0xdf437286c28d8f) (w 0xab436682c70522 0x1b5e3518bbe8d87 0xed2379cd0f0571 0x1c9c3948be30dae)))) (q (q (q (w 0x354445f46d7801e 0x2747cc89b50e22 0x23fc58e86a91486 0x162c3cc890511ea) (w 0x1bd60078a7b159a 0x2b418d82851cc9 0xf6c85583750e52 0x252c0b286f50872)) (q (w 0x2b3448288f50a52 0x216c53d890718a2 0x1bd600787991212 0x63c12c83b90ddd) (w 0x106403586a309be 0x1c4439788bf0596 0xd647cc8e89136a 0x216c3548a43013a))) (q (q (w 0x23d44838c511212 0x2b342c58799120a 0x3c131816514f6 0x170c1c78bb0813b) (w 0x58c05688cf03ca 0xf6c85581d1030e 0x1bd4081809d0872 0x252c366816504c6)) (q (w 0x2b3448288f50a52 0x216c53d890718a2 0x27600787991212 0x1b6c414828507d9) (w 0x14425484ad0dae 0x388c65490a1136a 0x252c04e89730a96 0x216c41c807b0a52)))))))) (q (q (q (q (q (q (q (w 0x2c946288909101e 0x1e6448288f5120e 0x2b342c585e109d6 0x11d204ec6cd14f6) (w 0x18820b1ce89065a 0x290c69d849507b6 0x26d4113817102c6 0x15842ef83390d72)) (q (w 0x1e5c56987e70c96 0x2b9c48488870d52 0x23d44838b2511fe 0x13ac0fe8799120a) (w 0x29ec566858b0bc2 0x3be40fe809d001e 0x1dfc22087c6813b 0x2763c5809c82c7))) (q (q (w 0x386a0c3c00f1b89 0x42ac69984910f02 0x32e20e8c00f08ce 0x1e2c47f865b051e) (w 0x2d0a04ec799013a 0x13e417d855d0656 0x35c1ca84090822 0x1fc2c686f71cda)) (q (w 0xd5c45d8e632122 0x3ebc23e40d7849a 0x24c22a84511b52 0x242444382af0472) (w 0x24e3cc8907164a 0x1a8c0e7880b0021 0x11b405f8bbf0436 0x94c0b8842d0882)))) (q (q (q (w 0x1ef20e7c00f17c6 0x167c06080dd0d46 0x966007825302e2 0x492147c11b21e1) (w 0x2bc2d4850306d6 0x2f8c0e780110cea 0x16ac56942af84b2 0x26d41478973055e)) (q (w 0x221c06b894b0126 0x2c74484882110b6 0x241c5928c5111fe 0x24e2f084eb0f32) (w 0x63c5fe806b1b59 0x1b941428125119e 0x1b3438f8f050dba 0x35ec2908ef92156))) (q (q (w 0x59413283db104e 0x23fc484885b02ee 0x290c0db87530f32 0x7f403d809d0126) (w 0x27a456940d7801e 0x371c69d894b096a 0x35c4b9811b0a72 0x20e403d80931486)) (q (w 0x1e6447f8b1d1212 0x2742f084eb03fa 0x1ab44cd89f08127 0x266c28b40d78d1a) (w 0x49634185830d5e 0x34ac624803b01f1 0xee3e581e50efa 0x63e27985bf09f1))))) (q (q (q (q (w 0x34ac216814703c9 0x1b347168dab0dca 0x38b20a3c00f0e42 0x2c3c38d814700c6) (w 0xb24142808e80c7 0x13b40238053094a 0x23442e684a91fa6 0x4940c784c50bea)) (q (w 0x3c0b2867f0d06 0x18e6b98062828f 0xa3e61d845b1685 0x24e66d878b0125) (w 0x39345698d7b085d 0x203c4ca81ff10ae 0x3c3a987991212 0x24e04e80930f16))) (q (q (w 0xed40cd86a30365 0x2cd40af850303be 0x2f8c6ff82f1017e 0xfcc20c409d801e) (w 0x2e2a04ec15f013a 0x14f42058011033a 0x3c12a843917c6 0xabe0498a0483ff)) (q (w 0x2b4417dc60912e5 0xa6c1b1896e8657 0x375c1bf831e865b 0xd3428e88610d1e) (w 0x92c2c586490c82 0x2b0c59281f8863f 0xc7a0fcc881110a 0xc7e0fc847b07ca)))) (q (q (q (w 0x46c0fc82f90bb1 0x20c45ad84550496 0x143c28f883911ba 0xc7a0fcc24b0236) (w 0xc7e08d824b089a 0x78407a8c0f0289 0x3f242168dff0e56 0x3c057825308da)) (q (w 0xa9c216852481eb 0xf241e68781071a 0x14742a983b501ea 0x1afa07ac00f068a) (w 0x3c9c399887f16b6 0x2f8c4a580f5118a 0xc7c4da82ed02e2 0x18fc2e485e1089a))) (q (q (w 0x2b3453286490c82 0x3d6125811b02ee 0xf343c082a7029d 0x18fc4da81710792) (w 0xe3421942ed801e 0xc7e1e483cd05ee 0xbb40fc814b174a 0x113c1ef8643003e)) (q (w 0xa6c55b832b01ea 0x3c5688a65007a 0x192c56985e109d6 0x1a3439b889881eb) (w 0x2d6c35f8b4283f3 0x3524462887f0e72 0x11340fc88a30a3a 0xb92176d0250496)))))) (q (q (q (q (q (w 0x2d0c6e482e58e6e 0x1f2c17b87111ec2 0xe34153842d05ea 0x113c1e483cd0f02) (w 0xcae007845708a6 0x221446e80df0d6d 0x52c28788371072 0xf481282ed0656)) (q (w 0xce6125811b0b16 0x35c446282f720a5 0x11340fc82ed0a3a 0x26c40b8832b0496) (w 0x46c125833914ba 0xbb62c585e109d6 0x259a195c68d077d 0xd3601e83398c12))) (q (q (w 0xd321bfc1650d3d 0x11b43ae43b58f22 0x26c43f782510cee 0xbb41bf83b512de) (w 0x190435484710c7e 0xbb600780f50c92 0xbb414d83630c41 0xbb627485c90d52)) (q (w 0x235428e8bdb093d 0x8e435b832b0812 0x1a4422c804d01e6 0x1924320858b05da) (w 0xbb607a85e109d6 0x1f2c5a1872b0c55 0xa9c17a842d05ee 0xf241e68781071a)))) (q (q (q (w 0x3c227845308ae 0xbb42448ac88657 0x181456840f581ea 0x158c28742ed94f6) (w 0x221c41c880f163a 0x1adc6eb88dd11a6 0x6121dac24b0236 0x318c58e8ac3004a)) (q (w 0x133c033887f1102 0x11344518cc30a3a 0xe721dcc11b0496 0x21fc6318b5b0516) (w 0x2d0c68f847d0fe6 0x15fc6478cc30a3a 0xbb2145c24b0236 0x15fc28e42ed81ea))) (q (q (w 0x220a1cecb051666 0x1aac06f851d1c0e 0x29bc398839d0d1a 0x190453b8a45007a) (w 0x46c125844d0c92 0x30841a1839c877f 0x61c5594343889a 0x1d8c3b087110e62)) (q (w 0x37c28e888311ea 0x5c41a1868d0d56 0x181452e87ef1362 0x11c431f844d077e) (w 0x13ac32486410d52 0x46c17680f50bc2 0x2f8c195439d8496 0x268c14d832b82e2))))) (q (q (q (q (w 0x17842758a77148a 0x228c38882e487cb 0x221c0048d490f9a 0x297412586b711ba) (w 0x2efc39a8d3685cb 0x16445a1894705ee 0x29742f084eb0afe 0x14743e743ed801e)) (q (w 0xfb4172868d01be 0x181452e87ef1362 0xe74229845707ca 0x190435484710c7e) (w 0x3d42f084eb0c92 0x2972172c24b05da 0x11641a183bf0c0a 0x46c12582e50d22))) (q (q (w 0x178427586490c82 0x25ba172c2ed01ea 0xe7630282ed8c0e 0x29dc1dfc60912bd) (w 0xb9607a82e5073a 0xb9453a86051591 0x203c17c40f581ea 0x94c33742e5910e)) (q (w 0x2f8c33743e580d6 0x8e44a389b10132 0x251a1f6c227049a 0x26e04d818507ca) (w 0x2d0c433857b0329 0x2d6c44288dd05f2 0x26c41888371072 0x114c22c89b117c6)))) (q (q (q (w 0x26e08d8a5d157a 0x1f446e835f07c5 0x15ec4358dd70d6e 0x3ebc5a1885d1b92) (w 0x26c226887d0822 0x46c52e8abd0ea6 0x1724354866680fb 0x19da04dc0f510e6)) (q (w 0x594227845916ae 0xc8c4238196832b 0x1cf41478b33124a 0x3c200419785c2) (w 0xb863488196851f 0x1a342bd873b1609 0xf8e3c087ca8647 0xaac77686850cd1))) (q (q (w 0x10b439183e3074a 0x94433b846d1f92 0x36ca1d2c00f02ca 0x251c007871b09c2) (w 0xc74582858d07cb 0x10442048d1f1876 0x26c4348804d080e 0x2acc19189f1074a)) (q (w 0xcb44b78195051e 0x2b4452e8abd0136 0x192407a887314ee 0x25ba04dc63f0c82) (w 0x251a1f6c24b07da 0xd141f9c5b90a4e 0x30fc43f847d1be2 0x19044f88b431a3e))))))) (q (q (q (q (q (q (w 0x46c52e8abd0c92 0x161482844018b42 0x160415685b9128e 0x23743c886b71566) (w 0xe12205c00f0d1a 0x55c217c2ab01da 0x3d840248d9b1002 0xb940c2850f07c6)) (q (w 0x2cc20588390012 0x10042a989370e42 0x26c40b88be30b42 0x113c229845908ae) (w 0x2b4452e8abd0bc2 0xfb404d839d0236 0x10ce07a863f10e6 0x116e4f88d1f1841))) (q (q (w 0x1dd42c0872f1609 0x221c23d834506be 0x168449b840b0e42 0xfb43a9817117c6) (w 0x102e568868d0aa6 0x15642c0835f13a9 0x21ac20589b1076a 0x1a34610841110ba)) (q (w 0x297455e875308b6 0x10cc22684e915a2 0xfb404d839d0236 0xfca1afc0f510e6) (w 0xd2e2d083450696 0x13545a487210165 0x3b42e984a90a16 0x614035804902ae)))) (q (q (q (w 0x21fc4408b1d1586 0x16841a58f2700ce 0xfb42f081e717c6 0x3a12033c00f0236) (w 0x2acc4ea82ad0e5e 0x1a441da8197023a 0x20f40fb80671362 0x19040db863f13e2)) (q (w 0x297455e87530c92 0xfb422684e915a2 0xf92033c39d0236 0x1a3439f8b050b02) (w 0xd7c18e842d00ce 0x2b441f6809b0866 0x3c07a863f10e6 0xc8c78c804c80cf))) (q (q (w 0xe940ca8ab31362 0x1f4196896f051e 0x297455e86490c82 0x1f6568863f07da) (w 0x1f2c6d9877d0a09 0xc74007842d0e36 0x1f631f807d0137 0x2ccc2c0841121c5)) (q (w 0x1a3439d8b051842 0x251a07ac44d08b6 0x6562d085b90cd6 0xf8c414842f1b35) (w 0x1d441c80090a1e 0x1adc6eb88dd00da 0x1c8405981950b02 0x10042a9868d126e))))) (q (q (q (q (w 0x11644d88be30b42 0x29742f0844f08a6 0x46c568863f07da 0x2603e8a77073a) (w 0x1c0c6108d1f11bd 0x297455e800901ea 0x2b4403383ed0ea6 0x1f453b839d0236)) (q (w 0x552004c63f0136 0x2f8c49b81710bca 0x222c348807d9362 0x26e35484710fde) (w 0x349404d845900f9 0x1bac37484df0e5e 0x2b443f7875d0552 0x1b3435484710c7e))) (q (q (w 0x2b240338a77137e 0x1d7203ec00f0012 0x3d6007809b8fde 0x251c4b780990a89) (w 0x92c26f83350682 0x1bac3748227049a 0x1b3407a82a900fa 0x11c431f8a77137e)) (q (w 0x2456480670d52 0x10b45bc875e80fb 0x220c18e873911ea 0x1aac06f845b0a3a) (w 0x18fc1a1844d0d1a 0x26600786490c82 0x34dc13f8787079d 0x2f8c3ae8f95054e)))) (q (q (q (w 0x11644d8800f02e2 0xe7408d8099089e 0x11c431f8ad10fde 0x2b2452e8abd0d52) (w 0xbb2004c07d0012 0x2603e80090496 0x1df43a38bab0021 0x2ada03ec77b0ee6)) (q (w 0x1ed436340998de2 0xb844d7814f0efa 0x27c441e8d1f063a 0x18fc191844d1842) (w 0x13ac3248641036e 0x26ba0a7c00f14b2 0x1af40a784590656 0x29645588a75159a))) (q (q (w 0x13ac32486410c7e 0x26453d414f8bc2 0x2b0c18081848133 0x21fc4408b5b163a) (w 0x19041a180df1842 0x55608d84eb0c92 0x55422c832b1355 0x18fc3788a5112ce)) (q (w 0x178427586490c82 0x1e740a780991d56 0x21cc01e829b0c12 0x2430280670012) (w 0x53e304896c8133 0xefa0aac6f10699 0x92c0a781550c0a 0x19c00488730132)))))) (q (q (q (q (q (w 0x42cc5be8db68013 0x34dc49b8da109be 0x4142033ca7717c6 0x26c47b0817105ee) (w 0x3c55e804d08ee 0x347c7b084468133 0x2acc15680990822 0xbcc12c86188133)) (q (w 0x16346b2414f857e 0x55653b89472166 0x10240cbc3250e0d 0x1340798b050822) (w 0x7de4d8869108b2 0x237444387910131 0x15ec46588a90d6e 0x2af444786590d1a))) (q (q (w 0x2f8c0fb409994ba 0x2acc1568203126e 0x14342958583131a 0x184453b8ad10ea6) (w 0x2a242fe896f0496 0x6bc49b41f78012 0x2acc156820304ff 0x7dc04c8623131a)) (q (w 0x1e9c568861114ee 0x17f44b7824b036e 0x3eba04cc0091512 0x1ce40268bdb0d32) (w 0x14bc44589b111aa 0x2af42f0867f1a6e 0x7de2958ac90b16 0x23544488bdb1769)))) (q (q (q (w 0x1a440268b271e9e 0x289a170c58b0496 0x26c45f182ed93b2 0x14ac29a81f705c2) (w 0x6dc2f081f9111e 0x92c2dd8a5d157a 0x2b2406686df14ee 0x1e9c54485fd12de)) (q (w 0x1a340b7815483ef 0x14ac1cf888f070a 0x2af40db87a70c7e 0x2a242fe896f14ba) (w 0x7e469b82ec83f3 0x11644d88be3057e 0x92c2dd80cd03ee 0x2454485fd12de))) (q (q (w 0x1a9a0fbcad10132 0x21c30f80690ae6 0x4e40b984e302de 0xab42548d81137a) (w 0x2f6c6a48891176a 0x237446a8ab3110e 0x1a0c35b81550f22 0x162c0fb85110c46)) (q (w 0x1aa431f85e114ee 0x17f44b7824b157a 0x26456480091512 0x17b45c0406995a2) (w 0x26f41bd863b0346 0xaa437584df09c6 0x26fc0d086cd01ea 0x2b243088a7700d2))))) (q (q (q (q (w 0x18fc54485bb0132 0x1a600486a908e2 0x17ec004840f1519 0x18e4586400980d2) (w 0x34543ba877d0ea2 0x16a417981af08e2 0x1a8435181550e42 0x26c4122867f1a6e)) (q (w 0x2b442f08ed90bde 0x9d43de40699322 0x26600782f30482 0x312c2b6871b0ee9) (w 0x17bc4d88a2709ce 0x10ec3e540f59322 0x18ec1c8879f026e 0x21b4155805b0e36))) (q (q (w 0x43404c80f5027e 0x11c451381710d52 0x2b442f789b10b76 0x137482840999322) (w 0x26604c82ad01eb 0x26c42fe806902e2 0x3c4c88ad10bde 0x3c40df40698bf2)) (q (w 0x35240bf81051036 0x221c41c884305ca 0x375c46e807100f2 0x44c47482450d6e) (w 0x433a082c58b0826 0x222444084c517b6 0x19fc6e580df144e 0x17e453b858b020a)))) (q (q (q (w 0x297455e85e11db2 0x26c454485bb048a 0x1a45648ad10bde 0xf22034ca891322) (w 0x1e147e48d9b059e 0x1c841d68d150526 0x5c469b86a10d46 0x17f40b88099001e)) (q (w 0x2b442f789b10bf2 0x1b1204cc00f1322 0x26c46b18fc9055a 0x141456887ef0bde) (w 0x29dc4df81a10d9a 0x264435484710bf2 0x29da06fc00f1592 0x37a082c9bf0c22))) (q (q (w 0x194454480690132 0x2431f89910c9a 0xf4326813280d3 0x2432d840f0cb6) (w 0x2603485fb00d2 0x3d2034c5e11db1 0x26c406682ad02e2 0x2b4404cc00f10ea)) (q (w 0x24da06fc009159e 0x13456840f5870e 0x5bc1bd4133882a 0x34dc10c8387128e) (w 0x3d41c241378cfe 0x289c4468c3709be 0xafc2dd85e5026e 0x13da07ac2ad02e2))))))))) (q (q (q (q (q (q (q (q (w 0x3f2462087110d9a 0x33400780f5089e 0x92c09989b115a2 0x2b24544841500d2) (w 0x192c329899101be 0x1a6004863f159e 0x2a3206fc29b0f39 0x4ce32580f58bf6)) (q (w 0xc7c7b0413780d2 0x103a09cc00f089e 0x192c03481370bf6 0xbd41c683c8826f) (w 0x25f209fc00f1f92 0x260048069026e 0xdea034c38304fd 0x41c41480471982))) (q (q (w 0x1dc6ad81850206 0x20452e85e11586 0x43341a78236826f 0x23546c1847d0e8a) (w 0x26c415f81371102 0x10541258ad110ea 0x3b6453b8a5d157a 0x2a244c885410bc2)) (q (w 0x4ec3c8813282e7 0x194c32781730bf6 0x4ce31f80090c96 0x3ca0b9cf3311b9) (w 0x19642bd88a91b52 0x1bfc0cb41a3911e 0x160c5ee8b0501e6 0x65e22c850d0a6a)))) (q (q (q (w 0x1fbc37782b30eb9 0x1aa423880690d9a 0x15c426f800f1566 0x65c0d186230d4e) (w 0x79c02684110812 0x92c52e8abd0d52 0x2b4455989910b92 0x18fc0998acf0cfe)) (q (w 0x6be0048a770102 0x1f040dfc0691591 0x7de5f18a770496 0x177449a85511591) (w 0x94c05788030206 0x86637f81be83f3 0x101c10c81f902a9 0x26c45f18d3703ee))) (q (q (w 0x26441258a77035e 0x4cc567867f1566 0x6be308863f0012 0x3ce1ac858b01e5) (w 0x65c0d18623037e 0x1a4402684110812 0x297455e813315a2 0x29dc04085c90496)) (q (w 0x65e0048ab30bf2 0x12a47a190f3113d 0x26f41ac858b1b02 0x68e040824b1592) (w 0x440fb840703f1 0x68c12581551b42 0x16ec4468be30432 0x19a0dfc5f914ee))))) (q (q (q (q (w 0x1a34447852b0a6a 0x68c0df86830d56 0x2f8c446821915a2 0x17e453b81971362) (w 0x2431f8ab3035e 0x17241258a5d157a 0x26440998acf0b76 0x221c41c892e80cf)) (q (w 0x19e4c68066832f 0x2c3c4428d271591 0x334c0c28285106e 0x104c1258a770102) (w 0x19c5fc85f90226 0x19e0998acf0012 0x68e366871b07f9 0x1bfc693840703f5))) (q (q (w 0x23d444281a31592 0x20c441a8837163a 0x92c3548a770fe2 0xcec04d41af8236) (w 0x1aa423889971646 0x2acc0d7864d1322 0x4cc56780671512 0x6fe007863f0012)) (q (w 0x440c38d907b126d 0x79c0268b59080e 0x7de56884d90d52 0x16b40448f25179d) (w 0x279458a89470bea 0x46c0268459080e 0x420fcc1af09b2 0x13645f18a132206)))) (q (q (q (w 0x26c40fb81f88433 0x6be0d78ad10432 0x2cc0f0819b06f5 0x24dc39080af0316) (w 0x2ce2d68be304a6 0x1c6c509907b0021 0x6fc0d78ab28317 0x19c544864d1322)) (q (w 0x18fc0048133159e 0x3b645444067931a 0x19c0dfc5e1035f 0xe5409088d283ef) (w 0x1adc20384110812 0x162c37f85c90f82 0x25bc0fb85cb14ee 0x4cc567800900ce))) (q (q (w 0x57c39388be8243 0x1d2419b41f9801e 0x24dc09e81b309be 0xbc405f81f91a6e) (w 0x1b345f1815f1bfe 0x1cc799413d801e 0x27c40118005113e 0x26c411c81210d1e)) (q (w 0x172c0728947027a 0x1aa4238863f0206 0x4cc5678a5d157a 0x19344c8806712de) (w 0x2437f81f706b2 0x165648a770b16 0x101c46b88f503f5 0x1bfc35487c10d6e)))))) (q (q (q (q (q (w 0x1b42011cac90b16 0x220c5ad88f51f02 0x347a039c35910fe 0x1cc693847b08aa) (w 0x8e4011868f13e2 0x190452e8abd0c7e 0x162c37f83590c92 0x1ca072cacf1592)) (q (w 0x2af456880d70d1a 0x2b24324864114ba 0x3e1415a809a80e7 0x4f477684e3010a) (w 0x1cc011824d128e 0x1407289b102be 0x18fc53b86ff0b16 0x2b3c00486a908e2))) (q (q (w 0x2644033896f0266 0x3c56481f70c9a 0x2acc033896f0c0e 0x1cbc1ab89d4800b) (w 0x140c5d58879128e 0x13426182a1080e 0x1c6c7168ad10086 0x172456786cd161e)) (q (w 0x110415040238206 0x1c6c716803b0086 0x8c4d88251161e 0x181c08185c9159e) (w 0x25bc09980090c7e 0x7dc326899100ce 0x251c13180628047 0x21fc46980d70dee)))) (q (q (q (w 0x2c3c1428ad1165e 0x297455e800914ee 0x19c4b78133159e 0x7dc32689910b92) (w 0x25bc00286070046 0x164c68ab300ce 0x8e01e811b0671 0x87402982a513e1)) (q (w 0x155445a84d10aba 0xce42c583590496 0x43042fd813b0046 0x2944556800914de) (w 0x1814002803d1562 0x49c36a4023800a 0x1c6c57a877d1cd6 0x19e66482eb00a7))) (q (q (w 0x17ec09d864d1316 0x18fc55a80230fa6 0x1401e81330012 0x1e4407a4023801e) (w 0xbea039c023000a 0xa2a042c7910236 0x15fc1dc845508a2 0x19e43028a7a8137)) (q (w 0x2b34042860912e6 0x1400480730f22 0x1f4c02940858046 0x18fc3e9806680a7) (w 0x196a033ceb5001e 0x1cc2e480670f22 0x4cc0028023010a 0x2e7c34540058012))))) (q (q (q (q (w 0x8e466889c8013 0x159a033c44109c1 0x66c3068385007e 0x94c6ff81e10902) (w 0x2b411a844105d6 0x1c9c0084073801e 0x35e5cf8a54810b 0x35c49640e5913a)) (q (w 0x3d662b889c81af 0x180400284211555 0x49e22c887c8243 0x1c8c3e2877d1939) (w 0x2a02099c7d300a6 0x4ee01e87910bf6 0x2a9c09ec5f71511 0x420d9c0050242))) (q (q (w 0x1a7412b88111fce 0x4d45d141f78fb2 0x2bd4203879f03ee 0x17fc53b80811d3e) (w 0x7de3ec896f0236 0x1f640fb85ff0035 0xc2437941f78b92 0xf8c3be89df0796)) (q (w 0x11040568ce51bfe 0x5c436b8bbf1a02 0x1b7c3988023128e 0x29dc56486ff0b92) (w 0xc246b741f9801e 0x339c36a8947053a 0xf241de844f13ca 0x1ca41f1803b13c2)))) (q (q (q (w 0x25bc0b88d710882 0x1b3412b84710576 0x11ec5cf87f083f7 0x7e40fd8ab28433) (w 0x46c2e4869d04ae 0x25bc0fb84710576 0x4d422c821883f3 0x17fc0fcc1f91362)) (q (w 0x2b244b7811b06b2 0x1455381b303ee 0x2e20fdc1210c7e 0x20dc40f888502e2) (w 0x17cc6c540b9906a 0x1b341f18ff91bb6 0x308420382ad0e4e 0x2a9c31f869b05fa))) (q (q (w 0x48422c811b000a 0xa6465280d8843b 0x1b947fc837b20be 0xe1206cc2ad0d9a) (w 0x38e0718d630e9a 0x8de13480c10456 0x6740a283a705e9 0x10b46ff81e10336)) (q (w 0x8dc00880af076e 0x3c1348be313f2 0x98e09080cc846f 0x38e12b869d01c5) (w 0x674306858505e9 0x4405781e10336 0x38c05f80c1085a 0x2f8c12b816f13f2))))))) (q (q (q (q (q (q (w 0x163c05c40e3801e 0x42cc123835d113a 0x1a7412b80e3128e 0x36205cca771592) (w 0x38e49b84df11a2 0x444213800b0289 0x44605785190c1a 0xf3c169833d01cd)) (q (w 0x5ac1c78bfd084e 0x146405781110026 0x9a415689f901c6 0x1e7c5c380d88027) (w 0x2e409a89b1043a 0x7dc0fd85ff04c6 0x18fc0028aa712de 0x2272071c1210366))) (q (q (w 0x4c4a3835d0012 0x26c409a821d01c6 0x17fc53b82630172 0x18fc0fb8ac903f6) (w 0x6cc2e48005154e 0x282004c12112de 0x1c7c05e836701fa 0x2efc06e8379015a)) (q (w 0x29dc07289470b5e 0x2a9c34e82570bfe 0x10540d9896f000a 0x3c0908009159e) (w 0x10544b7811b1012 0x4840048acf0366 0x7743858ae08027 0x170431e819f0efa)))) (q (q (q (w 0x251c4fc80ad0b4e 0x340453b813f01ca 0x95c0b886cb0bfe 0x2b3c20a85c90d3a) (w 0x11642ff82188143 0xd6405089b1026a 0xaec0098ac90fd2 0x1455384710c7e)) (q (w 0x244b781b30236 0x21c1c240138242 0x2efc1028585074e 0x1a742d7800f04b2) (w 0x3d44a340a184ae 0x37653b84150236 0x1455385ff0142 0x6cc0048acf0026))) (q (q (w 0x3ba050c12112de 0x248427a87d10aae 0x260420a8f37112e 0x113c18b87750e5e) (w 0xe3c0cd8d9b03c2 0xd40358385098a 0x16141d380ad1bb2 0x2af40b88bbf055a)) (q (w 0x33c53b869d14ba 0x2840b782f30b5e 0x2a9c12b85ff01ba 0x2b3c3a9863f000a) (w 0x4844b781b30012 0x46c404800f0026 0x2b3c0d9841512de 0x772050c1210012))))) (q (q (q (q (w 0x2b4149877d13be 0x2efc2e0863d033e 0x29dc474894713f2 0x1a7412b85ff0d96) (w 0x17240028aa70c7e 0x10544b781b30236 0x1fa45648013159e 0x11c409080090142)) (q (w 0x4d40934013801e 0x2b3c20a80131362 0x4844b781b30012 0x5fc1aa81848013) (w 0x21fc418847708fa 0x4840048ad08027 0x140908aa70c06 0x28607d89b08013))) (q (q (w 0x44c209869d15a2 0x1fc206ec99112de 0x17dc2ff8a89207e 0x44c04f8005154e) (w 0x484004899112de 0x3963ec801a81c7 0x17fc5448657159e 0x244c880e30bee)) (q (w 0x18fc0908005154e 0x170460a893681df 0xdec51382990f06 0x314c05e810d040a) (w 0x97c610844f0446 0x3fe207ac171154e 0x364366838f1b16 0x5c42ff80f5055a)))) (q (q (q (w 0x2844c88413154e 0x195c4748acf128e 0x17dc2ff8a8914ee 0x25bc089809f0826) (w 0x2a9c00480dd1322 0x4840778ac9000a 0x180c0908ad101c6 0x160028121154e)) (q (w 0x2651a864b1481 0x3324175805310e5 0x28d4518864d12fe 0x4b2029c00f0c7e) (w 0x18fc86f80530266 0x28c2029c5fb000a 0x17ec0298b2d0012 0x1c6c03e4009800a))) (q (q (w 0x8cc49a405395ea 0x17c42bb407d8d22 0xcd42db86a30446 0x125c4cf80110666) (w 0x9543e684690e4e 0x3c21c80d10eba 0x24a438886b28143 0xf744578eb11dea)) (q (w 0x1224050800f0fae 0x181486087d70c7e 0x31c46ae40dd807a 0x1d741ee84650f92) (w 0x1f5c4c780e38872 0x18fc07140ef801e 0x25d207ac00f0fae 0x3bc07a895d00fa)))))) (q (q (q (q (q (w 0x193408d860501ba 0x17ec255863f081e 0x1e72004c0050012 0x12ac3eb80090562) (w 0x1f5c0714009800a 0x19344a680dd801e 0x12ac31f800912c2 0x2621080050bf6)) (q (w 0x119c0b882550929 0x192c54040e3801e 0x3be01e8791156a 0x108207ac41d0ed1) (w 0x2600485fb01de 0x17ec31f80dd0cb5 0x2a3206ec0051486 0x3742fd80ef9d32))) (q (q (w 0x260048aab0012 0x2acc26f82b3211d 0x1d7439389370f22 0x10e47d486e301a2) (w 0x14007863f147e 0xf0425f8df881a3 0x1e7c2609093035a 0x1c6c4868af51e6a)) (q (w 0x16ec002863f04c2 0x289c4d840dd801e 0x24d403e84c50cfe 0x2f2c06e8ac91952) (w 0x614418883516b6 0x28fc3088a770102 0x8fc08985bb000a 0x25bc55380d11322)))) (q (q (q (w 0x2f2c2ca40d18012 0x1a3441a88d5111e 0x24d40c281370d06 0x172452e8abd0c7e) (w 0x37603e86ff0102 0x24c402c83191b65 0x29c1f18eb3017a 0x37412489470dae)) (q (w 0x26c42338255057e 0x2b243d3863f00fa 0x1451f8439036e 0x16600785f914ee) (w 0x111431d886d06f5 0x2c9c4d88be3057e 0x12a452d8bcb11ae 0x1640818d811982))) (q (q (w 0x1bfc04085bb0c7e 0x2b242fc8a770b16 0x34486f896f154e 0x12e202cc009000a) (w 0x20d451388891796 0x6144d8867f1b96 0x1bfc2c5807d126a 0x2af43088a770102)) (q (w 0x3762dd85c914ba 0x25bc4c88113047e 0x2b2402c89910ca2 0x2a9c00280d121be) (w 0x11a424b40598012 0xab45fe40d184aa 0x34dc21f40d981b2 0x9240aa40fb9616))))) (q (q (q (q (w 0x2bd43cf805281fb 0x3c86f8c990522 0x446163865c80a7 0x36616380d90199) (w 0x1451f863f00a6 0x24568800900b2 0x1406c8a3e80a7 0x2b407d40598012)) (q (w 0x265c2ba874a81b3 0x88c31087911566 0x26c412a846702e2 0x19344c8867f0d22) (w 0x2a9c0298a3f1512 0x1c62090c009000a 0xb0461487630e6e 0x23d46568287057a))) (q (q (w 0x375c46e88d7101e 0x24da093c11b0d6e 0x119c0b88d37203e 0x3cba096c26717c6) (w 0x1ed425783d30112 0xdd45a985710aea 0x1d2c3a483fd190e 0x265c3668b230332)) (q (w 0x20c458e87911566 0x330c09689b11ab2 0x1cd409385790afe 0x297455e893514ee) (w 0x251c13384390f4e 0x3c564811b189e 0x4b439a86208113 0x251c04482331362)))) (q (q (q (w 0x2b24544811b189e 0x1640908aa712de 0x19040028a3f0c7e 0x2a2432689910c92) (w 0x9840048aa700a6 0x19344c884390c7e 0x28fc55380531512 0x2456880050012)) (q (w 0x2034499821e80a7 0x1b9430d40598336 0x2acc1568bfd0d9a 0x28fc31f82c70f22) (w 0x26443258a89000a 0x162044cacf0ca6 0x166007825502d2 0x16ec3c8862d1565))) (q (q (w 0x19fc34889b100b2 0x192c54486531322 0x28fc5538053159e 0x48631f80050012) (w 0x34406181cb0435 0x1bbc6c0874f1d72 0xadc27186a3088a 0x1e44559888d0d9a)) (q (w 0x9542dd863f0c36 0x2a243298991057e 0x1451f84670c96 0x37346c040c382e2) (w 0x40c04086ff0b16 0x8cc30880dd14ee 0x18fc09080c31362 0x2b3c3258a890c9e)))))))) (q (q (q (q (q (w 0x14c3f380891592 0x2260048aa712de 0xdf2061c25504f9 0x1dd2068c2ab00b6) (w 0xab425d872d011a 0x218c15386cf1c8a 0xe3c5fe846f1b02 0x16ec068837b0256)) (q (w 0x23628082c70522 0xf7c16b82931c8d 0x34600782c70556 0x1b3c2b885650ee9) (w 0x3604431893701bb 0x4ac1c7846f1c8a 0x17d45ac80d106f6 0x18442808bcf011a))) (q (q (w 0x23614880c30b76 0x29dc4a390b313b9 0x18fc0468a8881a3 0x194c4c88005147e) (w 0x2365538acf0c96 0x119c446886d0a11 0x18442808385144e 0x26c402c82550b76)) (q (w 0x28fc31f867f0d22 0x26443258a89000a 0x1a8444641218ca6 0x289a093c5bb00d2) (w 0x2bc1d94155a18a 0x5a600782550b52 0x34dc0b480fd128d 0x2acc37c846702aa)))) (q (q (q (w 0x29dc12a85bb024e 0x3f62808d630c22 0x4ac02c84451b01 0x48428080fd06f6) (w 0x194c4c88089011a 0x14c567864b1512 0x2a9c0028a3f12de 0x388207ec0090c7e)) (q (w 0x3445f082670702 0x138c02d8ab30df2 0x131453b808100c2 0x1b3c6258e8280b7) (w 0x218c6e880690c76 0x11bc0808e451b02 0x16c1bd812b071e 0x18442808bcf0bea))) (q (q (w 0x28fc31f800f0b76 0x2a243298991000a 0x22404681210c96 0x25bc07e89b10466) (w 0x240298acf154e 0x2acc36686e480b7 0x37431d40618f22 0x39146c088631ba2)) (q (w 0x4ac1c7846f0202 0x14045e7806106f6 0x18fc02d800f0b76 0x194c4c88005147e) (w 0x2b3c044864b1512 0x2b440048aa700a6 0x195c09e40098012 0x28fc01c8acf1322))))) (q (q (q (w 0x3ae2029c009000a 0xdc437482d709be 0x1e4455986cd055a 0x28fc56882c70532) (w 0xab41f0405b800a 0x2f3c3c88ab30d9a 0x28fc56882c700b6 0x3ae41ea405b800a)) (q (w 0x2ff437484df070a 0x1b3415683710dca 0x3140a2906c80c3 0x33ec2af4069886a) (w 0x2d0a044c6930aba 0x20c41438b5b143a 0x20408d8e231b26 0x29cc5e582ca811b))) (q (w 0x34639c8636818b 0x32442d832715f5 0x3443b0891d11f6 0x245c4388403143a) (w 0xd6c2c78089018a 0x297455e894715e2 0x20432a86470236 0x898dfe))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,968339896823980085),(3,11073994836),(4,8265109702512701317173),(6,614076595801589187452196003871),(7,163),(8,14631420108),(9,566248636051998242322247214104268205400084),(10,472950223541132554774550478888),(11,633901773564549396049872617512),(12,58337681405931762861875240),(13,633901773564549400448321781800),(14,4362502177),(16,3579051189256885346329),(17,2292184663456489126837916851707921),(18,1531270604227944453),(19,1207024627612819469),(21,20771641885507840472476410611734143001),(22,991284),(23,139102583947390),(26,7932847639952155000872),(28,16980385985),(29,344404972012520439876437936699615713075241),(30,2040039),(37,1135023664799686749),(38,4685909879624235917343),(41,74961333618703816746311733),(42,7674638256168252833927),(43,104465953792135),(44,549711876295846971189100781715),(45,74962256221602286240440360),(46,1139516816717905992),(47,126455045546025),(48,1080990918591840296),(49,5132046386646207308120768803741849),(50,4685796232026425168583138523496488),(51,1139505824017817640),(52,1520400219450439652444294279821647234205933843099132297269),(57,42041703699666476780890653022158463016),(59,10330415394599735599109),(61,109959283499049),(62,314470925711887838713083011092),(66,139104127500494),(67,79723788034088),(68,56093171199627205332126821131229400237860045584609579252166664412336285270041),(69,84122438541352),(70,766327098550569943836119378045585869701912228927627272214),(71,7231862353554964619397),(72,79723788017704),(73,532378297340395715772730220597),(74,98416559464488),(75,110510113595432),(76,41210956462399477012302976552519770152),(77,1260136399559269761636000393099214843906613273),(78,2821370974413224438387016468382953083912060958),(79,9150287705672744706081),(80,42540427909025958625955812085113020573),(83,544757999522153730336105742449),(89,2821381867769565433869902056682599522818465912),(90,5131957243477439614120051053142169),(91,139103657795686),(92,12706374327609604961994763817218399500198268474527515467382809),(97,7932969243190884540456),(98,70620065061555931141512658512138018824),(99,67103020796438582157107350),(101,571993285661066193087746924678),(102,136354877923448),(104,21104030014093996422269803700605632556),(107,2398346968101550194705),(108,22655672986440319593175471943100393820926055055480),(111,17181909032),(112,15436283928),(113,9445701345774396498077),(114,76473450434699699970179112),(119,1135023662786420829),(121,38387564173814435047350303),(122,11363757328498583478292),(123,74958013042610721375117341),(124,9335115471768526487716),(125,2765585081352578100098208012949159300463362168),(127,119860593467525),(130,9150621005580275163241),(132,122416283436329225825755142),(133,4237311747681774469810101278292298413587349508),(134,126457260597391),(136,968380033428152360),(138,8855306433679067881493),(140,106114751766568),(142,152464114477142015958780081212701322723377),(145,1711436584052072501),(146,3568292112821534112499934936021202642653323305),(148,86321663205428),(150,5132063712970648111025545972686968),(152,126454441435166),(153,9335174030110163902505),(154,9150296712871999447073),(155,38458527424158211045831335391512132834218817601561),(156,1000311167864884772604549259304),(157,136903627104340),(158,1117016417075396692),(159,828758000491815062),(161,76472860080309007312625748),(163,5160821994237138445633786175395254459476342933207512573174870460239977886415057133586),(164,1711436583582441549),(167,596752993325781595628848160808),(169,869295894830612630),(170,549710364954001411232165445767),(172,5111711971772292256281481385705525),(174,87421308928086),(177,9445872506201548628125),(179,1117015317967151224),(180,596753597419666449476697071751),(185,7159948101264211158555420273057800),(186,1117016417075396680),(188,1139543210366345404),(189,3394583744670089814024),(192,986394433817002141),(195,633901773380108981305433366678),(196,8892235973166648926343),(197,76473450461713600414711965),(199,446468079780808867878734050117595882135570),(202,5030634334698423294705001426124816),(203,589390163151597349977310011418315700977670),(208,127007888285736),(209,102768029805239286377127961),(210,4685909891720541372436),(211,968376734893375635),(212,12987070831176628543513),(213,13023815693936053395461),(215,1116958684057600024),(216,8892253987565024190600),(218,1139543211641413805),(220,138555176222816),(221,1892404),(222,1387177408263856153),(223,1117010913141620760),(230,391859900852183065),(231,76473450389646657709121681),(232,42041521148075012186112427717809135766),(233,3579091736499086163988),(236,15436333086),(237,869298642803392552),(241,2576106207839370768051042945015828),(247,16710942744),(250,29319845655362830996938769),(251,2821381867769666858300039167507025405374111797),(252,104090618399819919305824716306632211053750951250086076181299535892),(254,7933054824775393484840),(255,626470505592003451394198839446),(256,16711860310),(257,1085494518219399334),(259,8892371081157416312985),(260,33853944744784538091667500),(261,34714767393885434938667962935482419152891448508460),(262,549703714644382320567417708686),(263,20771337609743357579739415999789916185),(264,477901982886594815883943747725),(265,314474553079813667132507963450),(267,4462645154196358469107155039518856),(272,4320660857819920334203549620772977),(274,1531277205459083284),(277,4868347824397788202099940894433415),(278,15436791894),(282,97318390079528),(283,12706374327609513618145153725793244009481118845899930958471208),(288,132503030833192),(289,12987016787981905403921),(300,8892299031258013606033),(304,9335137989766125912128),(310,1753174),(311,2039961),(315,129755525840936),(316,95118829854760),(317,77380144799411770893017245),(320,106114751782952),(321,532362579718343231258516242448),(326,1315075283132653572),(327,8892371093251775733800),(328,132504104607784),(329,11611185192),(330,940933566386292390880713711624),(331,11073388584),(333,16711622696),(335,11074052148),(336,774709854475821097),(339,11745419304),(341,11208286248),(342,15503515688),(343,64987585124560023898038325),(344,136902151184424),(348,1035923583015108649),(349,9150449853403419287593),(351,117108659953811),(355,12953526312),(360,127008022667304),(362,6789194543930004275240),(363,828759099600830504),(364,8855301943827497320489),(365,828753601908244520),(366,828759099600601128),(367,828759099466383400),(369,8892366584155462828206),(370,15975173130948329078804),(371,3122269042073628697510251163484095463016357913),(372,38085074311363110877102110),(375,77380144799411771899355281),(377,132503030603816),(378,102266259734690),(380,96725429056282854917668884),(382,9150598493086072537208),(383,1393961290185095814482701465898801829138128921),(386,37782510914157413711216669),(389,105016045478050),(390,517249969199440316075822910370519823327278),(392,15385147560759206092853),(393,1017921276784058409),(407,97318524297256),(408,37782068079683264107937804),(425,1071983717256577174),(432,277330607695589446404865884176),(433,12416393256),(434,12415565864),(437,7674561691126296838279),(438,1085469776657268881),(439,62642404865037224442543075635033792537),(441,8458527444099114428100972563103797),(443,72845602952094701589995560),(445,80273342496888),(447,118207633670168),(449,132506655056079),(450,9798992004),(452,1466420),(453,828752501658509364),(457,72542670448838854461759540),(459,10330505465492771381255),(461,762646328724404762629441495060),(464,968391031698727045),(465,12987070831176427577376),(467,7674624745369370665000),(468,391859901187727385),(469,10201538584),(471,1085491219013312552),(472,102767402377213166832230452),(473,36557989103176568615828316027817656455),(477,299483877805032712614996692024806098436228),(481,980482667179540403122501918786),(488,2292140091871939281655592816713753),(491,16711622708),(492,55617081735400891926749224),(495,968378385838432296),(497,1139540462862303411),(499,12885737536),(500,279803768724151291762180300820),(501,833250051756654632),(503,14362329209),(504,633901772789642016570379354272),(509,633893309312767016789217656989),(510,12544848943885073162265),(511,16107118704),(514,38387453493361539474243616),(523,828753600968720424),(524,1139542661952815261),(528,136904231084128),(529,34155733486841473699938324),(530,89464975092337560468619289),(532,851275997957562420),(533,131954348261448),(534,1139514621251829917),(536,1085487370789789860),(542,1878069767647240212),(543,36889930966756450204000665196936855672),(545,101165002293288),(546,1004420928699408543),(548,1040432680804614184),(549,1135011021691519029),(558,34155733486817281222803473),(559,1139537709519003701),(560,1071983717256445992),(561,477898356109135971996419629198),(565,15503769640),(567,118207835963539),(569,67705601845572966847881236),(570,96718677764131257546350633),(576,53198639737299335484858408),(577,7140240110045289796707033200984080),(581,16644243480),(583,3394583733124747919368),(589,9335169515514951745656),(590,136899399245848),(592,57128534180342357764096040),(593,5192893616968319584907547135623313),(595,1139543212379062356),(600,1787975236655292420),(601,136903425777748),(603,15503720512),(609,954875284611965060),(611,16644751480),(612,1085494518957334568),(613,106113744142376),(617,12027736550504854511622),(618,8043748802220925706402),(619,828749752678121524),(621,131402243891334),(622,132506654711848),(626,963883583378350214),(629,876630),(631,626470506366829754536063942801),(637,6051095052863760932889),(638,954878033323925636),(639,623994323171112632275012427829),(640,990910129816969349),(643,1349348909755331459756506900521918566605463572),(647,10330559516384881221654),(649,13577884612119143186529),(650,1639371844329447468),(653,118206560108584),(657,1008927826794635420),(664,33853944704252141176717328),(667,101166211055668),(669,136901949571124),(676,4612122919274396745760),(678,136901815214132),(679,96725429056282854917644313),(685,58491711169031809867253138237641973785),(693,17181909044),(707,1139514621251829812),(713,1961824790849314816428766324909047820846989461469761052692),(714,871608923411475771952847912968),(715,11363577191111498047513),(718,164715443085320565996407994941129705594900),(721,229253879193653),(729,864792293592432692),(730,101166815035444),(731,1080987069898621072),(732,9150490359409638965264),(734,828760197904244788),(738,15034138720),(739,106113744945204),(746,139101174267956),(747,37782510914149167978160176),(749,2031830),(753,7637744768020833730696),(755,36574175444402937182822425),(756,136901949448244),(757,101166680875060),(759,4685909879623765975069),(773,18610672720312785016853357644136726537),(774,1080944184649654312),(775,828760198508224564),(776,1745097),(777,689132665597231156),(778,296761951278108389826778061775202835111976),(783,29963459969165131072445186413860711061234400370761),(788,15385147559110341468186),(791,9445818460257039810735),(793,10268745780),(794,71946919700934206938922365670058623001),(797,8117549295362765340820),(802,12987079838376621506589),(813,954848891366023261),(815,206716306792489),(828,279805582297348167637781389332),(829,62569032400989367489888392),(830,8264825944947502260245),(836,954848893110493205),(837,11806488200064138469401),(842,2555846082063747991168796903096350),(843,299484209807783142037889015695074405810216),(850,5608481308422950846488),(856,12987079838376689000521),(861,9334921799940172955688),(864,12616892456),(865,1085494518219284520),(868,106115691200564),(873,869298643609600052),(875,76473413595251995743330449),(880,12987079838376689000465),(882,127008761372807),(886,1711473419906539573),(900,1080950232232017972),(905,1711436585461522509),(907,1639371844329504812),(914,864776896871931929),(922,1139523419156750481),(929,106114013380660),(933,1080995316638531785),(935,131957436039342),(936,131407076245678),(946,4685721949276617124904845429678230),(949,126458199531606),(973,10330505473189151449105),(976,36572699452641923228180500),(985,1080985420899664029),(988,4612122919273994256444),(989,136353804714048),(991,127005942472854),(1002,1153054009516753060),(1006,14362140758),(1016,693321382779867144933582512148),(1019,8322211925),(1020,16913186940),(1021,25994524856627063637032964),(1023,1823994134176776196),(1024,3318039),(1031,3547445),(1032,77380144799411770892738717),(1034,3318025),(1038,3350797),(1040,3547409),(1041,10330559509787811454981),(1044,25994340227052891329839108),(1045,1153060608666992819),(1046,1080990918592020681),(1051,3514649),(1052,3547417),(1055,27807507699133690547486740),(1057,3547421),(1060,3318049),(1063,3252519),(1064,12987079838376688607261),(1066,136902150701168),(1067,68725181423645),(1068,8855405535414214230068),(1069,3547433),(1071,14352044320389790793794),(1072,1783483730447679532),(1074,1819512527466643500),(1079,66196547783641049131622548),(1081,139104932995112),(1082,4686035998006323879967),(1083,9335011874131072393349),(1084,1085498366040055973),(1091,3547457),(1094,8523395679382683246727),(1095,2515281262251981731506388558430236),(1098,29319845709414272392757277),(1101,1040435979473903751),(1102,84627943648315083336130577),(1104,3318097),(1106,13909408028264029921305),(1107,1860038329325281306),(1111,1121514517668708511),(1123,15973802024),(1128,122060220711059),(1133,1878051627853062169),(1140,34154847921514998585786385),(1146,3481969),(1159,89464347903039054343880729),(1160,59543433953165718772588552),(1174,10330469437794794242065),(1179,1117012568181407864),(1185,8892402610751847833745),(1186,15436873824),(1193,12953264180),(1197,64986884076248522906828936),(1204,16711139415),(1205,2039895),(1211,16912449657),(1222,16643981415),(1225,968380035508781209),(1227,130857387614409),(1230,131956831412336),(1238,117661972095060),(1243,136903559790678),(1246,1080981019094589574),(1247,1117019159009239113),(1261,9150598491985956544632),(1268,1531292599292960788),(1270,126458065313876),(1274,4612122914324513988633),(1276,9150598490336890331256),(1282,14228070484),(1291,1265562078530674713),(1293,29319845686869884097708052),(1294,1387177408666705940),(1295,36573585040478146920652820),(1296,1878069770600488980),(1297,208919893876828),(1298,1265580221278101524),(1299,999917328870719647),(1300,14647043593583743614985),(1301,12544348973407935045657),(1302,37783101264017566357487648),(1308,15436775508),(1316,77378373745326614956474513),(1321,106389641527147772022104089),(1327,1116972980930379896),(1360,15101239417),(1361,12101573059248096878609),(1387,240188780772654411993527296020),(1389,6383316631413488566420),(1390,8194885799887723414043628885344281),(1394,8191322748760469250202),(1395,3416445),(1397,4612172460519766851664),(1398,4612172460519766851616),(1405,89464679944432381115809817),(1406,12986944727637813633041),(1407,3383679),(1410,38387453493361538668937248),(1413,869299742987010207),(1415,139104396042404),(1417,571994796929120273702052946068),(1420,3121461),(1422,3416405),(1424,633901469562022391738554089622),(1425,127008023060646),(1426,3514721),(1430,16712081601),(1432,3449173),(1436,67101249760377172994998414),(1437,66498484090646673965162650),(1441,262470492037476332793191841836),(1443,154489773064252),(1449,77380587498732848208527522),(1453,3416373),(1456,2793781),(1457,382843355278901268),(1458,84120693293128),(1464,3514709),(1466,1753209),(1469,571986635831251618766458634385),(1481,563000534983155732),(1482,563003283292266516),(1483,563003283292266521),(1484,4612100396326712680473),(1485,4612100382582011887636),(1486,1711436584387518493),(1487,2629913),(1488,169335864131637),(1491,8892344059559383679133),(1500,4612100385331395133472),(1503,67103315863271821324558481),(1511,1117010915222388856),(1513,4464440851152645595156),(1517,3449161),(1519,279805884528888644087987830792),(1521,1139531116677685405),(1523,2109568691251538281200733216997384),(1525,869298643609600157),(1528,3449129),(1529,257520848017045989605989679112),(1532,16644882552),(1536,8892402629996791210129),(1537,4612122918174146920480),(1541,27808429941757935089778696),(1542,562996686692261913),(1554,124259512541371),(1555,1531274456545533977),(1557,4464440867097980248089),(1559,12987079838376688607257),(1560,17614238560735380225243086713983975468),(1561,12987016787981905764384),(1562,11806425149670160539665),(1564,4612122919274463854624),(1571,42540427911501233245253872567243161745),(1576,3514697),(1577,8301967182756440096913),(1578,477901681466873220910678270105),(1580,2576128492272046993798201755557932),(1581,10330613570575056158737),(1583,58033088484009311853781017),(1585,14647012049144898576388),(1587,563000535318700052),(1589,9335137974922450845856),(1590,29319845686869884097691656),(1599,208923115102300),(1601,549697972062271710891632468118),(1603,869296994543485073),(1605,131955824976004),(1607,123314603042287727034376258),(1610,67101729398243836627697809),(1613,10330469431197724491796),(1615,15975348768584749072392),(1617,84632629477127711229132808),(1620,99136086609449551411879961),(1621,544751954487240799467821211788),(1622,1387155418031357977),(1625,106390084249001693230407705),(1627,154487558414356),(1628,229254349103124),(1633,14610298737421724516418),(1635,1157562001888608368),(1637,54502810489672950186440450513119158293),(1641,18135842811238431282331656),(1642,176475173322772),(1643,124257968726189),(1645,13422764104),(1650,1139548159443697837),(1653,138552827412601),(1655,67103463518287554891948182),(1670,38387564200849226951163935),(1672,954848893111279751),(1675,1139516821281816738),(1676,1589824000480419869),(1685,116561655931021),(1687,9150454357554480742416),(1689,968380035106226335),(1691,9150589481488032718968),(1692,12987079838376621940768),(1693,106115690905630),(1694,12986944727088862855199),(1695,10330559504839942021139),(1696,1139547059529613432),(1697,3579091739247865233428),(1698,13577880060690558484528),(1700,1000352270494138392211066626080),(1701,869292043318198288),(1702,954846144130785364),(1703,62871559003799854209179781),(1704,186931808477204),(1707,12987016787981436035104),(1708,983009019136208714960300400665),(1709,10330505466592283009046),(1711,12987070831176964505632),(1712,5030552625516973389041000359534712),(1713,9150553421901131186296),(1716,2271892346101135253292025345753104),(1720,1040432680536367254),(1721,9335137995815655211208),(1723,968380034703474847),(1728,990910129817288852),(1731,4612100385331193577503),(1735,1531274456545304595),(1736,990910129816895557),(1740,990910129816248341),(1747,1589788262325731336),(1748,14905446628855839596585),(1749,132506655146159),(1752,9335169515514481582200),(1753,76473265944715673285705885),(1754,1117010915222290462),(1756,77380144655278989489987729),(1761,38388006895682649101434911),(1763,10330613552982870097937),(1764,122408425186410819356295234),(1767,12987070831177568526368),(1770,76473450380641657678979229),(1790,12987016787982040137801),(1792,12986944728737324933137),(1797,4612122919271846379549),(1798,4464621025928227135520),(1801,126458199482470),(1802,38386973855492673059938324),(1803,279807698175895011507852148768),(1804,13577312602188096593959),(1809,84627943648308485461057558),(1814,15839584452),(1818,139104932995256),(1820,477902286077402023408285507729),(1823,12544222866020157857817),(1827,106115691282594),(1828,14315015698960621871108),(1830,1387155418836803613),(1835,237502900961340),(1836,9445818463005617553553),(1838,15502729255),(1850,1387144422915022873),(1854,9150593985088130187416),(1863,11806353092076257116189),(1865,2031683),(1869,1884227),(1874,32040297616812779986280454),(1877,126457260007496),(1879,2150116177182228783602249391816713),(1880,77380587377133458239512721),(1882,16912449639),(1884,131957436039345),(1889,138553901179004),(1893,206716307120201),(1896,9445872506202622533789),(1900,117106042126360),(1901,163281033789460),(1905,169880721203220),(1910,9150292209824074612856),(1912,633901773380077451713015414940),(1913,14362329191),(1916,1884281),(1918,954848886466486293),(1921,968389931314954393),(1933,10330316306611035054088),(1935,62569327476838052316414088),(1936,4612122914324849532953),(1942,89464347903039054343864345),(1947,1878047777884643353),(1948,279803768724151286813908172808),(1952,56494056015493839417948360825565659140),(1954,11806425149670295044137),(1956,89464347812963213304201221),(1957,1711436585125765173),(1971,954875284611965065),(1974,732949363142068955020605325318),(1987,14610330271413866733609),(1988,119688268305299409180672066),(1991,124807321944214),(2011,111225344855152480013901863),(2020,105014904504479),(2032,32039854985043498058162180),(2044,1080990919329956006),(2048,139104932602040),(2049,702645113209921557),(2053,562996687027806228),(2061,132504910110884),(2063,67103020796430335752716433),(2068,126456723136576),(2070,436895897461628957),(2072,15436611648),(2073,126458870620256),(2076,12987016787981905371153),(2084,9335169517714511872120),(2086,3394583751268568899604),(2088,72846303802253867834663062),(2102,41210530509533317509903960959219826808),(2103,1080973870188404841),(2109,1139540462795194525),(2112,9335174030109628235964),(2121,119861063303365),(2122,36573843402994766265679897),(2133,8523265057948509159574),(2137,9150485859658302169097),(2143,8892339564757392293904),(2144,1080990367828746281),(2148,8486204919017993150497),(2149,12986944719391476154397),(2152,15089733919008555704326),(2153,126454038781976),(2155,15435874391),(2156,15033376864),(2159,1157564208629350464),(2167,4612172460519162552345),(2174,991339)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d48368033042d 0x2efc0548c5313f2 0x18fc2f0800b0112 0x88c01c8acf0d52) (w 0x67c135817108ce 0x26c40028a3f15ca 0x1a41bd400b801e 0x88c0cd800b087e)) (q (w 0x26c4233817115ca 0x9ac02d8ac90c7e 0x240028a3f00a6 0x2e0078a8912de) (w 0x1d545738f4b01a1 0x388c046883106a2 0x1ce439b8f8918c6 0x1a637f86550c8e))) (q (q (w 0xdc0f2848d0ec9 0x3db201bc00f0066 0xa2442780899db6 0x1cdc0348f890002) (w 0x637f80810236 0x1d64034c7a90731 0x20d45ad808d91ea 0x2a637f811b1062)) (q (w 0x2494491880f0119 0x1fc40f681eb0fa2 0x13a408d80a91c46 0x2c6450e408d8dfe) (w 0xd443ab8b43061a 0x1a43ad40a98692 0x20c441a8b5b11ea 0x222034c6ff0236)))) (q (q (q (w 0x388c0a88c630512 0x3e2442780a900d2 0x6000808d0afa 0x2af404086ff0016) (w 0x1b7c564805b14ba 0x1954323896f0236 0x28fc01c8acf1512 0x17dc0ba8009000a)) (q (w 0x2456880cd0d9a 0x1bfc3c880008017 0x46c52e8abd0102 0x332000ca890c8e) (w 0x453b874b132e 0xbf42fb89b10a56 0x25bc005869b0d3a 0xe45678ac900b6))) (q (q (w 0x2b440048005147e 0x3c1638ba68003 0x28fc00480530017 0x2b9202dc001000a) (w 0x1c7c1fe4069833e 0x20c40c08b1d05ea 0x26c411787f11b56 0xbbc49b894700d2)) (q (w 0xe0c366811b04f6 0x25bc3f285f71512 0x2c741fe4089801e 0x251c11787f11062) (w 0x169438e877b0702 0x22434e82fd1362 0x2a2408d8bf90d9a 0x17fc02d80530bee))))) (q (q (q (q (w 0x28fc4b780010fca 0x180400480050c7e 0x5dc0df40018012 0x14e16880008013) (w 0x2d408c8487087d 0x57c132822b0022 0x36ca02dc00f17c6 0x1c9c05a81190502)) (q (w 0x7242404089801e 0x15a42db8b39041a 0x22469b893700b6 0x57c132843907e2) (w 0x3c776812f17c6 0x2263938d3680b7 0x2c2c140843f1b66 0x4bc02d829318aa))) (q (q (w 0x10e41f5815f0d2e 0x24326899104ca 0x1451f8aa70c7e 0x26c202dc00f0002) (w 0x24029805b001a 0x181c0028a3f159e 0x14e00085e116ca 0x4202dc0090001)) (q (w 0x1ca417a8d37018e 0x77c01d819d0e4e 0x10e431f8485031a 0x57c0028a3f04ca) (w 0x3c000860717c6 0x10fc04480f8811b 0x2260078cd70542 0x1bbc44f82a3193d)))) (q (q (q (w 0x251c75c807f1546 0x130c29f836b0a32 0xd1404484a91a56 0x28fc13284390922) (w 0x1b340af863f000a 0x138c0978ac90dfe 0x2cea044c0011dda 0x1dfc4468d37042a)) (q (w 0x3bb40448b0b19ca 0x28fc13284390c7e 0x2260078001000a 0xc4393872901f5) (w 0x18fc4ad81e50076 0x1451f82650872 0x224007800102be 0x181c5b280a1011a))) (q (q (w 0x1451f863f0bc2 0x17244c68ab30002 0x14c02d864d1322 0x2018cacf154e) (w 0x26c40028a3f001a 0xc400085e116ca 0x19340d7403180b6 0x178413084391322)) (q (w 0xc451f81770c7e 0x2a9c0028001159e 0x1432581ae800b 0x40bb85e1154e) (w 0x7ba002c0010c06 0x9bc00240318f22 0xb1c03040018002 0xee04b82de800b)))))) (q (q (q (q (q (w 0x29da029c00517f1 0xa0409f405b945a 0xb1c06181710232 0x226203817880c3) (w 0x2361e686bb0925 0x3c163817108ce 0x3c163808c812f 0x1c8c251849a811b)) (q (w 0xa440468e47036a 0x3c2dd847121be 0x126c3e184ee8153 0xb5401f80431b02) (w 0xb1c1488d17054e 0x3c0548bcf0122 0x391c1e283d8807f 0x2f3c048803f0926))) (q (q (w 0x437c16382910152 0x3bc201fc00f08e2 0x148c3a887770b52 0x119423f81b50e46) (w 0xb72021c00f1c8e 0x345c5e782a70122 0xfc0218493011a 0x11c486f809704e6)) (q (w 0x3c1638c6b0522 0x217c72481c4807f 0x1a3442185830b1a 0x382c48d8c030d06) (w 0x2b44021c41f173a 0x297455e800114ee 0x7c13c82f70076 0xe34153837b05ea)))) (q (q (q (w 0x119c69983cd071e 0xb1c14881710222 0x3dc4d8401f801e 0xfc567823f003e) (w 0x25bc4c88113154e 0x437c04b401f80a6 0xee029829108e2 0xb5c13980870069)) (q (w 0xb1c156844918d6 0x7c01d800f0522 0x2e54567401f80a6 0x25bc4c88113003e) (w 0xaac1e5401f954e 0x11bc13c8bcf070a 0x75c0e3882b0636 0x391c0da872303aa))) (q (q (w 0x437c1638c6b0926 0x14c14884710872 0x4201ac00f003e 0x31b201dc6710cc2) (w 0x29dc4a390b30b1a 0x103420e8860807f 0x2c413c831a810f 0xa9c1c78153070a)) (q (w 0xb1c1ef83cd0792 0x1cbc2308ab2811b 0x2342278b050f22 0x237441c817d0296) (w 0x2bac35b84070e22 0xb1c14886911b86 0x163403089b10466 0x29dc56889472166))))) (q (q (q (q (w 0xab45e78352811b 0x1cbc18d8ab304f2 0x391c20280ad0f22 0xb1c1488019089e) (w 0x2b4403089b10d22 0x350c5444019801e 0x1c4400c808d0c22 0x370c203869115da)) (q (w 0x1844d8823315a2 0x2ec06a408d8002 0x318c40c8087004e 0x29dc859858d18b6) (w 0x251c1198a5d157a 0x46c5448611022e 0x20e44108019011a 0x2bb420388dd0e22))) (q (q (w 0x8cc0008dc3185e 0x2b4403089b10d22 0x14c00f8035159e 0x28b200ccaa712de) (w 0x3c4757401f882a 0x286c0c2832107ea 0x3a3c2a781c308fa 0x9e12584130226)) (q (w 0x1854197842d16a5 0x2f8c0398bbf0d46 0xd600782530ce6 0x26c401a8123159d) (w 0x1fbc3ff80ed029a 0x92c52e8abd1a92 0x234c57388dd110e 0x2a9c5648a7714a6)))) (q (q (q (w 0x1e45688001147e 0xfc50d81850092 0x210c01389910496 0x23744438839101e) (w 0x29dc564858b14a6 0x2af452e8aa7147e 0x6841bd40358002 0x26c45ef82bf020a)) (q (w 0x1c40c1815100a2 0x35245684051808e 0x45c08380510ffe 0x9c4c8824b006a) (w 0x221c41c880f1086 0x2b242c58a5311ba 0x29745538a3f14ee 0x2a22013c001157a))) (q (q (w 0x234c58e8027184e 0x2b240008a7714a6 0x1ad2013caa7147e 0x23746a48d571b92) (w 0xd641b8839110a 0x20c58e88d32071 0x20040ab80031b1e 0x3d02001c049102a)) (q (w 0x352443f8b1d004a 0x61428780490006 0x385408d824b006a 0x3d02001c11b0496) (w 0x9646981ab163a 0x355c35c8d3d0135 0xc56840358496 0x9c27486111512))))))) (q (q (q (q (q (q (w 0x2af400085e11592 0x25bc00c8a3f14ba 0x432c62c4003954e 0x23742a78e8f0d6a) (w 0x20dc41c8b5b110a 0x9e209824b1062 0x1e441480f1107d 0x9c64d81850092)) (q (w 0x44c209824b0bde 0x2af400085e115a2 0x6451f899114ba 0x12653b8aa712de) (w 0x182a028cbe3029d 0x5fc0c28325029a 0x2374443883908f6 0x1a446178411080a))) (q (q (w 0x1ce125804d08b2 0xb94341868d1861 0x30e4601845708a6 0x10543d78bb91236) (w 0x1cc4d88051159e 0x297455e8001007e 0x1ce53b87530496 0x2f6c62d87fb09e9)) (q (w 0x163446e88d51072 0x1444a390b315fa 0x29dc52e85e103ce 0x2184631818280a3) (w 0x20e434583250c16 0x102420288dd110e 0x11643488c2f0822 0x142041c24b009a)))) (q (q (q (w 0x2b3a028c6731b22 0x20c4d880510132 0x1cc0818117020e 0x28fc52e8abd0002) (w 0x2b4453b8753154e 0x6400180490c42 0x4134544404992de 0x44c51f80010c22)) (q (w 0x372408e8adc80a3 0x1ae469c86e10a5a 0xbe42cb85cf0d6a 0x2d6c58e888511ba) (w 0x92c41888371072 0x372456e40738236 0x1624069888705ca 0x363c35a86b9117a))) (q (q (w 0x1b403a8829004a 0x654039850f030a 0x42f081e717c6 0x1d4c1258a5d157a) (w 0x3c84567811b09d2 0x1b670a89b0804b 0x2a2408d8ad1004a 0x28fc12580010bf2)) (q (w 0xc02480511322 0xe00c8aa712de 0x184400cc3e914ed 0x44c8823f0226) (w 0x2b240018aa712de 0x646cc8bf2804b 0x29dc37f858b0102 0xeec2a183e28093))))) (q (q (q (q (w 0x4b411080af1aee 0x29c6b180bd08c6 0x9244d8894710ee 0x19cc02482270466) (w 0x2a9c4b780010872 0x3e1a024c00f0006 0x2f6c79682950962 0x10341ca885b15ce)) (q (w 0x45c46e88d311aa 0x646198bf31806 0x1bfc2c58081157a 0x1ecc655407394ee) (w 0x3c23180db0182 0x1a840b3863a80eb 0x2efc07381030d46 0x10d41088b93017e))) (q (q (w 0x1d424b840717d6 0x26c44a3817108ce 0x1cc11382330492 0x40248acf0fce) (w 0x942e48ac90006 0x1844007896f154e 0x12646d8a88804b 0x22f405288430381)) (q (w 0x20a42e8881d01e2 0x191435c806f191e 0x208c28781851aae 0x106c024883111a6) (w 0x8fc08d845d0042 0x455e8a5d1512 0x346442840498bc2 0x2b4454480010092)))) (q (q (q (w 0x4b2024caa71592 0x1b4037c9470e6a 0x2a2408d845d0032 0x26445538ac90002) (w 0xc51f80250092 0x137c042407392de 0x26c403786208107 0x46c22e80730466)) (q (w 0x2a9c56480011512 0x28fc01280491322 0xae2037c96f0006 0x2f43a78d77132e) (w 0x118c1b4838d0182 0x5c42338497190e 0x3852039c00f04ce 0x188403989b10466))) (q (q (w 0x2b3c3f389f5080e 0x11744a38ad100de 0x2b240008a890236 0x940248991154e) (w 0x964b78003147e 0x20452986ff02e5 0xd641258a770032 0x2b2401286110033)) (q (w 0x44b78aa70006 0x1be20983d08093 0x3a4056833f05b1 0x16642bb8f1f0446) (w 0x24dc69b84d50182 0x1cd45f1800f04a6 0x143c0c2814b00d6 0x251c00c8471196e)))))) (q (q (q (q (q (w 0x1bc4c8811b08ba 0xc0008ac90496 0x1245448f21159e 0x66553802512de) (w 0x221c41c880f0b25 0x644d8803511ba 0x940248a890236 0x297455e80011592)) (q (w 0x660018aa712de 0x28fc12e8171188d 0x30bc01390df1362 0x10f446e8ad1159e) (w 0x61433f88311072 0x29dc01f808115ae 0xc52e8abd0002 0x44c553823f0032))) (q (q (w 0x2644308800f12de 0x2b4411981e2804b 0x9e0078dd51362 0x3d43d583a30411) (w 0x20e45ad8ae711ba 0x614341868d1062 0x36e201ac08115ae 0x19c40b4403f88ce)) (q (w 0xe841bd81551a6e 0xafc12c817108ce 0x1264a382550b76 0x2b4401a806f8492) (w 0x9c567875314ba 0xc00c802514ee 0x1ce000896f154e 0x26c4119803515a1)))) (q (q (q (w 0x29dc0138acf00e6 0x2a9c4b78a5d0002 0x9400c87530006 0x2b42013ca3f0c22) (w 0x237435c857b024a 0x61441b8839110a 0x453b808115ae 0x18441258a5d157a)) (q (w 0xc553896f004e 0x88c2b785f4804f 0x21bc3388d370022 0x300c46a8407026e) (w 0x29dc2dd80010d72 0xd60b882bf03ce 0x119c01a858d0091 0x2b3c12a8a770206))) (q (q (w 0x1bc0078a3f1baa 0x10e41304035947e 0x134c27a40498ce6 0x1c5c28685830f22) (w 0x434447188930a2a 0x2f6c6ad815118c6 0x237446a841d1072 0x1a446178dc315da)) (q (w 0x2b441198081022e 0xd44d88049159e 0x297400085e114ee 0x30ba01aca3f0ea6) (w 0xd2024c2331b4e 0x49201acaa70c22 0x235435a86b90d62 0x2b4415f81371102))))) (q (q (q (q (w 0x297455e80010ce6 0x1be0f38a770496 0x246c2bd88870249 0x10543d78c031872) (w 0x40378acf15a2 0x29dc1258a5d157a 0x23740a8819680df 0x2b441258c2f0092)) (q (w 0x29dc040806f1362 0x17e452e8abd0002 0x940138107006a 0x640018aa712de) (w 0x9e65b87f0804b 0x12611f80358236 0x402480890041 0x2a9c42b8acf147e))) (q (q (w 0x94544800312de 0x11c4028406f8032 0xc000804900de 0x25bc0128a89154e) (w 0x14601286208093 0x1be233817103fd 0x34e4296868d0411 0x173c3d58dcf0d72)) (q (w 0x20e458e8ae711ba 0x353c06c40739062 0x16b41c081b101d6 0x6140a5894700d6) (w 0x95408d850f1b8e 0x29740008073001e 0x1074568811b0ea6 0xc843e8407393ea)))) (q (q (q (w 0x250c162872f06c2 0xa8c03582850542 0x34dc6bb81b12036 0x2484572838f0cfe) (w 0x2af400088db10a6 0x353c568875312de 0xe046b0819b04aa 0x9244a385ad147e)) (q (w 0x27d4206841d00e6 0x64001806f159e 0x25bc0128a89154e 0x14451f80491322) (w 0x30bc46d88d280a3 0x402889b115a2 0x25bc0128a89154e 0xd6125803480a3))) (q (q (w 0x1ae12c8db10165 0x1be06b8947039e 0x1ce08d80011971 0x20c46e3806b128d) (w 0x401a806f080e 0x1cc08d8f21159e 0x1441258ad100da 0x2a2408d80491322)) (q (w 0x25bc0008019004a 0x17dc001c003154e 0x251c8598f1a8033 0xd60298a3e804b) (w 0xf3a024c001142d 0x434513878700be 0x88c0aa80ca80a3 0x163c4888cd680a7)))))))) (q (q (q (q (q (q (q (w 0x88c1998d2f1906 0x1b34572819d08ce 0x3514062405f801e 0x163c2e888b911ea) (w 0x3aa035c6ff06b6 0x27e44ed837b006e 0x314c5df80ad017a 0x17c24b806b128e)) (q (w 0x66c0cf80510d9a 0x1a742338ae50446 0x3c1358a770dfe 0x1eac4538212806f) (w 0x2dc457f89190fa2 0x7ac0f485d11166 0x52c01b89b103da 0x297402487f11c46))) (q (q (w 0x215c4c88ac90102 0x29dc5c9840d080e 0x2a24000896f0236 0xc01c8acf0032) (w 0xd651f803515a2 0x2c2a01bc00f05e9 0x3c2164049801e 0x1ae007842880bf)) (q (w 0x2faa036c00f0da5 0x3c2c3406f801e 0x2160078a4880e7 0x36ca043c00f1c71) (w 0x3c7234089801e 0x2460078fc8811b 0x414204bc00f1d61 0x3c64a4099801e)))) (q (q (q (w 0x29600790aa8137 0x1b22054c00f177d 0x3c18540b1801e 0x2d6007836c8167) (w 0x2c8205dc00f0419 0x3c2e340bd801e 0x1960078064817f 0x2162061c00f0995)) (q (w 0x3c1fd40c7801e 0x5600780148193 0x1282065c00f03b5 0x3c1d940d1801e) (w 0x34e42b8a88801f 0xd601a85ff0005 0x15407384db1801 0x23418a831700ab))) (q (q (w 0x9c4042849908ce 0xb7a042c7e50b5e 0x1c7c18786dd1ece 0x302c0a580bd06ee) (w 0xb1c14887e5075e 0x400c8a890016 0x8ec85980390226 0xa441638085128e)) (q (w 0x28fc01a800b1322 0xc2ff896f0006 0x4418787d48017 0x112c1fc8631006e) (w 0xfc3658c53043e 0x16bc1c0869d08ce 0x89c11489471362 0x388c3f8879b0296))))) (q (q (q (q (w 0x40db8cb91062 0x28fc01a87e50072 0x64544811b0006 0xfe005896f14ee) (w 0x88c49b838300a1 0x119c0b880691022 0x2c01a87e50d3a 0x28fc01f899104d6)) (q (w 0x32dc012400b8006 0x2a2408d8001019e 0x2c4d8896f0032 0x1461c180cc804b) (w 0x9ac38e80af00a9 0x276a02ac3810b5e 0x15417e82ef00a2 0xd43f28025128e))) (q (q (w 0xfc4c88003147e 0xc2ff8ad10016 0xe645b081088017 0x2b4465c887f1a92) (w 0x32e4418818500e2 0x2af400085f71512 0x2b2453b800314ba 0x104c4b78113013e)) (q (w 0xa012c00b1322 0x1a740544035827a 0x4c4a389b100ce 0x2af40008cb911d2) (w 0x46c005800314ba 0x8c4a3401392de 0x2acc4df82370e62 0x29dc4b7869d0172)))) (q (q (q (w 0x172400180250cda 0x3352011cac90016 0x1ffc4268d49051a 0x61469f807100f2) (w 0x26c465b84110236 0x2af400080130046 0x46c564800b14ba 0x29dc012803512de)) (q (w 0xd45688023026a 0x2e6454440138016 0x9656780238032 0x25bc00580010026) (w 0x1dec17989468027 0x4124418859b113a 0x17dc544801b1e6e 0x2c00187d90e36))) (q (q (w 0x940098a7712de 0x2644209896f0002 0x17dc072401b8016 0xc00080250cda) (w 0x6c009896f0016 0x640138a888027 0x44c8809f0226 0x664b780130016)) (q (w 0xd4568811b03f1 0xc00c866d12de 0x4c0058ac906b2 0x17dc0fb8a888027) (w 0x2c001866d0026 0x401140138032 0x4c567800b12de 0x6ba001c0030bfe)))))) (q (q (q (q (q (w 0x2e2f0800302ee 0x14c66b85471a6d 0x10dc6728b7b0922 0x119c7c780a50566) (w 0x264c0668d330f02 0x26c412d84671e06 0xc006816507b6 0x28fc568800b14ee)) (q (w 0xc0bb8ed88017 0x264406980138bc2 0x181c005c00b159e 0x346454440198006) (w 0x42f08ed90d72 0xa00dc00302ee 0x6a011cbf905a2 0x9145648a770b16))) (q (q (w 0x6655380191322 0x6600c86070005 0x6400dc6030005 0x1ac443f81248033) (w 0x346465c88950d6a 0x10a012c11f048a 0xcc45cd83030052 0xc1b1828e804f)) (q (w 0x2200ccbf90032 0x29740008ad1004a 0x26440058a77157a 0x6c0018019154e) (w 0x272004c0030c0e 0x79c21c8087031a 0x34dc67789368017 0x6e38d907a8033)))) (q (q (q (w 0x2c02986751a6d 0xe34175843503a2 0x34cc6b88f030fce 0x2fe41ed80e308ce) (w 0xc0048a3f04ca 0x960068a3e8017 0x944d8815f0015 0x29dc00185fd1512)) (q (w 0x17d40b1809a8017 0x61c20c84df0d46 0x1cbc06240258dae 0x93457e8e1711ae) (w 0xd6437f858b00fe 0x243f780248053 0x1b34014894708e2 0x45fc8aa71592))) (q (q (w 0x51a01ac00302be 0x221c42d8b3117b6 0x1ee448d89150d1a 0x319c0878ad10f5e) (w 0x297401a8acf082a 0x1bfc2c58009157a 0xa44a385fd1512 0x2a9c56480030d9a)) (q (w 0x2b42014c00117f2 0x2a9c01489b101e6 0x8c53b800b1592 0x660af80188017) (w 0x1b341038dab00dd 0x2c0048bf90006 0x2c0318bf88053 0xc00485fd04a2))))) (q (q (q (q (w 0x63c16184f4806b 0x1dec26284a90af2 0x1c7c56d85f50dba 0x26c31185c1033e) (w 0xd1455e8d37126e 0xfc38e8e58807f 0x2e84047403f868a 0x69c0ac8a5f0a8e)) (q (w 0x2bc3bd80b506f2 0x113c00c871d0b52 0x246c407803f0bae 0x9443d786b10fd6) (w 0x225c1c1810f02be 0x251c372831111a6 0x319c081841503ea 0x2a240008aa7147e))) (q (q (w 0x2b3c00180090bfa 0xd45688bf90d9a 0x2c0118a770052 0x2a2400680028033) (w 0x644d88a3f0026 0x13f443c400d94ee 0x36ac716808901fe 0x2c3c38d801b0dce)) (q (w 0x2b3c203872f1ae6 0x116443a804d080a 0x2b4436682390d22 0x2400080130706) (w 0x26c40058aa717f2 0xc301800d0032 0x4002001c0030c0e 0x2601e90310562)))) (q (q (q (w 0x257c4c184130041 0x3609d80028017 0x4e08d824b0845 0xf47558019893a) (w 0xf4000800d133a 0x1804210400d8006 0x2a32006c003001a 0x2aac5668a7b0026)) (q (w 0x4004800d12e6 0x2600186010bf6 0x43244c583051569 0xc01e858b0f22) (w 0x36001803d1d56 0x2b2c11f841f004d 0x296455c842b131e 0x1a24006896d147a))) (q (q (w 0xc01e85fb13da 0x46c211400d8002 0x8cc03089aa8037 0x1e4401e8a370036) (w 0xf42fd89ed21a6 0x344ce803d1d56 0x36001803d0002 0x29a4545824b003d)) (q (w 0x2e6453c401f92c2 0x13fc00f801912be 0xc2fd8001001a 0x1c45f3400d8012) (w 0x40ca00cc4cd02a2 0xc300803d001a 0x7e11f8304801b 0x89c11982490505))))))) (q (q (q (q (q (q (w 0x3c8400f89950036 0x29ec5468ad30b16 0x344b98aab159a 0x18042fd80010012) (w 0xf7404b40098006 0x1c944ba89290fae 0x1b52006c23f00fa 0x2b4768867b1ece)) (q (w 0x2ec24b80490e52 0x106433a86a30182 0x25043eb84390142 0x17ec01e8a371356) (w 0xf74071401b8c02 0x1e4400d401f8fae 0x117403e8013001a 0x46c0408f39044e))) (q (q (w 0x21a006c5fb0966 0x6e45783dd071a 0x25045c9840708ce 0xf451b8ab51356) (w 0x117400687910236 0x12cc08d801300fa 0x3aac01e90d30bf6 0x2e7c092400d807a)) (q (w 0xf4006899c8027 0x3601e86012066 0x27d42038d3b0035 0x265400f8ad3136a) (w 0x252c119823f136a 0x32dc5218dc7030a 0x2a3408d80810cf2 0x2adc5558acd14f6)))) (q (q (q (w 0x4004800d12e6 0xc30085fb007a 0x2ac43c88acc8013 0x6e62f8a8c801b) (w 0x7e08d823d091d 0x2600486090005 0x865698f211519 0x22011cb990371)) (q (w 0xa004c0030c0a 0x17fc55540278c0a 0x1b741718f668053 0x90438f829305be) (w 0x2cb4004403585d6 0x73c840403f8006 0xf401f90308087 0x38d455a403f8006))) (q (q (w 0xf4540829b1e42 0x160c6e481388093 0xa6c6018c3902e2 0x21d45dc8a47134a) (w 0x3ad479084150036 0x1784275804910e6 0x6e12585fb08e2 0x29a4790887314f1)) (q (w 0xe6a00dc5fb0036 0x29fc33e86011dc6 0x38430085fb0036 0x4c0c2401b807a) (w 0x15ec040824b15ae 0x2a0408d801398da 0x126040824b14a2 0x4e040824b0025))))) (q (q (q (q (w 0x3bf44d280431275 0x168c52340438236 0x10c0c280131062 0x204125804d03ea) (w 0x2a32009d081080e 0x204125801302f6 0x17842fd84eb0036 0x843c880488027)) (q (w 0xf42f084eb0026 0x24e2009c5fb0036 0x13406b89a3039e 0x46c53c9081080e) (w 0x29ec534800b1e42 0x2e2fd801b0026 0x1d1c44e90bf0ee1 0x198c65c80111062))) (q (q (w 0x1c6c099805f0cea 0x7c4c487d32102 0x180453f8a6d0102 0x2c53f867d0046) (w 0x38400d86010bf6 0x240018001007a 0xc3048027007e 0xbac3a480648003)) (q (w 0x1b341568ff90dd2 0x2600084c68007 0x2e329823f00b5 0x4e3f2862f0191) (w 0x4c3bd871f0119 0x6f2009c5af0fca 0x6e0c2883116b6 0x105a00fc2ad0131)))) (q (q (q (w 0xd8c15683cb012a 0x11425e85b08043 0xe9c05582790bc6 0x25ac1004023846a) (w 0x6a000c0090002 0x2611f81130102 0x2a0200dc26f12d9 0x1a042a440278752)) (q (w 0xe0028002807f 0x2ada002c78b0001 0x10e27480050006 0x2a740fe85010c3d) (w 0x241c6288ad308be 0x18fc274906f0f32 0x4706867f132a 0x26f40114045959a))) (q (q (w 0x94c054860d070a 0x252c2dd888d057e 0x3bc61a8a9d136a 0x1e9c20a878f0056) (w 0x38344ca867f008a 0x290c12585e71cea 0x2424443880f0086 0x2b3455b8ac50f32)) (q (w 0x4274800520de 0x92011c0010f1a 0x8c86c402582e2 0x8e00083ab0002) (w 0xe62015ce7d144d 0x1d424b84071996 0x19fc6fe863f055e 0x13a43cb81710056)))))) (q (q (q (q (q (w 0x2c94484880f0e02 0x314465484c50b16 0x89c000865f120e 0x1574447404388ce) (w 0x165408d81130c4a 0x1c045e98e0d1866 0x20459284e900f6 0x197c4838c511952)) (q (w 0x24c54640458002 0x150c00740498002 0x4444d80af07c6 0x2f8c3518673014e) (w 0x252c01580490872 0x2a744ca8d3b136a 0x89c11f82330492 0x1e5c56980450f1e))) (q (q (w 0x32a4262870109d2 0x432f890718a2 0x10c4a5400f956e 0xac33f86b71c02) (w 0x162c59284e90f2e 0x241c6288ca9098a 0x2dd400080230cbe 0xdbc3f38995136a)) (q (w 0x290c00787a70012 0x144c03d8797000a 0x13a432f890511ea 0x2600080230e02) (w 0xb24260839506e5 0x20a40238397070a 0x1ec38085e10b76 0x203c42d88ff09d2)))) (q (q (q (w 0x242441c80770102 0x45e981070cbe 0xae0028acc801f 0xd641ff40098012) (w 0x2424004824b0c6a 0x401187010cbe 0x40898a1e8013 0x43c680088047)) (q (w 0x41d5800121b2 0x1b6a021c5f70013 0x12a44da86cd0dae 0x141c4ca894b050a) (w 0x393444e8cad0ba6 0x2a3401c84b70236 0x243c58ef915a6 0x242440788390df6))) (q (q (w 0x476588ff163a 0xe452140458086 0x24000878b15a6 0x26940a1893a808f) (w 0x20c1fe404d930a 0x23fc58e86cd08d6 0x2a344ca89b517c6 0x8c43c58ef915a6)) (q (w 0x10c0228047047a 0x1e5c74980011d96 0x1160008b750002 0x11e004803907cd) (w 0x1c4420384a901f1 0xc9c3ad8f450ba6 0x13c6a88ea50652 0x13408d8e230b2e))))) (q (q (q (q (w 0x2c744078839110e 0x241447a84eb11fe 0x10941438285121e 0x91c118823d10b6) (w 0x242437d83590c6a 0x3392026c0011d96 0x35c41e584410f02 0x1304589805e809f)) (q (w 0x5b40ae80a7137a 0x261c4d3893d009e 0x2dc02686650bee 0xa8c11e8231048e) (w 0xd6415d890f0c6a 0x1bec3cb804708e2 0x13ac022890910b6 0x25dc00080091d96))) (q (q (w 0x2a8400040458002 0x229400183e6808f 0x13a40028ab7151a 0x3b2c0048045008e) (w 0x17dc50240038002 0x11e0008bd30236 0xba44248475049d 0xd6c105404d90ca)) (q (w 0x3edc57d404d809a 0x17443d4804d0692 0x216c44386fb0732 0x23d447f8ae7163a) (w 0x215c274807b120a 0x203c08d8a1d01ea 0x1360008ecb1212 0x21847528f4918c5)))) (q (q (q (w 0x318c1e1404f82a2 0x109457d82891c32 0x7a4314804f0692 0x3d450e804d03da) (w 0x2a34651811b0e26 0x1aa40238043000a 0x216c41c86fb0012 0x23fc5738909101e)) (q (w 0x114765890511ea 0x204274800100f6 0x43f40008b750006 0x1e3c000878d0002) (w 0x25ca001c02b0002 0xe0018009800a 0x453f81fd14f9 0x2aac0498a9c8057))) (q (q (w 0x5a021c001151a 0x2b4c10187d90bee 0x2aaa00bc2ad153a 0x129c2e4802f03fa) (w 0x5c00084e915a6 0xc3c584e9156e 0x5e000878f0002 0x12a41648e5d1855)) (q (w 0x1c6c5878e2d050a 0x242442d80810e02 0x2b4c55b80030cbe 0x5e0008017000a) (w 0x111444680590709 0x1b3401d85010626 0x7a017c5bb0706 0xee26e81a102ba))))))))) (q (q (q (q (q (q (q (w 0x11652186c31539 0x1244ca802f1369 0x290c274802306de 0x1c0454e8a65158a) (w 0xbe00080450cbe 0x265413d80690021 0x17dc546838310ae 0x1f9400280170d3a)) (q (w 0x44c3d040118006 0x352c00940478002 0x46c5e9822f1296 0x11c4ca85f7151a) (w 0xbc5558011136a 0x1d4c5218a9d008a 0x1455b80170006 0xec01540118002))) (q (q (w 0x2aac55b84e91e42 0x7c14984fa8027 0x2a742fb8171151a 0x424a009cab70026) (w 0x137436c8037184a 0x13241c18a8d000e 0x13c45b1401f8d9a 0x46c27d828519a6)) (q (w 0x299456282ff003e 0x4c4da8231153a 0x10540008ab70ea6 0xafc7c7800e8027) (w 0x42544ca8d5b089e 0x10c55580230496 0x20e4380841509d2 0x197c48489b502e2)))) (q (q (q (w 0x2294546400f8002 0x4c32f800f0bee 0x1e5c15d8a9d0002 0x44001801308e2) (w 0x3e0008005002e 0x1bb4007823105cd 0x242447f883915ce 0x1054009807b0cbe)) (q (w 0xc274801108e2 0x1e3c00280170002 0xeac000878d0002 0x2c8c53d40038002) (w 0x3e55b82ad153a 0x4656980391555 0x3e0018005001d 0x3a009c0051539))) (q (q (w 0x2007c0010f1e 0x117c00940179df2 0x20b4351901e8027 0xe0c0c5401f84ba) (w 0x252c0b8801e8047 0x156c6e389b51a76 0x2c942fc8a8d0236 0x1e6448489071072)) (q (w 0x4402e87530dfa 0x29ec53284eb1486 0x2b32008c0010bc2 0x241c3cc86fd0346) (w 0x44188837163a 0x1fbc01289b4803f 0x11c43cb87530b3a 0x46c00f892d1296))))) (q (q (q (q (w 0x299481689950d52 0x9600085e109d6 0x2b343df805f0045 0x52c8168995004a) (w 0x46c00f824b02fe 0x2adc53d85f9151a 0x4423882bb0052 0x1e5c0028ab714f6)) (q (w 0x46000800f0006 0x4600889770001 0x400880131c25 0x46000801119d6) (w 0xe040c48d4f0709 0x1e34008401384ba 0x16b400940118002 0x43c6800e8027))) (q (q (w 0x42ff83ee801f 0x7e001800514f6 0x32b435082850861 0x22f4009880f11a2) (w 0x27a426c83831296 0x236c4188ef91b8e 0x3bc08d8f211486 0x26d43088a8d153a)) (q (w 0x2e5c4ca8a7b0f4e 0x29ea009c001159a 0x1a3c29840238c22 0x234c6a18dc71abe) (w 0x43bc20e88db1062 0x2a34077811b13ea 0x1e9c00982330046 0x29ec2fc8a9c8027)))) (q (q (q (w 0x8c5158a8c8047 0x1bf43cc88ff163a 0xc00f8aab0026 0x1400780110002) (w 0xe00480010f1e 0x840b0861709c9 0x11ac168856d0b8a 0x2600b8003118e)) (q (w 0x1c0ad808b05b5 0xc1b182ad0042 0x7f2002c5c9000a 0x2dd400040078c0e) (w 0x40048005000e 0x160008ef90006 0x17f4303878b0085 0x180c00085e10006))) (q (q (w 0x181c66d40078006 0x1400387010006 0x60008b750002 0x42ea829f018d) (w 0x1600081ba8007 0x6ec0664007819a 0xb6c05980568013 0x4155836505ae)) (q (w 0x46000802c801f 0x2656880010012 0x1e5411640138022 0x435c009803d0bf6) (w 0x4c2fd803d045a 0x2b9c63f83b0802f 0xb7a00fc001163a 0x42c2e840218ede)))))) (q (q (q (q (q (w 0x2b9c58e8bf3095a 0x162c32586b911a6 0x963fb82008047 0x14ea014c0010711) (w 0x426b402b8002 0xbe000806a805b 0x1b201cc0010a99 0x42b5403b8002)) (q (w 0x10e0008072807b 0x16f2022c0010b69 0x42f440478002 0x13600085ea8093) (w 0x18ca027c0010c1d 0x435240518002 0x15600080b080a7 0x14da02bc0010b65))) (q (q (w 0x409440598002 0x176000861280b7 0x1c2202fc00107ad 0x43a140618002) (w 0x196000829680c7 0x2fa033c00112a5 0x400e40698002 0x1ae0008364803b)) (q (w 0x30a036c0010715 0x4360406f8002 0x1ce000844280e3 0x9da03ac001018d) (w 0x428d40778002 0x1ee00080ca80f3 0x7a000c0010725 0x37a00fcae71446)))) (q (q (q (w 0x5c30e407d8fbe 0x1fe40128d4080ff 0x20e4db8a98804b 0x5c4b0800f00b9) (w 0x1ac039807100ca 0x10c15380d080bb 0x1ac0328029159e 0x10c761408580e2)) (q (w 0xf40688cc7054e 0x140148011010a 0x216038806b00ca 0x194028806d0709) (w 0x1e4245805180d6 0x14e805805280db 0x19402e800f00a2 0x1ac039810300e2))) (q (q (w 0x5c51c405d810a 0x28a408e4087800a 0x64c0c884790306 0x1c34a81f303e2) (w 0x155c29986271986 0x210c0d48dcf0386 0x395c43f883111a6 0x26443258a210662)) (q (w 0x40c2038a5d154e 0x21c02e801d00e6 0x17842758011010a 0x19406882a7005e) (w 0x1e038802900d6 0x104019802100ed 0xfdc015816b0282 0xf43028035006e))))) (q (q (q (q (w 0x344153802f000e 0x1940028029002e 0x5dc035807300e2 0x1fb401e400780ba) (w 0x1e9c23880071592 0x22003c011010a 0x1e00880070c02 0x35a471f80a31fc1)) (q (w 0xcc448a85331662 0x261c3d785570d06 0x300c61c84eb1496 0x1c420381a50c96) (w 0x7403580730206 0x214003808700ba 0x13a4039810308e6 0xa9c017817700fe))) (q (q (w 0x174043800701a2 0xa40358065010a 0xc1c104400980e2 0x32cc48c85330f62) (w 0xcc44698b710d0e 0x2884112803f03a6 0x2aac54e865b132a 0xa9c017800914ca)) (q (w 0x194014801701a2 0x1cc0818071080e 0x1c042801d00d6 0xe12004c05d010e) (w 0x1cc014804f00b6 0x1c263402180d6 0x402c4c740078022 0x1c03e800f00c2)))) (q (q (q (w 0x19404280870012 0x1ac039810300e2 0xec15382d6800f 0x30344bf40098522) (w 0x1ec028802112b2 0x1c038840700f2 0x22017c085010e 0x694521400980d6)) (q (w 0x28cc51a89590e4a 0x3c02880210012 0x1cc081807100ca 0xbc043800700d6) (w 0xd40378a3c806b 0x243dd4035800e 0x1c038806500fa 0x28f2004c035005e))) (q (q (w 0x1c4003800900f6 0x2600b8a04800f 0x34415380430fd9 0x24544802f807a) (w 0x1c40328029002e 0x11c4003875300d6 0x5601980148013 0xa9c02283c7179e)) (q (w 0xa40088acf0086 0x1ac039807100ca 0x2b4422c8db48067 0xd1405984790792) (w 0x234c12185b905be 0x1934510800b10fe 0x1b40088aa71322 0x101c03280290066))))))) (q (q (q (q (q (w 0x1ac039810300e2 0x1e4010801d000e 0x194014802f0012 0x1c3a9806b00e2) (w 0x445fc400988e2 0x2600280090c02 0x1400b89ad1501 0x3be4012400b8012)) (q (w 0x2c0048005002e 0x9600485da8023 0x2c039810300a5 0x1c400780510022) (w 0x1f72005c06b00ca 0x9c4c540118f2a 0x8400580110106 0x240128797001e))) (q (q (w 0x1c40328005002e 0xf1c00a8c8a8013 0x1ac01482a7008a 0x10c6068a408017) (w 0x2564518897f0016 0x1e403d80510042 0x1ac0398065002e 0x1c3a98071080e)) (q (w 0x353403140078012 0xec14082a705aa 0x1c403280171462 0x2e004806b00e6) (w 0x844ac81cd12fd 0x1ec0078a3300a2 0x101c00480070016 0x27b2003c06500e2)))) (q (q (q (w 0x15a004c005002e 0x2e01480471916 0x237465981490905 0x3564418883915ce) (w 0x192c6d488611142 0x83c1ab834f068e 0x382007c64b1b0e 0x4600980050c12)) (q (w 0x253c688804d0121 0x3b0c6634015802e 0x17c002879d1c6a 0x36002800d0026) (w 0x13ac00e800f1289 0x3a6c00380110bc2 0x3e0028087001a 0xb3200ec64b1289))) (q (q (w 0x29b414280810df2 0x14617801f153e 0x1c0098605010e 0x29ec1078aaa803f) (w 0x2c9400e801e8043 0x21fc440888517e2 0x3a6c00780210d16 0x18142f084eb000a)) (q (w 0x1c00880870026 0x134688400d801a 0x16402280910572 0x5c0b8802d0056) (w 0x3e02f8007000a 0x440bb800d03b2 0x4c3008013000a 0x34340798a6e801b))))) (q (q (q (q (w 0xd640098605000a 0x29ea00ec007001a 0x1400e8ab70cf2 0x1d4c00581030c0a) (w 0x11c4009805f001a 0x440028945000e 0xae430480148023 0xdfc0158059008a)) (q (w 0x343a984710016 0x4c02f8005000e 0x19e44d140158022 0x5dc00789a91356) (w 0x1c0028011002a 0x1d4c00581030c0a 0x11c4009805f001a 0x9b2005c0130c02))) (q (q (w 0x3bca006c00b0f26 0x1455b800d0016 0x19c4b9400b801a 0x370a006c00b1486) (w 0x2c814400f8096 0x2e0058a43000a 0x8cc5658a2502f9 0x2a9408a80030102)) (q (w 0x2a5c4d7842b0036 0x19c0038017150e 0x2c034814b165a 0xc400940118026) (w 0x8040018ec2802b 0x4c0058b2d000a 0x1e9c119800e8037 0x2045a3817c801f)))) (q (q (q (w 0x262453682290cae 0x11c2038103001e 0x5c30280750072 0x2cb402f80070052) (w 0x4c00580690296 0x2cb400080050ed6 0x2c02a804900be 0x6c00480150026)) (q (w 0x2600281310022 0x1400486010ed5 0x22bc3b540098026 0x4c00580050012) (w 0x215400540098052 0x2a32007c0090026 0x32008c009002e 0x64011400d8012))) (q (q (w 0x2b4c040858b0466 0x26d455589952006 0x29ec8608ab714ca 0xc7403386050006) (w 0x1401483c70572 0x400484eb000e 0x12402f8b2d001e 0x44009800b00aa)) (q (w 0x60048a9d001a 0x2400986011539 0x44578a9c8007 0x4c01480090006) (w 0xe3c980018016 0xc00089690025 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h108 h114 h116 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z753,Z4025,Z753,Z753⟩,(R u85 Z1490 85),(R u108 Z2255 108)⟩,⟨⟨Z161,Z3616,Z161,Z161⟩,⟨(R u85 (R u65 Z873 65) 85),Z4117,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1636,Z2383⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,(R u21 Z1081 21),(R u108 Z1849 108),Z2667⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3948,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1228,Z2020,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,Z4044,Z774,Z774⟩,Z1520,(R u108 Z2275 108)⟩,⟨⟨Z191,Z3661,Z191,Z191⟩,⟨Z930,Z4135,Z930,Z930⟩,(R u101 (R u65 Z1692 65) 101),Z2421⟩,⟨⟨Z479,Z3882,Z479,Z479⟩,(R u21 Z1131 21),(R u101 Z1894 101),Z2793⟩,⟨⟨Z650,Z3968,Z650,Z650⟩,Z1319,Z2049,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z791,Z4077,Z791,Z791⟩,Z1546,Z2330⟩,⟨⟨Z335,Z3733,Z335,Z335⟩,⟨Z1005,Z4158,Z1005,Z1005⟩,(R u114 Z1758 114),(R u108 Z2473 108)⟩,⟨⟨Z507,Z3911,Z507,Z507⟩,(R u85 Z1171 85),(R u101 Z1933 101),Z2829⟩,⟨⟨Z693,Z3988,Z693,Z693⟩,(R u91 Z1379 91),(R u121 Z2102 121),Z3199⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z813,Z4099,Z813,Z813⟩,(R u91 Z1580 91),Z2362⟩,⟨⟨Z400,Z3810,Z400,Z400⟩,(R u21 Z1044 21),Z1809,Z2613⟩,⟨⟨(R u91 Z546 91),Z3929,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1206,Z1983,(R Z2884 u64 64)⟩,⟨⟨Z721,Z4007,Z721,Z721⟩,(R u91 Z1429 91),Z2170,Z3308⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3333,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z758,Z4030,Z758,Z758⟩,Z1501,(R u108 Z2259 108)⟩,⟨⟨Z174,Z3620,Z174,Z174⟩,⟨Z897,Z4121,Z897,Z897⟩,Z1642,Z2388⟩,⟨⟨Z463,Z3864,Z463,Z463⟩,(R u85 Z1103 85),(R u108 Z1862 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u108 Z600 108),Z3952,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u121 (R u91 Z1265 91) 121),Z2026,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z778,Z4048,Z778,Z778⟩,Z1532,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z284,Z3668,Z284,Z284⟩,⟨Z969,Z4139,Z969,Z969⟩,Z1712,Z2435⟩,⟨⟨Z491,Z3896,Z491,Z491⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),(R u114 Z2797 114)⟩,⟨⟨Z660,Z3972,Z660,Z660⟩,Z1331,Z2053,Z3178⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3473,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z795,Z4082,Z795,Z795⟩,Z1550,Z2340⟩,⟨⟨(R Z348 u69 69),Z3747,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1013 u28 28),Z4162,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1773,(R u108 Z2480 108)⟩,⟨⟨Z511,Z3916,Z511,Z511⟩,Z1189,(R u101 Z1937 101),Z2851⟩,⟨⟨Z702,Z3993,Z702,Z702⟩,(R (R u91 Z1390 91) u123 123),Z2117,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z139,Z3545,Z139,Z139⟩,⟨Z818,Z4103,Z818,Z818⟩,Z1587,Z2369⟩,⟨⟨Z404,Z3820,Z404,Z404⟩,(R u21 (R Z1059 u5 5) 21),Z1818,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z551,Z3934,Z551,Z551⟩,Z1216,(R u101 Z1988 101),Z2889⟩,⟨⟨Z725,Z4011,Z725,Z725⟩,Z1435,(R u108 Z2198 108),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,Z4035,Z764,Z764⟩,Z1511,(R u108 Z2263 108)⟩,⟨⟨Z179,Z3649,Z179,Z179⟩,⟨Z921,Z4126,Z921,Z921⟩,Z1653,Z2392⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,(R u85 Z1108 85),(R u37 Z1879 37),Z2753⟩,⟨⟨Z619,Z3958,Z619,Z619⟩,(R u121 Z1280 121),Z2031,(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z783,Z4068,Z783,Z783⟩,Z1538,(R u101 Z2311 101)⟩,⟨⟨Z290,Z3694,Z290,Z290⟩,⟨(R u91 Z979 91),Z4150,(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z1737 u50 50),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z497,Z3900,Z497,Z497⟩,(R u85 Z1157 85),(R u37 Z1908 37),Z2811⟩,⟨⟨(R Z668 u69 69),Z3978,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1339 u122 122),Z2058,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z804,Z4089,Z804,Z804⟩,Z1556,Z2344⟩,⟨⟨Z365,Z3758,Z365,Z365⟩,⟨Z1029,(R Z4166 u127 127),Z1029,Z1029⟩,Z1788,(R u114 Z2577 114)⟩,⟨⟨Z517,Z3920,Z517,Z517⟩,Z1195,Z1957,(R Z2858 u127 127)⟩,⟨⟨Z706,Z3997,Z706,Z706⟩,(R u91 Z1421 91),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z150,Z3568,Z150,Z150⟩,⟨Z823,Z4108,Z823,Z823⟩,Z1606,Z2373⟩,⟨⟨(R u1 Z417 1),Z3827,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1066 85),Z1834,Z2653⟩,⟨⟨(R u91 Z557 91),Z3938,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1220,(R u101 Z1998 101),(R Z2906 u116 116)⟩,⟨⟨Z737,(R Z4015 u127 127),Z737,Z737⟩,Z1440,(R u108 Z2205 108),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z769,Z4039,Z769,Z769⟩,Z1516,(R u108 Z2268 108)⟩,⟨⟨Z184,Z3654,Z184,Z184⟩,⟨(R u114 Z925 114),Z4130,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1657,Z2412⟩,⟨⟨Z474,Z3878,Z474,Z474⟩,(R u85 Z1112 85),(R u101 Z1889 101),(R Z2778 u50 50)⟩,⟨⟨(R Z644 u5 5),Z3962,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2044,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z787,Z4073,Z787,Z787⟩,Z1542,(R u101 Z2320 101)⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨Z985,Z4154,Z985,Z985⟩,(R u114 Z1754 114),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z503,Z3906,Z503,Z503⟩,(R u85 Z1167 85),(R u37 Z1912 37),Z2815⟩,⟨⟨Z678,Z3982,Z678,Z678⟩,(R u91 Z1372 91),Z2063,Z3188⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z808,Z4095,Z808,Z808⟩,Z1563,Z2354⟩,⟨⟨Z379,Z3762,Z379,Z379⟩,(R Z1038 u116 116),Z1799,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z539,Z3925,Z539,Z539⟩,Z1200,(R u37 Z1961 37),(R Z2880 u64 64)⟩,⟨⟨Z714,Z4003,Z714,Z714⟩,(R u91 Z1425 91),(R u108 Z2154 108),Z3304⟩⟩,⟨⟨⟨Z156,Z3610,Z156,Z156⟩,⟨(R u21 (R u1 Z836 1) 21),Z4112,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1630 u64 64),Z2377⟩,⟨⟨(R u65 Z443 65),Z3831,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1077 21),(R Z1843 u44 44),Z2657⟩,⟨⟨Z576,Z3942,Z576,Z576⟩,Z1224,Z2011,(R Z2910 u116 116)⟩,⟨⟨Z743,Z4021,Z743,Z743⟩,(R u85 Z1481 85),(R u108 Z2251 108),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z755,Z4027,Z755,Z755⟩,(R u85 Z1493 85),(R u108 Z2256 108)⟩,⟨⟨Z164,Z3617,Z164,Z164⟩,⟨(R u85 (R u65 Z875 65) 85),Z4118,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1637,Z2385⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,(R u21 Z1082 21),(R u108 Z1853 108),Z2672⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3949,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1229,Z2022,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,Z4045,Z775,Z775⟩,Z1527,Z2276⟩,⟨⟨Z258,Z3663,Z258,Z258⟩,⟨Z936,Z4136,Z936,Z936⟩,(R u101 (R u65 Z1698 65) 101),Z2426⟩,⟨⟨Z484,Z3884,Z484,Z484⟩,(R u21 Z1132 21),(R u101 Z1895 101),Z2794⟩,⟨⟨Z651,Z3969,Z651,Z651⟩,Z1322,Z2050,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z792,(R Z4078 u127 127),Z792,Z792⟩,Z1547,Z2332⟩,⟨⟨Z343,Z3735,Z343,Z343⟩,⟨Z1008,Z4159,Z1008,Z1008⟩,Z1760,(R u108 Z2474 108)⟩,⟨⟨Z508,Z3912,Z508,Z508⟩,Z1180,(R u101 Z1934 101),Z2838⟩,⟨⟨Z694,Z3989,Z694,Z694⟩,(R u91 Z1381 91),(R u121 Z2106 121),Z3204⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3522,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z814,Z4100,Z814,Z814⟩,Z1582,Z2365⟩,⟨⟨Z401,Z3813,Z401,Z401⟩,(R u21 Z1046 21),Z1811,Z2636⟩,⟨⟨Z547,Z3930,Z547,Z547⟩,Z1213,(R u101 Z1985 101),(R Z2885 u64 64)⟩,⟨⟨Z722,Z4008,Z722,Z722⟩,(R u91 Z1430 91),Z2188,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z761,Z4031,Z761,Z761⟩,Z1504,(R u108 Z2260 108)⟩,⟨⟨Z175,Z3632,Z175,Z175⟩,⟨Z900,Z4122,Z900,Z900⟩,Z1644,Z2389⟩,⟨⟨Z465,Z3866,Z465,Z465⟩,(R u85 Z1104 85),(R Z1867 u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u108 Z606 108),Z3954,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u121 Z1271 121),Z2028,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z780,(R Z4049 u127 127),Z780,Z780⟩,Z1533,(R u101 Z2304 101)⟩,⟨⟨Z285,Z3670,Z285,Z285⟩,⟨(R u91 Z970 91),(R Z4140 u127 127),(R u91 Z970 91),(R u91 Z970 91)⟩,Z1723,Z2437⟩,⟨⟨Z492,Z3897,Z492,Z492⟩,(R u21 Z1143 21),Z1905,Z2799⟩,⟨⟨Z663,Z3974,Z663,Z663⟩,(R Z1336 u122 122),Z2055,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z796,Z4083,Z796,Z796⟩,Z1551,Z2341⟩,⟨⟨(R Z349 u69 69),Z3749,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1014 u28 28),Z4163,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1774,Z2485⟩,⟨⟨Z512,(R Z3917 u127 127),Z512,Z512⟩,Z1190,(R u101 Z1938 101),(R Z2853 u127 127)⟩,⟨⟨Z703,Z3994,Z703,Z703⟩,(R (R u91 Z1391 91) u123 123),Z2135,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z819,Z4104,Z819,Z819⟩,(R u91 Z1591 91),Z2370⟩,⟨⟨Z405,Z3823,Z405,Z405⟩,(R u85 Z1060 85),Z1819,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u91 Z554 91),Z3935,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1217,(R u101 Z1995 101),Z2893⟩,⟨⟨Z730,Z4012,Z730,Z730⟩,Z1437,(R u108 Z2200 108),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z765,Z4036,Z765,Z765⟩,Z1512,(R u108 Z2265 108)⟩,⟨⟨Z180,Z3651,Z180,Z180⟩,⟨(R u114 Z922 114),Z4127,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1654,Z2404⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,(R u85 Z1109 85),(R u37 Z1880 37),Z2767⟩,⟨⟨Z621,Z3959,Z621,Z621⟩,Z1288,Z2034,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z784,Z4069,Z784,Z784⟩,Z1539,(R u101 Z2313 101)⟩,⟨⟨Z291,Z3707,Z291,Z291⟩,⟨(R u91 Z980 91),Z4151,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u114 Z1750 114),(R Z2457 u44 44)⟩,⟨⟨Z499,Z3901,Z499,Z499⟩,(R u85 Z1158 85),(R u37 Z1909 37),Z2812⟩,⟨⟨(R Z669 u69 69),Z3979,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1340 u122 122),Z2059,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3509,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z805,Z4090,Z805,Z805⟩,Z1557,Z2345⟩,⟨⟨Z372,Z3759,Z372,Z372⟩,⟨Z1032,(R Z4167 u127 127),Z1032,Z1032⟩,Z1791,(R u114 Z2586 114)⟩,⟨⟨Z519,Z3921,Z519,Z519⟩,Z1196,Z1958,Z2859⟩,⟨⟨Z707,Z3998,Z707,Z707⟩,(R u91 Z1422 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3301⟩⟩,⟨⟨⟨Z151,Z3569,Z151,Z151⟩,⟨Z825,Z4109,Z825,Z825⟩,(R Z1627 u28 28),Z2374⟩,⟨⟨(R u65 Z434 65),Z3828,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1069 85),(R Z1839 u44 44),Z2654⟩,⟨⟨(R u91 Z558 91),(R Z3939 u127 127),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1221,(R u101 Z1999 101),(R Z2907 u116 116)⟩,⟨⟨Z740,(R Z4016 u127 127),Z740,Z740⟩,Z1446,Z2214,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z771,Z4040,Z771,Z771⟩,Z1517,(R u108 Z2269 108)⟩,⟨⟨Z186,Z3656,Z186,Z186⟩,⟨(R u114 Z927 114),Z4131,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1658,Z2413⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,Z1128,(R u101 Z1890 101),(R u114 Z2790 114)⟩,⟨⟨Z645,Z3963,Z645,Z645⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2045,(R u108 Z3097 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z788,Z4074,Z788,Z788⟩,Z1543,(R u101 Z2322 101)⟩,⟨⟨Z308,Z3713,Z308,Z308⟩,⟨Z989,Z4155,Z989,Z989⟩,(R u114 Z1755 114),(R u108 Z2462 108)⟩,⟨⟨Z504,Z3907,Z504,Z504⟩,(R u85 Z1168 85),(R u37 Z1913 37),Z2823⟩,⟨⟨Z688,Z3983,Z688,Z688⟩,(R u91 Z1373 91),(R u121 Z2093 121),Z3193⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z809,Z4096,Z809,Z809⟩,Z1573,Z2358⟩,⟨⟨Z382,Z3763,Z382,Z382⟩,(R Z1039 u116 116),Z1800,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u91 Z541 91),Z3926,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1201,(R u37 Z1962 37),(R Z2881 u64 64)⟩,⟨⟨Z718,Z4004,Z718,Z718⟩,(R u91 Z1426 91),(R u108 Z2156 108),Z3305⟩⟩,⟨⟨⟨Z158,Z3613,Z158,Z158⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4113 u127 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1631 u28 28) u64 64),Z2379⟩,⟨⟨(R u65 Z447 65),Z3832,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1078 21),(R Z1844 u44 44),Z2664⟩,⟨⟨(R Z586 u28 28),Z3943,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1225,Z2016,(R Z2911 u116 116)⟩,⟨⟨Z747,Z4022,Z747,Z747⟩,(R u85 Z1482 85),(R u108 Z2252 108),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z756,Z4028,Z756,Z756⟩,Z1496,(R u108 Z2257 108)⟩,⟨⟨Z172,Z3618,Z172,Z172⟩,⟨Z883,Z4119,Z883,Z883⟩,Z1639,Z2386⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,(R u21 Z1085 21),(R u108 Z1855 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3950,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1230,Z2023,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3424,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z776,Z4046,Z776,Z776⟩,Z1529,(R u37 Z2278 37)⟩,⟨⟨(R Z270 u5 5),Z3665,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z962 u27 27),Z4137,(R Z962 u27 27),(R Z962 u27 27)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2429 u127 127)⟩,⟨⟨Z486,Z3886,Z486,Z486⟩,(R u21 Z1133 21),(R u101 Z1896 101),Z2795⟩,⟨⟨Z654,Z3970,Z654,Z654⟩,Z1325,Z2051,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z87,Z3460,Z87,Z87⟩,⟨Z793,Z4079,Z793,Z793⟩,Z1548,Z2333⟩,⟨⟨Z344,Z3742,Z344,Z344⟩,⟨(R Z1010 u28 28),(R Z4160 u127 127),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1765,(R u108 Z2478 108)⟩,⟨⟨Z509,Z3914,Z509,Z509⟩,Z1182,(R u101 Z1935 101),Z2839⟩,⟨⟨Z697,Z3990,Z697,Z697⟩,(R u91 Z1384 91),(R u121 Z2109 121),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z815,(R Z4101 u127 127),Z815,Z815⟩,(R u91 Z1584 91),Z2367⟩,⟨⟨Z402,Z3816,Z402,Z402⟩,(R u21 Z1050 21),Z1813,Z2639⟩,⟨⟨(R u91 Z548 91),Z3931,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1214,(R u101 Z1986 101),Z2887⟩,⟨⟨Z723,Z4009,Z723,Z723⟩,Z1433,(R u59 Z2189 59),Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z762,Z4032,Z762,Z762⟩,Z1507,(R u108 Z2261 108)⟩,⟨⟨Z177,Z3635,Z177,Z177⟩,⟨(R Z906 u50 50),(R Z4123 u127 127),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1645,Z2390⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,(R u85 Z1106 85),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u108 Z607 108),Z3955,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u121 (R u91 Z1274 91) 121),Z2029,(R u59 (R u57 Z3001 57) 59)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z781,Z4066,Z781,Z781⟩,Z1536,(R u101 Z2307 101)⟩,⟨⟨Z287,Z3680,Z287,Z287⟩,⟨(R u91 Z971 91),Z4148,(R u91 Z971 91),(R u91 Z971 91)⟩,Z1727,Z2439⟩,⟨⟨Z495,Z3898,Z495,Z495⟩,(R u21 Z1144 21),(R u37 Z1906 37),Z2803⟩,⟨⟨(R Z665 u69 69),Z3975,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1337 u122 122),Z2056,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z797,Z4084,Z797,Z797⟩,Z1552,Z2342⟩,⟨⟨(R Z352 u69 69),Z3752,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1015 u28 28),(R Z4164 u127 127),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1775,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z513,Z3918,Z513,Z513⟩,Z1191,(R u101 Z1939 101),(R Z2854 u127 127)⟩,⟨⟨Z704,Z3995,Z704,Z704⟩,(R (R u91 Z1392 91) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z146,Z3564,Z146,Z146⟩,⟨Z820,Z4105,Z820,Z820⟩,(R u91 Z1596 91),Z2371⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,(R u85 Z1062 85),Z1822,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u91 Z555 91),Z3936,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1218,(R u101 Z1996 101),Z2894⟩,⟨⟨Z731,Z4013,Z731,Z731⟩,Z1438,(R u108 Z2201 108),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z766,Z4037,Z766,Z766⟩,Z1513,(R u108 Z2266 108)⟩,⟨⟨Z181,Z3652,Z181,Z181⟩,⟨Z923,Z4128,Z923,Z923⟩,Z1655,Z2408⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,(R u85 Z1110 85),(R u37 Z1885 37),Z2768⟩,⟨⟨Z628,(R Z3960 u127 127),Z628,Z628⟩,Z1305,Z2035,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z785,Z4070,Z785,Z785⟩,Z1540,(R u101 Z2316 101)⟩,⟨⟨Z293,Z3708,Z293,Z293⟩,⟨Z981,Z4152,Z981,Z981⟩,Z1751,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,(R u85 Z1159 85),(R u37 Z1910 37),Z2813⟩,⟨⟨(R Z670 u69 69),(R Z3980 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1369 91),Z2060,Z3186⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z806,Z4091,Z806,Z806⟩,Z1561,Z2346⟩,⟨⟨Z375,Z3760,Z375,Z375⟩,Z1036,Z1796,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z521,Z3922,Z521,Z521⟩,Z1197,(R u37 Z1959 37),Z2863⟩,⟨⟨Z710,Z3999,Z710,Z710⟩,(R u91 Z1423 91),(R (R Z2143 u44 44) u58 58),Z3302⟩⟩,⟨⟨⟨Z152,Z3570,Z152,Z152⟩,⟨Z829,Z4110,Z829,Z829⟩,(R (R Z1628 u28 28) u64 64),Z2375⟩,⟨⟨(R u65 Z437 65),Z3829,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1840 u44 44),Z2655⟩,⟨⟨Z560,Z3940,Z560,Z560⟩,Z1222,(R u101 Z2000 101),(R Z2908 u116 116)⟩,⟨⟨Z741,Z4017,Z741,Z741⟩,(R u21 Z1461 21),(R Z2222 u123 123),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z772,Z4041,Z772,Z772⟩,Z1518,(R u108 Z2271 108)⟩,⟨⟨Z189,Z3658,Z189,Z189⟩,⟨(R u114 Z928 114),(R Z4132 u127 127),(R u114 Z928 114),(R u114 Z928 114)⟩,(R u37 (R u1 Z1666 1) 37),Z2415⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,Z1129,(R u101 Z1891 101),(R u114 Z2791 114)⟩,⟨⟨Z647,Z3964,Z647,Z647⟩,(R (R Z1313 u25 25) u58 58),Z2046,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3449,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z789,Z4075,Z789,Z789⟩,Z1544,Z2325⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1756,(R u108 Z2466 108)⟩,⟨⟨Z505,Z3908,Z505,Z505⟩,(R u85 Z1169 85),(R u37 Z1915 37),Z2824⟩,⟨⟨Z691,Z3984,Z691,Z691⟩,(R u91 Z1375 91),(R u121 Z2096 121),Z3194⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3517,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z811,Z4097,Z811,Z811⟩,(R Z1574 u27 27),Z2359⟩,⟨⟨Z389,Z3764,Z389,Z389⟩,(R Z1040 u116 116),Z1801,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨(R u91 Z544 91),Z3927,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1202,(R u37 Z1969 37),Z2882⟩,⟨⟨Z719,Z4005,Z719,Z719⟩,(R u91 Z1427 91),(R u108 Z2158 108),Z3306⟩⟩,⟨⟨⟨Z159,Z3614,Z159,Z159⟩,⟨(R u85 (R u65 Z862 65) 85),Z4114,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1632 u28 28) u64 64),Z2380⟩,⟨⟨(R u65 Z449 65),Z3854,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1079 21),Z1845,Z2665⟩,⟨⟨(R Z587 u44 44),Z3944,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1226,Z2017,(R u121 Z2939 121)⟩,⟨⟨Z748,Z4023,Z748,Z748⟩,(R u85 Z1484 85),(R u108 Z2253 108),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z757,Z4029,Z757,Z757⟩,Z1500,(R u108 Z2258 108)⟩,⟨⟨Z173,Z3619,Z173,Z173⟩,⟨Z894,Z4120,Z894,Z894⟩,Z1641,Z2387⟩,⟨⟨Z462,Z3863,Z462,Z462⟩,(R u21 Z1086 21),(R u108 Z1859 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u108 Z595 108),Z3951,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1231,Z2025,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3425,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z777,Z4047,Z777,Z777⟩,Z1530,(R u37 Z2291 37)⟩,⟨⟨(R Z272 u5 5),Z3666,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u91 Z967 91),Z4138,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2432 u127 127)⟩,⟨⟨Z488,Z3895,Z488,Z488⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R u114 Z2796 114)⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,Z1328,Z2052,Z3158⟩⟩,⟨⟨⟨Z88,Z3467,Z88,Z88⟩,⟨Z794,Z4081,Z794,Z794⟩,Z1549,Z2335⟩,⟨⟨Z346,Z3746,Z346,Z346⟩,⟨(R Z1011 u28 28),(R Z4161 u127 127),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1770,(R u108 Z2479 108)⟩,⟨⟨Z510,Z3915,Z510,Z510⟩,Z1187,(R u101 Z1936 101),Z2842⟩,⟨⟨Z701,Z3992,Z701,Z701⟩,(R (R u91 Z1389 91) u123 123),Z2112,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z817,(R Z4102 u127 127),Z817,Z817⟩,(R u91 Z1585 91),Z2368⟩,⟨⟨Z403,Z3817,Z403,Z403⟩,(R u21 Z1052 21),Z1814,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u91 Z550 91),Z3933,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1215,(R u101 Z1987 101),Z2888⟩,⟨⟨Z724,Z4010,Z724,Z724⟩,Z1434,(R (R Z2192 u41 41) u44 44),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z763,(R Z4033 u127 127),Z763,Z763⟩,Z1510,(R u108 Z2262 108)⟩,⟨⟨Z178,Z3645,Z178,Z178⟩,⟨Z920,Z4124,Z920,Z920⟩,Z1646,Z2391⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u85 Z1107 85),(R u37 Z1876 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z612,Z3957,Z612,Z612⟩,(R u121 (R u91 Z1277 91) 121),Z2030,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z782,Z4067,Z782,Z782⟩,Z1537,(R u101 Z2310 101)⟩,⟨⟨Z288,Z3689,Z288,Z288⟩,⟨Z972,Z4149,Z972,Z972⟩,(R Z1735 u50 50),Z2444⟩,⟨⟨Z496,Z3899,Z496,Z496⟩,(R u85 Z1156 85),(R u37 Z1907 37),Z2806⟩,⟨⟨(R Z666 u69 69),Z3977,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1338 u122 122),Z2057,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z801,Z4086,Z801,Z801⟩,Z1553,Z2343⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1017,Z4165,Z1017,Z1017⟩,Z1783,(R u114 Z2573 114)⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,Z1193,(R u101 Z1941 101),(R Z2856 u127 127)⟩,⟨⟨Z705,Z3996,Z705,Z705⟩,(R (R u91 Z1393 91) u123 123),(R (R Z2139 u41 41) u44 44),Z3231⟩⟩,⟨⟨⟨Z149,Z3566,Z149,Z149⟩,⟨Z822,Z4107,Z822,Z822⟩,(R Z1603 u127 127),Z2372⟩,⟨⟨(R u1 Z408 1),Z3826,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1065 85),Z1824,(R Z2646 u123 123)⟩,⟨⟨Z556,Z3937,Z556,Z556⟩,Z1219,(R u101 Z1997 101),Z2900⟩,⟨⟨Z736,Z4014,Z736,Z736⟩,Z1439,(R u108 Z2203 108),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z767,Z4038,Z767,Z767⟩,Z1515,(R u108 Z2267 108)⟩,⟨⟨Z183,Z3653,Z183,Z183⟩,⟨(R u114 Z924 114),Z4129,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1656,Z2409⟩,⟨⟨Z473,Z3877,Z473,Z473⟩,(R u85 Z1111 85),(R u37 (R Z1888 u5 5) 37),(R Z2776 u50 50)⟩,⟨⟨(R Z643 u5 5),Z3961,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2043,Z3052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z786,Z4072,Z786,Z786⟩,Z1541,(R u101 Z2317 101)⟩,⟨⟨(R Z296 u69 69),Z3710,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z982 91),(R Z4153 u127 127),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u114 Z1752 114),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z502,Z3905,Z502,Z502⟩,(R u85 Z1166 85),(R u37 Z1911 37),Z2814⟩,⟨⟨Z671,Z3981,Z671,Z671⟩,(R u91 Z1370 91),Z2062,Z3187⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z807,Z4093,Z807,Z807⟩,Z1562,Z2348⟩,⟨⟨Z378,Z3761,Z378,Z378⟩,(R Z1037 u116 116),Z1797,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨(R Z538 u27 27),Z3923,(R Z538 u27 27),(R Z538 u27 27)⟩,Z1199,(R u37 Z1960 37),Z2875⟩,⟨⟨Z712,Z4000,Z712,Z712⟩,(R u91 Z1424 91),(R u108 Z2145 108),Z3303⟩⟩,⟨⟨⟨Z155,Z3608,Z155,Z155⟩,⟨Z830,Z4111,Z830,Z830⟩,(R (R Z1629 u28 28) u64 64),Z2376⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1076,(R Z1842 u44 44),Z2656⟩,⟨⟨Z565,Z3941,Z565,Z565⟩,Z1223,Z2009,Z2909⟩,⟨⟨Z742,Z4019,Z742,Z742⟩,(R u85 Z1475 85),(R u108 Z2250 108),Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3395,Z35,Z35⟩,⟨Z773,Z4043,Z773,Z773⟩,Z1519,(R u108 Z2273 108)⟩,⟨⟨Z190,Z3660,Z190,Z190⟩,⟨(R u114 Z929 114),Z4134,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u37 (R u1 Z1672 1) 37),Z2417⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R u21 Z1130 21),(R u101 Z1892 101),(R u114 Z2792 114)⟩,⟨⟨Z648,Z3966,Z648,Z648⟩,(R (R Z1314 u28 28) u58 58),Z2047,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z790,Z4076,Z790,Z790⟩,Z1545,Z2329⟩,⟨⟨Z334,Z3716,Z334,Z334⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,(R u114 Z1757 114),(R u108 Z2472 108)⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,(R u85 Z1170 85),(R u101 Z1932 101),Z2826⟩,⟨⟨Z692,Z3987,Z692,Z692⟩,(R u91 Z1378 91),(R u121 Z2100 121),Z3198⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z812,Z4098,Z812,Z812⟩,(R Z1579 u27 27),Z2361⟩,⟨⟨Z393,Z3800,Z393,Z393⟩,(R Z1041 u116 116),Z1808,Z2594⟩,⟨⟨Z545,Z3928,Z545,Z545⟩,Z1205,(R u37 Z1972 37),(R Z2883 u64 64)⟩,⟨⟨Z720,Z4006,Z720,Z720⟩,(R u91 Z1428 91),(R Z2168 u122 122),Z3307⟩⟩,⟨⟨⟨Z160,Z3615,Z160,Z160⟩,⟨(R u85 (R u65 Z868 65) 85),Z4115,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1635,Z2382⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1080 21),(R u108 Z1846 108),Z2666⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3946,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1227,Z2019,(R u121 Z2940 121)⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,(R u85 Z1488 85),(R u108 Z2254 108),Z3325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
