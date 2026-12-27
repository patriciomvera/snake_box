import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2533297 : Store4 := (node (node (node (node (node (lf 286739) (lf 68723839311917) (lf 1153045214564941984) (lf 3293511)) (node (lf 1319049) (lf 1614019) (lf 139104396091597) (lf 9663963152)) (node (lf 127005875314855) (lf 7449747535) (lf 2007251) (lf 15033172003)) (node (lf 11216124826914795126800) (lf 14967087323) (lf 2089087) (lf 139650862661696))) (node (node (lf 11208417415) (lf 34638576148511) (lf 9003056068993060733092) (lf 3490145)) (node (lf 122606218043535) (lf 13893165191) (lf 69826438291503) (lf 10603446300)) (node (lf 1044931881915941000) (lf 62127843434513) (lf 8389566565) (lf 12215189558)) (node (lf 3959857203) (lf 139103322218701) (lf 141304359002305) (lf 16913031292))) (node (node (lf 13691388045) (lf 140200551833775) (lf 62129454243941) (lf 3375473)) (node (lf 123705863954577) (lf 127556637982856) (lf 62129856946225) (lf 17046683676)) (node (lf 7315267629) (lf 16175079633) (lf 7986667575) (lf 1597492)) (node (lf 93696104730989123407855654) (lf 123710025195679) (lf 3547567) (lf 138553498501216))) (node (node (lf 30238650327047) (lf 106115691323553) (lf 876643) (lf 3219847)) (node (lf 1351717) (lf 6241787981) (lf 974965) (lf 138549069316126)) (node (lf 7449468967) (lf 6376054855) (lf 16980598971) (lf 126456051843126)) (node (lf 1531963) (lf 9371950412022486253726) (lf 3375413) (lf 138554572243056)))) (node (node (node (lf 13020446854) (lf 68723570810909) (lf 6913040483) (lf 3293515)) (node (lf 10404369013426366930962) (lf 1613893) (lf 139104127590573) (lf 100065222246416)) (node (lf 127005875298439) (lf 14966989007) (lf 2023635) (lf 15435874339)) (node (lf 106114751766697) (lf 16846119067) (lf 14093884496544902398014) (lf 15033983072))) (node (node (lf 9731907719) (lf 69823216672799) (lf 108203214782563847118798918) (lf 3424613)) (node (lf 1318945) (lf 127008023109831) (lf 132507192058063) (lf 426012)) (node (lf 1417379) (lf 62128917192721) (lf 2072821) (lf 14362673238)) (node (lf 12550856883) (lf 69825498701915) (lf 141304224686305) (lf 125358687682646))) (node (node (lf 96217938911367) (lf 9371806279240076607646) (lf 15638257893) (lf 3482023)) (node (lf 15101075617) (lf 12175328519692063703106) (lf 13577312605488242360368) (lf 10603626526)) (node (lf 15906250925) (lf 8855446076609906966672) (lf 16577781975) (lf 15435874356)) (node (lf 105015642841239) (lf 140202833862863) (lf 3522845) (lf 131956697071716))) (node (node (lf 10671546503) (lf 141300197728433) (lf 1925347) (lf 3441021)) (node (lf 94569275629730) (lf 5167947789) (lf 1007735) (lf 426019)) (node (lf 11879702695) (lf 103367511432038389123694614) (lf 14020088513050675347548) (lf 138550679928886)) (node (lf 12685107355) (lf 6510321697) (lf 3522869) (lf 12685107355)))) (node (node (node (lf 4764917767) (lf 138551150198956) (lf 107598678076773038304280644) (lf 3227987)) (node (lf 51131384569883) (lf 1876165) (lf 9298226494919463764140) (lf 117657408552976)) (node (lf 8486322024707295297670) (lf 16040714439) (lf 2056371) (lf 1925283)) (node (lf 132504104607913) (lf 68725987057693) (lf 9445881521099734106334) (lf 15436636262))) (node (node (lf 1122439) (lf 140200686117051) (lf 128108608413863) (lf 3408231)) (node (lf 35736342749201) (lf 14027382981) (lf 132507191861423) (lf 1597468)) (node (lf 1532079) (lf 16174948559) (lf 974951) (lf 1376363)) (node (lf 11363464596172608782372) (lf 69825498701903) (lf 1157564759124345024) (lf 131955757547606))) (node (node (lf 927837191354310790) (lf 96716463925156082222497824) (lf 15638257833) (lf 3375481)) (node (lf 303139) (lf 1925325) (lf 132507057660081) (lf 13087522846)) (node (lf 15906349229) (lf 14698602707) (lf 2056315) (lf 16912449588)) (node (lf 1107989974220161174) (lf 122610245099679) (lf 3227943) (lf 131956831289446))) (node (node (lf 14429642887) (lf 1153027620231151776) (lf 62129722662989) (lf 3383707)) (node (lf 56628540203047) (lf 15906513101) (lf 1007715) (lf 12885426211)) (node (lf 16040452263) (lf 1108007568553951382) (lf 14020088509751603462204) (lf 117660629778496)) (node (lf 1548349) (lf 123710025212065) (lf 3375425) (lf 1548349)))) (node (node (node (lf 13355786375) (lf 35738356211743) (lf 130307497435301) (lf 3244381)) (node (lf 1302559) (lf 56630687883271) (lf 62129856897071) (lf 15771762704)) (node (lf 792726454291169416) (lf 8781650092566125265038) (lf 9224480056518695862450) (lf 16912769148)) (node (lf 8855234388183685070992) (lf 139103322218715) (lf 9445881518900173848766) (lf 1925315))) (node (node (lf 11342585993) (lf 106115691307167) (lf 9076843046387410583718) (lf 3539303)) (node (lf 53330676293661) (lf 14027366537) (lf 8855513644349823500462) (lf 15435874332)) (node (lf 1053944579064430754) (lf 15101206733) (lf 8523800663) (lf 17047027838)) (node (lf 11363716799950764785700) (lf 69825364418639) (lf 3260675) (lf 126458870415456))) (node (node (lf 7674638256168252850312) (lf 11806208975238511067168) (lf 16175145129) (lf 3473785)) (node (lf 1351843) (lf 1794243) (lf 8892402629997261095088) (lf 126454441230366)) (node (lf 3288719375) (lf 134155184259268) (lf 8523833435) (lf 13087719478)) (node (lf 35737953558581) (lf 140202699579551) (lf 3309867) (lf 16912449643))) (node (node (lf 118209782145159) (lf 565315) (lf 68726792429613) (lf 3506559)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 111830139851395718072385586) (lf 1335363)) (node (lf 1450033) (lf 794711) (lf 9445872513900345000124) (lf 12885778496)) (node (lf 68723570860085) (lf 123709890896033) (lf 3547567) (lf 68723570860085))))) (node (node (node (node (lf 9518817198302440767492) (lf 68723839311901) (lf 1153045214564843680) (lf 3162443)) (node (lf 10738647176) (lf 1630403) (lf 139104396091565) (lf 10939924496)) (node (lf 127004935774343) (lf 6375989319) (lf 2007219) (lf 15033720928)) (node (lf 106114751783081) (lf 14832853147) (lf 69826438225983) (lf 14362001475))) (node (node (lf 13355901063) (lf 69823216705567) (lf 9003074083391570215076) (lf 3514795)) (node (lf 8191075032088930599054) (lf 15503909063) (lf 110620845065368920025317422) (lf 286748)) (node (lf 385069) (lf 62128917192781) (lf 8389566517) (lf 12886278208)) (node (lf 3557187603) (lf 16980353229) (lf 141304358904033) (lf 17046683715))) (node (node (lf 13691617421) (lf 140200551833759) (lf 7047274597) (lf 3408241)) (node (lf 123708011454623) (lf 127557309087880) (lf 62129856913457) (lf 10603487262)) (node (lf 11879686309) (lf 15101206673) (lf 17114783975) (lf 14362001460)) (node (lf 93696104730989123407855638) (lf 123710025162959) (lf 3383707) (lf 139653010145376))) (node (node (lf 47832447049751) (lf 141300197744817) (lf 1007723) (lf 3375485)) (node (lf 55528894341157) (lf 5436448781) (lf 1007733) (lf 139648580960286)) (node (lf 4228243471) (lf 6376054807) (lf 17114816731) (lf 12214689846)) (node (lf 4228358203) (lf 1843297) (lf 3391797) (lf 139654083887216)))) (node (node (node (lf 4630814725) (lf 139101174472891) (lf 15504023779) (lf 3342667)) (node (lf 12483543195) (lf 1459208065340948484) (lf 139104127393965) (lf 105562780467216)) (node (lf 6715398561535624495238) (lf 16040730831) (lf 2023603) (lf 15436374118)) (node (lf 132503030833321) (lf 9224371956933029675162) (lf 14093884496544365527102) (lf 15301640259))) (node (node (lf 92918464454791) (lf 69823216607263) (lf 108203214782563847118798886) (lf 3457381)) (node (lf 18144022470673) (lf 118211393151111) (lf 132507192058031) (lf 12214255644)) (node (lf 1532077) (lf 12396644407632502292496) (lf 2007269) (lf 15033761888)) (node (lf 102266796662946) (lf 53332690034719) (lf 141304224686273) (lf 126458199326806))) (node (node (lf 113810124955783) (lf 1581121) (lf 128108608659625) (lf 3359091)) (node (lf 123708011454609) (lf 1695949) (lf 13577312604388730732592) (lf 100066161770526)) (node (lf 12684992677) (lf 12470404365078690807826) (lf 16577781943) (lf 876596)) (node (lf 105015642742935) (lf 123710025097375) (lf 3408159) (lf 138553766936676))) (node (node (lf 12282224791) (lf 141300197630113) (lf 2056427) (lf 3473789)) (node (lf 125355601207458) (lf 7315628109) (lf 974947) (lf 1335348)) (node (lf 12819243183) (lf 135804653068487) (lf 14020088513050675347516) (lf 139650191573046)) (node (lf 12819325083) (lf 12986944728738600452128) (lf 3359031) (lf 12819325083)))) (node (node (node (lf 4765048839) (lf 1564735) (lf 107598678076773038304280612) (lf 3490135)) (node (lf 51131384602653) (lf 15369609413) (lf 1957999) (lf 123154966773776)) (node (lf 97318121824393) (lf 16040845519) (lf 1859795) (lf 16107044899)) (node (lf 132503030800529) (lf 68725718491165) (lf 9445881521099734106302) (lf 876611))) (node (node (lf 11342520455) (lf 106115691372719) (lf 9076870068535266394310) (lf 3424615)) (node (lf 53330676293663) (lf 15637995717) (lf 140203773452495) (lf 14362001436)) (node (lf 1925295) (lf 14027448465) (lf 974935) (lf 1925288)) (node (lf 93091568025198314593337380) (lf 53332689936415) (lf 1157564758318907584) (lf 138552827412566))) (node (node (lf 1187857) (lf 11806208975238779568176) (lf 16175145189) (lf 3408249)) (node (lf 319523) (lf 1695939) (lf 141303419314353) (lf 117658348077086)) (node (lf 8707709976289488437388) (lf 1810643) (lf 8523849851) (lf 17046683700)) (node (lf 1107986125593821334) (lf 140202699612319) (lf 3309863) (lf 138553901154406))) (node (node (lf 14429905047) (lf 1153027620231053472) (lf 62129722662957) (lf 3408255)) (node (lf 56628540137479) (lf 14832738501) (lf 1007667) (lf 12886237248)) (node (lf 16040583343) (lf 1108003719927611542) (lf 139104664395965) (lf 123158187999296)) (node (lf 35738222026805) (lf 123710025113761) (lf 3408193) (lf 35738222026805)))) (node (node (node (lf 10134610055) (lf 69823350956087) (lf 9003074085041039229124) (lf 3318163)) (node (lf 86441664369572614550798358) (lf 12027664488512300269574) (lf 69826572574799) (lf 131951059927056)) (node (lf 1044931881915957412) (lf 1712209) (lf 1024117) (lf 17046683683)) (node (lf 8855301943827497320592) (lf 16980353243) (lf 9408965512754617893054) (lf 16107044931))) (node (node (lf 1384585) (lf 140200686117039) (lf 9076870068535266164902) (lf 3211631)) (node (lf 53330676293649) (lf 127557309087940) (lf 9372026984762365821102) (lf 1925148)) (node (lf 1417261) (lf 16174948557) (lf 8523800631) (lf 12214255668)) (node (lf 11363716799950966136868) (lf 69825364418591) (lf 3293443) (lf 15033262176))) (node (node (lf 1237015) (lf 11806208974138999439392) (lf 1080992019110461608) (lf 3506553)) (node (lf 1368227) (lf 1925339) (lf 9445818464107209818288) (lf 10604077086)) (node (lf 7449485359) (lf 1761367) (lf 8523833403) (lf 117659958689846)) (node (lf 3825655861) (lf 140202699514015) (lf 3326251) (lf 16913358972))) (node (node (lf 1319063) (lf 581699) (lf 139104396091621) (lf 3539327)) (node (lf 96218610196615) (lf 1695823) (lf 2023669) (lf 1597603)) (node (lf 35737416622097) (lf 6376104027) (lf 9445872513899808129212) (lf 15772155968)) (node (lf 35738221977645) (lf 141302345474209) (lf 3178821) (lf 35738221977645))))) (node (node (node (node (lf 1335431) (lf 33538661785629) (lf 1153045214430625952) (lf 3195211)) (node (lf 32437673631771) (lf 1728707) (lf 132507057627309) (lf 11275468816)) (node (lf 100617059360903) (lf 7449862223) (lf 2056439) (lf 15301640227)) (node (lf 132503030849705) (lf 14967070931) (lf 14093884496544902529118) (lf 14362894422))) (node (node (lf 13356032135) (lf 34638307647519) (lf 9003074085041038983332) (lf 3375461)) (node (lf 8191210140627843072142) (lf 14430036103) (lf 110621361578709332567638062) (lf 1335324)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 7852564533) (lf 1376323)) (node (lf 3959873587) (lf 1135030266232520908) (lf 141304358904001) (lf 17047249022))) (node (node (lf 87420906365063) (lf 7084410014100092207262) (lf 7584161895) (lf 3441009)) (node (lf 12953329809) (lf 127557309071496) (lf 13577312605488510992464) (lf 10940039198)) (node (lf 12685025453) (lf 16174948497) (lf 17114783959) (lf 15033172020)) (node (lf 93696104703966975552176150) (lf 140202833862871) (lf 3277079) (lf 126459138850916))) (node (node (lf 47832446984199) (lf 141300197744801) (lf 1941739) (lf 3391869)) (node (lf 55528894275589) (lf 6241755205) (lf 958563) (lf 1376291)) (node (lf 7449600047) (lf 5839052823) (lf 17114816699) (lf 15772074038)) (node (lf 12819341499) (lf 6510338141) (lf 3424565) (lf 139654889193596)))) (node (node (node (lf 1105927) (lf 139101174472877) (lf 1876069) (lf 3178833)) (node (lf 14631026843) (lf 1679557) (lf 8855504637150434525356) (lf 9664225296)) (node (lf 8486322024707362447522) (lf 14027448463) (lf 2056419) (lf 1925155)) (node (lf 132504104607917) (lf 1810525) (lf 14093884494345342271550) (lf 15302418532))) (node (node (lf 9731907719) (lf 106115691405495) (lf 108203214755541699262988326) (lf 3539301)) (node (lf 35736342749213) (lf 127008023044231) (lf 140203907735759) (lf 12885426204)) (node (lf 1925293) (lf 12396716465226540220432) (lf 2023543) (lf 15302197348)) (node (lf 33538930286643) (lf 69825498701911) (lf 141304224555201) (lf 14362173526))) (node (node (lf 113811198828687) (lf 35738356228145) (lf 16175145191) (lf 3391859)) (node (lf 1008911880453079184) (lf 1679555) (lf 132507192107217) (lf 105563719991326)) (node (lf 11611185293) (lf 1761491) (lf 16577650871) (lf 1925172)) (node (lf 855784546461073558) (lf 140202833862815) (lf 3522847) (lf 139653278580836))) (node (node (lf 14429708439) (lf 869299194305052832) (lf 1941613) (lf 3539325)) (node (lf 125355869642914) (lf 14027432133) (lf 974931) (lf 12214255651)) (node (lf 16040468655) (lf 1108007568553951430) (lf 14020088513050675216444) (lf 12885450816)) (node (lf 12550824091) (lf 123710025212113) (lf 3408183) (lf 12550824091)))) (node (node (node (lf 10134560903) (lf 35738356244511) (lf 107598678058756990325784612) (lf 3539287)) (node (lf 10478164998020239958042) (lf 1630279) (lf 69826572574823) (lf 125353990062096)) (node (lf 128104984289447) (lf 14966972559) (lf 1859763) (lf 16107462768)) (node (lf 7084346957107568115856) (lf 12839366271999406604316) (lf 9445881521099733975230) (lf 1925187))) (node (node (lf 11342585993) (lf 106115691372703) (lf 9076870068535266394278) (lf 3457383)) (node (lf 35736342732817) (lf 15637995657) (lf 140203773452463) (lf 15033171996)) (node (lf 1532067) (lf 132506252353743) (lf 974903) (lf 16107503728)) (node (lf 11363716799950966136882) (lf 69825498701855) (lf 3227907) (lf 139652339056726))) (node (node (lf 114910844690577) (lf 11806208975238779568160) (lf 132506789388457) (lf 3424633)) (node (lf 417827) (lf 1794255) (lf 9445818464107210014928) (lf 123155906297886)) (node (lf 3288719399) (lf 1728709) (lf 8389615707) (lf 105565330604086)) (node (lf 1107989974220062870) (lf 140202699579599) (lf 3195179) (lf 139653412798566))) (node (node (lf 118208171532423) (lf 1153027620096835744) (lf 68727060930637) (lf 3441023)) (node (lf 10846928735012479320070) (lf 15906480325) (lf 811091) (lf 548899)) (node (lf 16040452239) (lf 1108007568553853078) (lf 9445872513900345131228) (lf 125357211287616)) (node (lf 68723839311931) (lf 141302345490593) (lf 3440961) (lf 68723839311931)))) (node (node (node (lf 11208351879) (lf 69823350956079) (lf 9003074085041039229092) (lf 3375457)) (node (lf 86441664369572614550798350) (lf 14430101703) (lf 69826572574767) (lf 138548129792016)) (node (lf 1044928033423917192) (lf 62128917192783) (lf 958565) (lf 17046986878)) (node (lf 1466419) (lf 15101305037) (lf 141304359002353) (lf 16107724912))) (node (node (lf 24740957921293) (lf 140200686117023) (lf 9076870067985174806694) (lf 3285391)) (node (lf 12953329823) (lf 114362498449544) (lf 9372022478413690945710) (lf 16107044892)) (node (lf 3288703013) (lf 132506252353741) (lf 7986798679) (lf 12885426228)) (node (lf 1499191) (lf 123710025195735) (lf 3350935) (lf 15772418144))) (node (node (lf 30238650327059) (lf 106115691421873) (lf 893035) (lf 3539321)) (node (lf 1466531) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 15771877406)) (node (lf 4228243495) (lf 5839151175) (lf 17114833147) (lf 123157516910646)) (node (lf 4362543159) (lf 8265145767599913156766) (lf 3457327) (lf 17046683755))) (node (node (lf 1237129) (lf 680003) (lf 132507057823949) (lf 9663905808)) (node (lf 127005338443943) (lf 5436465223) (lf 2056437) (lf 14362001443)) (node (lf 35737416605713) (lf 6241869907) (lf 9335178535360133824700) (lf 131954281152576)) (node (lf 35738221977629) (lf 1153045214564942032) (lf 3195205) (lf 35738221977629))))) (node (node (node (node (lf 1597575) (lf 68723570810925) (lf 1859683) (lf 3244363)) (node (lf 50029859676187) (lf 1859779) (lf 139104127590605) (lf 9664102416)) (node (lf 127005875364007) (lf 14027448519) (lf 2023651) (lf 15302156388)) (node (lf 132504104607919) (lf 14967070875) (lf 14093884496544902529086) (lf 15033172035))) (node (node (lf 7305658333200028598407) (lf 69823216672815) (lf 1892455) (lf 3391845)) (node (lf 8191210140077751713934) (lf 15503777927) (lf 140203907735783) (lf 1376284)) (node (lf 1433773) (lf 62127843418129) (lf 16980549861) (lf 1597608)) (node (lf 3691405331) (lf 1826911) (lf 141304358772929) (lf 123159664394326))) (node (node (lf 113809185431687) (lf 9371810785588751483038) (lf 7584161893) (lf 3457393)) (node (lf 15100813457) (lf 647235) (lf 13577312605488510992432) (lf 11275583518)) (node (lf 11879686285) (lf 132506252353681) (lf 17114783927) (lf 15301640244)) (node (lf 93696104730989123407757334) (lf 123710025162911) (lf 3244315) (lf 15772450916))) (node (node (lf 10256777031044682629126) (lf 106115557105825) (lf 1958123) (lf 3416479)) (node (lf 125905692598437) (lf 7315497029) (lf 958515) (lf 1376419)) (node (lf 91277957943850287122137102) (lf 52232641470535) (lf 2072701) (lf 131953610063926)) (node (lf 12685107379) (lf 6510338081) (lf 3473717) (lf 12685107379)))) (node (node (node (lf 2617434119) (lf 105565801365676) (lf 59930430971941) (lf 3211601)) (node (lf 14631256219) (lf 15369609413) (lf 9298240007368015970476) (lf 13087408144)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 2056403) (lf 1335403)) (node (lf 106114751733905) (lf 68725718605853) (lf 141304358756543) (lf 15435874371))) (node (node (lf 11342520455) (lf 106115691405471) (lf 108203214782563297027211302) (lf 3359079)) (node (lf 53328528793629) (lf 8486466157489704943750) (lf 140203907735727) (lf 548892)) (node (lf 1433763) (lf 15101206735) (lf 1040503) (lf 15436415078)) (node (lf 31339638579237) (lf 53332690001951) (lf 141303419248833) (lf 15772336214))) (node (node (lf 927837191354318991) (lf 35738222010417) (lf 132506789404841) (lf 3252619)) (node (lf 1335331) (lf 1794253) (lf 132507192107185) (lf 10603749406)) (node (lf 15906218149) (lf 1794259) (lf 1693418338862825528) (lf 16107044916)) (node (lf 1107989974220161190) (lf 140202699612375) (lf 3211559) (lf 15772467302))) (node (node (lf 12282159239) (lf 1153027620231151792) (lf 68727060930661) (lf 3359103)) (node (lf 1368103) (lf 14832771277) (lf 974899) (lf 12215148598)) (node (lf 12819226791) (lf 999917328870719638) (lf 14020088513050138345532) (lf 13087801408)) (node (lf 9224227824150620029082) (lf 141302345490653) (lf 3522871) (lf 9224227824150620029082)))) (node (node (node (lf 11208302727) (lf 69823350956091) (lf 107598678076771388835266596) (lf 3178845)) (node (lf 10478164998020239958028) (lf 56630687948871) (lf 62129856897103) (lf 126453501706256)) (node (lf 128104984289445) (lf 16040714383) (lf 1728691) (lf 16912449571)) (node (lf 8855301943827497320616) (lf 15101305051) (lf 9445881521099197104318) (lf 1597547))) (node (node (lf 1187977) (lf 140200686117047) (lf 8781695141208057757862) (lf 3506535)) (node (lf 53328528777233) (lf 15638077637) (lf 140203773255855) (lf 15301640220)) (node (lf 1925307) (lf 123709085573265) (lf 8523800679) (lf 16912810108)) (node (lf 11363716797751741530148) (lf 69825364451415) (lf 3252619) (lf 125359358771296))) (node (node (lf 7674566190327676371080) (lf 11806208975238779502624) (lf 15638241449) (lf 3449251)) (node (lf 811043) (lf 1925327) (lf 9445818464107210014896) (lf 125354929586206)) (node (lf 4228259887) (lf 1810629) (lf 8389615675) (lf 12214362166)) (node (lf 9076653868811560468630) (lf 122609976598687) (lf 3244331) (lf 16108052592))) (node (node (lf 118209782210711) (lf 1597507) (lf 68726792429645) (lf 3473791)) (node (lf 10847144907794593103878) (lf 15906611405) (lf 811059) (lf 1597475)) (node (lf 8781505959783715618958) (lf 9076798001593970114710) (lf 9445872513900345131196) (lf 126456722931776)) (node (lf 33539064504349) (lf 141302345474257) (lf 3522881) (lf 33539064504349)))) (node (node (node (lf 13355835527) (lf 69823350956063) (lf 8707908163813707907236) (lf 3408225)) (node (lf 86441664369572614550765582) (lf 15503843527) (lf 69826438291535) (lf 139647641436176)) (node (lf 1044931881915957384) (lf 53331750412305) (lf 958517) (lf 1376308)) (node (lf 3691421747) (lf 16980386013) (lf 141304359002337) (lf 16912449603))) (node (node (lf 42333143965709) (lf 140200551866551) (lf 1908841) (lf 3342703)) (node (lf 15100813471) (lf 1044949476048404616) (lf 1974385) (lf 16912449564)) (node (lf 4094042157) (lf 123709085556881) (lf 7986798647) (lf 548916)) (node (lf 93694038668630720082395158) (lf 140202833862875) (lf 3416479) (lf 131956428636256))) (node (node (lf 47832446984211) (lf 106115691421857) (lf 909419) (lf 3187075)) (node (lf 1859747) (lf 5436448837) (lf 9445818463007429755056) (lf 131951999451166)) (node (lf 3154436111) (lf 5839151127) (lf 16980599003) (lf 125356540198966)) (node (lf 4362543157) (lf 9371954918371161129118) (lf 3211569) (lf 17047576702))) (node (node (lf 10805764233) (lf 811075) (lf 132507057823917) (lf 86871082516496)) (node (lf 100616656707719) (lf 6376005711) (lf 2007267) (lf 14362632278)) (node (lf 62126769446929) (lf 8255152219) (lf 9445872510601273245884) (lf 138551351017536)) (node (lf 68723839311925) (lf 1013431976714698912) (lf 3227975) (lf 68723839311925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9e056821904a9 0x1fa63ad83790eb9 0x7360e6850b03a9 0x8a40eac5530b11) (w 0x8ec09c47eb8a76 0x169c20242318462 0x189e33386268fdb 0x13f42bd47ef8c86)) (q (w 0xf541b6457b8afe 0x19c42f5457f8a8a 0x1fc61da87ea8bd7 0x187c3f9c6670cc9) (w 0x107c27f84248c3f 0x1096089826c883f 0x70a3fac4950b0d 0x1fe62c487f789e6))) (q (q (w 0x1fee1e583c105b9 0x18c3fec19f0385 0x14a42ae85748fff 0x200e2a283709003) (w 0x19c4337480580da 0x1624404c663100f 0x154c29c83bb0ada 0x203603480089017)) (q (w 0xdbe1b7850906e9 0x190a1bac3c3053a 0x203e26285690fe6 0x4e2408c0bf0105) (w 0x20a117c22f0472 0x10242144239817a 0x19bc33886509027 0x15742d08578902b)))) (q (q (q (w 0x206633385f2902f 0x1b5240dc6610c09 0x207604180c9017a 0x15e240fc34107f9) (w 0x192c27c48218aba 0x169c200464b8b86 0x179632b85e49047 0x1dca412c4450991)) (q (w 0x2fc366481d903a 0x2076041881d0192 0x1782413c2a5004d 0x20ae0e088298bd6) (w 0x742416c2430399 0xb02417c5470486 0x115c20d48318522 0x20d60ed81b69067))) (q (q (w 0x18bc2e1861d07d5 0x152408084388b87 0xa8c21c48378546 0x188631186209073) (w 0x94441dc8190bc5 0xa8c1b9483d8362 0x21062a98584907f 0xe2a421c3c706e1)) (q (w 0xa341ac484587a2 0x21262ae8576908f 0x1622425c2a506dd 0x19c42f8484d8436) (w 0x20862cf8820909f 0x17c2428c4430f6d 0x17940dd48538bd6 0x20f412884e70bea))))) (q (q (q (q (w 0x21560c48138907b 0x57e0b1815f0381 0x20d20b1c3410809 0x139c0d84835833e) (w 0x19c432041b18376 0x215e29485788377 0x18223f7c7ef0995 0x49416485d90c36)) (q (w 0x216e0c8826e90b3 0x15e242ec2a50011 0x16f42ed485f83e2 0x20ac41a45bd824a) (w 0x199c32945db83b6 0x14d42ed482b8bc6 0x151c0e845db833e 0x218e012811c90c3))) (q (q (w 0x4e2432c0ff0399 0xf6440248678ac2 0xb0417682c2900b 0x21ae0a1813890d3) (w 0xdca436c6670bc5 0x3e40e6486f854a 0x8fe11f813890e3 0x964427c84f0cdd)) (q (w 0x21d641d825a90e7 0x21de3a280c90e79 0x1dc242ec28310b9 0x48243cc7a70192) (w 0x36c08e487b8322 0x11b42bd487d81b2 0x220632b865490ff 0x220e2a785f58bea)))) (q (q (q (w 0xef4425488584b2 0x2fc1cf8400910f 0x18be338862e9113 0x74a338c5590b11) (w 0xe2a445c5090a2e 0x3bc013488d8abe 0x7f441e488f854a 0x22462a381d2907b)) (q (w 0x74a41ec1df1079 0x17640924893833a 0x14a41cf88208bb3 0x2fc1e68402912b) (w 0x6ee0dd866e912f 0x19be24a858d104a 0x47a44cc1bb0b0d 0x12f244dc4510206))) (q (q (w 0xbd426a489d8622 0x22860a1819a913f 0xc3c1c082f305b9 0x2282179c403080a) (w 0x73408f811d0482 0x228e28185749143 0x137a452c19104e5 0x22453c4830316)) (q (w 0x1c4368c6c50da2 0x203436948a980da 0x203645486ff0f0a 0x374377854d03a5) (w 0x1bc00448ab81b6 0x11640c8811e915b 0x1e94456876a915f 0x22c64298254915b)))))) (q (q (q (q (q (w 0x19a22f2c5e50cd1 0x17942b648b38cae 0x22d61c8856c8bcb 0x20a05bc0b707d5) (w 0x20242b548b7806e 0x22ee10d81c09173 0x70245ec5f104a9 0x22c629d821b1162)) (q (w 0x95440cc8190cc9 0xda42e08614917f 0xa4421046158bde 0xe442f281b29183) (w 0x18ea2f2c5230412 0x206e25182c91036 0x16d2461c55d0b21 0x231600185d70c9e))) (q (q (w 0x106c210814f091d 0x16fc332856c918f 0x232e0cf81b29193 0x702466c4870835) (w 0x23460ec88cf833e 0x188c30948d38a76 0x188e0d481388c27 0x234a46ac5530ad1)) (q (w 0x157c28c48d38436 0x23662a9856c91af 0x1d9a46dc0e1036d 0x95246ec75f08de) (w 0x237e0da883b9076 0x135c183848505b9 0x1352470c28309ba 0x1ffa471c4dd0292)))) (q (q (q (w 0x238c24847ff8a82 0x159409c48e589aa 0x206640c856a91cf 0xa474c4c10ad5) (w 0x9ba2dac5b70b6a 0x18fa2dbc16f02d2 0xb9c2b448eb8b7a 0x41c31181d091db)) (q (w 0x17042f748ef81b6 0x23c607e81388bdf 0x4922e0c5c10bd1 0x11b42b445e9918a) (w 0x175e2eb8124918b 0xb22479c4f10821 0x192432346078c0e 0x23d6244841c8c8f))) (q (q (w 0x96a47bc4f30b11 0x8dc2c948f98be6 0x239e23588e691f7 0x164a0f7c1a903dd) (w 0x13bc0df48fd8aba 0x90c2cd41bf838e 0x6d4279856c838f 0x16fe2df85e30cca)) (q (w 0x6742f1c21311bd 0x23fe27981b48ccb 0x2342480c03500b1 0x20ec0d949038432) (w 0x241e2378568920b 0x1ab2484c34d06e1 0x64c480490b8412 0x16140dd84c69203))))) (q (q (q (q (w 0x20a641481b4921b 0x1042487c3c707fd 0x87c2c444eb89d6 0xbc426b49118776) (w 0x2264263491389ba 0x245624a85849133 0x216042808710b1 0xaf4160834108b5)) (q (w 0x246632b8674922f 0x91e093812b048d 0x246e2b588b30c51 0xdb248ec3c306d9) (w 0x17f248fc351077a 0x940e945fd8cc2 0xc4425d49218046 0x127c25088589247))) (q (q (w 0x249e00b8082924b 0x10a2494c3bb0fd5 0xce4202492b89e2 0x18a2497c3a1125b) (w 0x246431946298cae 0x1d343fd86c89233 0x192431a47fb8e82 0x24c61e384028c6b)) (q (w 0x100a455c0731155 0x43a499c3350786 0x74406d816900de 0x11bc2b54935839e) (w 0x18ae324862a926f 0x8b4119818d0271 0x195249cc27104ea 0x22ce2b686559166)))) (q (q (q (w 0x24ee2a38237039d 0x5bc0e580210215 0x24f623d85768397 0x10e2435c16b10d5) (w 0x924136493f8032 0x250e2a184389283 0x2124a2c2f10809 0x2ac04a8097007a)) (q (w 0x2162a18434807b 0xdba4a3c3bd06dd 0x13ec47d4949878a 0x18c36f494b89fa) (w 0x14e4488494d8ece 0x202e10f880a929f 0xb1211fc241047d 0x10242154241887e))) (q (q (w 0x254e1e2880292a3 0xda633c861306d1 0x184e07782130399 0x17da33cc495098d) (w 0x5a40e645f78bf2 0x255e204842c92ab 0x164a4acc14f0af5 0x1134161495b91ce)) (q (w 0x8bc139495d8682 0x195c319495f8186 0x195e0de88aa8c67 0x2586106820b0271) (w 0x258e09381310421 0x5b64b0816d11f9 0x9ca4b2c5110b25 0x7324aac23312aa))))))) (q (q (q (q (q (q (w 0x17e42e64967846a 0x22e645c81d48b9b 0x24424b4c2a712b9 0x12bc47349118aa6) (w 0x16524b5c5990b2a 0x87c439496d8426 0x14142cc48739222 0xeec0ea45978b2e)) (q (w 0x72e06d81ca8b33 0x6aa086c0db0219 0x119c25e496f81ba 0xabe14182ae897b) (w 0x42a25cc4670971 0x36c088410b81b6 0x43e06d810e8223 0x123225dc4670975))) (q (q (w 0x1194247448d88ca 0x12462328490891f 0x3aa074c0d901d1 0x36407640eb81b2) (w 0x2276233889c81db 0x21aa0d5c1ed0355 0x119c49141ed81b2 0x3d606980f490d7)) (q (w 0xd2a07bc0d301ed 0x9ec14d434b84fa 0x129622f84a48537 0x128a145c2790515) (w 0x147c41a44a388be 0x226e019889a906b 0x2302456c71d1159 0x149c47a48c18a56)))) (q (q (q (w 0x1fd629b87f491eb 0x2132491c52f0b11 0x147c2ed484d8a76 0x22ee29d88ba8bb7) (w 0x1662488c5391221 0xa0417945998a72 0x23be2a588ee85e7 0x19ba470c12d11c1)) (q (w 0x9a40b6466f8a62 0x21ce29c887282db 0xa492c45f1249 0x16e400145bb8b76) (w 0x4962ea81248007 0xb220b3c5dd02cd 0x181416445b98c06 0x177630482c88bab))) (q (q (w 0xd2a164c60b0591 0x193427c434b8c22 0x19240b344f98cce 0x17262fc85c882cf) (w 0x4922dcc65f0b71 0x19842ea41258cc2 0x174632785d08bab 0xd2a2fcc64f0bfd)) (q (w 0x18f4001434b8c9e 0x17fe30d86008007 0x17722ddc61b0b75 0x1e6400445dd8c36) (w 0xb4e16980088c03 0x22142c2850011 0x1bdc00442818502 0x18163cb80088c07))))) (q (q (q (q (w 0x2213bc2770011 0xa1c00442838506 0xb361668008850f 0x2216cc2d90011) (w 0x1e3400446098e4e 0x18463b780088c17 0x2230dc7a10011 0x1e74004463d8f4a)) (q (w 0x19363c280088c93 0x22327c7590011 0x1e24004465f8f22 0x199e3a080088cc3) (w 0x22347c68f0011 0x1bec16e40098d62 0x1e00382dc8d63 0x180216ec7110d61))) (q (q (w 0x3740d546018e22 0x180e06786028357 0x9da302c70f0c09 0x37c14342778df2) (w 0x18263738608850f 0x1842305c7070c15 0x1c6430d46118de6 0x18f638e863c8c37)) (q (w 0x1932324c7150c91 0x1bbc327464d8dfe 0x197e385865e8c9f 0x199a330c7030cc1) (w 0x1a0c34746678dd6 0x2635280088d07 0x5b2347c8ef0399 0x1bc308416d84ba)))) (q (q (q (w 0x1ac6441825a8d4b 0x25a237bc21f1109 0x7fc35f46fb8062 0x6842f4470f83fa) (w 0xa4416241a38346 0xa022f4c34108a6 0x18c0e1472780de 0x148449b47418432)) (q (w 0x1dbe01d85e88eb3 0x1e16080854b0871 0x76c33d85ef0385 0x18c0cf82291252) (w 0xf2400347898a66 0x5442bc478d877e 0x66a3cbc48d0f23 0x2442b4479982d6))) (q (q (w 0x17343f9809b0eb2 0x8a4494867b0ce6 0x24623785530776 0x47404dc14301d9) (w 0x1e7608184511136 0x1e8611481db0ffd 0x67c2a7882b0369 0x8fc43047a583b6)) (q (w 0x17d62fa82549057 0x22160ef81fd0d61 0x87c2fac5f50a9d 0xd0422c82c29137) (w 0x7740ef873a91df 0x113c25384d6926f 0x1d3c24a874892e3 0x87c10c876a92e7)))))) (q (q (q (q (q (w 0x1d9c0cf874092eb 0x77444187e692ef 0x1c9c14182c09107 0x111c3a3497980de) (w 0x111c3f1497b8e9e 0x111c3b3497d8f9a 0x111c3f0497f8ebe 0x111c3e849818f96)) (q (w 0x80c35449838886 0x3fc142498583fe 0x1e5c2ba49879116 0x146c28e87ca8f2f) (w 0xf2419a83fc9313 0x147428f87469317 0xd6417a8796931b 0x14a4400855d131f))) (q (q (w 0x14840484991873e 0x67c41487fe8123 0x18224c9c21903b2 0x1bc333499580de) (w 0x26660fe87e6932f 0x10d423f80fd11cd 0x150c25389710b26 0x10d207ec4550816)) (q (w 0x9ca4cdc4a70202 0x5b64b0816d0476 0x9ca43ac8750365 0x5b4138499d8466) (w 0x267e249858682db 0x219a2fdc5fb0515 0x219e2bd85790292 0x19c24d0c55d0b29)))) (q (q (q (w 0xc8c16443a98752 0x11c426242c9863a 0x269628783729347 0x26820d3c1a70385) (w 0xe3443f49a78a8a 0x26a6236884890ff 0x16324d5c2f70919 0xaf24d6c229076a)) (q (w 0xa742bf49af8542 0x26ce1d188469363 0x7024dac0070c21 0x16c1b849b789e6) (w 0x26ee2d089a09373 0x10a24dec46d0989 0x16224dfc409092a 0x104c38242238446))) (q (q (w 0x7124e0c0d101ae 0xd3406980d51372 0x1d603a884a9373 0x1f62425c46f0821) (w 0x270e22e84630ad6 0xdba4e2c5530eb1 0x56c2c349c787ae 0x168442449c982ae)) (q (w 0x273603b83729397 0x55c0aa89b71391 0xcb42dc860c936f 0x1524151836c865b) (w 0x273e2ce88c28c1b 0x269a4e8c4610825 0xf643c049d38b3a 0x4421649d58d9a))))) (q (q (q (q (w 0x56c0aa89508023 0x2766315865893af 0xa2a008c00f0021 0x129c26e428b85be) (w 0x2776204841093b7 0x1db2044c0890139 0x2763cf879b0b56 0x277e10b855b1245)) (q (w 0x27e0ab8159013d 0x1b2a4f0c2a30865 0x14c44ab49e387b2 0x274622e89d092af) (w 0x1daa4f2c8f30ad5 0x85412a49e393c6 0x56404441f583ea 0x566003860a8113))) (q (q (w 0x254210ac34d107d 0x36414049e78a62 0x27ae02d836e93d3 0xdc24dac77b1369) (w 0x12b446149ed8a2e 0x27c631a865893df 0x10d24f9c0ef03ad 0x1932083c4ab020e)) (q (w 0x128a255c7af000e 0x27d62c4858b0a6e 0x1534152807906e5 0x27e614682bc93ef) (w 0x18ec10b855b13e9 0x162a4fac5d510b2 0x24642c5c58d09d2 0x70c279884c8b1b)))) (q (q (q (w 0x25aa4fdc5eb100e 0x256a4fec5a50462 0x16940c681870462 0x18361a6860c92b7) (w 0x27fe0f8821304dd 0x1134500c2a30585 0x86c45f88d89407 0x28162b08576917f)) (q (w 0x18e2503c00713d1 0x206412a4a098bde 0x282e29d85869033 0x26d2506c80703a9) (w 0x4e2507c3d107ae 0x1922508c18d030e 0x70a509c7d7000e 0x27ea50ac5f10bd6))) (q (q (w 0xa8c1b749fb8a76 0x37446b82dc942f 0x27ea46bc2870506 0x5c408549fb8436) (w 0xb0a50cc4390866 0xb0a50dc02d068a 0x5cc25c4a1d8612 0x28864d388c3143f)) (q (w 0xdba511c0150579 0x2392512c2a500f2 0xe8c4004a27895a 0x23ac2524a298902) (w 0x3cc0e248eb81e2 0xc0417e84289457 0xc061e7836c85fb 0x15aa4cdc44f1335)))))))) (q (q (q (q (q (q (q (w 0x110c2a74a2d83fe 0x28c603280f6945f 0x20c519c0310c11 0x28de1978402946b) (w 0x154c4074a398796 0x13e4339480f892a 0x12542a9890c9477 0x12e42c9490d8a6e)) (q (w 0x28fe3f98758947b 0x11bc3ac824f098d 0x2460318090849f 0x14618a801b00a1) (w 0xaf2520c30f055d 0x154c44c4a4386ae 0xe7c2bd489988de 0x28d64ca8a34948b))) (q (q (w 0x1c7c0ed8a478e42 0x292e03486089493 0x15d2526c3a71245 0x77c38f4a4f8b52) (w 0x292652480c90e46 0x9c2528c47b0ae9 0x1ac11a895512c2 0x8dc2a3816c92ab)) (q (w 0x2584508899c82db 0x256a49cc9390416 0x210a529c543094e 0x5c49f484380da) (w 0x295623e84de927f 0x1a452bc0310105 0x1ca252dc6c714b3 0x187c1f54a5d86f2)))) (q (q (q (w 0x1a9c1c887368c3f 0x29864fb860894bf 0xdc2531c3790e52 0xd3452e4a6580e6) (w 0x111c39a4a6394c6 0x133c4e54a678e5a 0x23f4257896104de 0x41608281cc899f)) (q (w 0x7542a988c90ce5 0x25a464c3910412 0x298c39042e985d2 0x2926524872b03b6) (w 0x24e2531c5a111f9 0x222c1b94a698b56 0x643044a6b80e6 0x29be19484ca94db))) (q (q (w 0x162a538c0310509 0x1c40414a73892a 0x2926524871e94eb 0x1cbc53bc4450e69) (w 0x29ee29c81d494f3 0x12e253ec34d06e5 0x840874a7f8626 0x245629b89149503)) (q (w 0x212e20485211095 0x125448a81bb0989 0x27b64f681d08377 0x137a541c29106b1) (w 0x1e453e4a858682 0x10242208412950f 0x2a2e1a084029513 0x1462546c5eb0ca1))))) (q (q (q (q (w 0x23a42c34a8f8816 0x24441dd836891d3 0x150413e827b00c6 0x153c4ec841086d3) (w 0x9e428e844713b3 0xd0c1ff4a9184fe 0x2a5605a86ae9527 0x22f254bc46f1521)) (q (w 0x1e8c2a9821b0c96 0xffc1fe80a90b46 0x7fc0cf827f04fa 0x2a6e1bc87829533) (w 0x12cc54ec29f0865 0x129c2c84a9f8a86 0xd344024aa18a86 0x2a8e18d83fe900b))) (q (q (w 0xffa552c0bf0119 0x2782553c3c3065e 0xec39249e18a92 0x12b41e485969553) (w 0x2ab605e808c9557 0x153a557c54906e5 0x154c27c8ab18ca6 0x2ad60a780e89567)) (q (w 0x1e6a41fc549107d 0x15da55bc5af152e 0x1224293855d041a 0x192c29d87a29573) (w 0x9fc13e85510aba 0x2af62e0862c9577 0x6d255fc29d06e5 0x285412a4ac18bc2)))) (q (q (q (w 0x21362a9884c942b 0x18c3ff85410c29 0xf1436787830432 0xe9c13e827b079a) (w 0x154c51d884c9587 0xe9c56187a30a76 0x148c0cf827f04fa 0x25b62a8896c958b)) (q (w 0xdc2563c9190851 0x1232564c36d0046 0xaac1b74acb85ea 0x86405982588557) (w 0x2b3e0108372959b 0x2a9655280690149 0x287e2c88a1f0b29 0x6d2568c2910835))) (q (q (w 0x67c2918ad383b2 0x2b5e017811e95ab 0x1a56cc1fd0369 0x14a44d94adb87ae) (w 0x23a56ec34d1367 0x2321c4c5610712 0x2b741b7838715b6 0x6d256dc071054a)) (q (w 0x2ab40414adf8412 0xa94018836f070e 0x67c39f4ae180e2 0x154c426867309f2) (w 0xe9c2a2851b0f46 0x2b6c1b783730f3e 0x9fc13e8795054a 0x1db41a680710a6a)))))) (q (q (q (q (q (w 0x2a6c3ab827715c2 0x7a40a8820e909b 0xe7c1c485790aea 0x1cfa56dc24b0a52) (w 0xa9c1604ae18a3e 0x1e2c3c7829115c7 0x1e9421f8447088a 0x2b84018873f03fa)) (q (w 0x9dc56d85a90f36 0x1e1c35787570a6a 0x30c2004adb909a 0x7a4047808b070e) (w 0x2b6c3b685ad0af2 0x21343c3839f0a52 0x149c52843898712 0x102c081894294a3))) (q (q (w 0x138c2a74943854e 0x14d40ee821b0fea 0x16b4064840095b7 0x221e038888695c3) (w 0x10041ff83410b61 0x16041b486cf017e 0xe0c1c3879f0496 0x96c10186ae86d3)) (q (w 0x1e6c3468a9502fe 0x10041ff85a30686 0x1d021c3c383070e 0x1b3c35787e710a6) (w 0x21b40da468d817e 0x7fc34683870be6 0xda43d1873f033e 0x1e7c0ee851b0a6a)))) (q (q (q (w 0x1d21b4c8870f06 0x2b1439f4387878e 0x21a4003488783ba 0x10fc552801f0096) (w 0x23c4c287a503d6 0x14d43ca873f011a 0x1e7c44380310a36 0x21343c3838906d2)) (q (w 0x6d2046c75704ee 0x7a41384369833e 0x1a40e1808b0426 0x1e8c2d3808300b6) (w 0x17842f5864b0aa6 0x67c0ed8209036a 0x9fc13e873f0d5e 0xc4064851b0a6a))) (q (q (w 0xe243cf808d0eda 0x1d5c13b884d0f0e 0xe261a68a82811b 0x9da426c4590e49) (w 0x5bc1394887800e 0x11ec502416f8236 0x221e3ca8886940b 0x23ba54ac6510a9d)) (q (w 0x1c41554aa58076 0x2b1622b87248557 0xffa4f8c9f10a9d 0x149c49e4ae58796) (w 0x2b9e10d8252927b 0x2ba61df85630715 0x2bae184830b0b2d 0x1abc104851f0f49))))) (q (q (q (q (w 0x2bb629a839f0f3e 0x1e3c148829f0575 0x1e2c576843f088a 0x1e7c0ed8535152e) (w 0xe741cb8887073e 0x1e2c3b7872495db 0x1dbe14f878f0886 0x221c3b78aa90585)) (q (w 0x1dbe21f839d072e 0x2ace13f827d1565 0x32436788830ed9 0x168c1e48403112e) (w 0x1e6c3b78ab30f46 0x221c357820915da 0xe7c1cb839d0f3e 0x147c0ed819f0a6a))) (q (q (w 0xe5c19788868edf 0xb0a3b7c76f05de 0x1c9414e8aed8076 0x1a344418783087e) (w 0x1abc3b686cf03fa 0x67c29a80c9017e 0xffc39f851f03b6 0x2bbe39f876f065e)) (q (w 0x185603186150f41 0xf0c36787a30f06 0x2bbc1d383cb0792 0x1cfc29a827d04f6) (w 0x9f413d861495df 0x1a440846158a6a 0x24b2578c2770062 0x1db444385a70192)))) (q (q (q (w 0x18543d18ac3077e 0x1dbc0ed8af10d9e 0xe9c3ab8aef0e7e 0x154c51d87ea8c2b) (w 0x2b0e29a827f04fa 0x221c5618add0f3d 0xf141de86cf0f46 0xe9c30a8783078e)) (q (w 0x2bbc39f851f033e 0x143c2ba46158eae 0x14a417682f106b2 0x221c1a7888c85db) (w 0x6d410486ae911b 0xe2c2a8864b0bc2 0x147c13f827d069e 0xff455b876c9587))) (q (q (w 0x2a5c3cd833d1532 0x2a6628f81db0a6a 0xce401882410f49 0x211c14286af0412) (w 0x2a643c5852b0526 0x185437c8ac3110e 0x76c28f876f15de 0x1d5c29a873f033e)) (q (w 0x7f43464a99811a 0x2b841ff86af0eda 0x76c0cf85350672 0x2b743c1468d8ede) (w 0x2a643cf888d0d1a 0x1dbc0468aef0c2a 0xf8230ac7570e7e 0x86c0e1468d817e))))))) (q (q (q (q (q (q (w 0x22360ff81b28edf 0x135a54cc33109b9 0xaea55bc4df0616 0xcc42298ac38522) (w 0x12c426b4aef853a 0x2bce05c825495e3 0xdbc01883090579 0xd5c1698af580e2)) (q (w 0x1c413b4af7853a 0xde457b878295f3 0x1be41cd83a3110e 0xb0257bc6150f0e) (w 0xc415287a5087e 0x1cfc13b86af0412 0x146c3ab853506ae 0xde43c18af70f3e))) (q (q (w 0x23aa57bc6150f0e 0x155c4ab842901c6 0x189c27c862f082a 0x153c55986530ca2) (w 0x9f4163827b0886 0x9fc13c87930dea 0x67c29a8a970a36 0xde43c3427b8eae)) (q (w 0x9da37ac615058f 0x1e4e1a68af910de 0x1e3c148827b0f15 0x1e4c27d854906b2) (w 0x1cfc0ed8af7069a 0x1e1c54d879f0eae 0x110c208427b8c2a 0x4823c9c27f04f2)))) (q (q (q (w 0x1e6c01d8a0309a2 0x1e3c070843f088e 0x1e4c20b84110e4a 0x1e0c13f82790c4e) (w 0x1346236851d0dea 0x3bc41f805b0389 0x221c21d83510f27 0xa8c5018331099a)) (q (w 0x111c3cd84810076 0x9e42088725087e 0x147413d853504fe 0x11b43ab81db033e) (w 0x1e0c2a484d10bda 0x144c3c944cd8dea 0x10fc15184330876 0x1d5c0ed819f0a6a))) (q (q (w 0x153c37a87830a92 0x1d5c0ed851d0a6a 0x1b3a3c9c6530bda 0x221c4d68351108a) (w 0x124c25384a90f46 0x1e1c04684810f26 0x1e0c57b85350c2a 0x2aec26886730dea)) (q (w 0x9ec0cf84cd0c4a 0x2a42046c7570a3a 0x1e3a266c7570a6a 0x13343cd808d145e) (w 0x14d423684d10ca6 0x2363ab81db0a3a 0x9ec57b859d1001 0x7f405c88bc899b))))) (q (q (q (q (w 0x14a42be86af1576 0x9ec57b86150f0e 0x86c3ab81db033e 0x147404684cd0f46) (w 0x2e446f44d18eae 0x86c26881f10d5e 0x76c0cf86150f0e 0x23426687a30eae)) (q (w 0x2aec56044cd8a3a 0x15ec0f885290aea 0x2bdc25f84cd013a 0x67c28e827b0ace) (w 0x276046875703b6 0x1d5c29a81f10f49 0x1334294857c899b 0x153c3288abb15ee))) (q (q (w 0x9ec0cf81db0a6a 0x2743cd84470eae 0x1e2c39f851d011a 0x1e0c57b8388811b) (w 0x9ec04685270dea 0x2764fb8276811b 0x2aa416082a504ed 0x13361a8837084f7)) (q (w 0x106a268c52b06b1 0x14042898421156a 0x1bd61a082c48c2b 0x9ee13d82c70f05) (w 0x2a0c03d89870c29 0xb1e295808d0df2 0xb1c1fc80810589 0xfe60378a56858f)))) (q (q (q (w 0x23413d82c704ee 0x2524218888a84f7 0x2b1413d42c792a6 0x10c6080872484f7) (w 0x23404ec34d0139 0x1e4e1bc87830eaf 0xb12422c2370399 0x1c941a088bd8076)) (q (w 0x1e2c223879b11d7 0x28be3c9878704f6 0x20c52bc06f04ed 0x23ac3c34a91811a) (w 0x1e2c54b879b0f26 0x222a475c1df04f6 0x1e3c03989530862 0x14bc29887830f46))) (q (q (w 0x1e1c04688eb0a66 0x2aa454844318f26 0x1e1c218876d0192 0x21343cd44318f26) (w 0x3243b681df152e 0x1e4c3c38aa91522 0x1e6e218827b0f16 0x1e8c3c78073058d)) (q (w 0x14cc29785310f06 0x1e1c04684310f36 0x122c2ba42c78f26 0x269c443823f0742) (w 0x167c154850106a2 0x15744a98949078a 0x1e0c3d1878f00e6 0x1be4299852f0a62)))))) (q (q (q (q (q (w 0x1e4c3c3808d0f2a 0x122e21f8a2e8863 0x1db435781fd1135 0x1e4c3c380a90192) (w 0x10c413d878b0a3a 0x20a3cac2c70f3e 0x14a41ac479b9552 0x167c400484d873e)) (q (w 0x1e543d18887873e 0x11b404188110d9e 0x153c32986270822 0x1e1c13f82791552) (w 0x9ec3c5851d0f26 0x122c163879f0862 0x1db4064879a84f7 0x1e4c3c3827b03be))) (q (q (w 0x74a13dc08d14ae 0x9ec39f42c78202 0x5c00c8a6a84f7 0x19940e644318a9a) (w 0x3fc392448b83a6 0x110c44d4665811a 0x151c2a587a30f1e 0x7f4332848b011a)) (q (w 0x1b3c3b686af03be 0xfe440880a90192 0xa443c5851f0062 0x9ec37c808d0e4e) (w 0x1d5c3c1853304ee 0x2743c1427b8e7e 0x23413d878706f2 0x27601d8082811b)))) (q (q (q (w 0x27ba13dc3c50b21 0x534074448b8792 0x71e2a381c6829b 0x168c1658335144d) (w 0xdc415682848ccb 0x2152357c54906de 0x152c0e746cf8306 0xc4400c82ae8df3)) (q (w 0x8523abc2bb058a 0x58407a42158a92 0x19fa3b6c429085a 0x70a05dc0bb0166) (w 0x23a270c4e709c2 0xce4003408f83d6 0x79409c41eb865e 0x139e2bc857502a2))) (q (q (w 0xe220d1c1a30369 0xd4418043898a56 0x23c05143018a8a 0x154c10488b4811f) (w 0x1e3e039836e8f17 0x12e23c9c39d108d 0x22320bac175062e 0x20ec18bc0d101aa)) (q (w 0x1e56374852303fe 0xc5a3cdc03b0dc9 0x1dc36143178a46 0x1e8e03983728f3f) (w 0x10aa41dc4590dc9 0x1bc0e94847892a 0x1bc301485581fe 0x22d60568254911b))))) (q (q (q (q (w 0x1c6a475c34109b1 0xe3446249498aa6 0xa8c4ab8708918b 0x180a4abc0d3052a) (w 0x10c404149a78f1a 0x289e2f58a9493df 0x180a444c3cd1111 0x2f41384a2f800e)) (q (w 0x129c2a188fc94af 0x34c0ee88ba9523 0x7c42be4a9781aa 0xca43404a9b88da) (w 0x2aa60bc818f0992 0x28ba2c6c58d0855 0x2ace38683d107ae 0x211e06b80d3108d))) (q (q (w 0x1b9255ac313000d 0x8243514abb88a2 0x34406a81b91583 0x2b1643686e90a46) (w 0xc5a57bc2371149 0x2a6218bc6e903be 0x2b040d94a99895a 0x148c06a80d11583)) (q (w 0x180a57cc86d0dd2 0x2bee11b81cd01fe 0x110c384879d0c05 0x1b9401d85e90e0a) (w 0x1b0a57ec3790e02 0x8dc11a871b0b32 0x16bc1394aff8426 0x2bfc1bc87010192)))) (q (q (q (w 0x1b9437686f10322 0x19cc37481db03be 0x148c57e854f158a 0x2bf656286530dd2) (w 0x231c20d82f10589 0x14ac148840b0076 0x111437287050e12 0x1c342a7843f088e)) (q (w 0x194c37485230ace 0x2b1657e8713158a 0x223601d888d0105 0x1bc41bc87010192) (w 0x76c0ef86e50dda 0x1c02562c6e9158a 0x234c38d83791112 0x1b0c3748ac50e2e))) (q (q (w 0x35406981c500c6 0xf2c1e08a2e9113 0xe7c202840105da 0x12bc4b04afd8e1a) (w 0x2bfe1bc8700895f 0x222437880bd15fa 0x34c0e280630d86 0x2226562871701aa)) (q (w 0x2b1438b85ad15fd 0x1c6c2cf8afe9603 0x222458086f111a6 0x1ba4562871701a6) (w 0x17b443688349113 0x222637480d11112 0x2b84580c3090809 0xbd437880070192))))))))) (q (q (q (q (q (q (q (q (w 0x180c351884d03fa 0x29142bc850f0abe 0x14a4374870d03e2 0x2a0c3cb4b03873e) (w 0xc241f0834f0abe 0x10140b6893905da 0x33c0648ae112aa 0x5b61cf85290e1a)) (q (w 0x269a49cc21f04a9 0x111c38949558e1a 0x121c24087051382 0x54411f89a112aa) (w 0x151c410880108da 0x147c294870d019e 0x2bf24aac39f0dd2 0xd0c34049a7817e))) (q (q (w 0x24e405480b1080a 0x255438d89a70d86 0x18ac2f9816d0de2 0x2c0c0d985e710da) (w 0x3541bc8701073e 0x2b1438b835b01a2 0x222437686e90a3e 0x7f40bf88748bcf)) (q (w 0x2a406386a30d02 0x1bc438986e5111a 0x34406a85ad0b52 0x1ba428f8ac50e2e) (w 0x2bfc2f388890dda 0x5b62d6816c8bcf 0x1c6c2a3823714c5 0x34c21588470926)))) (q (q (q (w 0x2b5c301487581ae 0x22260c8844f0202 0x1bb4378816d15fd 0x1c5c2f381db03be) (w 0x14cc1ad86e9158a 0x26e41ec86c282db 0x22363868a2e8bcf 0x27041f581f110fd)) (q (w 0x170431386210372 0x35431c86310c6e 0x18de374851f01a2 0x255c384810114d5) (w 0x1534206863710ea 0x31434083290152 0xec04180c90e02 0x10360b686fd00e6))) (q (q (w 0x162a31bc40b106d 0x19dc0dc8aa913fe 0x18bc31a85c10c82 0x1c2443a84950c72) (w 0x35420687050c6e 0xed4297851f01a2 0x32438082390d86 0x2bec38d803b0106)) (q (w 0x1bc40b686fd00e6 0x76c37686e503be 0x18dc38448378dd2 0x20dc22384450e0a) (w 0x1ba40ed86e50dda 0x2ad231bc16d0dfa 0x20fc1b7886906a2 0x10cc3018071127e))))) (q (q (q (q (w 0x1c342a4840b0546 0x211a41bc16d0dfa 0xc04328871b0c5e 0x21a418480070a9e) (w 0xa94018836f0586 0x5b437e870d00e2 0x111429886e90a3e 0x211a41bc8370e12)) (q (w 0x14c4374851f13e2 0x20dc3014847888a 0x1e6c43448378c6e 0xc0446183d5111a) (w 0x34c4f389570926 0x151441b8705088e 0x1bf431b88470e36 0x7c44d4487582da))) (q (q (w 0x170431381b31382 0x1c6c43a86390c62 0x147c06880d5108e 0x111c31b85290dd2) (w 0x71243ac8370e0a 0x16c03986ed0a6a 0x5b437e80d501a6 0xd44184888c927f)) (q (w 0x21a449f883f06de 0xa8c2f7879b0586 0xb024aac16d0dfa 0x18b420a82890f36) (w 0x21d438482a312aa 0x18dc41b8705088e 0x5b437e80d701a2 0x18de38986e90a3e)))) (q (q (q (w 0x135c26f830b0979 0x8b409c84830617 0x1e6e38680cf0466 0x9bc0e680f912c1) (w 0x644444879b8f36 0x1bb4378807315f6 0x33c0ed81df0dca 0x5b437e86e90e1a)) (q (w 0x64457d879a906f 0x18dc372870d019e 0x1e6c44486e48f37 0x1514267479b8c6e) (w 0x2f436182290e36 0x6442ed821304e6 0x34438680cf01a6 0x14a40b686fd0dd2))) (q (q (w 0x1b943cd86ed0c6e 0x6cc0fe86a2899f 0x147c06880d50f37 0x7f457948758dd2) (w 0x24c2444c6e90d46 0x2b434086c3068e 0x7f412a80a9016a 0x1a060b686fd0dd2)) (q (w 0x17cc44487010d46 0x133c378887510da 0x15d243ac637106e 0xf3c44684810746) (w 0x5b437e855d07aa 0x5e405c88f89113 0x6cc26f86a310da 0x15dc2ba81f105de)))))) (q (q (q (q (q (w 0x1ba428f80d101aa 0x14440e848f98902 0x2acc2a6870111f2 0x86c36186ed078e) (w 0x1bf4444871b043e 0x18dc41b852902da 0x133c37888750426 0x1bb42a689ec906f)) (q (w 0x20dc4e9871b0436 0x133c37888750426 0x133e31b816d0dfa 0x1bf426780710c05) (w 0x18de55d84cf82da 0xbdc1e783d51119 0x124c2bc88490b22 0x18bc0d9842b03e2))) (q (q (w 0x34c32e86510b82 0x147c06b80d101aa 0x14c4267843f0dd2 0x15740b686fd0a8a) (w 0x10fc374851f0a9e 0x211c38d8531099e 0x14a438986370e12 0x115c2068704906f)) (q (w 0x10fc0ef86f10dca 0x76c3768531099e 0x1c2438986e9106e 0x1cc48483a70c6e) (w 0x20dc0ed86ed0a9a 0x1036374816d0dfa 0x18de2a680731211 0x1c5c206883b099d)))) (q (q (q (w 0x124c0bc84d6881b 0x10fc236858504b6 0x153c2b583e507d2 0x147c297855311b2) (w 0x201c37481ff03be 0x21b432985f30bc2 0x103418b85c10cda 0x1bf449f821487cb)) (q (w 0x5e448943e982da 0x10bc12d843f0926 0xa540598531085a 0x1b0c38483cf111a) (w 0xfa448489b106e6 0x151449f8805069a 0x35c06983e50e36 0x7fc0ef816d0dfa))) (q (q (w 0x178431785eb0dd2 0x103418b886d0be6 0x1e544b6856c87cb 0x2a2c1fe80a9071a) (w 0x5b437e8545078a 0x1ba40ff81df0a3e 0x103418b85c10cda 0x133e1f287010682)) (q (w 0x1c6c46c838d0711 0x153c2218705099e 0x147c0b686fd0a62 0x194c37481ff03be) (w 0xc5c2e0866d10da 0x1e7c10a4705881a 0x18641ca8681043e 0x1bb4175837d0696))))) (q (q (q (q (w 0x2a5c46c856b0c96 0x406a852f0aa6 0x147c0b686fd01ae 0x17ac37481ff03be) (w 0x19b443685f30bc2 0x1c0420683170b82 0x6382870907ca 0x600084cf0e35)) (q (w 0x34406a85e50d45 0x170456043178dd2 0xdcc14a842f0c72 0x34406a80d3127e) (w 0x147c0b686fd01ae 0x256c489434b8dd2 0x22342168493087e 0xdcc1e782950696))) (q (q (w 0x34c2a289b11006 0x1bc406b870d019e 0x5b437e834d0002 0x1c24298893f0c62) (w 0x103457c85ed07d2 0x35e20683171292 0xc5e1ce83971119 0x10141de833d1119)) (q (w 0x5b437e89330802 0x5b437e8933062e 0x1c0406480d70e02 0x600086f101ae) (w 0x1bb41a689f70c05 0x1ba400080d783b6 0x1bf2000c16d0dfa 0x35e374816d01ae)))) (q (q (q (w 0x123a18bc1f104e1 0x11142a742f785ee 0x194c1f487090a62 0x147c06b8af90bda) (w 0x103400087130dd2 0x35e48c89148003 0x7321a5c073157d 0x3fc1f2c08304ca)) (q (w 0x1cc1b986030032 0x5b437e854d069a 0x24fc11c43e98002 0x8a42f586c30076) (w 0x34c41a85db0bc2 0xfa437681db01a2 0x21b43cd43e98dd2 0x34406a893f0bda))) (q (q (w 0x103637481df0a3e 0x180c0b689f70df9 0x17842f588bb0dda 0x354068851f036e) (w 0xfa437881df01a6 0x1bb420689870dd2 0x6dc2f085eb1176 0x34c1f486f103be)) (q (w 0x147c06880cf01aa 0xd3437e43e98dd2 0x3fc166440d82da 0xf3c1ea81cd111a) (w 0x103403988030b1e 0x40b686fd019e 0x6da067c3e90e36 0x76c28f80d101aa))))))) (q (q (q (q (q (q (w 0x103637480cf0dda 0x17842f589030bcd 0x34c2d086f1081a 0xfa438d85450002) (w 0x1ba40ed816d0dfa 0x606786ed0a6a 0x16c1b982a50c05 0x34c2f085eb038a)) (q (w 0xfa438d854501aa 0x1bb429a86e903b6 0x5b437e834d019e 0x1bb40ed8ac081a7) (w 0x35428f80d1019e 0x438b80d30dd2 0x28402840018dca 0x2862d08ab880a3))) (q (q (w 0x262a067c59d1521 0x110c4f340d18b46 0x3562a1899a81a7 0xbb20b6c52b1505) (w 0x149c50242ed85de 0x10362a68a8687d3 0x26fa217c53b1359 0x15043a0448f8882)) (q (w 0x179e2a68a6a899f 0x1e2a301c2d70cc9 0x14d43d246198a46 0x19962cf89908c73) (w 0x2882340c53b136d 0x60c0b746a38a8a 0x1b0e2228ada82df 0x226a372c51f1109)))) (q (q (q (w 0x14d444146e98a5e 0x1bc629786f68ddb 0x10ea37bc52113c9 0x123a21bc4370a0e) (w 0xcc3ce443b8a6e 0x18e628f8638891f 0x163237ec5231191 0x3940db458d8a6e)) (q (w 0x1c162cf88c28e03 0x14940db8abd0829 0x5663e381588e13 0x1c3601780ff0239) (w 0x1ed2389c0710c79 0x1b8a1d7c3b5075e 0xeb61d786d3075a 0xebe29985350eb5))) (q (q (w 0xb1a38bc03b023d 0x1a0a38dc50309f6 0x10023a0c699000e 0x584264478b9602) (w 0x941b7479582aa 0x641b7479b8042 0x20542a7479d802a 0x14bc0ed87eb0f3f)) (q (w 0xb9c23988588f4b 0xb9e00084150826 0x20de2a482a3123d 0x20ee2ac83b70b09) (w 0x41db83b910b1 0xf6000803c908f 0xa424c0011249 0x42da40038002))))) (q (q (q (q (w 0x16ee00085ba8b6b 0x16f22ecc0010bb1 0x42eb45bd8002 0x49600081248baf) (w 0x216243ac00113e9 0x40d148598002 0x68e1c083dc8003 0x47a277c4ef11ed)) (q (w 0x482441c02f01fe 0x77c46f48858076 0x162427184ef0166 0x3da444c21f076a) (w 0x1d822e9c5bb0ba6 0x952446c75f0886 0xe041ef489b83be 0x23de14887a89193))) (q (q (w 0x226a444c52f1111 0x87c444867b0bee 0x50c26c48898166 0x11042c6489b829e) (w 0x2222c6c409092a 0x16ec2da85d90b8e 0x175c2e880f48113 0x1ef400386608b8f)) (q (w 0x12be2578a6291f3 0x228a48cc2ef0579 0x14c43ea48a38a22 0x114421a49258a5e) (w 0x23c2285c5150a16 0x1e7441348f181b6 0x7423cdc0710f36 0x145c284893f80e6)))) (q (q (q (w 0x16e430b83949293 0x161417f84c4872b 0x191c32888070936 0x4c410742ff8cb2) (w 0x3e43114131824e 0x1f9a30bc1cd1056 0x188e10c81c310a6 0x1cca163c54b058d)) (q (w 0x111c429c7d70322 0x119c1a084d492ab 0x1124568495788ca 0x11a4232852b12b7) (w 0x70c02d821492db 0x14d42a7865d0bde 0x262e28f81db033e 0x8dc11a83df0c19))) (q (q (w 0x1d924c8c2db05ae 0xde425589911316 0xb4416b88f90426 0x14a42bb498b85b6) (w 0x9224c8c46508d6 0x16c1b88953078e 0x153c32e85ef0386 0x1d940ed819f0a6a)) (q (w 0x147c10981370266 0x1c6a4cdc50109f6 0x1c6e4cd873300e6 0x15b44cdc2090d75) (w 0x1004339838d0fe6 0x1b741f085530b32 0xb5c11b82350fbe 0x269e3d7821305b6)))))) (q (q (q (q (q (w 0x204421a82b50879 0x70c36e80ef00b6 0x19742f787ff119e 0x1d940ed819f0a9e) (w 0x1c6c3d78533134e 0x84c234846709f6 0x266c31c471b8a3e 0x147c1ad89a70eca)) (q (w 0x25be09b896e934f 0x14644b781c90429 0x269c2558549069a 0xb5c168846b0e36) (w 0x9844c5846905b6 0x98c12e89910fb6 0x98e4b687c68393 0x1b720e4c1c912aa))) (q (q (w 0x9421945998b32 0x1c6e2348467086a 0x1cca0e4c1c90e99 0xbc3994955822a) (w 0x289c0e1496f8106 0x1bc3b281db033e 0x1f5c041844500b6 0x84c3998191005e)) (q (w 0x7243e7853104c2 0x726300874d0a3e 0x214a4c5c06f0c01 0x14ac20d4853888a) (w 0x269e23484650522 0x153a4d4c51f0e99 0x26b62a988b39166 0x18024dbc1cf0ec9)))) (q (q (q (w 0x26fe04189b980e2 0x270629889a90a9d 0x1d324e9c39f1001 0xed431b87650f4a) (w 0x264436e83df0fb6 0xb5c1358267017a 0x26463ef83e305b6 0x27960e78a8103a1)) (q (w 0x15dc3b281f10c71 0x168453184fb0a8e 0x119c0e4885308ca 0x84413849e788d6) (w 0xca43de85a70192 0x153c32c86470996 0x5e44f387db08de 0x63c3a08137025a))) (q (q (w 0x1f5c16882db05ae 0x214c29887330322 0x26fa4f3c1c90a3a 0x23e41bc84ab0076) (w 0x151c2c9826b0b4e 0xb5c4f381db0eca 0x72439982d105b6 0x26fe3a6846b08ce)) (q (w 0x279e3e38457134d 0x1cca4f6c3790f5d 0x10124dfc9bf13ce 0x1ef406482710ae6) (w 0x26da2b9c31b0652 0x25442a780ef03b6 0x1904322862f1102 0x1d340ac8573104a))))) (q (q (q (q (w 0xb4427d85030a4e 0x15ce4d482db05ae 0x262c0e681130105 0x26de2a781db0eca) (w 0x2094194839f0f79 0x1d344db86590c8e 0x15cc2bb857504ce 0x119423581791352)) (q (w 0xb5c0c787410392 0x125429b82d105b6 0x6443eb88530fb6 0x15ce4df87df0e66) (w 0x262c0e684250105 0x1d940ed874c884b 0x191444089c1084a 0x16b447c8329104a))) (q (q (w 0x214c2b9826904d6 0x63c3a081c902f2 0x125416882db05ae 0x6443eb89bf0fbe) (w 0x279a134c7db0e66 0x1964323867908de 0x23e44c889ec84d7 0x9ac3a689b70192)) (q (w 0x1f7c28d88530a6e 0xb5c0c887d7137e 0x72439982d105b6 0x1f1a0e4c26902f2) (w 0x150c2c94269934e 0x109623784c684d7 0xa0a2b9c54314c5 0x1d0615387118e22)))) (q (q (q (w 0x15a412c1c90f9e 0x123c02181990686 0x3244b480830036 0x4b401883790f7a) (w 0x1f3c4b682d10266 0x42a00dc6010392 0xdcc08a80730042 0x15241a6843d0866)) (q (w 0x4cc233801b0f5e 0x20940e487cf08d2 0x66601089268037 0x4b42268451032d) (w 0x1c420e4c01b0266 0x119c0e484330e36 0xd0c0cd42d188d2 0xec3a0895d0586))) (q (q (w 0xde43de81c90e66 0x4b416885490f5e 0x15d20e4c01b0266 0xb46232846b0a52) (w 0x17bc40384ef0381 0x1aea0e0c65d0ca2 0x1c6e3a6871183fa 0x20423a0c34d1099)) (q (w 0x214e01d882580d6 0x166a493c0390589 0x25b6233846b078a 0x4724c8c1dd15cd) (w 0x4b401d89a701da 0x26de2218268934f 0x119c235854504f5 0x26fe0ef874c84f7)))))))) (q (q (q (q (q (q (q (w 0x248a4e0c0770399 0x210c1d386dd043e 0x279e1a6854d0c6e 0x1cca134c51d04d1) (w 0x14742a749a7934e 0x1dec05c86ba93e3 0x27fe372874c93eb 0x5e44fa86bb0a62)) (q (w 0x7243e7801b0ef6 0xa2a4fac9a7087e 0xbf4195860f0bfa 0x1044265800b05be) (w 0x189c31786470826 0x5e432986510cb2 0x11bc0e487cf0812 0xa2c4df854e8517))) (q (q (w 0x6c3bd84570f8e 0x7243e78531087e 0x14e3ed851b00a6 0x65a145c3cd0b35) (w 0x167c3eb819b00a6 0x6c099812d09a6 0xbf64fa87bd134e 0xf343b282190db9)) (q (w 0x84c2c985970a8e 0x66a195c46708d6 0x11644e987d700a6 0x6c2328133025a) (w 0xbf44d387330f7a 0x27043b242fd93ea 0x84c10f821b0dba 0x183e036836e8bfb)))) (q (q (q (w 0x6c38dc71b0ef5 0x19742fb85fd04a6 0x1f7c00d877b02f2 0x269c21f854f05fa) (w 0x1f7c0e487cf0a6e 0x1dec4df89a905fa 0x83c2be42fd8036 0x1ef4029839f0a52)) (q (w 0x1f5c0cd819706f2 0x4dc099846b025a 0xbf43d789a708ca 0x11644d340538036) (w 0x22ca029c73300a6 0x1f6c4c485530406 0x114c1c6839f0d76 0xde43de80c7080a))) (q (q (w 0x66415742fd887e 0x1ef406383430586 0x72416b835b06f2 0x65c08981150336) (w 0x14c099801b025a 0x66403981108bfb 0x27fc35d47c78106 0x5e409987c70152)) (q (w 0x111400d877b0a62 0x14c08981c90f9e 0x1f5c0cb85fd0f5e 0x65e00d8133025a) (w 0x1eba459c7110d61 0x286c26982fd081a 0x65c3e78531068a 0x1dec524812d032a))))) (q (q (q (q (w 0x43c012810d0036 0x65602981c90266 0x2a43a681df1165 0x1dec0bc81330f8e) (w 0x1f3c29880530036 0x94157401b8392 0x1ebc1bc87bd11de 0x44c0cb81c905ae)) (q (w 0x6a0cbc053032a 0x9a40e487cf136e 0x454089819704d3 0x91208ac053032a) (w 0x4cc1e2896d0c6e 0x6564028545026e 0x147c134843f0035 0x44c087401b8e9a))) (q (q (w 0x94567410f802e 0x14c087801a8227 0x255a00dc1330392 0x17f43de85a312aa) (w 0x14c00d87af06f2 0x216200dc1150fbe 0x154c2b540538932 0x11cc2388858822b)) (q (w 0x7260148082832f 0x119c235854711f5 0xbf6070842284d3 0xec61d8849f0b09) (w 0x15a2145c2430515 0x15aa206c55506f6 0xb420fcc55703f2 0x134e2d682d1873e)))) (q (q (q (w 0xa2a2fec13f10b1 0xa2e2a3846708d6 0x9a23e3c5531229 0x1e7c0ea42698b4e) (w 0x1f3a459c51b0a5e 0x98e222844704c6 0x1312477c1250b9d 0x1fcc23a856905c2)) (q (w 0x11d632c86470ca6 0x17622b4c8ef01ed 0x1fd247dc21d042e 0x16a4168492b9256) (w 0x84c11a859892ab 0x25564aa87da8b33 0x18024abc0ed0231 0x25be4c5896d92de))) (q (q (w 0x1b7434c817f0de1 0x147c05480bf018e 0x1c4431c46998e9a 0x1a644b787650e9a) (w 0x1ef43bd89550fae 0x20c01786008d33 0x1ac05f896c8e23 0x194440389110dba)) (q (w 0x1dec297851f0a9e 0x25563de86990e9a 0x201c4aa89e70f5d 0x147c2a785530ca2) (w 0x1dec29787bd0e9a 0x18e43b249558d32 0x1a640ff895512db 0x180234cc74d0ef6)))))) (q (q (q (q (q (w 0x9b24aac1cd0332 0x4dc09685990422 0x194440380c90036 0x147c26987db0a9e) (w 0x1802096c52f0e9a 0x1ebc03980830862 0x1d32096c0c9025a 0x266c09687650c72)) (q (w 0x1d3434c84d30fb6 0x262c388412d8f7a 0x3240ed87651492 0x4b43a681df0ef6) (w 0x167c168412d8f7a 0x8f43ff86dc826f 0x262c4aa42d18426 0x84c195859b07ea))) (q (q (w 0x17dc35d80ad04aa 0x1f6c0ff854f0cba 0x151c14586dd026e 0x147c299846708d6) (w 0xa2e3a6877b03be 0x4dc3ed81ff0c71 0x1ef43bd828b0eca 0x4de3a6812d0fbe)) (q (w 0x7c441481db05a1 0x76c0cf827504e6 0x32413485a70eca 0x6c3a6851f026e) (w 0x4de09687df0f7a 0x1ebc13d85a70329 0x1ef409687df026e 0x119423388ea825b)))) (q (q (q (w 0x4b421f87bd0036 0x4b6131812c8037 0x6e096801b0fad 0x125448a84f10855) (w 0x5740b2842a825b 0x5961bc801a826f 0x6d20cac19d13e5 0x27dc3004263833a)) (q (w 0x5943d7896d069a 0xf7a134c71b0e9a 0xa943cd83730a8a 0x8e430080c5009e) (w 0xb5c099803b013a 0xd3400d83e305b6 0x9a439981650f5e 0x4ce0b287af1372))) (q (q (w 0x233a051c01f0145 0x27b400d416581de 0x10fc4db87cf13c2 0x6e23384690266) (w 0x15aa099c37f0c95 0x38c0d8426988f2 0x804134427b83f6 0xa2e2d4816284d3)) (q (w 0xb4622683410575 0x4e216bc61314e5 0x74c116823301b6 0x19fa16dc01b03a2) (w 0x88a195c0bf018e 0x12742c542238ab6 0x10c6022802686ff 0x8fa232c54703ad))))) (q (q (q (q (w 0x119e00d82370de6 0x1dca234c0bf0d41 0x108a235c5a90b56 0x16b43e1414d829a) (w 0x37406d81ce89a7 0x16842cf87728ab7 0x166426987808b33 0x6860d0864a89a7)) (q (w 0x18062a382370b29 0x69a34cc50d0835 0x1224074405f80be 0x8c600d8230834f) (w 0xbca09cc01b0271 0x6c11742f38036 0x122600d868e845f 0x2392347c01b118d))) (q (q (w 0x6c0f646bb8036 0x8fe00d823e83db 0x258236ec01b12bd 0x6c41547118036) (w 0x1cce00d88668e37 0x1e32003c01b000d 0x6c4fe474d8036 0x1dee00d8a108ecb)) (q (w 0x29a23c6c01b14a5 0x6c27347af8036 0x1b3e00d86ce89cf 0x281a0f5c01b03d5) (w 0x6c47847bd8036 0x12be00d84ae8f9f 0x193a00dc01b0c2d 0x1c32f46179276)))) (q (q (q (w 0x1f6e01c82bc8faf 0x1efa3efc4510575 0x1bd23ffc5a70b4a 0x199a414c03b08b2) (w 0x624118482b800e 0x1072433c27104ea 0x231e22a80e708fe 0x37400280db0c2d)) (q (w 0x20bc28885948c2f 0x23962a3806b0486 0x119e2a3846712d5 0x8c4475c6cf04e5) (w 0x1684433820d0416 0x255605e86a091e3 0x9d4138822d0d9d 0x1c44367899c92bf))) (q (q (w 0x2924afc95f0416 0x12e034804b011e 0x1a9a047c03b0231 0x5d405249618406) (w 0x5d62498596814b 0x2a12234c4690d69 0x1bc432496b88b2 0x6140c5813890cb)) (q (w 0x25be06486ac92db 0x268447e831307b9 0x6e11f801a9317 0x9a4cdc4590581) (w 0x22024c0fb0092 0xf6c51e499d800e 0x20b447285110202 0x23962a38243105e))))))) (q (q (q (q (q (q (w 0x37406d88910ddd 0xd0422c84dc9123 0xaf422c8348934f 0x38c0d949a98582) (w 0x31c33e49b783f6 0x129c0c584d68cfb 0x1c30449b9889e 0x2706003864e937f)) (q (w 0x1e124e9c22d0271 0x279e22882c70a2a 0x269a4f6c17f0dc9 0x27ce0c884590eae) (w 0x295c13a8189045d 0x82c36786dc93eb 0x1b762d689f5041a 0x4624e9c23313a5))) (q (q (w 0x1b1a4fec0fb005e 0x12742c349ff8dd2 0x281e01d8810940b 0x2fc37786dd0ea9) (w 0x11ec29386988dbb 0x1b4234cca5108aa 0x259e00280db12ce 0x3d607a85d10c0d)) (q (w 0x142c0e6817310d5 0x142e08089e7058e 0x47a303c0e711e9 0x136a07dc18501f6) (w 0x16a452841858962 0x11ec22a841c91eb 0x2a9422c886293cf 0x23cc48348638076)))) (q (q (q (w 0x2846017863c91e7 0xff250dc0691039 0xb3c17884050d1a 0x1a363cb85750596) (w 0x288624c80f10855 0x28a517c4f105cd 0x17bc27040a38046 0x12cc2a1870489c3)) (q (w 0x11f4147841e8e0b 0xe641d0882a88fb 0xb1418382ae947b 0x1a43274a538582) (w 0x298e034863c94af 0x20a2490c9210505 0xbce1a08aa505e6 0x239600d812711c9))) (q (q (w 0x137a534c33d0809 0x1bc3054a6b8676 0x3e453f4a818106 0x13f449d86011296) (w 0x21ac3c2493b8a06 0x250e22b894290d7 0x1dba4a5c6470995 0x23aa3b7c19f03b2)) (q (w 0x27d4106820b045e 0x87c539422f817a 0x27d6034861091d7 0x1c52472c06b11c9) (w 0x1cca4f3c0d913ce 0x284118473382d6 0xc4c4d040a18b2a 0x23ba4d0c55d0b26))))) (q (q (q (q (w 0x2792477c0f701c6 0x10da2dbc1cf0b6e 0x120c11849e58952 0x2a1606186c694ff) (w 0x28ba543c4a909b9 0x162c2c4849d0936 0x69c210449b8446 0x135a0d3c5270836)) (q (w 0x1e3425380cf14fe 0x28be01084388843 0x1dec1478ab70f79 0x107620e841b0abe) (w 0x1be238bc1010e2d 0x1b3c08f47bd8352 0x143420e4a9190fa 0x11ec293893d07d2))) (q (q (w 0x107625a857287d3 0x12d63df84470f6d 0x2a422b9c03b10f9 0x4b23e7c03b0f9e) (w 0x176a43ec62f100e 0x1b9a2edc0ef01c2 0xfc01e493d8ae6 0x8c420e403f812e)) (q (w 0xfa220ec711041a 0x110c39743e988a6 0x1f2422287c4952f 0x279614f89e49553) (w 0x25b40f381e50df1 0x2ace0ed83688df3 0x23324dcc4831371 0xcc454348cd851e)))) (q (q (q (w 0x2ad62418138950f 0x14342b081070af6 0x12a454e4ab78af2 0x2ae642784ee953b) (w 0x22c610d88b104aa 0x16242c282171091 0x12e625c88fc9577 0x23f62ba89450f2d)) (q (w 0x26fa4a2c06b0105 0x177447d43d387a6 0x23ee17887968bbb 0x83a25cc9a10971) (w 0x18c3ae4abd83ca 0x23ee47d8574957f 0x14a560c55110bd 0x2940e34053892e))) (q (q (w 0x237a052c24300d6 0x5a408741c79572 0x5a60358a56821f 0x279223ec45308f9) (w 0x167c24549e5889a 0x14e629c883a8917 0x17a41dc51b11a9 0x31c549405f8a82)) (q (w 0x1dbe29d876e91ab 0x2aca4f3c0df13cd 0x152c0834a578a3e 0x2a4e2268a9c820f) (w 0x19e2380c5250e01 0x14dc1d84679888a 0x241e28e89068763 0x2bda4dbc525136d)))))) (q (q (q (q (q (w 0x148c5164a9d8b4a 0x288629f8a20945b 0x1f3a210c5a50841 0x14ec0e047cf88a2) (w 0x1b7636e87208383 0x21f20cbc45d032d 0x117c029487d8a6e 0x1e9628f87a480a7)) (q (w 0x2aea096c5370259 0x27441734ab38a6e 0x149e29389e685cf 0x28e2025c2d50095) (w 0x158455a49e7817e 0x137251cc5790af6 0x23aa258c3310962 0x1d5c26a4ab58776))) (q (q (w 0x157c1cc868c9573 0x10dc18684ba9577 0x40c01380490586 0xc41614049854e) (w 0x2b3e1df81ea958b 0x12320e3c1c704a9 0x794122448d8312 0x199a122c1310972)) (q (w 0x28ec2c34ad18e9a 0x1186231845f08c2 0x2b9251dca970e59 0x14540e84a97865e) (w 0x86c3904adb8a0e 0x2b9e153828295cb 0x167406789b9047d 0x26e406f80d49373)))) (q (q (q (w 0x1f3422187d481ab 0x1d1c22187489373 0x214642887b895ef 0x1c2a57cc0bf05e5) (w 0x21257dc7070886 0x36c06f871d094e 0x260e4c18aa8810b 0x13fe28684ff0af1)) (q (w 0x2aa635b84470d79 0x2bf638a84470e0d 0x2bfe3a784450e91 0x284a580c0690ccd) (w 0x3940004b03877e 0x6292827b0362 0x69a13dc55f0f2d 0x2c1620584490522))) (q (q (w 0x2c1e1cd83a3137d 0x2682016c02d0861 0x1e444004b09846e 0xb23c8c5290aba) (w 0x2812016c109054e 0x11244604109843a 0xa4c2114a058816 0x9d2585c529090e)) (q (w 0x3b2399c2710e66 0x4e2586c11b029e 0x21ac21a4b0f82d6 0xa1c141878490d7) (w 0x37c097886a9623 0xd62435c1010a96 0x263c4514b1385ea 0x293a451c5110a2e))))) (q (q (q (q (w 0x263e24089b30a1e 0x75a015c02b0861 0xd0c1624a4f8352 0x4f412d4b158522) (w 0x234a58bc1fb0362 0xa02518c76f1462 0xa4e14982dd000e 0x2c6616582cf07b9)) (q (w 0x2c6e1cd83a31055 0x17462eb85d11461 0x1a12084c4f30211 0x1b9439a8a3182fe) (w 0x1c7a58ec0a9018e 0x7f452b4b1f8a16 0x2c8e32780091643 0x1d9a592c4510091))) (q (q (w 0x11a2593c6bd1642 0x2a436f832b13da 0x16b4399432b817e 0x295c0fe86b48e67) (w 0x2cae2e08b209653 0x2134225841902dd 0x157c1a78abb0aea 0x1ccc3c5871107c2)) (q (w 0x1b7406485ad15c2 0x24dc0ed86ef0eaa 0x5be1cf8a490a52 0x15e42348551129d) (w 0x1c5a20cc1f103fa 0x113c0808ab70df2 0x152c2d4839f0a52 0xa14140884c8897)))) (q (q (q (w 0x1b76003846985ba 0x1bbe2d4839f02c5 0x416388825f0209 0x1e5a37cc5471611) (w 0xd3c1ac47178736 0x20b2399c5290736 0x29fc1374ab780d6 0x7c452b4a7f9396)) (q (w 0x1e44393801a9613 0x22ba393c39b0e66 0x4ac1244b2d8076 0x8c42574249824e) (w 0x7f435544af841a 0x157c1494b2f8eaa 0x1bba34cca510d32 0x143c1ac4b318192))) (q (q (w 0x1c443bd81849667 0xefc40f41858416 0x2a82105c39f0e72 0xe7c0684b35877e) (w 0x120410589bf0e72 0xe7c40087388417 0x1164258420b8416 0x28e63888a388963)) (q (w 0x64433080ed13f9 0x14a43818a39024e 0x23e40c884b0966f 0x1372258c3a30736) (w 0xcc454382c3113a 0x1c4453f84590076 0x23e438185290962 0x12c60c883a30736)))))))))) (q (q (q (q (w 0x23e253fc3310585 0x4e259cc39b0746 0x1584303896d15e2 0x158622a847b0a1a) (w 0x2ba2303c74d0505 0x20ac107834f03d2 0x1d4c51488210f22 0x264a0f4c39f0a52)) (q (w 0x1e0436086e303fa 0x2a94414828d0c0e 0xe7c40f86ef017e 0xaba4b6c1e9131a) (w 0x181c3b5844b0e1a 0x20a4453828d01da 0xd0422c881f154a 0x112e1cf835b12da))) (q (q (w 0x2a9407688630505 0x207c1878aa48c0f 0x158434c4863873e 0x2bc6381822e92db) (w 0x2bc44c585091365 0x1e4416782310e56 0x1c0c294835b0f2e 0x2bc63b987c30aba)) (q (w 0x12364e5848d04dd 0x12dc2cb831502ed 0x1fb20bbc71104ce 0xa9c14244b78192) (w 0x213259dc081057a 0x1d3414982dd050a 0x121c1cf8ae1077e 0xa041ac4b3d910e)))) (w 0xbb416e8007167f 0x1a342028abb0a1e 0xbb61cf85290192 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177428023221085793878943490201993222),(1,1805979735667294212),(3,119860593524871),(4,1097756),(8,108203214755541699262603271),(13,9408663730893022838934),(21,59848063818106017361830023),(22,8523220008206863573127),(30,386578382959305069783817540949021254983697),(31,386578382959305066761281567925472439017489),(36,5152326320672601964820857619546247),(37,999912927468445831),(40,122607224676495),(41,279808000370424893023302664236),(47,11437373172956122243091),(58,122060220391559),(66,1085495069048594558),(68,1753254225954763819422961832527388271059811970501207703556),(70,67),(71,96768366002340),(72,2576175538829464527169595507990557),(77,15302271141),(78,11342708886),(79,86441664311034065799340054),(80,5192928284428645743144262272819362),(81,8191250673024489439367),(82,631424986754742959874925396127),(91,106389051217826614903808017),(93,711647912471830561),(103,1148557009375518910),(104,1148550411231920335),(105,1612349146651205670),(106,9408979020804250853545),(107,13245334269153927553118),(116,11544101029),(117,15302197413),(118,15302230181),(122,2150158270771006118239628545024006),(123,1324114368627269638),(125,8892375574860163776647),(126,5192928280801167231442936556495010),(130,626455997522892332621903347847),(131,8892375605650314944687),(132,115457101777678691209732143),(133,819750800968704134),(134,1035927981531660455),(135,126455716831369),(136,1035927981531652230),(137,1108003719927357575),(138,14020097521899197530172),(146,1769972931565568044),(150,945894393560867997995703713830),(152,12886450351),(153,1022574140041488767624826994738),(155,108203214755541699262930991),(156,102266259734690),(166,73753182891143743201935501),(172,1026940575633997924),(175,93696104703966975552249871),(177,1153054010859290784),(178,93697912764113224678694965),(179,128452426897000134244352014),(180,10671546422),(182,15369732306),(183,5152358509531475276169081195536437),(186,1153061707239112815),(187,42540468506026468019746408932874404001),(194,5192923329041194462796328870584482),(202,9076653868809680478247),(203,279807395833728110513388732462),(204,11208491143),(208,1022575349041176426090307477557),(209,8265145769249180598430),(211,9335097462319832662184),(213,12215279771),(216,1387141674337476644),(221,314473646385435442613838397520),(223,11437260579666835849238),(224,113945944395045975534002214),(227,2576153250165031468994611361783840),(228,87970997739655),(229,105014636109975),(230,104465886920854),(234,14093884498194169839678),(244,633901773564549392750397603892),(245,123709689569415),(246,105015844151461),(247,9224227824150620070042),(250,96718677547955176494858271),(252,14020088509751603191861),(261,9445872508951267180670),(266,15503909014),(273,14093884494344268242975),(279,9445872482559229968543),(280,1148524020670759074),(284,106113543618696),(287,1148522920622260386),(288,114362363740265),(290,42540468506038256780661740131931570334),(291,1144019871287582878),(292,1144019320927789214),(295,63145794036039534005949776665151807545),(305,11364000557514084515893),(308,114852565098911131977130029),(309,9445881521099197178046),(315,1097795),(317,633901773675297423283573186764),(320,13221773446),(321,13355991174),(322,14161297542),(323,1859718),(325,1139543211977179296),(329,125908712800453),(333,1468220762757849094),(341,122060220784775),(343,1035945575865442438),(355,1040432131183288470),(356,123314603042287727034376258),(358,13758644358),(360,1085494518890414276),(361,13892862086),(363,945841503904873140702535204903),(364,14698168454),(365,9076667379610442629270),(366,119860593524899),(371,3969690555134157295794631275832246199942234148),(372,85837127740363342447116317),(374,5192925808548198156435245430849729),(377,1153054010858872992),(379,1135039063399309484),(382,9003074083391570214949),(383,933445177517486532621052477519),(384,140202431144134),(389,633902075796053850299794063534),(395,1153027620230922301),(405,4868335426557697462388406817824798),(406,277330608654923736974124138512),(421,1108003719927685303),(436,11363716799950966153269),(439,122060220711062),(442,123709488226454),(447,14093884491595489198127),(451,123709487833223),(452,15369732311),(458,262472305979671133941301526556),(468,14093884494344469831742),(470,1144031963700273247),(471,14362787959),(472,14093884496543895789647),(489,9408843893572164190367),(498,9482495749231247278216),(500,77380587593330981445533858),(508,12282232967),(518,14020088509751603486811),(524,4259790824104860880403445409552386488439119925),(526,9408979015304142626978),(527,1062977070777794724),(528,77078356138428975969476770),(530,111225787599531549473415216),(535,14093884489946423025695),(536,59847953106111429574983815),(539,1071984270166769830),(541,13208440776058035019846),(549,348491185451032967698621163150361047842903),(560,38387748726842257901600818),(562,9408695262138332397718),(563,633902378027445676620377243712),(564,9335065931073785004166),(565,1157564208629153856),(570,933444573054567718107344601165),(574,132506520756388),(580,1040435979809554582),(581,9408979023553701355727),(582,348491518001460447786950100708784078291113),(583,127008895213703),(584,1135037413527748780),(589,2341919588871502902098812046483449289775921500833964130335),(593,13503521126143398363182),(594,13503584177088541343790),(597,981902380337037398),(599,77078356160951919358484642),(600,633901773564544897397174902880),(602,1080989269927731296),(603,1148541614803255489),(604,633902378470275652120437309614),(605,1144046262788145326),(606,1144045712428351662),(614,1108007568822427798),(615,93694961046367352297766943),(616,125908847050948),(617,1157564200911634496),(624,15975407323077493055510),(627,633901773896676362166604251298),(629,107598788793268476805161028),(631,1720444882952634419),(636,126035018231867610875183154),(639,1153060608063275196),(645,9372026980360896454806),(659,1139536611148849264),(668,1720444884026613847),(685,135252682399907),(688,633901773933556344464017268898),(692,32040297616812779986280454),(697,15570641059),(701,1153060608667254972),(703,1148536116574019782),(709,1720444884026638398),(710,38387564200851427920691238),(715,1153061708313116862),(716,1157565308946088000),(730,1787965337157812228),(731,5192905994554511962466671706652840),(732,14352044320389790793794),(733,1823994134176776196),(734,1842030525603495980),(735,126035128903311657187868725),(736,3547445),(737,13245199145770534174752),(739,32038674285319895036256262),(740,3547421),(742,3547423),(744,421971238626584764285693058253747896303660),(745,30830043577577798159613956),(746,14499618272979467206722),(747,1783483730447679532),(748,1819512527466643500),(749,752191851641364533),(750,2576128490155799620174094575067180),(753,472928156254131065607298629664),(754,309521885637763895933809229853),(755,118210789040294),(756,132506520920200),(757,3383607),(759,3547447),(762,292188911957334104518513066016),(763,3547457),(764,3252551),(765,213310356627460),(766,2150158270771006118243477641109550),(767,3318087),(768,9445881521098123124919),(769,77078319244940828349309135),(770,1097835),(771,8892357587949646586018),(772,1376390),(773,15301918820),(774,15503966423),(775,122060220711071),(776,12885999680),(777,100615380787239),(778,1044961021792911528),(779,140200685887542),(780,14020097521897922011165),(781,16912531580),(783,14056855885013754445856),(784,3514721),(785,2393485283571957786742675004956694),(787,3416421),(788,3449189),(789,3481957),(791,3383655),(793,3449191),(794,3481959),(795,14899929271),(796,57178631626805),(798,17046749310),(803,3481969),(804,16107225200),(805,124826092412252981700476978),(806,14362394710),(807,12214911030),(810,3121529),(811,14429905059),(815,15436136550),(816,15033483360),(818,9408979020254294057170),(819,1097780),(823,38387564200847578690469936),(824,14093884494344268505150),(828,13577375657532561612848),(830,123705862881296),(832,115463853326510728799461423),(833,9664774160),(839,623995533130310267332200071364),(844,77380587593330983257620649),(849,633902378470248625024578281678),(850,105565398425664),(855,1040453574143000726),(856,292188911957334103418732937248),(861,633901471333153050184327495884),(865,115466288296759797763022903),(871,869296994543542434),(872,10604298270),(878,1139534415414280396),(882,35667148894162008299274269),(884,314471832664470948366917042207),(886,35062685984358542472372253),(887,139104395993248),(888,314471832664470946167356915743),(890,1085495068646211720),(891,940942028867007175288410374204),(892,9445881522746383933623),(893,132506655137927),(894,314474553264218049226603929629),(896,11363649243757330972677),(898,9408979015306290381007),(900,257522057164172480577295237156),(902,1044935730206638215),(903,138542827675701),(904,1139516821281816738),(905,139652406370430),(907,633901773896676373164203925708),(909,9408663734191759048854),(915,77380661434344973582803106),(921,16980336836),(928,139103322169540),(934,1148541615004549255),(939,8818588628804915822788),(940,14020088513050473963580),(946,77078097884006443927306402),(950,7261830582517546880698291272990726),(951,11437553318590417379350),(957,1085473625552068770),(962,8560329705973257527465),(964,4686035992508094652447),(965,1153045214430617760),(966,9408924972108614082722),(967,122060220711095),(968,1153061709319733421),(969,134155519803597),(970,13577312602188096593959),(971,633901773896676373164203933900),(972,8855301951524280041616),(973,122060220252295),(974,122060220211335),(975,1724943536254419000),(976,11437553330685045284895),(977,1108003719927611575),(978,38388006927208945669283871),(983,9335137974922383736992),(990,1040435980078080166),(995,14093884498193834369118),(999,1040437629278322857),(1003,1035947774888738918),(1005,936857587298934929),(1007,1040445876421034153),(1011,96716463916146683877253149),(1012,123159665098806),(1013,14093884498192558907423),(1014,9408852908468268966048),(1015,13171484234767120597040),(1016,14093884498192760234015),(1017,3416445),(1018,14093884496544566927422),(1019,93696289450634738238152726),(1020,7748648029807043665456612791214102),(1021,1013432525395492894),(1022,93696104730989123407880214),(1023,1157565304919687264),(1024,1153061709319864540),(1025,1148539965200285846),(1026,17114521759),(1027,3383679),(1028,3137917),(1029,314474553190408551085539557407),(1030,10134143006),(1031,2576175539736601708340871393149008),(1032,123705729663112),(1033,108203214782563847118823494),(1034,3137913),(1035,9408979022452780179644),(1036,2535603292888877994092713793224736),(1037,2271904730338006202848682145497134),(1038,675614717339238430),(1039,1153054010859307228),(1040,9408979022453115945148),(1041,9408852909568585900192),(1042,123707340349576),(1043,7932847631706153353351),(1044,132506252247209),(1045,119860593524788),(1046,1148518521434792086),(1047,1148518522240098454),(1048,127558718374024),(1049,9003074083391570215081),(1050,169328482099236),(1051,127008694296791),(1052,9076843046387410722982),(1053,1711437685778645084),(1054,19647332203720035019259933),(1055,127008023134358),(1056,14093884498194169970782),(1057,1108009217821393055),(1058,1148524020133838998),(1059,2576128491667288936085707345477676),(1060,314470321470415540720478142508),(1061,107599010140684363347304516),(1062,139103322128580),(1063,3137857),(1064,1035953273654026336),(1065,123707340431519),(1066,1107986125593845895),(1067,1153060609606779068),(1068,262470492037476332793191841836),(1069,9445818439365111021737),(1070,14430036130),(1071,9445872513900344999997),(1072,1148522370866495638),(1073,9445872508951267500201),(1074,104465886945415),(1075,77380661164111952570761376),(1076,127557107761288),(1077,76775645027646452603887779),(1078,3416373),(1079,1108003719927218311),(1080,855784546259771542),(1081,314474552120375780576875249695),(1082,4259615214973086965939501976721855834537443372),(1083,88517129011252),(1084,963858837386477632),(1085,8892375584755768656008),(1086,124826276857169123925016614),(1087,1153060605445120093),(1088,3449209),(1089,1044935730676441223),(1090,127555161366692),(1091,140204713017569),(1092,4685909879624235917343),(1093,116010759012502),(1094,1035953270835454006),(1095,7932775569713666252839),(1096,140198672515126),(1097,1107986124788383795),(1098,140204712927420),(1099,1153061707440586911),(1100,2576175540341064627155385100779568),(1101,8892402627796626940069),(1102,1144045712428294318),(1103,77380144857964063808397509),(1104,42374010718411283269738077724578283656),(1105,77380587606847829990670515),(1106,9445818439365110866080),(1107,77380587593332631719485609),(1108,14429642782),(1109,118209782243382),(1110,139648111198262),(1111,1085473624411127944),(1112,314465182133594509959883964448),(1113,4686036001856560807992),(1114,96716463925156082222358557),(1115,10738647185),(1116,2576175541550174941234547688718396),(1117,93696436785893249061896230),(1118,127557309071529),(1119,2576175539735826751410799204818976),(1120,127558718603428),(1121,9445881522749001547998),(1122,14020592970635370512500),(1123,9003096601389706879145),(1124,9371954918371362455710),(1125,93091568025198314727579684),(1126,9335151507164830122189),(1127,93696104730989123407880230),(1128,93696104744503220824875046),(1129,11437553318590417379366),(1130,123709958094993),(1131,626472017819265695948599779462),(1132,14020097521899197399100),(1133,11363937507119032868914),(1134,8855464076159572877366),(1135,287221736446443473408195182624),(1136,633898146676441616215547707565),(1137,9445818464106941382829),(1138,77380661375778386278105247),(1139,1148555905367113890),(1140,520014597561169297226174272228399463759921),(1141,115457101755155197461012511),(1142,114852565098911131373248581),(1143,2150187988282608288812496662601734),(1144,9408978994411810865312),(1145,63145550647122476797166260155119796292),(1146,9335178533710396661980),(1147,117660965437526),(1148,1008926177124515936),(1149,633901773896676373164203933905),(1150,5192923331761572848961158962184352),(1151,11363748355934951768117),(1152,8892267485169968095374),(1153,93696104744499372399837215),(1154,2352920464969264934159934936088608),(1155,14020088513050473963612),(1156,135254830145686),(1157,864759852227338293),(1158,314474553079800153585719427120),(1159,8302025743298779676831),(1160,14093884498192089227295),(1161,9445818464106941358256),(1162,14093884496544566927454),(1163,69521647356557570065367176),(1164,995408230879887496),(1165,13171538285660035973180),(1166,9076811512392852299974),(1167,1108009218089869510),(1168,1107994922022486178),(1169,1720444884831944766),(1170,17047535735),(1171,1044949475913965713),(1172,14093884498192089145375),(1173,63477898215840277688793395428265082942),(1174,1153045214430601376),(1175,1153060607928934560),(1176,9445746393866908729503),(1177,9445818456958974943392),(1178,74357424264358147099336872),(1179,12214345785),(1180,96718751334932021088878623),(1181,633902378175100719843279036585),(1182,1900707),(1183,1108003718585311410),(1184,5152209941009064974903604935917726),(1185,1148544913941799047),(1186,100616052662408),(1187,1013430327111630998),(1188,118211661512887),(1189,15680241428791619616816),(1190,8855256897381701705751),(1191,14093884496542821785631),(1192,108203214782563847118823462),(1193,1148541614467727510),(1194,106113676853276),(1195,8412508025715315490952),(1196,9445872497403912102053),(1197,1099008066954502370),(1198,1085494518890414216),(1199,77380587377132908953485472),(1200,92367365873725),(1201,16912982191),(1202,9445881518900173586611),(1203,869295344336420894),(1204,1085494518889906311),(1205,9445818463006959730857),(1206,633901773933556344464889684130),(1207,123705863176220),(1208,77380661380311127124476073),(1209,1080990362929848372),(1210,1144014365272825887),(1211,51512453065616208219943843966514274335),(1212,1044935729736769672),(1213,131956697014324),(1214,1144046262049292393),(1215,1080989267109158966),(1216,1135039062794535017),(1217,131956832239721),(1218,8389140541),(1219,950360138031841430),(1220,16913301621),(1221,5192928284428498070106432943407262),(1222,1867893),(1223,9335151512112363962573),(1224,11806488200064943972400),(1225,35062058795060036347797535),(1226,12282298519),(1227,12282159156),(1228,96716463898131735477739549),(1229,1085476375002161288),(1230,119860593524764),(1231,14094388902452215595070),(1232,9445881522749001294014),(1233,111225344864159682825683021),(1234,1130538760830238870),(1235,9445818464106471358633),(1236,554659404806723919120503537800),(1237,1080994217999442092),(1238,314474553264303623119095431224),(1239,936862535100989575),(1240,140202162667727),(1241,16980263117),(1242,981897982156210240),(1243,93091014645394101443641389),(1244,1144040764491153513),(1245,9408979023552426025150),(1246,13577871053491706593360),(1247,119860593524904),(1248,981897982156128310),(1249,1711506404651393084),(1250,14020097521898996146236),(1251,968387732626989206),(1252,14093884496544902029359),(1253,9408979022453853921468),(1254,9076766473646994022559),(1255,9408979023553701462238),(1256,13134604256868827963428),(1257,869299743725289634),(1258,8228216236355917185054),(1259,108203214755541699464142895),(1260,292188912105083718936683905080),(1261,77380661380308928101482672),(1262,107598678076773038438522948),(1263,1720444882952659003),(1264,1071984270166999255),(1265,8228216230858358964254),(1266,132506654990502),(1267,140752589545631),(1268,13221798022),(1269,122060220710935),(1270,292188005262969388596950442001),(1271,968374535937245319),(1272,1693418338057494584),(1273,5192893615155299808382027172421801),(1274,105563787812928),(1275,118211594346631),(1276,114362968227976),(1277,124826276771579287373799446),(1278,792729753027379335),(1279,3407836040853569697189682653626400),(1280,1044962121573073032),(1281,1085494518219407496),(1282,15504023716),(1283,123706400825494),(1284,2941239),(1285,14093884496544365264951),(1286,15237582630764162039870),(1287,8228216242957416915008),(1288,139649319247998),(1289,1080983771162443888),(1290,2393485284176568275008928950255638),(1291,127008492937366),(1292,609136625549358428175966994566),(1293,5866677179212437651486),(1294,1044957722989609096),(1295,633902378359595187678180262094),(1296,108203030288100962167349295),(1297,936857587298787463),(1298,122060220588167),(1299,1400684363083743288),(1300,1153061709319905485),(1301,767558491468895913001336619015),(1302,14020088513050138124341),(1303,74357498236005667501695111),(1304,756683909819277361),(1305,1376393),(1306,12282298528),(1307,1153045214564835488),(1308,633901773675301922483341738146),(1309,126459139391593),(1310,1139534415615606836),(1311,15385147574504980783164),(1312,1035950524204638342),(1313,121509995135112),(1314,1153060608667295932),(1315,11275599926),(1316,1376313),(1317,11275591831),(1318,1720497661725851710),(1319,9076653871010919268502),(1320,9445872513900143747292),(1321,8560325195776425787526),(1322,77380144830940816776732848),(1323,169328817659957),(1324,10738720903),(1325,92369715257374),(1326,14362673249),(1327,138549740183645),(1328,118211594346664),(1329,139648648274046),(1330,1108007568553951415),(1331,131956697530473),(1332,9445818456959310471328),(1333,9445818463007429730480),(1334,13356040329),(1335,111225344855152483302244369),(1336,14161297545),(1337,14093884491596093440062),(1338,118208238518407),(1339,131952670482535),(1340,131956831748201),(1341,14093884498192559169598),(1342,135254360244374),(1343,1085495067438268552),(1344,1026921331092947044),(1345,134155788320978),(1346,1013416030306050078),(1347,9445818460808339382448),(1348,107598678099293235598630948),(1349,1153054010859307168),(1350,3088695),(1351,75566940623003906559590578),(1352,8560158547195238596744),(1353,1108018014988288207),(1354,1855547925448163384),(1355,1013430876330262687),(1356,9445881516150992003248),(1357,9335178535359059173437),(1358,9408924951217222000800),(1359,1148545463832297679),(1360,9445881521099398504670),(1361,1013431976714305617),(1362,132506252263593),(1363,1013430876867518624),(1364,131956697014300),(1365,9445881516150522241214),(1366,119859720757403),(1367,1040449725517054102),(1368,1873562323957645368),(1369,63473212966837899587181743815665393708),(1370,115457101755155196991250463),(1371,140200014823583),(1372,633898146602654646518786162884),(1374,105565935607980),(1375,8264961052936457412631),(1376,9445872510600198709309),(1377,127558718456006),(1378,127557309087879),(1379,115759001155155279460712518),(1380,1108007568553951367),(1381,1080994217999245484),(1382,96717644530285399425548319),(1383,1148541615004590215),(1384,1148541615004549172),(1385,93091568047718511887687730),(1386,11363757335096659992629),(1387,1044931881915957383),(1388,93091568047716312730189853),(1389,124807321936022),(1390,16980304077),(1391,93091900318793220498014237),(1392,1139534415682830529),(1393,1044962120297414791),(1394,819747499681521727),(1395,15503777954),(1396,9408852908469007302810),(1397,1153061706366836926),(1398,127557309087913),(1399,132506520838351),(1400,42540427909027167699371856613660614720),(1401,96717644530288698296041501),(1402,968387732627292295),(1403,126459138875444),(1404,1153054010858872991),(1405,126459139350633),(1406,131956697489513),(1407,131956831232052),(1408,10671546420),(1409,77077876451020516003250288),(1410,139103724937384),(1411,139103053660328),(1412,169337474703413),(1413,1139536614974398628),(1414,8744801651408015532198),(1415,860289795288826018),(1416,8560329682331811201158),(1417,1099008615971963085),(1418,1044961022732017800),(1419,96725429056284504722087968),(1420,1008928926440464542),(1421,139103053660212),(1422,4868335428674904129759139724697629),(1423,9372026980360896299060),(1424,1387144423049437213),(1425,1387208749781360693),(1426,628946084029307015211317788807),(1427,11364275313378727567413),(1428,11364203208502535446581),(1429,1950094376470749213),(1430,132504104542374),(1431,864791188107345973),(1432,139104395993281),(1433,138005085651140),(1434,77380661420846272550281435),(1435,5192923329040899386955890381103200),(1436,1139533865859792992),(1437,8523346135937551974561),(1438,9408979014206778622145),(1439,1098999269451645062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533297,get4 s2533297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ea346c0c90f15 0xe7c29484b7167a 0xd3c0b64abb8aba 0x40c0cd8118967b) (w 0x31c09880ed048a 0x10140408509050a 0x1e4441088970cca 0xe7c294855d11f6)) (q (w 0x1bcc4c986ea8337 0x7c40de819b0d8a 0x157447d88971042 0x66a122c39f0a52) (w 0x91455e88611122 0x228c202898d00f6 0x157447d87911042 0xff20cdc39f0a52))) (q (q (w 0x1a341764245865e 0xce41fe48a3873e 0x2d0e59887769683 0xa125a2c4bd09b5) (w 0x4c425c4b4785ba 0x14a44108791157a 0xf2c2014b49873e 0xf243824b4b866a)) (q (w 0x2d3606482f28e0b 0x2a8436383db07a5 0x133c514855d0e5e 0x113454343d3833e) (w 0x133e1bc872a87b7 0x106a543c0370579 0x2ccc2bc4b4f88da 0x3bc43e4b338a52)))) (q (q (q (w 0x125c14b881296a3 0x1c8c2d58734892f 0x2d5606d8b2c96a7 0x18425abc0930c71) (w 0xb125acc75507f2 0x2d6e148803b08ae 0x2192466c5131199 0xa4415f4b5d8426)) (q (w 0xd9c21442bf88ae 0x115c460436789ea 0xa4457382c089eb 0x111c3ba8ae78076) (w 0xa025afc6f3087e 0xec16182c5054e 0x2b9a57ec43f15fa 0x1df2502ca0501b2))) (q (q (w 0x110c3ba4ae796be 0x23344d94b5f8eee 0xb0418382af000e 0x14a401d8b5b0e66) (w 0x10fc4c188cd8522 0x1c340c580ec96c3 0x8b43de48839106 0x111c3ba47bd9522)) (q (w 0x2cc43914b638efa 0x1b1a5b3c4cf16cb 0x266638f86a71332 0x2ae2542ca850e45) (w 0x2ae623d829108a6 0x27fa105c5a90415 0x201c05480bf0832 0x2924299854f0ca2))))) (q (q (q (q (w 0xde4294871f0416 0x26341cf85a902c6 0xe7c294898e8417 0x24e4560894e931f) (w 0x28ec1058b66929f 0x133c2d483411572 0x10ec39c49ff86b6 0x1cca55cc7350e5a)) (q (w 0x2aec4df82ed0522 0x16b4064868d125e 0x14245a442ed873e 0x6d2560c59f0cca) (w 0x7f4084c0010212 0xa64353871f1693 0x201c56087391572 0x197432885c10c5e))) (q (q (w 0x14cc396851d0a9e 0x1cc4524872514ee 0x1cac17687230e6a 0x2ae61ad89ff06f2) (w 0x75c39c821314e5 0x1c841d3859f100e 0x10143288023004a 0x153c15e863907fe)) (q (w 0x147c01881fd163a 0x145c14281eb0d4e 0x5b4399871f0a12 0xbb43918ab90522) (w 0x292453b853306b6 0xe7c4ff87350dce 0xaea176c3790e56 0x1cba00cc2c50032)))) (q (q (q (w 0x12c459b42ed85da 0x12c61bc877308d6 0x84c4ffc8650cc1 0x1e841dd875d14e6) (w 0x1c0c578822f0daa 0x12c43df87730e8a 0x201c32e85ef06f2 0x2d745394a778ca2)) (q (w 0x2ae63d083bb0eba 0x198455c8a1b0da9 0x17bc4038a7709a6 0x1efc3a2865d0ca2) (w 0x46250dc3790962 0x98412f826512b2 0x3fc43283f913a6 0x153c0ed875d0cc2))) (q (q (w 0x147438185331436 0xde43b987450f6e 0x5dc24642618076 0x70c0e2821301de) (w 0x1c0c37c875d033e 0x171c07182e682ef 0x29cc111829902ba 0x1e8421d89510a72)) (q (w 0x147429984950776 0x189c32e85ef0812 0x1944403862f0ca6 0x1be455f817682bb) (w 0x17bc0ae87c311e2 0x1eec299854f0cba 0x1efc3db851d0e06 0xc3415e417785f6)))))) (q (q (q (q (q (w 0x1ec07f82a1004e 0x1d744af83570cc2 0x8bc36a817703b6 0xec3a287030a52) (w 0x5de1bc8b390746 0x1b5440e80690cc1 0x9941fc422f8076 0x76c3ae866110ca)) (q (w 0x134c117815d0a9e 0x98459c82fb02ee 0x14743a284b10f7e 0x1eec42887b70ee6) (w 0x23417683790a66 0xd04453860682ef 0x11ac59886f308b2 0x5dc176822f86f2))) (q (q (w 0x1a3455d88a284c3 0x1312132c39f0b5a 0x21640cb868b064e 0x184407181f70056) (w 0x67c51081b7036a 0x214c4fa87550d5a 0x57414a80ef0d9a 0x125c21d89510a72)) (q (w 0x170431788070c8e 0x153c32e86510cb2 0x102428e87790a66 0x1e644ab402b892a) (w 0x3fc432824702bb 0x1d5405f80c70c22 0xec01581db16b2 0x9943c087750efa)))) (q (q (q (w 0x994560873d06b6 0x5dc04682ed06b6 0x3d2015c2611306 0x3d6262879508e2) (w 0x1d7422c88830cc1 0x153c32e85c11652 0x1474299874503be 0x1d120bbc3790f6e)) (q (w 0x153c32e85c11652 0x6de28e853303ba 0x1ad4130c1fd1169 0xc9e4c58213061b) (w 0x6de1bc81b70f6d 0x1c9c47283270da9 0xc9e381835b0a8e 0x25441b0806b05ad))) (q (q (w 0x2ad424a843b0daa 0x18bc40383270f86 0x153c32e86510bee 0x1efc28e853303be) (w 0xc3436a42d786f2 0x17dc4ff82130486 0xb5c2a785b30cba 0x6dc3ae874503be)) (q (w 0x21443db851d02ee 0x92c17683790a66 0x7f431c41778056 0x218c22541b78d82) (w 0x1b1422542438b52 0x92c10d821910c6 0x1412142d78b52 0xd6c4318aa5055e))))) (q (q (q (q (w 0x952186c5a905da 0x19442fb88070832 0x14cc28f854f0cba 0x138433d43278152) (w 0x17c4328894f0a9e 0x1b241dd806313f6 0x2fc16b830d064e 0x14a42d486ef0152)) (q (w 0x92c17683790a66 0x1d4a186c1dd073e 0x29cc59341b7836e 0x1704403876f06c6) (w 0x153c32e86510bde 0x7740de85330a3e 0x18c4fd43278436 0xd8453944198776))) (q (q (w 0x201c3a7844b8876 0x14742a786510c5e 0x1d1c10d81dd0a66 0xc3456081b7064e) (w 0xc360bb802b0496 0xc9e40f8a411549 0xc9c45380050c0d 0x16a41cf84590682)) (q (w 0x5dc176835b064f 0x77c13086c088d7 0x12c65088082891b 0x134e371832b00d6) (w 0x123410988650c79 0x134c2a7865d0bee 0x1dac28e875303be 0xde42998ac10f9a)))) (q (q (q (w 0x5dc015824b05da 0x19e2246c46b061a 0x65c17385c7027a 0x125c4a885390532) (w 0x1d9c3b184950876 0x189c204851d0a66 0x1944403862f0ca6 0x1b420cbc6590c8e)) (q (w 0x65c173c86510a6 0x84c10b821d043e 0xe9c55180f4832f 0x2fc4a885390532) (w 0x125421d8a73092e 0x14cc3b387630d96 0x153c173893681eb 0x14cc109821f032e))) (q (q (w 0x77c13041978a3a 0x201c225874f0d7a 0x197432885f70c5e 0x91c063815c8533) (w 0xec4cb81cd013a 0x1d3c2c680ef126e 0xeec14c854f03be 0x160412585330132)) (q (w 0x214c36f415d8a3a 0x201c323844b01ea 0x3d632886590c5e 0x77c49b88530d91) (w 0x65c0ae80f50a9e 0x3d61cf85330a3a 0x1adc34a89ed0e8d 0xec54080a9018e))))))) (q (q (q (q (q (q (w 0x14cc07a87c90ebe 0xbb4186846b091a 0xae0bb808d0056 0x5dc01583271305) (w 0x23d2015c2ed06b6 0x12fc293839f12da 0x57622b88cc81eb 0xae176802b06b6)) (q (w 0xd406388ad0105 0x3d62d480f482ef 0x9920cbc3c91605 0xd6c3bb8b4302ba) (w 0xac1bc87b905da 0x66e2cf819a848f 0x1ee417687d50486 0x92c015870b06f2))) (q (q (w 0x2cac35c4299848e 0x982173c2470056 0x214c35c86d9043e 0x19742fb82e70ec2) (w 0x91c29981df0a9e 0x1ee414c87c50a3a 0x1d2401582ed06f2 0xd6c176815d0056)) (q (w 0x2d8407a832682bb 0xde43dc82ed06b6 0x7ba015c15d0056 0x123c330415d845a) (w 0x7be26783790056 0x1c8a123c1df0e89 0x7bc1ad8b6504ca 0x29241e981e88533)))) (q (q (q (w 0x7a62cf85810496 0x7a447d88971331 0x14a42ae859f0e0a 0x7a6524839f084e) (w 0xa6437780bf1331 0x29242a7865d0bee 0xb9e0f7898d0a66 0x16c04180311645)) (q (w 0x1c7c0de876f0656 0x7a417387390832 0x17dc328802b06f2 0x153c32e85c10bde) (w 0x263429981ef1492 0x82c0f741e98532 0x224459d420b8532 0x23ec1aa840500f6))) (q (q (w 0x14a42ae859f0cca 0x2d22173c739073e 0x1cd430486a7001a 0x201c04687310e5a) (w 0x19440f4820b05ce 0x153c32e85c10532 0x7bc4c685331492 0x18420f4c71f0056)) (q (w 0x1e8436689f50092 0x1cf401d84510f02 0x25e428540498056 0x122105c03b08a2) (w 0x5bc3aa854f151a 0x1bcc39e819b0416 0x14cc1ad822f04ca 0x7a40f7802b131a))))) (q (q (q (q (w 0x66c04282428093 0x2160f7802b0b02 0xf8412a855f10bd 0x2a94054830f05ae) (w 0x16a4377881f15f2 0x7bc1cf852906b6 0xac228808503ba 0x7ec2e8422f8496)) (q (w 0x277c2c581610c72 0x234c1af836308c2 0x19742f7819f0ede 0x153c328821b100e) (w 0x2c92121c1dd0a66 0x90c364866700d2 0x21411781b70832 0x19442fb84510076))) (q (q (w 0x14cc0ee854f0cba 0x7a4015898d084e 0x83a0dbc0490496 0x157c3038579026a) (w 0x2a9418783e1114e 0x16a440f8af90682 0x1daa107c39f0a52 0x422117c71d0416)) (q (w 0x1d7c3278b2f001a 0x42612587670ec6 0x82e228886b0415 0x19442e088070211) (w 0x1cec0b7854f0cba 0x214107822f0416 0x12412581b708a2 0xd6c4c6808d03d2)))) (q (q (q (w 0x1260f7802b0a66 0x1bec040828312b9 0x1b9c53385a902c6 0x2141074081873e) (w 0x20421f835b1662 0x21601581ef0092 0x2d434d84470d29 0x67c55481fd11be)) (q (w 0x82c0ef897f0436 0x66c1a18ae712fa 0x21457e897b04ca 0xac1ad898d0102) (w 0x2c12024c1ef0092 0x1240158449140a 0x126338849a8057 0x6ca040cae50e71))) (q (q (w 0x173c072812503e6 0x26dc29280f70ba6 0x234402f81c300ca 0x7640cf85ef0b82) (w 0x196039883e80bf 0x41c21988e10271 0x9ac28685630aca 0x8dc2d284a70f1a)) (q (w 0x3de1e2860c810b 0x254a083c34d00c9 0x27dc3024109869a 0x5be3b187ad069a) (w 0x1de20cdc6550a9d 0x226a0dbc74b145a 0x49c165833b097a 0x7be1d983ea83d3)))))) (q (q (q (q (q (w 0x82e1e0839707fd 0x75a107c61506b1 0x167c35141d780e6 0xd040b688fa845f) (w 0x14a41a783990abe 0x1ba2121c39907fa 0x37c28c426583fa 0xef4121426b81ba)) (q (w 0x180216bc5ad0533 0xac39442e7877e 0x1bfc4af872885db 0xac06482d70b5a) (w 0xc3614e836c85af 0x2772122c3c30489 0x14bc3da43278c4e 0xc361e1830c8657))) (q (q (w 0x15341868a250509 0xf0c51b43558786 0xa0442e82d086bf 0xece0038a130fae) (w 0x11a21e9c54d0f45 0xfe4497839f0f16 0xb5e06482d70b5a 0x15241b685130879)) (q (w 0x118603886088897 0x1d0219fc33f137d 0xa6436e44698502 0x3242d6892f06be) (w 0x123628289a488d7 0x123e2b784e30ae1 0xdbc1b9838507bd 0xa4422b841e8937)))) (q (q (q (w 0x134e03c8280883f 0xdc218ac315009d 0x14142878551149a 0xa0c142836c86e3) (w 0x138e1d388b289c3 0x220431484eb0a9d 0x13a455844eb8a3a 0x147437b856b0c4e)) (q (w 0x268a275c4eb0cd2 0x7f444443238646 0x149e0d4877a8a33 0x6c229cc70d1621) (w 0x11b4541851305fa 0x14ac2b6856b071a 0x37c21c42fd8522 0x1bfc2a482a301b6))) (q (q (w 0xf541e7882a8acb 0x15c601587428adf 0x174614d85f90bad 0x1f3c38a84950cbd) (w 0x4d4002812916aa 0x17e6455864e8ba7 0x9aa302c0050c11 0x1574135c34d0a52)) (q (w 0x140ee85f88c0f 0x14bc3cf85868c2b 0x236232ac51b0aa6 0x7fc3754671930a) (w 0x1b760ef86ea8d47 0x84c10d81d70c9d 0x75e06d800501ba 0x14379c4510c11))))) (q (q (q (q (w 0x1be42b986088df3 0x19222b9c70b000a 0x182c3ac86e708b2 0x199c0da84f305fa) (w 0x116430442fd800a 0x17043f982fc8df3 0x153c351865d0ca6 0x146c2b98531087e)) (q (w 0x14308802b0e32 0x1430886dd127a 0x1431c85f885fb 0x110c002864d0d46) (w 0x153431c864e8bf3 0xa7446b46a3800a 0x2ec38146dd800a 0x1f403d81c700ae))) (q (q (w 0x1441e183d70612 0xb740eb8373074e 0x157c38e86dd06da 0x7f4351826b0c0e) (w 0x2b7429480430012 0x4a422185f90e32 0x184430a8573025e 0x147c002864d069a)) (q (w 0x4be2a2860680a3 0x37c06c843f1181 0x1c1c27a860883af 0x1406f80d900a2) (w 0xc0c42c40518dd6 0x14617e805084d7 0x75e21381d715f5 0xbf61e883d705b9)))) (q (q (q (w 0xbf41b782b51181 0x6d410487191616 0x36400280830012 0xad602880bd01be) (w 0x37c06c84531181 0xad60cf82b48607 0x15ce0028adf0011 0x14437385d3085d)) (q (w 0x1b9a2fcc651100e 0x182c14a88130ba6 0x203417e82b506de 0x170431785f90d8a) (w 0x1c742a7865d0ca2 0x1c0c0eb8add025e 0x14015864d08d6 0x76c28f853f00a2))) (q (q (w 0x19742e08572825f 0x67c29f81d70a9e 0x4bc38c81db0a3e 0xad61ce892c825f) (w 0xbf61ce85af02c5 0x182c08c81791131 0x13d401d85d30e2a 0xeec4598a4916aa)) (q (w 0x156c0b482130da2 0x36406e812905b6 0x185c38e80df01b6 0x195c37f802b0e32) (w 0x376002864f00a2 0x24343738179011d 0x23e06d80d908de 0xeec362816912cd)))))))) (q (q (q (q (q (q (q (w 0x18145aa8715011e 0x1bfc0eb802b0e32 0x1c74002864f0cae 0x108a047c0510c2e) (w 0xc0c1488a8305ee 0x13ec284808f0e0e 0x37c06c812901ba 0xac30b871d0a6e)) (q (w 0x14432b86ff03ae 0x23e09780050c9e 0x1baa06cc09d0c11 0x11bc4a5408f811e) (w 0x3760ed87fc81b7 0x23c38587cf0c11 0x4d4002812900a2 0x4a6379856481bf))) (q (q (w 0x1002097c0c31261 0x11b441d4135872e 0x86c474899083af 0xb7216dc51b0aa6) (w 0x5b217bc39d072e 0x37c2344303872e 0x11a61e284e08847 0x195227ac5490cbd)) (q (w 0x18f40ee8445092a 0x15242a2864f0cbe 0xa14141836d0a9a 0x108e211861b01be) (w 0xf1c36880ad1339 0xb3416982d90846 0xa0c1b9442381be 0x26722adc0df050a)))) (q (q (q (w 0xb6421188f90172 0x108e06f82cd05a6 0x1514327821b0c79 0x273436845658a9a) (w 0x18f410d821f0c9e 0x159406f82850506 0xf641bb45738846 0xd6c05986d1101a)) (q (w 0xddc23488f886ef 0xb6421185650ae6 0xa1416682d30506 0x7f4333437781be) (w 0xddc211c2550012 0x1cc591866688d3 0x17cc43685450ab6 0x77c333446988d2))) (q (q (w 0xa0c3d1446988d2 0x15ce2a280df050a 0x86436883d909c1 0x37c2a285730c9e) (w 0xd0c3ed446988d2 0x9640bf86830c12 0xa040ee89fb0be2 0x18f41bb80df0506)) (q (w 0x1cc1ef864f08d2 0xa0c1b9805b00da 0xb641698469050a 0x108a12cc3a701be) (w 0x29cc211c67b0bee 0x1524327865f03ba 0xddc1d382590a9a 0x70a12cc4690c7a))))) (q (q (q (q (w 0x13cc2f7857393d6 0x108c36187f50cba 0x96406f83770506 0x774234863d0a5e) (w 0x15342a4864f0cbe 0x96606f825909c2 0x159410f880d06e5 0xa0c234863d04b2)) (q (w 0x9661ad80df050a 0x1cc40682290c9d 0x2f406c437786b6 0x153432782290da2) (w 0x26d4142828306e6 0xb3416c82d304b2 0x12ea06cc37701be 0x197c21c843302e2))) (q (q (w 0xa1c25f843f088a 0x13d406f82d30506 0x199a0b8c581088a 0x15ca12cc54f0a3e) (w 0x29cc2c383a709e6 0x197432885ef100e 0x193c32f849504b2 0x37c141854d0a92)) (q (w 0xdde0b8852f01b2 0x233c32780770ab5 0x197c249843d01de 0x201c539858b0cce) (w 0x197432883df0bde 0x22cc30d82590e82 0xa0c1408287074e 0x14bc2c082d905a6)))) (q (q (q (w 0x37c06c817106ee 0xa14141837706da 0xf4c32740d981be 0x36433381db02e3) (w 0x36606f82850506 0xa0c0ed87a30c9d 0x36431e8545050a 0x1a0a12cc66701be)) (q (w 0xa0418d8329150e 0x186a1bbc0df0506 0xd6429480090722 0x2bc4ce43d3871a) (w 0xe9c32d862107d6 0xf4c1bb83d90da2 0x36431e83c511f2 0xa1416c82cd05a6))) (q (q (w 0xd221bbc0df0502 0x10fc15d82c1006e 0x193c29a83770a9e 0xdcc33380730a3e) (w 0xa141418281097e 0x18f41e282590a8a 0x37c16682d301b2 0xa14141836d006f)) (q (w 0x36431e854501be 0x15541c9805281b3 0x1d6424784c501c6 0x1fcc3238a8903f2) (w 0x149432986590c4e 0x24ea12cc20908de 0xeec0dd43778b4e 0x1b441bb863d0aa6)))))) (q (q (q (q (q (w 0xde44da88f910a6 0x193c12c854f03be 0x1144104865f0c72 0xaf416080090636) (w 0x14cc223846f0076 0x14941ac85290c36 0x9dc25f84d10c16 0x12ac14282830502)) (q (w 0xb3416982d901b2 0xe920ddc60901be 0xb6406c84ab0056 0x6ec06f82cd05a6) (w 0x131411b817486ef 0x18f40ef8647136a 0x203c2a7864f0cd6 0x11bc12c8639091e))) (q (q (w 0xfdc21f84570c16 0xaf4160831b07da 0x2429182090076 0x9dc1bb884d0c36) (w 0x182414282830502 0x12ac29e81bb071a 0xb6416682d301b2 0xec160400981be)) (q (w 0xa04004865f08a2 0x199c30480df0506 0x140c27d88548013 0xf2c05f804a81b3) (w 0x6ee1e18ac882eb 0x208a12cc3bd1591 0x2c443942778192 0x90e2cf824286ef)))) (q (q (q (w 0x144c2838ac9050d 0xf7e037864c87a7 0x19321f6c1df0e85 0x275c12843f7805e) (w 0x19742fb8409026e 0x284a128c6510c5e 0xce40f584238012 0x1dac0cf87088867)) (q (w 0x148c0ff89048873 0x2fc53184b0887b 0x4ac0a5894088d3 0x13cc3ac44bb824e) (w 0x25d40cf843c89a3 0x10fc2a744e18ed6 0xa9449282c109eb 0x1c4c31e883f0062))) (q (q (w 0x1d4a283c291069a 0x1daa283c5070a3e 0x20d431e852593ee 0xd3407087530ab7) (w 0x156e1a6855a8acb 0x141c32e85c10ac9 0x18f40ed85248a0f 0x141c2b2c34d0ea6)) (q (w 0xc44189836e8a0f 0x174e5178a188ae7 0xaa62a482a91239 0x3bc3a988930e11) (w 0x15341b98295085a 0x18943178925069a 0x3843ea8409082a 0x141c3e6851d0512))))) (q (q (q (q (w 0x17e420484388bf3 0xa243e680e10faa 0x18f221cc7530a0e 0xd342a48373055a) (w 0x17e44dc84388bf3 0x10e638985650a0e 0xa8c16080150c79 0x17e621f89b9042a)) (q (w 0x1816093889d1135 0xa8c2288a110581 0x17042ad87528c0f 0x181c492854f0cba) (w 0x17e43e6851d01c2 0x10e628387390872 0x1d4a283c39d14d1 0x159421c455b83b6))) (q (q (w 0x21944f488288873 0x9540bf82130fc6 0x5dc34f876b04b6 0x3840d8875282ef) (w 0x5de0bb85f310da 0x38437184e10ea5 0x11a40de802b0fca 0x80c1bc87c302ee)) (q (w 0x10e43da802b0fca 0xde43e141778e72 0x5de0bb86c089c3 0x2e437184690f85) (w 0x5dc39c86c1015a 0x5dc0ef875282ef 0x12c645684b082ef 0x1ed427080c90ab6)))) (q (q (q (w 0x156e0bb87810872 0x20c227ac4f515ad 0x1f9428d84f5022e 0x50e0a184ba822f) (w 0x3b44368653022d 0x20c0118753106a 0x50c31e802f0332 0x32423484b1037a)) (q (w 0x1ed4299802b01c2 0x156c0bb87810872 0x1ce421c87b509c2 0x80c05a825a822f) (w 0x5de1de84cc8287 0x170433584d10371 0x148c544862d0c56 0x64408d41b988de))) (q (q (w 0x96e15182d08237 0x237a21cc1fd0d81 0x11a610d819f03b2 0x29aa258c5a313b5) (w 0xb541d244bb890a 0xbbc41544d18596 0x1aa2270c3810612 0x145c42144f58722)) (q (w 0x1fac40489068ab7 0x24c51f45658aa6 0x154c3f580910ce6 0x24e03886668123) (w 0x50a2fcc03b0e3d 0x84c2c646079462 0xe9c28b80ef03a2 0x1cc1b783730bce))))))) (q (q (q (q (q (q (w 0x182e42e83728bcf 0x1de03b8615869a 0x20aa30bc9fb0be1 0xa644998a3d14d2) (w 0xcd419e882a8c37 0x18b60c480ec8c57 0xb0408f811d0522 0x20c33380230042)) (q (w 0xf8c125803b10ee 0x18f65ad87468043 0x78419084730ba1 0x1b3c26484c70d0e) (w 0x1d2c3758179031e 0x19e409e8a8883c3 0x1d22190c51d08e6 0x11ce14a82a30876))) (q (q (w 0x20aa2e8c52704dd 0x197e1c0839d0792 0x293a33cc33b14a9 0x1bc233dc54d045a) (w 0x138415d46838162 0x199a34fc60d0546 0x20aa019c2c10066 0x2bbc375833b05b2)) (q (w 0x2d6c1488033054a 0xe2434f8aff0e3e 0x20fa019c43f0522 0xcc57b869f8126) (w 0x15bc4014033869a 0x183e30786c88adf 0x1384351c09306dd 0x2992362c3070ae2)))) (q (q (q (w 0x1b1458d46cf8a9a 0xe5c197882a8d8b 0x102c34746d185de 0x10fc4bd82910a56) (w 0x1b7601289a88d1f 0xf8c378c2ef0749 0x1c1e049856e8de7 0x1c2628d89850dd9)) (q (w 0x1bcc37582a505b1 0xde43a186a30d8a 0x1b443a244e189c2 0x86c50544e189c2) (w 0x5e408f871e8d47 0x11bc0b687468d8b 0x1d0a368c34f09c2 0xd3c16783790e0e))) (q (q (w 0x1fcc4c2848e8de7 0x1a1c0bf84cb0c86 0x1d4c37987450686 0xc6c222851b101e) (w 0x5fc3f746d18da2 0x1a1c290846f13ba 0xc6c0b683430e8e 0x36400446f389c2)) (q (w 0x22042a78a49126e 0x5fc1ac84cb0c8a 0x1d1c343828908de 0xc6c0b683430de6) (w 0x146c298844509c2 0x1d0a379c34f0c8b 0x13d43a2470786f2 0x1a0a27ac6d10de6))))) (q (q (q (q (w 0x201c495468382fe 0x2b1a368c4950c5e 0x19442a786c309ca 0x24dc14a821b0da2) (w 0x24c367836f0e76 0xef41178753092a 0x109c25f834f05aa 0x8be2b88531088a)) (q (w 0xac43cb83010b65 0x1384399822f0712 0x157c25f82cf0496 0x13d43a885290ae2) (w 0xac631b8936845f 0x139628d852f1359 0x24dc15889f7006d 0xed43074037869a))) (q (q (w 0x114416144f5874e 0x2de19480b68b67 0x163433780ef0d89 0x183e3a4831b0e9e) (w 0x16ac3128a0d0ea1 0x3b40a784d7082a 0x3ec09084bd01c2 0x1d4c3a387490812)) (q (w 0x1c7c04180cd0322 0x1b24114860f068a 0x199c41583bd07a2 0xae415b8033131a) (w 0x1d4c39d8289051a 0x14b42a2854d06b2 0xdcc1d3830909f6 0x24c3a3883f06de)))) (q (q (q (w 0x3ee1a684e10712 0xdc08c81e10e79 0x10542a7843b01c2 0x189c44086330c8e) (w 0x19dc07780f101e6 0x29cc2c686730cea 0xa2422c874f12e6 0xec07d82bd0586)) (q (w 0x2634297803306b6 0xde3a387490812 0x1c7a079c22906d6 0x4451541e188b2) (w 0x16ac38883e88023 0xf441eb882a856f 0xce01985708573 0xdae2b884e10711))) (q (q (w 0x2821f4c06d0471 0xaea050c5a10a8a 0x15c4375829110ba 0x115c38f436b86d6) (w 0xa54214436b86d6 0x105601882bc852b 0x1a8a2c6c78f0ae1 0x1cec49b821b0fee)) (q (w 0x14bc2f588070b1a 0x16362b8836f00b6 0x19442a78073126d 0xcc2b8836f0b1a) (w 0xe9c297836b131a 0x1944158854e8b1b 0xe9c2c684730c5e 0x26343a380330ae2)))))) (q (q (q (q (q (w 0x1d12158c52f06d6 0x16f426480bf0592 0x15643648073013a 0x24dc524821d049a) (w 0x162c2c289df11d6 0x194433b83210a9e 0x18bc31a86270c82 0xa8c23987490c62)) (q (w 0xcc2b8874b0e7e 0x14bc1b5898d0e8e 0x179c3a4424d8562 0x1d1c52480730a16) (w 0x15342c084bf06d6 0x1bac03b42c98ae2 0x162c10f86c90a9a 0xb242a78651100e))) (q (q (w 0x2634019852f049a 0x1de2b882b106d6 0x162a009c0130b8d 0x24dc10d854f102a) (w 0xcc15880770e76 0x1de297836b131a 0x3bc21b84510e3d 0xa8c24981c1049b)) (q (w 0x86c2b8807712e6 0x14bc49b854f0e76 0xdac4c684bf0066 0x1dc50b89728563) (w 0xac41d384bf0ae2 0x16c12681be8563 0x153c32e85ef0562 0xcc39d89370436)))) (q (q (q (w 0x124c297836b131a 0x12fc03b89730546 0x25cc58f80338ae2 0x1cc25f858100ee) (w 0x15c2019c5710066 0x2b742b740778126 0x1d4c03b8571069a 0xd342b840338066)) (q (w 0x1cf4235857080ef 0xae41b7424d8066 0x16cc01b42b180da 0x1b24114871f0076) (w 0xdac27a80fb0562 0x1bac42e824d0e8a 0x15c441589b10ea6 0x15341a542b180ee))) (q (q (w 0x15c441582b10e76 0x14a438b42b180ee 0x12fc1b582b10abe 0x1c7a158c57115ba) (w 0xdcc2a6873b01e6 0x15c434f809306de 0x1d4c1da807706d6 0xcc39e82b10b42)) (q (w 0x199a03bc24d0e8a 0x15c403b8093854a 0x1b404e871e80ef 0xcc39e8571017a) (w 0x273a019c0770d92 0x24c2b840778a8a 0x93601b871e8127 0x3ec33381e11589))))) (q (q (q (q (w 0x24c019874f0ae2 0x12b41ea80768067 0x90c31583fc80ef 0x16742b88a3d078a) (w 0x92c43b81988127 0x151407987528563 0x3ec08983a7057e 0xde43a1834d0f36)) (q (w 0x2f43648025003a 0x3fc39d82b10332 0x47200ec02f0206 0x9da079c11f0c5a) (w 0x2420ccc7ed159e 0xe340cc87530776 0xac61dd85648123 0x1d4c0cc84e11485))) (q (q (w 0x115c3a380910562 0x74457874f0042 0x8c3a185710ea2 0x265c39d8b010d92) (w 0x29d438387450106 0x1002010c02f0d52 0x21ba048c40309c2 0x1c1c0388545069a)) (q (w 0x666010824b10ee 0x19ec33782290e75 0xac608f8a9102f2 0x8a41528457006d) (w 0xca415889f70e76 0x1c41a6869f0e92 0x1b241da83790e86 0x1a1c0cc8753017a)))) (q (q (q (w 0x841258877018a 0x1d3a010c02f003a 0x740178021115e 0x862a28764803b) (w 0x93201bc2ad155d 0x1d4c15c86c90452 0x15141d38291051a 0x3ec1b9836f057a)) (q (w 0x1cec018869f00e2 0x3ee1a689f7054a 0x1aa20ccc3270c85 0x169c048424d8e12) (w 0x3ee07d8666855b 0x20aa019c0330ea1 0x184c09642b1873a 0x146c08a42b994e6))) (q (q (w 0xafe56d841a822b 0x230a164c59d1451 0x15742ca84e702e6 0xac61cb82b082e7) (w 0xc8631387f30ded 0x6662208199098d 0x73a193c84f04a9 0xd2e2a3859b0a22)) (q (w 0xdae10484450c71 0x5160f28145161d 0xcaa0a6c14d05f1 0x2432441e58a66) (w 0xcae1d1857c85f3 0x106e34980b10da9 0xa442958455057d 0x9f413f81a0857f))))))))) (q (q (q (q (q (q (q (q (w 0x128c31d85d5024a 0x56c26182eb0282 0x28b44e1830506f6 0x161c129854f11b2) (w 0x17cc329866d1246 0x178443685c1100e 0x154c28d85670a5e 0x206a0d0c1ff03be)) (q (w 0x56c260830506f6 0x14bc12989230b0e 0x1944403865d0bee 0x28b417585671386) (w 0x146c0ff88d90aa6 0x26fa0adc6530fe6 0x13aa13ec397073a 0x299c237871f03fe))) (q (q (w 0x292414482910e5a 0x36c32c427f8e6a 0x10fc224854f0e5a 0x9fc15e82c10636) (w 0x146c52487351462 0x36c37d84ce81b7 0x14cc153802d0062 0x854394802b0e6e)) (q (w 0x7b2016c6c70c12 0x73408f80db8352 0x114429c803b058e 0x82e05f820a83db) (w 0xa0417c844d0581 0xcec162427f8506 0x4040f642c7851a 0x1ac04c802d03db)))) (q (q (q (w 0x8c2016c24b00a2 0x5ac473423181be 0x2a3a0b5c4b11542 0x5042b543058a56) (w 0x21ca0a0c20104a6 0xe7c59c4201815a 0xdee03983de84a7 0x21c2121c3bf0485)) (q (w 0xe745a043df8466 0x128e2d78b4c88e7 0xb9a260c4571409 0x148c0fc42e78ac6) (w 0x9661a8825883f3 0xcaa261c4530cf1 0x2f44a2432b8a52 0x139e06f85608993))) (q (q (w 0x125a275c5ab1471 0x13b41b344978a7a 0x2162a3808486cf 0x612276c06f13dd) (w 0x1408241858b56 0x13d626088cc820b 0x83a1d9c2dd0765 0x14fc008420f8a56)) (q (w 0x56e0ef815a8023 0xb6a285c8451141 0x2ac01f42db8a5e 0x17e2a0805e807f) (w 0x1b5a024c9d10091 0x1f2a055c6d90886 0x2a2a2acc7d30886 0x6da2b0c5af0192))))) (q (q (q (q (w 0x158c59a41b788ba 0xe040b145658b46 0x8fa2b7c0c90ac2 0x1aea2c2c23100a2) (w 0x1e34258458d913e 0xc6619a83188963 0x5c6141828502e1 0x19822cac6171271)) (q (w 0x112441c459d80e2 0x29122d9c5490816 0x267c26c45c78b52 0x17c421f846d100e) (w 0x154c12a85f51032 0xac3d544d98a36 0x17861c489828bab 0x14540d488c70271))) (q (q (w 0x179e01587368a2b 0x20ba09ac3c10269 0xd3c18145118a22 0x3f423f82308607) (w 0x3f60c885a512e2 0x1ac2307c5a513b5 0x8a43fc46138152 0x189615082c28c2f)) (q (w 0x1474221840913b1 0x18ce1fc82d28c5b 0x1d0a31ac1010f79 0x24231bc37901f6) (w 0x18ee2d1850715a2 0x20ac14688290e3d 0x19be3a283bf0792 0x165c31588e302d5)))) (q (q (q (w 0x168c37584a70aca 0x17a62fc85e882d7 0x5ae21f816b15ee 0x1d1439e88770559) (w 0x17e65ad871e855b 0x18ae247846f0e8e 0x22042a78633126d 0x1384158862b0cd2)) (q (w 0x14cc28d86eb071a 0x168c3a780fb0e86 0x1d3a33cc7450122 0x95c415817f01a2) (w 0x22c109879315d2 0x199c095886501b2 0x265c056801b130e 0x214c46a86c90d0e))) (q (q (w 0x22042a78a49126e 0x1bac33686690bee 0x168c40f408b8a66 0xd64159850a8257) (w 0x13c06c80ff004e 0x6c09389870cce 0x214c46a803b132e 0x50a027c6eb126e)) (q (w 0x235434342b382fe 0x153c32e85f70566 0x662285c5330a36 0xd642ab828900a6) (w 0x1d2409d875908de 0xe3c3a3898701b2 0xb4c0f6801b0726 0x265c3158b5b02fe)))))) (q (q (q (q (q (w 0x13c46a832f0d0e 0x22c2858a49126e 0x146c25f873f0dd6 0x13e2dc85fa8037) (w 0x7b2045c5030a29 0x6664cb871f0dd6 0x3a2285c6370e89 0x11f414781e91052)) (q (w 0x2fc04840e988a6 0x153c5038a4883d3 0xe9c48a86751102 0x146c3a4853103d2) (w 0x2bfc3a787510aa6 0x160407d85710b62 0x191431e41e98496 0x29243f98647049e))) (q (q (w 0xeec45986730cee 0x7a4364821f156a 0x2bfc4b986370e8a 0x154c3a187490e9e) (w 0x7a607d85710ea2 0x199c386860501d9 0x292422c8aa516b6 0x2bda127c3410332)) (q (w 0xd04127854f0bf2 0x16040cc87490a62 0x3ec2b887510a36 0xafc1c681d6849f) (w 0x66457b871f02da 0x75e07d85710ea2 0x10244a8819509f1 0x656328862f0ca6)))) (q (q (q (w 0x5b4147c38d0ce1 0x75c1b381950e8e 0x18bc32987f30a36 0x161c10988410e86) (w 0x7a41278651100e 0x154c0cc87490a62 0x65607d85710ea2 0xe9c05f828f07fd)) (q (w 0x2444364851b14f6 0x3ec3a185710ea2 0x21d4134874683af 0xe341c7839302da) (w 0x1d2c354898511b2 0x1d442a9851b0e7e 0x75c2c180fb0ae2 0x654250849f0682))) (q (q (w 0x194c32887f3100e 0x7a425f8749049e 0x13ec3c941958332 0x65631b8745032a) (w 0x1fec0ebc34107fd 0x23641c680bf032a 0x244436486a90406 0x194c32887f3100e)) (q (w 0x7a431b8745049e 0x1d4428d87430332 0x6564cb80fb0ae2 0x4ac15881e10c05) (w 0x3643c941e18bd2 0x2614333801b0e9a 0x6543a9871f0d52 0x15c43a887430a16))))) (q (q (q (q (w 0x66457f874f01f6 0x1d1c249842481b3 0x29241098b5b0b2e 0x191c0bf82b304ae) (w 0x19b433586870bee 0x18ac05483fb018e 0xf2435489850cf2 0x191406c838d0562)) (q (w 0x6643a4874f15fe 0x142c1f181950ea6 0x36607d85710ea2 0x15c406c866f03c1) (w 0xf8c0ca875301f6 0x261c38f40d98a16 0x3664cb80d90dd6 0x22e1ef808b03a1))) (q (q (w 0x2044139810f0399 0x272087c23500d6 0x36438f8877132e 0x1694452409d8c6e) (w 0x65631d850a81b3 0x1d442b880770125 0x19bc364816b049a 0x27439d8195017e)) (q (w 0x165203bc50b07c6 0x18c1dd8751130a 0x1b2407d87430ae2 0x142c39d80a9017e) (w 0x1dc3a9809d126e 0xe9c0eb40938e7a 0xe342f8880703aa 0x142c29a88bf04aa)))) (q (q (q (w 0x27439d821b126e 0x261428d80770ea6 0x2404022866680ef 0x2d43648687068e) (w 0x1aa42858077015a 0x15c42d4861a808b 0x1143a840778a16 0x1c7c39e809300ee)) (q (w 0x16bc179871e808b 0xf8c022824b10ee 0x7433340458a16 0x1cec0ee873d1492) (w 0x2b4413b4077813a 0x2b4428540938a16 0x656197850a82d7 0x150c182897b0035))) (q (q (w 0xd3c1c587490356 0x6544158563045e 0x24c0b5873d130a 0x1d44022874f013a) (w 0x1d0c35484e10ae2 0x7438f40938a16 0x142c19c8092803b 0x24432f87ec8127)) (q (w 0x24628585a70196 0x1d4404e824d0e75 0x249c38f40cb8ae2 0x1b2414680cb087e) (w 0x24439e83cd02d6 0x2c52065c50b0126 0x10fc38f897b0072 0x19e201cc0450a16))))))) (q (q (q (q (q (q (w 0x93400d86c90182 0x32c35489850072 0x27439d80910e7a 0x1d44285874307c6) (w 0x24c022874f0ae2 0x17dc15986a88037 0x1cec29a854f0cba 0x1d4428d8077013a)) (q (w 0x1a1c022874f0ae2 0x250c333401b8036 0x11438f8aff12f6 0x1cf404984b68073) (w 0x24628580390036 0x24415883c90559 0x142c1f180390036 0x1c7a00dc0fb0ea6))) (q (q (w 0x142c19c828d0fbe 0x1cf400e86668073 0x159c01c868e803b 0x195201cc0450066) (w 0x1dc022897315fe 0x1cec00e821b0066 0xb6a048c01b013a 0x17dc3f98807130a)) (q (w 0x153c32e86530ca2 0x146c00e80910072 0x27439d85350066 0x1143a7801b00ee) (w 0x6c15386668037 0x6142bb401b8122 0x15ec0a284da803b 0x82452b40338902)))) (q (q (q (w 0x9cc29389348073 0x1de1df8276808b 0x110c26e84a90f55 0x11342584091887e) (w 0xd044f940938682 0xfcc1f88032813b 0x129c3828aa10956 0x157437f80cf0aca)) (q (w 0xe641d084aa8067 0x32e1f685f48183 0x12aa07dc2e511d9 0x13520a2c3bf0792) (w 0xcd43c58313118a 0x9640dd800682d7 0xf041e58158830b 0x260c0f68a66832b))) (q (q (w 0xde03880368333 0x284a0d5ca5905f1 0x22e20ddc197146e 0x1a040b341e18aa6) (w 0x89c0af84a101e2 0x1924018823881e3 0x1bf435e415f80da 0x57c36f8229076a)) (q (w 0x1f8429a83790f62 0x59e03882f882bf 0xdcc0f4c2a50c91 0x59e1a6854502ce) (w 0x59c0f6c3790f61 0x19220afc15f0fc6 0x2a6c31c416780e2 0xd5c3e489830c5a))))) (q (q (q (q (w 0x76c29a82890522 0x284a113c7d10a52 0x89c39982bd0612 0xc4152836f091a) (w 0x2b740b382150c92 0x1332113c02b0f62 0x57a117c545079e 0xa9c4c1415f844e)) (q (w 0x82418186490c72 0x5d416942278d7a 0xc4120417581be 0xce414686490c72) (w 0x82411381751426 0x1f8c3c486df0d7a 0x9da0bac02b0fc2 0xad40cb81bb072e))) (q (q (w 0x7a43d881750ffe 0x8e20bac7bf0192 0x19240cbc03100d2 0x1ec40b3894683d3) (w 0x1f840f486df0f12 0xe5c03b87e315c2 0x89e3c487e083d3 0xef436f87b10056)) (q (w 0x1dc3f181e90782 0xad40dd41e9872e 0x89a0ddc7bf0ffe 0x1e2c3d886df073e) (w 0x1922113c35f13ce 0x12e06483cb0096 0x1e243d8816706e9 0x16b43f0804b0dbe)))) (q (q (q (w 0x1922025c0c9044e 0xce414682bd0062 0x6ec3f1804b1426 0x1efc064817503d2) (w 0xa8415d404b82be 0x59e0f687be82bf 0xbe2025c04b0035 0x59c0bac34d13ee)) (q (w 0x19220b3c04b0ece 0x37c0cc41bb87f2 0x9400b82bc8333 0x7b603c82f883d3) (w 0x1d9c0b380c90375 0x17442db404b8096 0x4560cd81148377 0x4520cdc19b1075))) (q (q (w 0x1a9a113c51f0412 0x14c43d542358412 0x63425d42398a66 0x93614f82d08483) (w 0x24c140809d137d 0xb9c55582dd000e 0xf82049c5af046e 0x16bc0648561021e)) (q (w 0x1c140828305a2 0x73204ec09305ba 0x28ea087c017002a 0x15b2127c6bb0952) (w 0x84c32987f3062e 0x154c28d88b30a9e 0x10fc561824e84af 0x95c38c8632849f)))))) (q (q (q (q (q (w 0xe341d3830f049e 0x1ce406481630806 0x14cc1a085af05ae 0x24e049809d0946) (w 0x53c25e81010235 0x269c4b58491024e 0x16bc16b819108b2 0x24c2d7856e813b)) (q (w 0xc0c04e87288127 0x2762d782d505ce 0xf6c04888f70ead 0xd042d78191134e) (w 0xe340cd40918e52 0x25ac189846d103e 0x2443948191134e 0xb5c3d9851b0b5e))) (q (q (w 0x1ca2048c7b503ca 0x246048811b88b2 0x12ac04882371555 0x12c2d78093013a) (w 0x2442518a488123 0xa0c15d40918096 0xaea049c07909a6 0x5dc42e80070502)) (q (w 0x24e2a683550126 0x1e412c8375000d 0x1be404940798a9a 0x207a03cc0790682) (w 0xc3416e82f7077a 0x2442a68079069a 0x2d1203cc04b0b5e 0x274c119877b090a)))) (q (q (q (w 0xad2048c2cb045a 0x12c2d780790192 0x12ec226809080f3 0x102048c2370676) (w 0x2440758153018a 0x1ebc116877b13a6 0x274c2418233056e 0x18d2020c04b0b56)) (q (w 0x10422c830b0076 0x16ac4e9877b0906 0x1c44119822d0096 0x1e9a020c23301be) (w 0xe0c55640918056 0x13ec282815d09d6 0x1ebc13781bb0ef6 0x12c2d5804110b6))) (q (q (w 0x122403f89788127 0x16ac3d7826f031a 0x12c0208093089a 0x1fc0c3826e80ff) (w 0x1fe02585ab0082 0x1534049c0730c15 0x10602082ed1292 0x1c4402080f91659)) (q (w 0x10606f804b00fe 0x28b203fca971381 0x34000409d89e6 0x27604e81b48003) (w 0x1242075c28d137d 0x1fcc479415382a2 0x57623785210c4e 0x10143c583bf067d))))) (q (q (q (q (w 0x271a0bbc0c70802 0x7ac142418780da 0x1c8c4b08736831b 0x15c0a380428337) (w 0x1c211404380b2 0x1660038b4680af 0x15a0a3c1f30ad1 0x27120f2c39b0746)) (q (w 0x2b4a116c7c71012 0xb840294233833e 0x1e5a029c4c70996 0x86c46f424f9366) (w 0x6341624257833e 0x966148830302da 0x9a602b81eb0c49 0xd0434282b30e69))) (q (q (w 0x26fa139ca490686 0x29e432a4277877a 0xa3e5838856850b 0x4d417e8b4b137d) (w 0xab612586c7150a 0x9ea051c0a3055d 0xf1450f427b859e 0xac628084fd1362)) (q (w 0x9ea15bc4411095 0xc44461427b8736 0xafe2a283d50afe 0x12bc1e782931595) (w 0x20040b9879106b2 0xd3415f8b07051e 0xac29487290a8a 0x5ce37385a10aba)))) (q (q (q (w 0x182417782a50829 0xa3e146834d06b2 0x18e2149c46114f9 0xa4c10482a31476) (w 0x26fc00d828f0a56 0x1ce42a28737079e 0x15145648608851f 0x1ce40b9828f069a)) (q (w 0x297439c834d1362 0x153c1c48a3a82e7 0x5cc353428f9492 0x2114089860882e7) (w 0x1c841a6854700e6 0x44e39c817314ba 0x100c20283c904f9 0x44c39585a702e7))) (q (q (w 0xc0c4df42938e72 0xb3e5338339065e 0xcbc4df827d00ed 0x44c39587390672) (w 0x44c39580c90526 0x26fc1df840080ef 0x141c0b9833504fa 0x15bc0b583e08227)) (q (w 0x1fcc21f80c90ac2 0x24a411486731166 0x154c15680990776 0x292439485e70a36) (w 0x1c842d780770b02 0x96a0b5c4bf00f2 0x207c51d83bd01d6 0x16bc1a6827d02da)))))))) (q (q (q (q (q (q (w 0x138c39b40eb82d6 0x8a4524898f08e6 0x1e439080eb00ee 0xd0409786c7097e) (w 0x207a075c16b0b5e 0x16bc13e80eb04ee 0x32449940eb82d6 0x3ae2d7816b01d6)) (q (w 0x3ac097ca5d0e55 0x5ac155860882d7 0xcc451982c282d7 0x5ae0b5830f087e) (w 0x1c842bc8b090035 0x15445a980410a52 0x92c0ea85890e6e 0x1dc25f852f0b02))) (q (q (w 0x1944403865d0b82 0x1c840208a5e82e7 0x16041c681730452 0x3ac39583b5097e) (w 0xb7c027427780ee 0xfac20984110016 0x1a9c00e80af08da 0x15442788b530a52)) (q (w 0x7542c483a90e6e 0x92c37387310e4a 0xed419882fb097e 0x201c32986270a3a) (w 0x27c432d86210ca2 0x3ac3958a4902d6 0x29f200ec0770a5e 0x8a439080730a9a)))) (q (q (q (w 0x1cb44f88277003a 0xde4394829d15de 0x3ac395852f1492 0x61a00ec16b00ee) (w 0x1b1c52e816b853a 0x76075872b003a 0xa3c0c3c4610429 0xe24396851d04ee)) (q (w 0x75603b852f071a 0x5cc1148a610e41 0xed42978187051e 0xd3403b80eb0e56) (w 0x5ce1c4872d0a3a 0xa441e98b4f1075 0x10fc51d87f30a56 0x8a43f888b30ce6))) (q (q (w 0x2324367860d0e42 0x7540b98b070e6e 0x742c08a49069a 0x3ac39583b50132) (w 0x3ac3958a5d00ee 0xf4403a8b3e82e7 0x1ca41a68add137e 0x1cdc2f38b070a52)) (q (w 0x13b439041d58dce 0x19b42e086090072 0x6c05e80770c32 0x1b1c0ea83790e52) (w 0x3ac395801d02e6 0xdac397401d8d4e 0x1cd4036801b042a 0x291c3538a5d003a))))) (q (q (q (q (w 0x1bf438f406d817a 0x29740ba87210452 0x1a9c03686c7076a 0x1b603b801d0a5e) (w 0x1b439580c91469 0x1cbc24a828482e7 0x5d639a80771492 0x7ac4df801513f1)) (q (w 0x5d441b82a9042a 0xe1c15286c70452 0x1b4395801d00ee 0x18241a681730e42) (w 0x24a454b86c682eb 0x19440ae8807071a 0xa442a7872d0ca6 0x9a415e843f0512))) (q (q (w 0xb2c16a832f0542 0x7439a852f1492 0x5cc390851b00ee 0x1cac06481750e52) (w 0x576304803100da 0x96621f825914cd 0x1944403892914b5 0x57413e82590a9e)) (q (w 0x292406486090062 0x1dc00e852f0dce 0x1c84036872b0a36 0x1b60ba872902e6) (w 0x16b41228299137d 0x179c3948add073e 0x1c7a0aec06d0e6e 0x124539849d11de)))) (q (q (q (w 0x1c84114842f0382 0x88c304800d13ee 0x1c940ea86c7076a 0x574395834d0e62) (w 0x201c32986270a3a 0xe2439689f10ca2 0x292403685e70e52 0x1dc297801d0e6a)) (q (w 0xaac22d8a1c82bb 0x7414e81870062 0x5ce03685e70e52 0x1ca41c4815d0c12) (w 0x2bd20aec06d0bce 0x5cc1488175853a 0x1cdc0ae8b070c12 0x57603685e70e52))) (q (q (w 0x152420581ed0ba5 0x299c53c82150546 0x179c394815d087e 0xb1200ec01d00da) (w 0x1b614882bb14da 0x1cac05f827d03ad 0x1824000872c82bb 0xb40cd801b01d2)) (q (w 0x1974040821d0b82 0x22cc17e854f0e46 0xf341e08739137e 0x2924392815d074e) (w 0x1cdc28d85330e62 0x639580bf0dde 0x83c43482a71475 0x10fc14686090062)))))) (q (q (q (q (w 0x14ac205895a8103 0x3a6236846f0e5a 0x14c439080650e5d 0x5448c415d8a6a) (w 0x29f4146860906b2 0xd344d88545137e 0x28ec4f841738602 0x1bb20eaca490e5a)) (q (w 0x1cdc28d87230336 0x7fc12b41d78d4e 0x7b6524871f0a46 0x7b60f680ad0d4d) (w 0x7b60f6801d0e45 0x264c39480710211 0x1c7c304852303fe 0x7b403b87230e72))) (q (q (w 0x83e2b3819a8213 0x1c7c436852306d1 0x2cc10782550be6 0x1c8c10c81090e56) (w 0x42652481ed00ee 0x26fa0f6c5230b7d 0x202430c424587ae 0x12042e342578f8e)) (q (w 0x218212cc1f10336 0x2654524801b04c6 0x153c109865d0b82 0xf1439485330bea) (w 0x1bb4390833d07fa 0x1ba439c85a30d4e 0x96612582591492 0x852134c02b0fb1)))) (q (q (w 0x128c075427780e2 0x88411285d881d7 0xc2dd85c500ce 0x78c4e485fc8007) (w 0x45417f84c7081a 0x196432386530fe6 0x194440388410caa 0x146c297854f08ea)) (q (w 0xfdc39440678aa6 0x92c43c837b0106 0x88628f826483c7 0x10ca112c2b30d29) (w 0x72c2cd4265865e 0x2a7c25984510896 0xdb4289850f06de 0xe5c2a30a92)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,72845381447031931664072791),(1,17614015394803177156301048845757890564),(3,119860593524871),(4,1097841),(8,7261870192367526728186649626689543),(9,32039153918684608174850087),(12,127557309071495),(13,52),(14,1581224),(16,77077913330993465621053602),(21,2072663),(22,127005875232833),(25,5192928284428313634194741529944150),(27,127008023134343),(28,1387177408398270493),(30,386578382959305069783817540949021254983697),(31,47189744013587044282383003897085272081),(32,1144053406526529648),(33,7674764356957819224200),(34,42540285934636425535326247629387743392),(36,34897321296803696484846055595743661010020081106975),(37,16107708528),(39,32039854985043497856811012),(40,1573027),(41,500914421643819640010615308132436888911916),(43,131956026753228),(44,119860929085644),(47,589386673847065438610858665177499052711982),(50,127008023134391),(51,2576175538829796663166556833333304),(54,127558718455976),(58,122060220391559),(59,12953387134),(60,123708011634800),(63,557139516642199178836859674678),(64,120960037748841),(66,77077913376038257987870882),(68,1753254225954763819422961832527388271059811970501207703556),(69,4990069518815370949518043190149270),(70,67),(71,1335399),(72,139103255052384),(73,1108003719927488674),(77,15302271141),(78,7708078258235046549356053585657909),(79,86441664311034065799340054),(80,631425893818038048723517841570),(81,569519521350397852855865434266),(82,631424986754742959874925396127),(85,1035953269224841246),(91,106389641527148872808505361),(93,711647912471830561),(96,9335065932723589333078),(101,4340727844093414899406471864746016),(103,1148557009375518910),(104,1148550411231920335),(105,1612349146651205670),(106,9408979020804250853545),(107,13245334269153927553118),(108,9408924951217691762848),(109,860288146155643045),(110,11437512784544503603222),(111,163),(116,1040423881288851565),(117,16175079617),(118,15302230181),(120,70622985924103462791720735788228821039),(121,8560316177030487261320),(122,1139543212245655721),(123,140203236532439),(125,14020088513050675093573),(126,77077913371533558848757922),(130,76471679385118692879810695),(131,15503909047),(132,92367365791775),(133,819750800968704134),(134,1035927981531660455),(135,104465886683271),(136,1035927981531652230),(137,9445881516150521921696),(138,314474553264303625318923993144),(139,17047003262),(141,132506789265494),(146,1769972931565568044),(148,127004532850774),(149,1148550411231936732),(150,945894393560867997995703713830),(151,15034138792),(152,12886450351),(153,1022574140041488767624826994738),(154,1153045214363123871),(155,108203214755541699262930991),(156,102266259734690),(160,7708107968796210795440332832440365),(161,96718677547953526690521105),(162,9408852910117939150934),(163,2150187977402386592745276683116550),(166,4949492320208892375097999659401384),(169,1135037413527748797),(172,1026940575633997924),(173,933445177628094913627862581301),(174,118211594223735),(175,1044949476652384391),(177,1153054010859290784),(178,93697912764113224678694965),(179,131956429299824),(180,10671546422),(181,14430101663),(182,15369732306),(183,7181353014),(184,118208372719670),(185,1148552059828093096),(186,118211393126535),(187,9445881507354093355153),(194,9076811512392852275335),(195,15503909032),(198,1013429777087471778),(202,8412728730136951906404),(203,12953313415),(204,1080989267176636521),(205,138551351377981),(208,93394205601230858849075253),(209,8265145769249180598430),(211,9335097462319832662184),(213,16107438239),(216,1387141674337476644),(219,1711473419906662507),(220,37783101291044111051563044),(221,42540285934636425535326250379173494946),(223,11437260579666835849238),(224,113945944395045975534002214),(227,2576153250165031468994611361783840),(228,87970997739655),(229,1148544913472413903),(230,104465886920854),(234,1693479919030698102),(235,9298023796644025655327),(240,314474553264303625318252920892),(241,963876435411075158),(242,139104328851662),(244,114362363994247),(245,123709689569415),(246,15385147558008749228085),(247,106389051208812818512216095),(250,96718677547955176494858271),(252,1711436585125765173),(256,314474552120375780576875241501),(261,123709756670111),(263,105564391579709),(266,15503909014),(272,314468204448125530483500245021),(273,14093884494344268242975),(274,6490935617352390370175289926287389),(275,314474553264267594319660490781),(278,38388006967746293205286972),(279,140202431144086),(280,140200686117036),(281,11363716802700013658165),(282,92367365840949),(284,15436791927),(287,1148522920622260386),(288,9445818460806594437293),(289,140204712927451),(290,8228229759804418359455),(291,123151745294393),(292,1144019320927789214),(294,1085494518890488004),(295,633901773896676373164203933906),(296,62642262883220053145451177225845334048),(297,139103053660256),(299,314474553079777631738687561757),(300,40047557459936993229523630025454387231),(301,1085494518890553540),(304,96716463925153882997776413),(305,11364000557514084515893),(306,131956496613585),(308,8322375767),(309,2150170653798176453410861072367660),(313,96722367545348192761028637),(315,15503908999),(317,9445872510601541746907),(318,123709890871464),(319,127004465758342),(320,13221773446),(321,13355991174),(323,1859718),(325,1139543211977179296),(330,108206203191135883687157858),(333,1468220762757849094),(340,1040455223410835663),(343,1035945575865442438),(344,633902378212016731488876503255),(345,96718677764131257143500817),(346,140752589529248),(347,13134644792563942072388),(348,7748766888976957276835357435682910),(351,9445881522746920943823),(355,132506722082952),(356,140204713058509),(358,13758644358),(359,1080987619654172777),(361,13892862086),(364,14698168454),(372,85837127740363342447116317),(374,16980295848),(379,123709890871459),(380,1966214),(384,140202431144134),(385,15369773275),(394,1004398385019617423),(396,72846562295392469364818062),(400,126035128867289459990233148),(401,111225344864159682825822285),(403,14130498728526183071776),(405,1139548160517578940),(406,277330608654923736974124138512),(421,9408911456361728368806),(437,4612194981813821022237),(439,122060220711062),(440,14094442994028134785086),(442,123709488226454),(443,314474552120375780576875241489),(445,12282159190),(447,14093884491595489198127),(452,15369732311),(458,262472305979671133941301526556),(468,14093884494344469831742),(470,1144031963700273247),(471,14362787959),(472,14093884496543895789647),(473,68010121102126211715170406),(498,9482495749231247278216),(500,118210453299336),(502,117653516066873),(507,117659086692438),(524,124826276740054089982205983),(525,8264852992934283845665),(526,9408979015304142626978),(527,129757741392036),(528,77078356138428975969476770),(535,14093884489946423025695),(536,59847953106111429574983815),(539,1071984270166769830),(540,1143983578947231797),(541,13208440776058035019846),(542,309504657153562302308401053728),(562,9408695262138332397718),(563,633902378027445676620377243712),(564,38387674710156541732233248),(565,139103322169537),(581,9408979023553701355727),(583,1711436585126035516),(584,1135037413527748780),(587,108203030288100962368938063),(589,628947897159989211547749826710),(594,13503584177088541343790),(597,981902380337037398),(599,77078356160951919358484642),(602,1080989269927731296),(604,633902378470275652120437309614),(608,15504023721),(609,1153054011127603376),(612,106115154305160),(615,15033761879),(616,138553499295951),(620,328066765209693651387346689078954278977568),(626,4686036001856426573880),(627,77380587638373577205080233),(629,76473561187221734990135458),(631,1720444882952634419),(634,1139538264443240617),(636,126035018231867610875183154),(639,1153060608063275196),(648,1148555905970987158),(652,4685909879623765975069),(658,9371914378822118522934),(668,8560329682331811217570),(684,1135033565236396137),(685,1108009217821139103),(690,1148550411634614491),(692,32040297616812779986280454),(697,131406069620886),(706,140200551833772),(709,1720444884026638398),(710,633901471333153050184327495877),(715,1153061708313116862),(716,1157565308946088000),(718,123159731953760),(729,127008962699430),(730,1787965337157812228),(734,1842030525603495980),(736,3547445),(737,13245199145770534174752),(739,1139543212715417788),(740,3547421),(742,3547423),(746,139103657705574),(747,1783483730447679532),(748,1819512527466643500),(749,752191851641364533),(750,2576128490155799620174094575067180),(752,1080990369171824745),(753,472928156254131065607298629664),(754,309521885637763895933809229853),(755,11275305047),(757,3383607),(759,3547447),(762,292188911957334104518513066016),(763,3547457),(767,3318087),(768,9445881521098123124919),(769,77078319244940828349309135),(771,6490787064547676124523059973693457),(772,1376390),(775,77077913376038258994585776),(776,12885999680),(777,398652360241684115278189232176),(778,135254359949462),(779,7748648029807043665453314189025302),(780,14020097521897922011165),(783,14056855885013754445856),(784,3514721),(785,2393485283571957786742675004956694),(787,3416421),(788,3449189),(790,4353918046786837577784),(791,3383655),(796,57178631626805),(803,3481969),(805,124826092412252981700476978),(806,14362394710),(807,12214911030),(810,4686036005155766779960),(811,14429905059),(816,15033483360),(818,9408979020254294057170),(830,123705862881296),(833,314471832996687984827935481873),(838,1153045214430617793),(844,77380587593330983257620649),(849,14093884496544365289527),(850,105565398425664),(855,1040453574143000726),(856,292188911957334103418732937248),(878,4543769844176608436860580692820103),(882,35667148894162008299274269),(884,314471832664470948366917042207),(886,35062685984358542472372253),(887,139104395993248),(888,1135030266232520913),(890,1085495068646211720),(894,314474553264218049226603929629),(896,11363649243757330972677),(898,1148557008704381135),(900,4612154428526453579805),(903,138542827675701),(904,1139516821281816738),(909,9408663734191759048854),(934,1148541615004549255),(940,14020088513050473963580),(950,7261830582517546880698291272990726),(951,11437553318590417379350),(962,8560329705973257527465),(964,4686035992508094652447),(966,9408924972108614082722),(969,134155519803597),(970,13577312602188096593959),(971,633901773896676373164203933900),(974,122060220211335),(975,1724943536254419000),(976,11437553330685045284895),(978,38388006927208945669283871),(995,14093884498193834369118),(1011,96716463916146683877253149),(1012,123159665098806),(1017,3416445),(1024,1153061709319864540),(1026,17114521759),(1027,3383679),(1029,314474553190408551085539557407),(1033,108203214782563847118823494),(1035,9408979022452780179644),(1036,2535603292888877994092713793224736),(1038,675614717339238430),(1039,1153054010859307228),(1040,9408979022453115945148),(1042,123707340349576),(1043,7932847631706153353351),(1044,132506252247209),(1046,1148518521434792086),(1049,9003074083391570215081),(1050,169328482099236),(1051,127008694296791),(1054,19647332203720035019259933),(1055,127008023134358),(1056,14093884498194169970782),(1058,1148524020133838998),(1059,2576128491667288936085707345477676),(1060,314470321470415540720478142508),(1064,1035953273654026336),(1068,262470492037476332793191841836),(1069,9445818439365111021737),(1070,14430036130),(1074,104465886945415),(1075,77380661164111952570761376),(1076,127557107761288),(1078,3416373),(1084,963858837386477632),(1085,8892375584755768656008),(1086,124826276857169123925016614),(1087,1153060605445120093),(1088,3449209),(1090,127555161366692),(1091,140204713017569),(1093,116010759012502),(1094,1035953270835454006),(1095,7932775569713666252839),(1098,140204712927420),(1108,14429642782),(1111,1085473624411127944),(1112,314465182133594509959883964448),(1113,4686036001856560807992),(1115,10738647185),(1117,93696436785893249061896230),(1118,127557309071529),(1125,93091568025198314727579684),(1127,93696104730989123407880230),(1129,11437553318590417379366),(1130,123709958094993),(1133,11363937507119032868914),(1134,8855464076159572877366),(1137,9445818464106941382829),(1143,2150187988282608288812496662601734),(1144,9408978994411810865312),(1148,1008926177124515936),(1150,5192923331761572848961158962184352),(1151,11363748355934951768117),(1153,93696104744499372399837215),(1156,135254830145686),(1157,864759852227338293),(1159,8302025743298779676831),(1160,14093884498192089227295),(1161,9445818464106941358256),(1163,69521647356557570065367176),(1165,13171538285660035973180),(1167,1108009218089869510),(1168,1107994922022486178),(1169,1720444884831944766),(1170,17047535735),(1172,14093884498192089145375),(1175,1153060607928934560),(1180,96718751334932021088878623),(1183,1108003718585311410),(1187,1013430327111630998),(1190,8855256897381701705751),(1192,108203214782563847118823462),(1194,106113676853276),(1198,1085494518890414216),(1201,16912982191),(1202,9445881518900173586611),(1204,1085494518889906311),(1207,123705863176220),(1208,77380661380311127124476073),(1211,51512453065616208219943843966514274335),(1212,1044935729736769672),(1214,1144046262049292393),(1215,1080989267109158966),(1216,1135039062794535017),(1217,131956832239721),(1220,16913301621),(1223,139104395993293),(1224,11806488200064943972400),(1226,12282298519),(1229,1085476375002161288),(1230,119860593524764),(1232,9445881522749001294014),(1237,1080994217999442092),(1239,936862535100989575),(1241,16980263117),(1243,93091014645394101443641389),(1244,1144040764491153513),(1245,9408979023552426025150),(1246,13577871053491706593360),(1247,119860593524904),(1253,9408979022453853921468),(1258,8228216236355917185054),(1263,1720444882952659003),(1264,1071984270166999255),(1265,8228216230858358964254),(1266,132506654990502),(1267,140752589545631),(1270,292188005262969388596950442001),(1272,1693418338057494584),(1275,118211594346631),(1277,124826276771579287373799446),(1278,792729753027379335),(1280,1044962121573073032),(1281,1085494518219407496),(1284,2941239),(1287,8228216242957416915008),(1290,2393485284176568275008928950255638),(1296,108203030288100962167349295),(1297,936857587298787463),(1299,1400684363083743288),(1302,14020088513050138124341),(1304,756683909819277361),(1309,126459139391593),(1312,1035950524204638342),(1316,1376313),(1317,11275591831),(1320,9445872513900143747292),(1321,8560325195776425787526),(1323,169328817659957),(1331,131956697530473),(1335,111225344855152483302244369),(1336,14161297545),(1337,14093884491596093440062),(1340,131956831748201),(1342,135254360244374),(1343,1085495067438268552),(1348,107598678099293235598630948),(1353,1108018014988288207),(1354,1855547925448163384),(1356,9445881516150992003248),(1358,9408924951217222000800),(1362,132506252263593),(1363,1013430876867518624),(1364,131956697014300),(1365,9445881516150522241214),(1368,1873562323957645368),(1369,63473212966837899587181743815665393708),(1371,140200014823583),(1374,105565935607980),(1380,1108007568553951367),(1382,96717644530285399425548319),(1386,11363757335096659992629),(1388,93091568047716312730189853),(1390,16980304077),(1393,1044962120297414791),(1397,1153061706366836926),(1398,127557309087913),(1401,96717644530288698296041501),(1414,8744801651408015532198),(1417,1099008615971963085),(1419,96725429056284504722087968),(1420,1008928926440464542),(1424,1387144423049437213),(1429,1950094376470749213),(1430,132504104542374),(1431,864791188107345973),(1433,1153060607593316540),(1438,15369732315),(1439,1098999269451645062),(1448,124827752659750363341840478),(1451,3837341632337058996253),(1453,15369633961),(1455,1035953271506542656),(1457,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa161c8861f0c31 0x148c43687f30139 0x3de07b85e0813b 0x76440c840f0879) (w 0x154c290821b033e 0xf14095428f83fe 0x10fc45e8a3a8527 0x27dc00480788533)) (q (w 0x1440b84009869a 0x241a689f7037a 0xecc25f80568013 0x614141891e80a3) (w 0xaae41b870b069a 0x2cfc152807106dd 0xef438582ab09f6 0x2a9a155c34d106e))) (q (q (w 0x1ae2156c37500f6 0xb462f6886d0072 0x1ddc36c80c3121d 0x14d406e876f0452) (w 0x1b6414c87a48187 0x16c48483a7078e 0x1d841c482d10186 0x2b743e983390012)) (q (w 0x1e4c27d828d0036 0x80c3bb40c3869a 0xac42d386b90c72 0x30c3ea829301ee) (w 0x1e4c3e9801b09f6 0x243b0834d15ba 0xab415580508013 0xbe2004c00900a3)))) (q (q (q (w 0x85415182bd002a 0xce4146800904b6 0x288c53e400980a2 0x23c1414015854a) (w 0x5404782cc80a3 0xce4146879309f6 0x1a00ac009069a 0x30e1528375128e)) (q (w 0x29f4552807d122d 0x61402882f90502 0x542138389069a 0x30a028c009011e) (w 0x13ec1ac828100e2 0x241a6808f00a2 0x1e741694009802a 0x1df200ac357057a))) (q (q (w 0x1e7c53940518096 0x21741e1801480fb 0xe5c06f805704ca 0x52061c009073a) (w 0x30c1a080090e16 0xd3414e83c30552 0x23c14e801481ef 0xd0400483c301ee)) (q (w 0x116413e40158186 0xbdc14182810576 0x30c1a08015000e 0x260048397073a) (w 0x560cf81db0389 0x30e0cf81fd1429 0x111c09080e70f51 0x8243d88639087e))))) (q (q (q (q (w 0x6241fb87b30b4a 0x1ca437f88f110ce 0x39e118801b0d66 0x18e41fb843f0241) (w 0x6c12e814b0e52 0x39e11880e703e2 0x3de0f886390035 0x11bc3d488db083d)) (q (w 0x17043238a6f08da 0x76c2a7865d0cb2 0x146c3d88535033e 0x1e9c348801b0f66) (w 0x9b42d38179031e 0x39c06c80f704e2 0x3de3da86ff11e2 0x111c3d584c10f51))) (q (q (w 0x3643d880f7088a 0x1aca073c7b501ce 0x39c39440f78072 0x8f406c872881cf) (w 0x113404240d9817a 0x170c21540858dfe 0x102426f80ef0636 0x124c3d48153108a)) (q (w 0xe142c9816d06f6 0x2c641ee81a30ac6 0x8dc0f180d9074e 0x12bc04282390f56) (w 0x169454c85470dfe 0x158c12084aa82a7 0x2a640a9860108ce 0x12bc3d983910236)))) (q (q (q (w 0x78c2d286ff04ce 0x2a43d8854700f2 0x6ea03cc7710d66 0xdec045411b90b6) (w 0x1e422187290f52 0x151c042811b0f56 0x1dc43d885a5046e 0x2a7402240798dfe)) (q (w 0x8dc2a3808500f2 0x1ec43b885a50dfe 0x1d6c2c080e6808b 0x12440a7888480f3) (w 0x25c422789130842 0x169437f84a701fa 0x17400140858322 0x38c46780150007))) (q (q (w 0x11b4586841301de 0x11640ed851f09ae 0x189c31787010022 0x194c32885ef0b82) (w 0x110c204854f0cba 0x16943c187ad0f52 0x147c0c880d90da6 0x1eac00d81db033e)) (q (w 0x2cf2008c771010a 0x165c57584ab0346 0x1374489847f0462 0x1694008845509ae) (w 0x1dc40c880c901b2 0xec36e8a528023 0x115414884c3165a 0x64406280c90b4a)))))) (q (q (q (q (q (w 0x2cb2045c079010a 0x194431780d301de 0x22c3d484430a9e 0x1eac0088493095a) (w 0x6c28f81db010a 0x1d6c1d780790e52 0x463d88771008a 0xb4a022c2ed09a1)) (q (w 0x37c53882bd0542 0x13cc2b540798522 0x147c31c81b50ed2 0x1aac1048768810b) (w 0x21411a87368117 0x1fcc32e85c103a6 0x8e4524854f0ca6 0xd3428b85090a3e))) (q (q (w 0xd4c0a6846d090e 0xabc0f480230036 0x10fc224807900b2 0x14ac5ad82c5057a) (w 0xd341a785130522 0x4ba03cc0df14e2 0x37c03c818d069a 0xe440f64085869e)) (q (w 0xc1c02c40d38412 0x115c41982c105e2 0xd3c28982910a56 0x21403c80df14e2) (w 0xbbc022834880b3 0x1acc06987b2808b 0x1e60f284cf0f4e 0x194c02282bd0542)))) (q (q (q (w 0x147c11c8a490a9e 0x7ac4d78056808b 0x5b41488303073a 0x21602c82f90062) (w 0x194c03c8333135d 0xc411c80450a9e 0x2b8a022ca490a3e 0xe0437840798892)) (q (w 0x5d41b782bd03ca 0x3660188071054a 0x11606c8a790089 0xd240418055023d) (w 0x13441778023004a 0x115c27a8b5b0582 0xc403c801b008a 0x5b417c808501b2))) (q (q (w 0xa0a022c29100b2 0x15616282bb0062 0x216359883d0ee1 0xde435a883d1039) (w 0x4740bc80e1010a 0x28c10980a9023e 0x20a042c099014e 0x6c5968085019a)) (q (w 0xe0c1c083450682 0x15419882ef000e 0x8c02c816d01be 0xb04152801f004a) (w 0xc403c804508a6 0xb04152812f0522 0x114c02a83410062 0x7e148804501be))))) (q (q (q (q (w 0xb041d2803b034d 0x7c14182d9050e 0x114c02a82ef0682 0x37c02c816d008a) (w 0xe7c048401f8522 0x1c198815e8047 0x9419d8018804b 0x9611f85928033)) (q (w 0x10a022c01f1475 0xb4c0638029008e 0xa619b82cb0dce 0x1b1c494807703ad) (w 0x201c4ca8a4b0e42 0x179c28d854f0ca2 0x2aaa021c5331492 0xe3c2ee40478b46))) (q (q (w 0x11c39c84e50726 0x95439a817d0426 0x66c15980b50286 0x1c9452487310e46) (w 0xac00e86a705f6 0x146c2a7865d0bee 0x1ca42998a490bce 0xa601486850012)) (q (w 0x80410f817909b1 0x2fc36340558a66 0x179c52480a900aa 0x1b1c056805480b3) (w 0x66c02c83ff0796 0x34439c801d0e46 0xac2f38a49066a 0x16635380090e52)))) (q (q (q (w 0x1b653382cf00d9 0x166014843f00b2 0x42a036c43f00d9 0xc64363804d005a) (w 0x5c39c83ef1016 0x1c8c0cd86030b1a 0xa7c126895d13ca 0x146c015801d003e)) (q (w 0x10fc00487290bce 0x12a419a8059071a 0x5e014806d008a 0x2924056834100a9) (w 0x1a9c00487290bce 0xa410586c68053 0x24394802b0336 0x2026c01d0e46))) (q (q (w 0xf8c02689bf0102 0xa4363801704fa 0x24394802b0336 0x61a0801d0e46) (w 0x1b1c4df808104b1 0x2a409583cd077e 0x439c85a30226 0x179c28d801d0e46)) (q (w 0x5c13e80090e52 0x1ac40bb8a308003 0x14cc52483f5041e 0x2439485e70a36) (w 0x1b439a801704fa 0x2a400e87230002 0x1a9c30386848053 0x9f40148a4911aa))))))) (q (q (q (q (q (q (w 0x74391865d0bee 0x14cc524851b0a9e 0x5c000873500da 0xa600487290bce) (w 0x10c0f4826308c9 0xa3439086090036 0xefc36380570212 0x10141ff858f079a)) (q (w 0x170413e802b0052 0x146c2a7820f0cba 0x403685331492 0x1ca42f3801d002e) (w 0x1f1c39740298012 0x4541fe80e9074e 0xac01487390b62 0x83c328880704fa))) (q (q (w 0x14cc524851b0a9e 0x5c000873500da 0x2439485e7003a 0x5c13986a6802f) (w 0x19742fb801d0e46 0x146c000806d0a9e 0x1ca42998a490bce 0x5e26780018012)) (q (w 0x43958a4901a5 0x1cc10a80448053 0x194c3f3854f0e42 0x201436380290be6) (w 0x29241c8856d09d2 0x5c39480010e56 0x1c8c0ff87390a36 0x912014c6a700ee)))) (q (q (q (w 0xed4111404387a2 0xa430c86a6809b 0xa600d80010e56 0x7c0ae818703a9) (w 0x220400b8729069a 0x2b62014c0290cd2 0x146400d40558a3e 0x7439180010e56)) (q (w 0x1b9c42e81728003 0x1ca401487370a52 0x4353401d802e 0x1822000c01d0e72) (w 0x4363804300ea 0xd3401487371366 0x30a000c0170e52 0xc9a00bc21900c6))) (q (q (w 0xdfa00ec911043e 0x4f44654029843a 0x233c00780dc8087 0x1bbc13d805680b3) (w 0x24bc1cf801f0d1a 0x18e29485ad0192 0x7642a080ad002d 0x12e40988578802f)) (q (w 0x35c21d406d8aba 0x15dc4d5857880ef 0x206080800080f3 0x2042c21b02b5) (w 0x139c34c4035806a 0x167c2ba40a394a2 0x51409540a78aba 0x6a061c39f0592))))) (q (q (q (q (w 0x3c0b08569136e 0x21b44ef84ef0b16 0x17cc221880713f6 0x95406588b10be2) (w 0x86c1f687ad03e2 0x1ea428e80630ee2 0x18b454985d4801f 0x14142af82890956)) (q (w 0x13fc2bc8b3308da 0x2a41d3800f0b8e 0x1ea40b1898f103e 0xfb42d48529073e) (w 0x1ed41d780630ee2 0x2007c75b0186 0x16a41cf800f0146 0x28e07a8000801f))) (q (q (w 0x2061c44f0001 0xc4455240cd88b2 0x116419a85a909aa 0x1044144882881a3) (w 0x189c068846d0a3a 0x28c3d489f10ca6 0x346031877107da 0x1e1407788bb0eb5)) (q (w 0xa7c25484370f6a 0x101c20485d50e0a 0x17bc22c80d109ee 0x28c3d489f10cba) (w 0x346031877107da 0x219422c82af15d9 0x42a389a101aa 0x1f9c10987b50eb6)))) (q (q (q (w 0xfb40fe82611272 0x2a435983410b52 0x27c2069c0bf0da6 0x3562ea82390886) (w 0x1bbc2f980d30035 0x19742fb80d281af 0xa2c01980d50036 0x1ea42d483ed0182)) (q (w 0x34400040338146 0x1c1429685d50886 0x28c3d480330916 0xe9c0fe81c68067) (w 0x2b4011881f0036 0xfb44f386d3043e 0x1ea428e85a907c6 0xcc3da86b30146))) (q (q (w 0x38429c800e81a3 0x124c26a846d082e 0x248c2c5828909e2 0x1ca440385d51052) (w 0x1ba42f8843f0886 0x14741f686ff1272 0x35c31380a30f52 0x16a41fe83a70152)) (q (w 0x2fc369821f0682 0x3e01987b50516 0x30400781fd0035 0x1d6a007c0d10d66) (w 0x484000403381ce 0xbe01780008147 0x1c2a060c1030001 0x4a413f408f811e)))))) (q (q (q (q (q (w 0x34e08c800081a3 0x27f206bc0c50391 0xeec11640d98306 0x3d600f875e81d3) (w 0x3f61048391091d 0x5c403885450c29 0x1c430a4101811e 0x2081c08f02e2)) (q (w 0x42609380ed01b2 0x11641cd83570031 0x4b40b3801989d6 0xc5441380ef021a) (w 0x201c30c87690212 0x194c32887f30c5e 0x7c44686ab0ec2 0x6c1da885d06de))) (q (q (w 0x1d741f486cb01ae 0x5c403880830192 0x26f42be410b811e 0x125443e838d0c82) (w 0x643b38329016e 0x172401e410d8e22 0x8ac336831f064a 0x1bf430c82850722)) (q (w 0xed435587690116 0xc54447810c807b 0x43636583b50d12 0x36609380ed01b1) (w 0x209c3b38b510c39 0x36418a8019021a 0x42c2a78a49007a 0x7c42e888d06de)))) (q (q (q (w 0x1aac344851f076a 0x15343b0875d0d96 0x149408185050a5a 0x35c05480c90202) (w 0x23c0b880710106 0x5bc1f4801b011a 0x195c0b8403d86b6 0x13ec30a41018c9e)) (q (w 0x1c401b803d0207 0x40a01ec101000a 0x2080c071000a 0x2c4c4004103823a) (w 0xf542cc88f904a6 0x36418a410b845e 0x70407780270002 0x142013c3a70452))) (q (q (w 0xc5400c882716a2 0x9c36c81090002 0xfa4125854f0ca2 0x76c28f801f01ae) (w 0x14b41b783a70036 0x1c4002885d14fa 0x5438080028033 0x19742f785c1119e)) (q (w 0x18e42a780ef040a 0x23406c8315104e 0x340cf83e906b6 0x14b41b7801f01ae) (w 0x1c4002885d14fa 0x400d81db0a3e 0x643ee86e30f9a 0x29f42a2801f07d2))))) (q (q (q (q (w 0xe038800510ba 0x3bc35e88af0001 0x8a42a781c100fa 0x147c36086b912aa) (w 0x1f9200ac01b03b6 0x153c10486e1004e 0xfa400a80030c72 0x76c28f801f01ae)) (q (w 0x15141b783a70036 0x1442e8a7d0a5a 0x176a001c0710106 0x260c079887b0452) (w 0x10fc02280ab1372 0x7c1f4801b0006 0x1442e8a7d0a8a 0xf401b810100e2))) (q (q (w 0xa0c06682c08007 0xbe4068808f0502 0x342002c35b0006 0xa0c4cd401586b6) (w 0x21ea00cc2f90502 0x135c0a780010076 0x1e342d284a7089a 0x23e2013c2310e06)) (q (w 0x1e34489860f15d6 0x9c2c985630e06 0x30c2d284a70a86 0x12d42d987b8804f) (w 0x23e2022c7bf088a 0xe145388a9310d2 0x23e22687030a26 0x34605c80b30d41)))) (q (q (q (w 0x205dc0bb0835 0xac35940d781fe 0x3ce00487c281b3 0x6207fc02b0eb5) (w 0x6606f80010076 0x512080c34104c9 0x110424b4109878a 0x44e23181b6821b)) (q (w 0x72a06ec53501b9 0x1574050411987aa 0x46e298862c8143 0x16202ac1df00a9) (w 0x151c01240598a6a 0x13e13c804e804b 0x45208ec52f044d 0x2b411041158a5e))) (q (q (w 0x2760ff809c8243 0x93a093c53b0c2d 0x14bc03e41298a52 0x3c629f80f080fb) (w 0x2096c1890001 0x644000412f8316 0x4f622880008263 0x20a1c1930001)) (q (w 0x3e4000403b8076 0x608f800081f3 0x7c3ba411f8262 0x1d5406b8610828b) (w 0x151c4b281ce829b 0x57611480dc82a7 0x7ba0afc03b0205 0x7fc56a4163863a)))))))) (q (q (q (q (q (q (q (w 0x86c29d81c282cf 0x20c037801882db 0x5c4087801882e3 0x5ce01d8170821f) (w 0xa541b741758192 0x161c02d83a709e2 0x17bc11480dd00fa 0x1944403862f0cba)) (q (w 0x1254297851f0a9e 0x1dc40f1875a80fb 0x5206ec1df03b6 0x11401d87b90182) (w 0x1d72022c4bf088a 0x57602d807302ba 0x1d742f581db1529 0x147c297807302ba))) (q (q (w 0x144c09e89e082bb 0x57441f849b0ae6 0x2642c087bf008a 0x1aba022c2a30a92) (w 0x1142ce883f011e 0x11638185490546 0x1dca047c59d14f9 0x214435a81210006)) (q (w 0x1d740ed8509008a 0xe018808f0a9a 0x17d2018c0690031 0xf541b740458432) (w 0x8bc381885d11f2 0x2842ce810a80d3 0x1dcc1a6852b0e06 0x2860ef801a811f)))) (q (q (q (w 0x1fcc3ac88ff0035 0x38406b815e8217 0x198431c81b10eba 0x42c0aec7bf019a) (w 0x27c4329865d0b82 0x262410187a70a7a 0x2443e0801f0f6e 0x1ad4123801b100a)) (q (w 0x7c42841778daa 0x10da0bbc177084e 0x19840c1c2a70182 0x61e25a8185894e) (w 0x6260bb87b9087e 0x170408581850f7d 0x80c4f8865d0ca6 0x62429987c1027a))) (q (q (w 0x1e9c04887b71312 0x1ee41238805003e 0x5de35a86d502ee 0x40bc86e50035) (w 0x2b4376875d0102 0x80c3d385330076 0x61c09e80910f82 0x1edc28e86b5027a)) (q (w 0x35c0004185803e 0x284358866102f2 0x14cc3db851d0076 0x28600f88510f4e) (w 0x1b94070817901a5 0x198400d81b901ae 0x80c00f87b70076 0x1d7405080cd0f7e))))) (q (q (q (q (w 0x6143dc88510dda 0x24429987c10406 0x147435a80ad0f4e 0x1852050c01f0f6e) (w 0x2842a287030b3a 0x35c42240a182ee 0x1d74330806f80de 0x1f0410484b50c72)) (q (w 0x7c00d86b50122 0x76c50488ce82ef 0x8dc249875d12a2 0x53c13784d70426) (w 0x28c07680ef0296 0x3343dc88510002 0x5dc01385a50262 0x14cc00f803b0f6e))) (q (q (w 0x2843b9801b0f4e 0x904038806882ef 0x8dc118823b0222 0x442034c5a5004e) (w 0x23e449f8869054a 0x8410883cf03ce 0x9bc257814b12c6 0x2a6400080a300d2)) (q (w 0x1514381803b019a 0x1dcc2d28131004e 0x1982010c1770142 0xd340bb8027806e) (w 0x94c094406982ee 0x15742cc82bf011e 0xf43b9408f869a 0x23c3e0836b069a)))) (q (q (q (w 0x1efc01d80690f72 0x28400d81770042 0x6b40dc40218d6a 0xd7427c403d835e) (w 0x14dc3e380770ce6 0x1a620485210aa6 0x20a03bc03b1039 0xc03b408f8076)) (q (w 0xa9400d80210f86 0xe00c801f00e2 0x1982038c1310145 0x1f0c3c486d5032e) (w 0x2443e0801b0042 0x2863b980030f4e 0x12d44288081023d 0x4b40764111887e))) (q (q (w 0x204096c0010206 0xf4033414b827a 0xf6034846f092a 0x33408f80d70cc1) (w 0x52c3dc803d0f7e 0x1f0400d87bb0f0e 0x1b541dd87b70122 0x44401087c30992)) (q (w 0x7c01d80a10eba 0xe3b980030f4e 0x197423785c102b9 0x77c28e854f022a) (w 0x14bc01587c103fe 0xf600180210f86 0x400e81430175 0x214401680810daa)))))) (q (q (q (q (q (w 0x7fc01e843f096a 0x843e1802b0f82 0xb600181df0f6e 0x214403280811115) (w 0x67402a403d80e6 0x170453e89210d6a 0x1cc01e854f0cba 0x77c01687a70a9a)) (q (w 0x1f0c001852f0e06 0x6c3db851d0042 0x15435a402d803e 0x23e442e8a7e807b) (w 0xd4401340558e06 0x2144501833b00aa 0x9e00f843f096a 0x27c432e85c10079))) (q (q (w 0x1edc29781dd004e 0x843e18003003e 0x6c016875d033e 0x11dc07d8410804f) (w 0x13dc0d28161108e 0x1fcc0b681bf0282 0xd8c2fb85ef0c4e 0x22cc32a865d0ca6)) (q (w 0x86c0ee852f13e2 0x59a01ec5530a3a 0x110c00d80558342 0x1e9c04887c1007a) (w 0x86c00f87b7004e 0x1eec3c3802d0eba 0xec00180210f86 0x74c06d80008007)))) (q (q (q (w 0x3e409c4027839a 0x1c6c11f81a9039a 0xf62e08232805b 0x20d2032c06f0031) (w 0x9c081400b8016 0xbe06b802f004f 0x204c420813704d5 0x14dc20488490b0e)) (q (w 0x38c20940678aa6 0x11e448d852308f2 0x34a034c523040e 0x129c0c140a181c2) (w 0x7c2ac40bb819a 0x9bc05e824881b7 0x43a05ec20d04ea 0x6207cc2370192))) (q (q (w 0x121426d4007800e 0xf2c00340fb867a 0xe5c0804103826a 0x1a087c4030802) (w 0xad408783c9077e 0x5240a780a28223 0x44e08987d8823f 0x1442099c37d0265)) (q (w 0x2fc1e680a500d6 0x2d605a85f4814b 0x4d629885350ec1 0x4de42c81f70c71) (w 0x51a07ec46f01f9 0x55412a8059027e 0x240c0598219159a 0x46443480568273))))) (q (q (q (q (w 0xa8c09e803b0602 0x42409780fa80af 0x10d42868591004a 0x30c25385430102) (w 0x76c3aa40258b46 0x7f437640fb83be 0x46628f86df0d7a 0xbd452b81f10655)) (q (w 0x4be29483a306b2 0x1da40ef81ff0215 0x4fe3b3875501ea 0xd342a28ac90031) (w 0x24e1a680928283 0x1b8435f870f0dd9 0x50e28f87690efe 0x77c0ff80d10089))) (q (q (w 0x147c35686ab0d42 0x2cc05786ac808b 0x151404980fa815f 0x24c0a140b381be) (w 0x1c1ec854515ba 0x37c0a083d5079e 0x194c2e0813e81a3 0x1142a787090cba)) (q (w 0x151402b8093026a 0x2cc28f814107b2 0x1d52022c0df0ace 0x15c049877706d6) (w 0x1514022877d0d5a 0x260a022c0d101be 0x11402bc057003e 0x2ce3878638808b)))) (q (q (q (w 0x2b74049805713c6 0x15142c0804513aa 0x5041ea83cf000e 0xec163404581be) (w 0x3460038057819a 0xf3c00380570089 0x12022c14107aa 0x114002c34d0076)) (q (w 0x4d60ff890a808b 0xf1401080450035 0x1a8c0b740218282 0x20b2022c46308be) (w 0x170458b413f8102 0x31c45b41418bee 0x18bc40380668287 0x26e04d800080cf))) (q (q (w 0x21c171803f0659 0x8ac04a80970762 0xa1437e85c9100e 0x14dc1da866d0cc6) (w 0x21e10486190aa6 0x107204ac0df12f1 0x37c42e409781be 0x9606f8024828f)) (q (w 0x24a016c0df0059 0x16d2049c54d01be 0x1a030c06100ba 0x47c03c40df873a) (w 0x157409e80971396 0x142458c89ba80f3 0x205c094879704be 0x2f407640978aba))))))) (q (q (q (q (q (q (w 0x73406b8018817b 0xbe017801881db 0x5ca088c5a70221 0x4fc052411f817e) (w 0x2b400e40a580d6 0x4a600f87ca815b 0x4fe31788070571 0xd6063803502e1)) (q (w 0x11c25688e30b09 0x31e2ea87d2808f 0x1dc206cc0d90d7d 0x4c215406380c6) (w 0x18c3d940138852 0x52601587e480c7 0x1daa008c0110f69 0x1eaa0a7c75b0042))) (q (q (w 0x1eca0aac7d50042 0x1dc20aec7e50042 0x1da20b0c7810042 0x10c4c840ff81fe) (w 0x10e0fd81df0a3e 0x1e9a034c40900d1 0x404500406380c6 0x1ea20b7c83702db)) (q (w 0x1d6a0bbc7cd0042 0x1f8a020c7710082 0xa0c1c7b10042 0x127c14d41858012) (w 0x17642ff80130eda 0x3ca0c3c1250b9e 0x2af403640f38042 0x42416487930a12)))) (q (q (q (w 0x167c0a8810107fa 0x1ed405388210486 0x24401585290046 0xad4081406d81e6) (w 0x843594091821e 0x111c08e40a78d82 0xe5c06f40f388de 0x194410b806681bf)) (q (w 0x32c034838f0726 0x147c22184e50a9e 0x19e2a9852f03fe 0x7c095860301bd) (w 0x1842eb4069819a 0xec4b4801880c3 0x276237809c81bf 0x9a080c39305d1))) (q (q (w 0x243d5410386f6 0x37c00141098f72 0xec13b8014821f 0x1ecc0078062802b) (w 0x243df400f8006 0x426084810f0f62 0x12d43d4803b02dd 0x47622384bf087e)) (q (w 0x4ae14f832f0585 0x476084801f0239 0x424223801f0f89 0x4843694109823a) (w 0x9441286b30f6a 0x9607587710076 0x2143da856501a1 0x943ad83af0a9e))))) (q (q (q (q (w 0xec075812b0ee2 0x1eac061808d0a3e 0x3743d8800f0f62 0x1972007c1090006) (w 0x147c0ef854f1656 0x30e0bc8612804b 0x34601d813d02d9 0x1b62004c009001d)) (q (w 0x84c10f81d10ab6 0x2d2007c54d00e6 0x1a5c00786b903fa 0x147c0ef80730286) (w 0x1ae2007c021124a 0x4240078761004a 0x3e010892502aa 0x1aca004c0090005))) (q (q (w 0x47c369407381e6 0x1cc03186b30242 0x2d600180dd0f52 0x2d43ad80250d65) (w 0x374297807300c6 0xacc34840738f52 0x153c1d780350d66 0x147c04e85f30ca6)) (q (w 0x1ec232814e816b 0x23f431c8abd0182 0x145c0f881510032 0x199444a80230a52) (w 0x1ecc443859f0aba 0x37425f824b016a 0xc03987b50f52 0x21e407c80328047)))) (q (q (q (w 0x1cc3da80230ee2 0x2408480030f56 0xce41b80d08047 0xe2007c023001e) (w 0x147c2a7865d0b82 0xdc17c40738a5e 0xcc0114037869a 0x1f4c07986b88067)) (q (w 0x5d43b040b588d6 0x1f143bb80b503b6 0x8c004800f0066 0x12fc01b8154801f) (w 0xc0118009001e 0x2c400e4009803e 0x47c0ff869b0dbe 0x43c3b387e1006a))) (q (q (w 0x77c00480030056 0x1d9c0ba877c801f 0x3e0078003021e 0x103c516803d0cd9) (w 0x8e0ff851f0dae 0x242019c21b00a9 0x2fc2c0824b0b62 0x1e2436f8051006f)) (q (w 0xc015810f0fc2 0xdda007c00f0012 0x47c34a86d702fe 0x12fc4bf8447006a) (w 0x47c36b403d83be 0x56c23788dd043e 0x7fc01e854f022a 0xc299808d0a3e)))))) (q (q (q (q (q (w 0xf60ef84bf0012 0x47c34e86830dc1 0xf44c08769006a 0xc01584bf0a3e) (w 0x232a01ec1df0012 0xdc0d0854f0046 0x154c3c4808503fe 0xc299808d0a3e)) (q (w 0x86c0ef80090056 0xe9c05f84028047 0x1e5401486e10636 0x201c20c864711a6) (w 0x194432c85ef00be 0x1f2c134854f0cba 0xf410d80231302 0x147c12581df0b62))) (q (q (w 0x12fc2c08533011a 0x8e00480030056 0xa60ba811f0d99 0xa4365816900ed) (w 0x5d43528026806f 0x4f401d854b0102 0x64060812c804f 0xec09e80270eaa)) (q (w 0x2fc0d5403d8006 0x1a82028c003097e 0x14436b86e101e6 0x1460ed80090056) (w 0x1e243d08981144d 0x8c01e81db00a2 0x24299851f0056 0x252007c00f097e)))) (q (q (q (w 0x8e21f81990076 0x6740d9803b0141 0x5e410985c1039e 0x153c35885f50cba) (w 0x1b7c34d80b10046 0x7fc04080a5006a 0x1f8c3f087670a86 0xf60ef851f01be)) (q (w 0xc05f80310105 0x188c55440518076 0x77c028894d0dbe 0x14cc01e819f037a) (w 0xac08787e103fe 0x1560048003001e 0x17bc4bb80510dbd 0x43c02a854f0cba))) (q (q (w 0x14cc28f803d037a 0x24001800f0056 0x274558403d83be 0x147c07f875f12fe) (w 0x12fc0ef853306b6 0x438780c280a3 0x147c01d813d02e2 0x14cc011808103be)) (q (w 0x892000c4bf0056 0xa9c43684310be6 0xc400c8a570182 0x7fc22381df1552) (w 0x2aa2011c4bf0076 0x111c01186d7002e 0x14425f802b1302 0x402880b30002))))) (q (q (q (q (w 0x6004802b007a 0x44200bc003004e 0x1d543b580238192 0x4001800f002e) (w 0xa7c2b28006802f 0x3ac4ae80570f02 0x8c5b140078076 0x824360402792fa)) (q (w 0xc01381490c72 0x1dfc09a8638807b 0xc01180090056 0x5c0038027007a) (w 0x24001800f0002 0x1e01c86ac8003 0xaba000c01f0001 0x1a416180470e9a))) (q (q (w 0xd0406680570b46 0x5fc358400f8076 0x1f5400787d11306 0x1b6435c80a9015a) (w 0xd408f81710d2e 0xc2ea85330a3e 0x406381ff03be 0x5e01d800906b6)) (q (w 0x1d841ad8033018d 0x1a43a68a40804f 0x15c16180270faa 0x42ea8341019a) (w 0xec004800306b6 0x9c4c18638804f 0x31c0ff80170ec2 0x7c000800906b6)))) (q (q (q (w 0x1e2408887d4802f 0x23c3b080310db2 0x5c3bb80c902ea 0xd6c0018001018e) (w 0x20408140018012 0x4f400a875b0a96 0x109c00083790076 0x5e1bc80008013)) (q (w 0x4e40004027884e 0x6d2018c53503be 0xf9c0f040338a3e 0x18e201cc28f081e) (w 0x33c0c18047888e 0x7f400f87a90f6a 0x67c0ef851f0bc6 0x109c00081fd0172))) (q (q (w 0x15605380150012 0x11c0c180bb0031 0x1ea402a87b303fe 0x5400f80090f6a) (w 0x156213800106f2 0x147c05c81fd08d1 0x6cc01c854e80bf 0x3640ff815b0342)) (q (w 0x23428f87a900be 0x67c0ef84270002 0x86c00a801f0a6a 0x41bc800900aa) (w 0x168403c4009884e 0x82402340398a52 0x4425f803902ba 0x5401d81770f6a))))))))) (q (q (q (q (q (q (q (w 0x240b080a7003e 0x11e08b80a28073 0x109c00083790071 0x19408387b48073) (w 0xe4013814f02c2 0x65c00c40398012 0x2400a877080ab 0x1c40254065804e)) (q (w 0x1acc2f280f301c2 0x5401d813d0f52 0x42a98065003e 0x76c0138039084e) (w 0x2f40514071833e 0x23ba03bc1310b56 0x12402c81c1093a 0xeb4114842f009a))) (q (q (w 0x189c40380550da6 0x197432986510bde 0x1dc02584470a9e 0x4f43d487ad0f66) (w 0x19400f80150076 0x147c0de81db00e2 0x16042138001011a 0xe601380390a5e)) (q (w 0x1263b881070ea9 0x5401d814b0eb5 0x9c01c8049003e 0x170400340098012) (w 0x2d7c2a780078cba 0x2cc00f81db0a3e 0x56200ac0090056 0x1a402b8603077e)))) (q (q (q (w 0x10fc4dc84431306 0x8e41bc8003002a 0xac00b801f0012 0x5e059877e802b) (w 0xac004801501b6 0x3ac088803c802b 0x92c00f80030192 0x3da00ac379002a)) (q (w 0x110c2a7865d0b82 0x540aa801f02ee 0x76c00482390a3e 0x9c59080d8804f) (w 0x153c32e85c10ee2 0x147c00f81770886 0x540aa823903b6 0x59406940278012))) (q (q (w 0x132c2cb81790426 0x4dc19184710926 0xfac0b183a70756 0x14a42d08097071a) (w 0x38c19480fd0f66 0x31441a869101c2 0x1b4c05488790192 0x39c35984bf1442)) (q (w 0x9c125801100aa 0x1fcc31786210c8e 0x196c32c85ef0b82 0x153c32e86530ca2) (w 0x5540bb84430812 0xec00a87b50f5a 0x23428f81db003e 0x2ada008c0090472))))) (q (q (q (q (w 0x42a00ac755029a 0x153c32e86530b82 0x4ec01640278a3e 0x15541c988590d4a) (w 0x2343ac81f9091e 0xb60a2846f0ef2 0xfc0808133009d 0xadc54481af01ca)) (q (w 0x198c33485c90c52 0x204c24c802d0cda 0x1de4046851f021a 0x11bc05487770812) (w 0xec0b88135004e 0x2400f8b5f028a 0xd6201cc02b0efe 0x53444581d30a06))) (q (q (w 0x123c03d8289071a 0x11bc3aa87f30642 0x48c04f8052807b 0x7e4247802d0aaa) (w 0x2d7c3bb808d0eb2 0x5c40548009003e 0xb60a2846f0076 0x192c0808555009d)) (q (w 0xadc54481af01ca 0x198c33485c90c52 0xd741b0802d0cda 0x190c086803906ca) (w 0x9c01e85cb0c62 0x4d43be868b08de 0xc007803512de 0x2a400a86cd06f2)))) (q (q (q (w 0x5142a381710812 0x1e043aa877f16be 0x8e428f87770ef2 0x7c01580110012) (w 0x290416140158076 0xc03483410e9a 0x1d9c066805706f2 0x44004876b00a2)) (q (w 0x5401d801f0056 0x5fc00786bc804f 0x11a016c67d0d82 0xe601d80cd001e) (w 0x3bc0a983f50695 0x18fc2528297085a 0x102400985bd0926 0x1f243f181f502fa))) (q (q (w 0x4e05486df0d36 0xe4009809d0449 0x1fcc3178113005a 0x84c0ab81790bee) (w 0x1ac432e86530ca2 0x4428f854f0bea 0x7fc0ef801f0056 0xd400081730152)) (q (w 0x541bc8003023e 0x4e01380090472 0x4c4dc800f1305 0x2401383790006) (w 0xba007c01f0056 0x1a72009c03b012a 0xc01a86bf13da 0x4c06687e106f2)))))) (q (q (q (q (q (w 0x1f940b985470152 0x5400780db01fe 0xac00880090472 0x1dac01187e8801f) (w 0x5d41bc8002802b 0x3c00880150047 0x84c1bd80ec801f 0x1b435981fd15e6)) (q (w 0x194c2fb809d0f66 0x3342a781830cba 0x7c0098177087e 0x8e428f877103be) (w 0x1d6c3da85470012 0x1932009c011001e 0x1ed43ad801300de 0xe52007c011001e))) (q (q (w 0xbac1dc83b716ae 0x139445985f508ba 0x7fc046851f022a 0x147c2a780070436) (w 0xffa008c37901f6 0xd040ca80bf06ae 0x2ac22186f500ae 0x1e24008843f1306)) (q (w 0xde400180010076 0x2411c800f003e 0x2fc105807e8023 0xe3440389110d96) (w 0x139402b83410ca2 0x22340ff87670a9e 0xc008875500a2 0x8e428f80fb06f2)))) (q (q (q (w 0x4600f800f0012 0x76c3c480730d41 0x3d404580e88027 0x260c0258013006e) (w 0xde4000800301d6 0x24008824b00aa 0x4600f802b001e 0x154015801701fd)) (q (w 0x19742f787a10dc2 0x36c07f81db0a9e 0x2411c851f0022 0x57a008c02b001e) (w 0x1df4066814d0136 0xa40a283bb045a 0x401d801f037a 0x3c1bc8003026a))) (q (q (w 0x201c55940138022 0x194423b838f108e 0x13940bd817d042e 0x1ac42fa854f022a) (w 0x77c2a9808d0a3e 0x1a8433f86d70156 0x4c0ef801d0db6 0xc01a811f026a)) (q (w 0x5cc05483790002 0x3c0048239003e 0x600880230022 0x47c35f81210dc1) (w 0x1dfc0ef83790006 0x406d8011001e 0x44011802b0012 0x1ea422186388003))))) (q (q (q (q (w 0x1aca001c1ff003e 0x5cc3d480a900ce 0x77c001875b003e 0x1eac3d6800f011a) (w 0x18e2001c0090002 0x1ea435984430412 0x400487ab003e 0x95c1c880868023)) (q (w 0x1acc05486d3075a 0x78c01d81730992 0xc3b880110eb6 0x1eb40078581011a) (w 0xe00480010f56 0x110c11c802501b1 0xc00f87a90f56 0x182008c0090002))) (q (q (w 0x1c04026812701c6 0x15436983ad106a 0x3c4008877100c6 0x19642f785c1100e) (w 0x1ea406a865d0ca2 0x2340ed819f003e 0x1eb400785810472 0xc3d980090f56)) (q (w 0x1ac07640118002 0x48406586d30426 0x8e428f81df03fa 0x5cc05486b3001e) (w 0x110c001801101fe 0x43d5801f0f52 0xf9443f40138012 0x35c08280b7098a)))) (q (q (q (w 0x4fc00c861d0c82 0xdec194849502e6 0x132406283ad0d22 0x4c3b880630082) (w 0x5cc3d486b30886 0x4407f801f0076 0x43d580030f66 0x6004800f0b02)) (q (w 0x584010843914ad 0x19742e0835b029e 0x249407d851f0a9e 0xe00080090042) (w 0x3e507814706dd 0x61a008c0fb0281 0x1d52006c019001a 0x22a40074007800e))) (q (q (w 0x3e1a689b30d9a 0xed40268061024d 0x1c0441a80e3001e 0x67c07880070efe) (w 0x1ddc3bc8755028a 0x17042f78659011a 0x153c32888070cba 0x8449280fb0a3e)) (q (w 0x1e00180090002 0x17040b386190d55 0x1c32987f30cba 0x249407d851f0a9e) (w 0x400180090042 0x641e88074801f 0x4bc350816b133a 0x941a685c10166))))))) (q (q (q (q (w 0x17bc3b7805b06e2 0xc003821b0cba 0x147c2a78651100e 0x24010892501f6) (w 0x11ec35b40138002 0x4a4294857d0232 0xfac1c682eb0236 0x2c2ef8181064a)) (q (w 0x3c40448849024a 0x2b341da842f00ba 0x264057803100fa 0xdc40f881f30026) (w 0x1641d4805b0066 0x86c01280430ede 0x17dc32c808d033e 0x19742e085cd0bde))) (q (q (w 0x1c022865b0c42 0x147c2a78651100e 0x24010892501f6 0x3c000835b0006) (w 0x85c008800c8017 0x2cbc05c8af304a2 0x1d8407a84090d56 0xd6c00380450016)) (q (w 0x201c317865d0bee 0x3ec28f854f0ca2 0x40048021124a 0xe00081850006) (w 0x17c221801f0d6d 0xc004805f0d72 0x1c0c28000800f 0xc00f888c800f)))) (q (q (w 0x512003c0070012 0x1c00487770886 0x7c4dc40078006 0x840048003000e) (w 0x1400040038002 0x6c00080930006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h60 h64 h74 h76 h92 h100 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2533297 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1515,(R Z2484 u108 108),Z3649⟩,⟨(R u76 (R u74 Z602 74) 76),(R u101 (R u65 Z1692 65) 101),Z2793,Z3898⟩,⟨Z971,(R u37 Z1961 37),(R u121 Z2933 121),Z3999⟩,⟨(R Z1205 u20 20),(R u101 Z2304 101),Z3211,Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z1565,Z2591,Z3762⟩,⟨Z768,(R u100 Z1798 100),Z2824,(R Z3940 u78 78)⟩,⟨(R Z1041 u92 92),Z2021,(R u57 Z2951 57),(R Z4018 u20 20)⟩,⟨(R u57 Z1242 57),Z2369,Z3294,Z4100⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z1597,Z2648,Z3826⟩,⟨Z812,(R (R u100 Z1868 100) u108 108),Z2863,(R Z3960 u78 78)⟩,⟨(R u21 Z1080 21),(R u100 Z2054 100),(R u57 Z3015 57),(R Z4037 u90 90)⟩,⟨Z1363,Z2412,Z3339,Z4139⟩⟩,⟨⟨Z529,Z1640,(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨Z883,(R u37 Z1907 37),(R u57 Z2914 57),Z3979⟩,⟨(R u21 Z1142 21),(R u44 Z2175 44),(R u121 Z3138 121),Z4058⟩,⟨Z1447,Z2434,Z3563,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1519,(R u57 Z2490 57),Z3668⟩,⟨(R Z643 u5 5),Z1712,Z2797,Z3902⟩,⟨Z982,(R u101 Z1986 101),(R u121 Z2937 121),Z4003⟩,⟨Z1219,(R u101 Z2322 101),(R Z3234 u64 64),Z4086⟩⟩,⟨⟨(R u76 Z172 76),Z1572,Z2615,Z3778⟩,⟨Z777,Z1808,Z2838,(R (R Z3944 u78 78) u90 90)⟩,⟨(R u85 Z1061 85),Z2031,(R u121 (R u106 Z2978 106) 121),(R Z4024 u20 20)⟩,⟨(R u121 Z1274 121),Z2385,Z3304,Z4125⟩⟩,⟨⟨Z343,Z1605,(R u100 Z2676 100),Z3830⟩,⟨(R u76 Z822 76),(R u37 (R Z1888 u5 5) 37),(R Z2884 u64 64),(R Z3964 u90 90)⟩,⟨(R u85 Z1106 85),Z2061,(R u121 Z3039 121),(R Z4043 u90 90)⟩,⟨Z1379,Z2416,Z3458,Z4144⟩⟩,⟨⟨(R u76 Z543 76),Z1647,(R u101 (R u85 Z2745 85) 101),Z3876⟩,⟨(R (R Z930 u66 66) u90 90),(R u37 Z1912 37),(R u57 Z2919 57),(R Z3983 u90 90)⟩,⟨(R u85 Z1156 85),Z2196,(R Z3179 u64 64),Z4063⟩,⟨(R u85 Z1481 85),(R u44 Z2448 44),Z3570,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1551 u78 78) u90 90),Z2562,Z3701⟩,⟨Z681,(R u106 (R u100 Z1752 100) 106),Z2804,Z3908⟩,⟨Z988,(R u101 Z1996 101),(R u121 Z2941 121),Z4008⟩,⟨Z1226,Z2345,Z3258,Z4090⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1583,Z2630,Z3786⟩,⟨Z785,(R u100 Z1845 100),Z2842,(R Z3948 u78 78)⟩,⟨(R u85 Z1066 85),(R u100 Z2043 100),(R u60 (R u57 Z3001 57) 60),(R Z4028 u20 20)⟩,⟨(R Z1309 u10 10),Z2390,(R Z3312 u124 124),Z4129⟩⟩,⟨⟨(R Z352 u69 69),Z1627,(R u100 Z2683 100),Z3858⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z2901,Z3968⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3105,(R Z4048 u90 90)⟩,⟨(R Z1390 u92 92),Z2421,Z3501,Z4150⟩⟩,⟨⟨(R u76 Z547 76),(R Z1655 u92 92),Z2765,Z3881⟩,⟨Z954,(R u101 Z1934 101),(R u57 Z2923 57),Z3987⟩,⟨(R u85 Z1168 85),(R Z2219 u108 108),(R Z3184 u64 64),Z4069⟩,⟨Z1500,Z2465,Z3614,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1559,Z2586,Z3745⟩,⟨Z724,Z1785,Z2813,Z3913⟩,⟨(R Z1036 u92 92),Z2009,(R u121 Z2945 121),Z4014⟩,⟨Z1231,Z2358,Z3262,Z4094⟩⟩,⟨⟨(R u100 Z186 100),Z1587,Z2644,Z3792⟩,⟨Z793,(R u100 Z1857 100),Z2855,(R Z3954 u78 78)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R u57 Z3011 57),(R Z4033 u20 20)⟩,⟨(R Z1313 u10 10),Z2399,Z3323,Z4134⟩⟩,⟨⟨Z404,(R Z1631 u64 64),(R u100 Z2692 100),Z3862⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2908,Z3974⟩,⟨(R u21 Z1132 21),(R (R u106 Z2164 106) u108 108),(R u57 Z3117 57),Z4052⟩,⟨Z1395,Z2427,Z3524,Z4158⟩⟩,⟨⟨Z558,(R u37 (R u1 Z1666 1) 37),Z2771,Z3885⟩,⟨Z967,Z1957,(R u57 Z2929 57),Z3991⟩,⟨Z1182,(R u60 (R u44 Z2229 44) 60),Z3207,Z4073⟩,⟨Z1507,Z2476,Z3620,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1516,(R Z2486 u108 108),Z3661⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u101 (R u65 Z1698 65) 101),Z2794,Z3899⟩,⟨Z972,(R u37 Z1969 37),(R u121 Z2934 121),Z4000⟩,⟨Z1213,(R u101 Z2311 101),Z3231,Z4083⟩⟩,⟨⟨(R u65 Z129 65),Z1569,Z2592,Z3763⟩,⟨Z772,(R u100 Z1799 100),Z2829,(R Z3941 u78 78)⟩,⟨(R u21 Z1044 21),Z2025,(R u57 Z2953 57),(R Z4019 u20 20)⟩,⟨(R u57 Z1245 57),(R u106 Z2372 106),Z3298,Z4101⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1598,(R u60 Z2649 60),Z3827⟩,⟨Z813,(R (R u100 Z1869 100) u108 108),Z2866,Z3961⟩,⟨(R u85 Z1103 85),(R u100 Z2055 100),(R u121 Z3036 121),(R Z4040 u90 90)⟩,⟨Z1364,Z2413,Z3341,Z4140⟩⟩,⟨⟨Z531,Z1641,(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨Z901,(R u37 Z1909 37),(R u57 Z2915 57),Z3980⟩,⟨(R u21 Z1143 21),(R u44 Z2177 44),(R u121 Z3143 121),Z4059⟩,⟨(R u21 Z1449 21),Z2435,Z3564,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1530,(R u121 Z2516 121),Z3670⟩,⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R (R Z1734 u36 36) u42 42),Z2799,Z3903⟩,⟨Z983,(R u101 Z1987 101),(R u121 Z2938 121),Z4004⟩,⟨Z1221,Z2325,(R Z3235 u64 64),Z4087⟩⟩,⟨⟨Z173,Z1573,Z2616,Z3780⟩,⟨Z779,Z1809,Z2839,(R Z3945 u78 78)⟩,⟨(R u85 Z1062 85),(R Z2033 u36 36),(R u121 (R u106 Z2980 106) 121),(R Z4025 u20 20)⟩,⟨(R (R Z1282 u73 73) u90 90),Z2386,Z3305,Z4126⟩⟩,⟨⟨Z344,Z1606,Z2677,Z3833⟩,⟨Z823,(R u101 Z1889 101),(R Z2885 u64 64),Z3965⟩,⟨(R u85 Z1107 85),(R Z2086 u42 42),(R u121 Z3040 121),(R Z4044 u90 90)⟩,⟨Z1384,Z2417,Z3462,Z4146⟩⟩,⟨⟨(R u76 Z544 76),Z1652,(R u101 (R u85 Z2746 85) 101),Z3877⟩,⟨(R (R Z933 u66 66) u90 90),(R u37 Z1913 37),(R u57 Z2920 57),(R Z3984 u90 90)⟩,⟨(R u85 Z1157 85),Z2213,(R Z3180 u64 64),Z4064⟩,⟨(R u85 Z1487 85),(R Z2459 u64 64),Z3572,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1553,Z2563,Z3722⟩,⟨Z687,(R u106 Z1755 106),Z2806,Z3909⟩,⟨Z1021,(R u101 Z1998 101),(R u121 Z2942 121),Z4009⟩,⟨Z1227,Z2349,Z3259,Z4091⟩⟩,⟨⟨(R u100 Z177 100),Z1584,Z2641,Z3787⟩,⟨Z787,(R u100 Z1847 100),Z2849,(R Z3951 u78 78)⟩,⟨(R u85 Z1068 85),(R u100 Z2044 100),(R u60 (R u57 Z3002 57) 60),(R Z4029 u20 20)⟩,⟨Z1310,Z2391,(R Z3315 u124 124),Z4131⟩⟩,⟨⟨Z353,(R Z1628 u64 64),(R u100 Z2685 100),Z3859⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),Z2903,Z3971⟩,⟨Z1128,(R u106 (R u74 Z2150 74) 106),(R u57 Z3106 57),(R Z4049 u90 90)⟩,⟨(R Z1391 u92 92),Z2424,Z3505,Z4152⟩⟩,⟨⟨(R u76 Z548 76),(R Z1657 u92 92),Z2766,Z3882⟩,⟨Z956,(R u101 Z1936 101),(R u57 Z2925 57),Z3988⟩,⟨(R u85 Z1170 85),(R Z2220 u108 108),Z3203,Z4070⟩,⟨Z1501,Z2470,Z3615,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1560,Z2588,Z3756⟩,⟨Z747,(R Z1787 u36 36),Z2814,Z3914⟩,⟨(R Z1037 u92 92),Z2011,(R u60 (R u57 Z2947 57) 60),Z4015⟩,⟨Z1232,(R u106 Z2361 106),Z3263,Z4095⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1588,Z2645,Z3820⟩,⟨Z797,(R (R u100 Z1865 100) u108 108),Z2856,(R Z3956 u78 78)⟩,⟨Z1076,(R u100 Z2049 100),(R u57 Z3012 57),(R Z4034 u90 90)⟩,⟨(R Z1314 u10 10),Z2401,Z3325,Z4135⟩⟩,⟨⟨Z512,(R Z1632 u64 64),(R Z2695 u124 124),Z3863⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),Z2909,Z3975⟩,⟨(R u21 Z1133 21),Z2170,(R u57 Z3118 57),Z4055⟩,⟨(R u60 Z1398 60),Z2428,Z3525,Z4159⟩⟩,⟨⟨(R u76 (R u74 Z592 74) 76),(R u37 (R u1 Z1672 1) 37),Z2790,Z3886⟩,⟨Z968,Z1958,(R u121 Z2930 121),Z3992⟩,⟨Z1190,(R u37 Z2278 37),Z3208,Z4074⟩,⟨Z1511,Z2477,Z3632,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1517,(R Z2487 u108 108),Z3663⟩,⟨Z621,(R u101 (R u65 Z1703 65) 101),Z2795,(R Z3900 u20 20)⟩,⟨Z979,(R u37 Z1972 37),(R u121 Z2935 121),Z4001⟩,⟨Z1215,(R u101 Z2313 101),(R Z3232 u64 64),Z4084⟩⟩,⟨⟨(R u65 Z130 65),Z1570,Z2593,Z3775⟩,⟨Z775,(R u100 Z1800 100),Z2830,(R Z3942 u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,(R u57 Z2955 57),(R Z4020 u20 20)⟩,⟨(R u57 Z1248 57),(R Z2379 u78 78),Z3299,Z4102⟩⟩,⟨⟨Z331,Z1600,(R u60 Z2652 60),Z3828⟩,⟨(R u76 Z820 76),(R (R u100 Z1870 100) u108 108),(R Z2880 u64 64),Z3962⟩,⟨(R u85 Z1104 85),(R u100 Z2056 100),(R u121 Z3037 121),(R Z4041 u90 90)⟩,⟨Z1365,Z2414,Z3427,Z4141⟩⟩,⟨⟨Z532,Z1642,(R u101 (R u85 Z2736 85) 101),Z3874⟩,⟨Z903,(R u37 Z1910 37),(R u57 Z2916 57),(R Z3981 u20 20)⟩,⟨(R u21 Z1144 21),(R u44 Z2179 44),(R u121 Z3144 121),Z4060⟩,⟨(R u85 Z1475 85),(R u44 Z2436 44),Z3566,Z4167⟩⟩⟩,⟨⟨⟨Z88,Z1541,Z2541,Z3689⟩,⟨(R (R (R Z666 u69 69) u73 73) u78 78),(R u106 (R u100 Z1749 100) 106),Z2802,Z3904⟩,⟨Z984,(R u101 Z1988 101),(R u121 Z2939 121),Z4006⟩,⟨Z1223,Z2329,(R Z3236 u64 64),Z4088⟩⟩,⟨⟨(R u100 Z174 100),Z1580,Z2618,Z3783⟩,⟨Z780,Z1811,Z2840,(R Z3946 u78 78)⟩,⟨(R u85 Z1064 85),(R Z2034 u36 36),Z2999,(R Z4026 u20 20)⟩,⟨Z1289,Z2388,Z3306,Z4127⟩⟩,⟨⟨Z346,Z1611,(R u100 Z2679 100),Z3835⟩,⟨(R Z827 u78 78),(R u101 Z1890 101),Z2888,Z3966⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3041 121),(R Z4045 u90 90)⟩,⟨(R Z1388 u92 92),Z2418,Z3467,Z4147⟩⟩,⟨⟨(R u76 Z545 76),(R Z1653 u92 92),Z2753,Z3879⟩,⟨(R (R Z934 u66 66) u90 90),(R u101 Z1932 101),(R u57 Z2921 57),Z3985⟩,⟨(R u85 Z1159 85),(R Z2217 u108 108),(R Z3181 u64 64),Z4065⟩,⟨(R u85 Z1490 85),Z2463,Z3574,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1556,Z2565,Z3724⟩,⟨(R Z694 u10 10),Z1765,Z2811,Z3910⟩,⟨Z1022,(R u101 Z1999 101),(R u121 Z2943 121),Z4010⟩,⟨Z1229,(R Z2351 u42 42),Z3260,Z4092⟩⟩,⟨⟨(R u76 Z184 76),Z1585,Z2642,Z3789⟩,⟨Z791,(R u100 Z1854 100),Z2850,(R Z3952 u78 78)⟩,⟨(R u85 Z1069 85),Z2045,(R u60 (R u57 Z3003 57) 60),(R Z4030 u20 20)⟩,⟨(R Z1311 u10 10),Z2392,Z3321,Z4132⟩⟩,⟨⟨Z399,(R Z1629 u64 64),Z2686,Z3860⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),Z2906,Z3972⟩,⟨(R u21 Z1130 21),(R u106 (R u74 Z2152 74) 106),(R u57 Z3111 57),Z4050⟩,⟨(R Z1392 u92 92),Z2425,Z3519,Z4153⟩⟩,⟨⟨Z556,(R Z1658 u92 92),Z2767,Z3883⟩,⟨(R Z957 u20 20),(R u101 Z1937 101),(R u57 Z2926 57),Z3989⟩,⟨(R u85 Z1171 85),(R Z2221 u108 108),Z3205,Z4071⟩,⟨Z1504,Z2471,Z3616,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1562,Z2589,Z3758⟩,⟨Z748,(R u100 Z1796 100),Z2815,Z3916⟩,⟨(R Z1039 u92 92),Z2019,(R u60 (R u57 Z2948 57) 60),Z4016⟩,⟨Z1235,(R u106 Z2366 106),Z3292,Z4096⟩⟩,⟨⟨Z261,Z1589,Z2646,Z3823⟩,⟨(R u76 Z809 76),(R (R u100 Z1866 100) u108 108),Z2858,(R Z3957 u78 78)⟩,⟨(R u21 Z1077 21),Z2051,(R u57 Z3013 57),(R Z4035 u90 90)⟩,⟨Z1341,Z2409,Z3328,Z4136⟩⟩,⟨⟨Z524,Z1634,(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2910,Z3976⟩,⟨(R u21 Z1140 21),(R u44 Z2172 44),(R u121 Z3132 121),Z4056⟩,⟨(R u60 Z1401 60),Z2430,Z3540,Z4160⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R u37 (R u1 Z1677 1) 37),Z2791,(R Z3896 u78 78)⟩,⟨Z969,(R u37 Z1959 37),(R u121 Z2931 121),Z3997⟩,⟨Z1196,(R u37 Z2281 37),Z3209,Z4075⟩,⟨Z1512,(R Z2482 u108 108),Z3633,Z1512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1518,Z2488,Z3665⟩,⟨Z622,(R u101 (R u65 Z1704 65) 101),Z2796,(R Z3901 u90 90)⟩,⟨Z980,(R u101 Z1985 101),(R u121 Z2936 121),Z4002⟩,⟨Z1217,(R u101 Z2317 101),(R Z3233 u64 64),Z4085⟩⟩,⟨⟨Z139,Z1571,Z2594,Z3776⟩,⟨Z776,(R u100 Z1801 100),Z2837,(R (R Z3943 u20 20) u78 78)⟩,⟨(R u85 Z1060 85),Z2027,(R u121 Z2977 121),(R Z4021 u20 20)⟩,⟨(R u57 Z1251 57),Z2382,Z3300,Z4124⟩⟩,⟨⟨Z333,Z1603,(R u60 Z2658 60),Z3829⟩,⟨(R u76 Z821 76),(R u37 Z1878 37),(R Z2881 u64 64),(R Z3963 u20 20)⟩,⟨(R u85 Z1105 85),Z2057,(R u121 Z3038 121),(R Z4042 u90 90)⟩,⟨Z1366,Z2415,Z3445,Z4143⟩⟩,⟨⟨(R Z534 u12 12),Z1646,(R u101 (R u85 Z2742 85) 101),Z3875⟩,⟨Z922,(R u37 Z1911 37),(R u57 Z2918 57),(R Z3982 u20 20)⟩,⟨Z1154,Z2181,Z3158,Z4061⟩,⟨(R u85 Z1478 85),(R u44 Z2442 44),Z3568,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1547 u78 78) u90 90),Z2554,Z3690⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R u100 Z1750 100),Z2803,Z3905⟩,⟨Z985,(R u101 Z1995 101),(R u121 Z2940 121),Z4007⟩,⟨Z1225,Z2339,Z3247,Z4089⟩⟩,⟨⟨(R u76 Z175 76),Z1582,Z2620,Z3784⟩,⟨Z781,Z1817,Z2841,(R Z3947 u78 78)⟩,⟨(R u85 Z1065 85),(R u100 Z2042 100),(R u60 (R u57 Z3000 57) 60),(R Z4027 u20 20)⟩,⟨Z1290,Z2389,Z3310,Z4128⟩⟩,⟨⟨(R Z350 u69 69),Z1617,Z2680,Z3854⟩,⟨Z830,(R u101 Z1891 101),Z2889,Z3967⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),(R (R u60 Z3074 60) u64 64),(R Z4046 u90 90)⟩,⟨(R Z1389 u92 92),Z2420,Z3500,Z4149⟩⟩,⟨⟨(R u76 Z546 76),(R Z1654 u92 92),Z2764,Z3880⟩,⟨Z936,(R u101 Z1933 101),(R u57 Z2922 57),Z3986⟩,⟨(R u85 Z1166 85),(R Z2218 u108 108),(R Z3182 u64 64),Z4066⟩,⟨Z1496,Z2464,Z3579,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1557,Z2566,Z3742⟩,⟨(R Z697 u10 10),Z1782,Z2812,Z3911⟩,⟨Z1028,(R u101 Z2000 101),(R u121 Z2944 121),Z4013⟩,⟨Z1230,(R u106 Z2356 106),Z3261,Z4093⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1586,Z2643,Z3791⟩,⟨Z792,(R u100 Z1856 100),Z2852,(R Z3953 u78 78)⟩,⟨(R u85 Z1073 85),Z2046,(R u57 Z3010 57),(R Z4032 u20 20)⟩,⟨(R Z1312 u10 10),Z2394,Z3322,Z4133⟩⟩,⟨⟨Z401,(R Z1630 u64 64),(R u100 Z2689 100),Z3861⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z2907,Z3973⟩,⟨(R u21 Z1131 21),(R u106 (R u74 Z2161 74) 106),(R u57 Z3112 57),Z4051⟩,⟨Z1393,Z2426,Z3521,Z4155⟩⟩,⟨⟨Z557,Z1659,Z2770,Z3884⟩,⟨(R Z959 u20 20),(R u101 Z1939 101),(R u57 Z2927 57),Z3990⟩,⟨Z1180,Z2222,Z3206,Z4072⟩,⟨Z1506,Z2475,Z3619,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1563,Z2590,Z3759⟩,⟨Z749,(R u100 Z1797 100),Z2823,Z3917⟩,⟨(R Z1040 u92 92),Z2020,(R u60 (R u57 Z2950 57) 60),(R (R Z4017 u20 20) u90 90)⟩,⟨(R u57 Z1239 57),(R u106 Z2367 106),Z3293,Z4099⟩⟩,⟨⟨Z262,Z1592,Z2647,Z3825⟩,⟨(R u76 Z810 76),(R u100 Z1867 100),Z2859,(R Z3959 u78 78)⟩,⟨(R u21 Z1078 21),Z2052,(R u57 Z3014 57),(R Z4036 u90 90)⟩,⟨Z1362,Z2411,Z3331,Z4137⟩⟩,⟨⟨Z528,Z1635,(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2911,Z3977⟩,⟨(R u21 Z1141 21),(R u44 Z2174 44),(R u121 Z3137 121),Z4057⟩,⟨(R u60 Z1407 60),Z2432,Z3546,Z4161⟩⟩,⟨⟨(R u76 Z596 76),(R u37 (R u1 Z1678 1) 37),Z2792,Z3897⟩,⟨Z970,(R u37 Z1960 37),(R u121 Z2932 121),Z3998⟩,⟨Z1202,(R u37 Z2284 37),Z3210,Z4077⟩,⟨Z1513,(R Z2483 u108 108),Z3645,Z1513⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
