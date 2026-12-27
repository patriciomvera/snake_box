import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1695939) (lf 11275567132) (lf 9518817198302440767492)) (node (lf 100615582834835) (lf 136903762043033) (lf 15301640259) (lf 100615582834835)) (node (lf 1532079) (lf 909419) (lf 1532079) (lf 1532079)) (node (lf 139101174472885) (lf 1148555360443547838) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 13355901063) (lf 14027448519) (lf 12214255651) (lf 13355901063)) (node (lf 10268893333) (lf 139103053766869) (lf 15772336214) (lf 10268893333)) (node (lf 16040452239) (lf 16040714415) (lf 16040452239) (lf 16040452239)) (node (lf 140200686117051) (lf 3375385) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 113811198713999) (lf 14698586323) (lf 1597608) (lf 113811198713999)) (node (lf 1581215) (lf 17114587351) (lf 1581215) (lf 1581215)) (node (lf 99517749035156) (lf 991317) (lf 99517749035156) (lf 99517749035156)) (node (lf 12953575613) (lf 3391829) (lf 12953575613) (lf 12953575613))) (node (node (lf 117108525670547) (lf 1540282755446259734) (lf 138550545711156) (lf 117108525670547)) (node (lf 1368103) (lf 15906676933) (lf 1368103) (lf 1368103)) (node (lf 35737953558553) (lf 16577650871) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630279) (lf 3482023) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1204359) (lf 5436448837) (lf 117658213859356) (lf 1204359)) (node (lf 118209782145171) (lf 136903762026697) (lf 16913031292) (lf 118209782145171)) (node (lf 12684992677) (lf 2056427) (lf 12684992677) (lf 12684992677)) (node (lf 139100905971885) (lf 8523849793) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 40133852274697) (lf 16040845519) (lf 14227767331) (lf 40133852274697)) (node (lf 837756402579759250) (lf 16980353229) (lf 15772450916) (lf 837756402579759250)) (node (lf 12953460911) (lf 16040960177) (lf 12953460911) (lf 12953460911)) (node (lf 106115691307167) (lf 3309863) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 10134659219) (lf 1744981) (lf 15302197348) (lf 10134659219)) (node (lf 1581209) (lf 17114587295) (lf 1581209) (lf 1581209)) (node (lf 1396149973103861782) (lf 1024053) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1630403) (lf 3490135) (lf 1630403) (lf 1630403))) (node (node (lf 117110136316053) (lf 9076798002144061571222) (lf 117659958689846) (lf 117110136316053)) (node (lf 100617059377319) (lf 16040911047) (lf 100617059377319) (lf 100617059377319)) (node (lf 66524816023605) (lf 16980598971) (lf 66524816023605) (lf 66524816023605)) (node (lf 127008023060679) (lf 11275468816) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 11074183301) (lf 15906513101) (lf 100066161770526) (lf 11074183301)) (node (lf 7895918115861830975622) (lf 16711884953) (lf 138551887888456) (lf 7895918115861830975622)) (node (lf 7449468967) (lf 16980484301) (lf 7449468967) (lf 7449468967)) (node (lf 9298023808194401632412) (lf 3252619) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 7379382255801213173892) (lf 14027448521) (lf 1925155) (lf 7379382255801213173892)) (node (lf 1302559) (lf 139103053652125) (lf 15435915366) (lf 1302559)) (node (lf 12282405043) (lf 2023635) (lf 12282405043) (lf 12282405043)) (node (lf 140200551866527) (lf 3522871) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1220629) (lf 972894631594852500) (lf 16912810108) (lf 1220629)) (node (lf 319523) (lf 9371950412022486253726) (lf 319523) (lf 319523)) (node (lf 855784546461073558) (lf 17114800375) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 55530505183301) (lf 3514795) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 6641530511650192507012) (lf 14564384981) (lf 116561118134336) (lf 6641530511650192507012)) (node (lf 1035923583082487942) (lf 2040037) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12685107355) (lf 139105000063196) (lf 12685107355) (lf 12685107355)) (node (lf 8486466154191170060422) (lf 11275534360) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 79187223900077411688054791) (lf 8707854109071898083468) (lf 125354929586206) (lf 79187223900077411688054791)) (node (lf 1261021641035644936) (lf 68725718556701) (lf 15772319828) (lf 1261021641035644936)) (node (lf 12819226791) (lf 1957999) (lf 12819226791) (lf 12819226791)) (node (lf 69823350956063) (lf 3547567) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 17043571204103) (lf 14027432081) (lf 12080971828) (lf 17043571204103)) (node (lf 8191210140077751713934) (lf 14967070935) (lf 138555109113976) (lf 8191210140077751713934)) (node (lf 1482805) (lf 1728691) (lf 1482805) (lf 1482805)) (node (lf 7084410014100092207262) (lf 3490121) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 46731190542357) (lf 188022797295686) (lf 116560312827956) (lf 46731190542357)) (node (lf 125906229502117) (lf 1810649) (lf 125906229502117) (lf 125906229502117)) (node (lf 1107989974220062870) (lf 17114783959) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 117111478853765) (lf 3457383) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 30238650343447) (lf 14564384969) (lf 138551351017536) (lf 30238650343447)) (node (lf 11342749833) (lf 2039977) (lf 11342749833) (lf 11342749833)) (node (lf 103916399665309) (lf 8523735135) (lf 103916399665309) (lf 103916399665309)) (node (lf 12175328519692063703106) (lf 125354526933016) (lf 12175328519692063703106) (lf 12175328519692063703106))))) (node (node (node (node (lf 1106053) (lf 1794255) (lf 98966515908636) (lf 1106053)) (node (lf 118207768879251) (lf 14564368585) (lf 15302418532) (lf 118207768879251)) (node (lf 128655344124076) (lf 1941739) (lf 128655344124076) (lf 128655344124076)) (node (lf 139101174472877) (lf 1148555359906676926) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 7305658333200028598407) (lf 16040730831) (lf 12885426211) (lf 7305658333200028598407)) (node (lf 972861642219094152) (lf 14832804045) (lf 136353804124246) (lf 972861642219094152)) (node (lf 8781505959783715618958) (lf 140203773255855) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115691372719) (lf 3408153) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 113811198828687) (lf 14295916691) (lf 13423149128) (lf 113811198828687)) (node (lf 1286297) (lf 14967038111) (lf 1286297) (lf 1286297)) (node (lf 103366241058964) (lf 991285) (lf 103366241058964) (lf 103366241058964)) (node (lf 12953559217) (lf 3359063) (lf 12953559217) (lf 12953559217))) (node (node (lf 117110136283283) (lf 135804653068439) (lf 139650057355316) (lf 117110136283283)) (node (lf 56628540203047) (lf 1892455) (lf 56628540203047) (lf 56628540203047)) (node (lf 66524816023607) (lf 16712122584) (lf 66524816023607) (lf 66524816023607)) (node (lf 56630687899719) (lf 3219847) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1597575) (lf 100344827939109294114897932) (lf 136349911810076) (lf 1597575)) (node (lf 118209782210711) (lf 119311307448473) (lf 17047249022) (lf 118209782210711)) (node (lf 15906218149) (lf 1941613) (lf 15906218149) (lf 15906218149)) (node (lf 139100905971869) (lf 8523817025) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 92918464454791) (lf 8781650092566125265038) (lf 14362001443) (lf 92918464454791)) (node (lf 1286173) (lf 16980353181) (lf 136354743648356) (lf 1286173)) (node (lf 11879686313) (lf 1941713) (lf 11879686313) (lf 11879686313)) (node (lf 140200686117039) (lf 3359031) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10403094675) (lf 1531274456545656852) (lf 15436415078) (lf 10403094675)) (node (lf 1581201) (lf 140202699612375) (lf 1581201) (lf 1581201)) (node (lf 1396146674501730326) (lf 827477) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1728707) (lf 3539287) (lf 1728707) (lf 1728707))) (node (node (lf 117108525670533) (lf 9076770979996205891734) (lf 125356540198966) (lf 117108525670533)) (node (lf 100616656707719) (lf 2040039) (lf 100616656707719) (lf 100616656707719)) (node (lf 66524279119897) (lf 17114816731) (lf 66524279119897) (lf 66524279119897)) (node (lf 118210990497927) (lf 116557896908816) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13221666949) (lf 14832738501) (lf 13087522846) (lf 13221666949)) (node (lf 7896026205551489900690) (lf 1558297154291458074) (lf 139651399532616) (lf 7896026205551489900690)) (node (lf 11879702695) (lf 16980484269) (lf 11879702695) (lf 11879702695)) (node (lf 1564735) (lf 3293443) (lf 1564735) (lf 1564735))) (node (node (lf 42333143965709) (lf 1712335) (lf 16643981347) (lf 42333143965709)) (node (lf 10551960982613777367054) (lf 1826911) (lf 136354877866086) (lf 10551960982613777367054)) (node (lf 12550840499) (lf 2023603) (lf 12550840499) (lf 12550840499)) (node (lf 105015642808479) (lf 3547567) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 15944596496403) (lf 990909030104334484) (lf 17047027838) (lf 15944596496403)) (node (lf 99517413531813) (lf 1827037) (lf 99517413531813) (lf 99517413531813)) (node (lf 1107989974220161190) (lf 16712130775) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 55531042054213) (lf 3391845) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 7822122132367603810436) (lf 119311441764553) (lf 117660629778496) (lf 7822122132367603810436)) (node (lf 97318121824421) (lf 1876169) (lf 97318121824421) (lf 97318121824421)) (node (lf 16845873339) (lf 139105000063164) (lf 16845873339) (lf 16845873339)) (node (lf 1646665) (lf 13087473688) (lf 1646665) (lf 1646665)))) (node (node (node (lf 10134560903) (lf 1695823) (lf 136350046027806) (lf 10134560903)) (node (lf 1261038683667218452) (lf 68725718491165) (lf 136353669906516) (lf 1261038683667218452)) (node (lf 16040452263) (lf 13503584176538449985582) (lf 16040452263) (lf 16040452263)) (node (lf 69823216672799) (lf 3383707) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 9961593105863934074886) (lf 1712329) (lf 12215189558) (lf 9961593105863934074886)) (node (lf 1302685) (lf 17114587355) (lf 139654620758136) (lf 1302685)) (node (lf 103915996881045) (lf 1126035161941164210) (lf 103915996881045) (lf 103915996881045)) (node (lf 9371810785588751483038) (lf 3195211) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 46732801155093) (lf 188022797295638) (lf 117659824472116) (lf 46732801155093)) (node (lf 125906229436549) (lf 122060556402896) (lf 125906229436549) (lf 125906229436549)) (node (lf 9076653868811560468630) (lf 17114783927) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125908377247941) (lf 3506535) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 47830836387863) (lf 16711885015) (lf 139650862661696) (lf 47830836387863)) (node (lf 792726454291169416) (lf 1646761) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139100906021045) (lf 140203773386943) (lf 139100906021045) (lf 139100906021045)) (node (lf 1695949) (lf 15771828248) (lf 1695949) (lf 1695949))))) (node (node (node (node (lf 1204357) (lf 1794243) (lf 13087506460) (lf 1204357)) (node (lf 100615582834823) (lf 16711885013) (lf 16643981379) (lf 100615582834823)) (node (lf 11879686309) (lf 1958123) (lf 11879686309) (lf 11879686309)) (node (lf 139101174472861) (lf 1148553160883421374) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 40133852209159) (lf 14027448463) (lf 1597475) (lf 40133852209159)) (node (lf 50029859676187) (lf 16980353237) (lf 138552827412566) (lf 50029859676187)) (node (lf 106114751783081) (lf 9372022478413690945710) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691372703) (lf 3490073) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1187857) (lf 14698602707) (lf 14228455508) (lf 1187857)) (node (lf 1286289) (lf 17114587343) (lf 1286289) (lf 1286289)) (node (lf 1499191) (lf 1024101) (lf 1499191) (lf 1499191)) (node (lf 106115624304816) (lf 3408215) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 99516071190661) (lf 9076798002144061571270) (lf 13087719478) (lf 99516071190661)) (node (lf 56628540137479) (lf 196819964190790) (lf 56628540137479) (lf 56628540137479)) (node (lf 66524279136281) (lf 17114833147) (lf 66524279136281) (lf 66524279136281)) (node (lf 47833655336967) (lf 3416479) (lf 47833655336967) (lf 47833655336967)))) (node (node (node (lf 1597587) (lf 14027432133) (lf 10603487262) (lf 1597587)) (node (lf 118209782145159) (lf 136903762026649) (lf 116561655005256) (lf 118209782145159)) (node (lf 15906349229) (lf 68726792429645) (lf 15906349229) (lf 15906349229)) (node (lf 139100905906333) (lf 8389599297) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 92919001325703) (lf 44535523123217) (lf 15301640227) (lf 92919001325703)) (node (lf 12684861595) (lf 139103053717709) (lf 138553766936676) (lf 12684861595)) (node (lf 12953460909) (lf 130857723101360) (lf 12953460909) (lf 12953460909)) (node (lf 105015911309471) (lf 3408183) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10403111059) (lf 990910679573217476) (lf 1925288) (lf 10403111059)) (node (lf 864778000343957648) (lf 140202699579599) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 11437260579666835849238) (lf 827445) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1859779) (lf 3391835) (lf 1859779) (lf 1859779))) (node (node (lf 117110136348821) (lf 9076798002144061472918) (lf 136351656640566) (lf 117110136348821)) (node (lf 127005875314855) (lf 1892521) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524816023577) (lf 17114816699) (lf 66524816023577) (lf 66524816023577)) (node (lf 118211393151111) (lf 136349106503696) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13221798021) (lf 15906480325) (lf 116558836432926) (lf 13221798021)) (node (lf 7896026205551489900678) (lf 9224371956933029675162) (lf 117661971955796) (lf 7896026205551489900678)) (node (lf 12819243183) (lf 139104127590605) (lf 12819243183) (lf 12819243183)) (node (lf 35738356211743) (lf 3326211) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 774704907479523460) (lf 14027448465) (lf 16912449571) (lf 774704907479523460)) (node (lf 10671579279) (lf 52232909938719) (lf 16643981419) (lf 10671579279)) (node (lf 12148170899) (lf 2056403) (lf 12148170899) (lf 12148170899)) (node (lf 140200551833775) (lf 3375433) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 29138736029715) (lf 990910679573102740) (lf 105565196386356) (lf 29138736029715)) (node (lf 99517145063557) (lf 1827033) (lf 99517145063557) (lf 99517145063557)) (node (lf 1107989974220161174) (lf 16712130743) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 55530236715013) (lf 3359079) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 1237015) (lf 136903762043093) (lf 125357211287616) (lf 1237015)) (node (lf 11879653543) (lf 1876137) (lf 11879653543) (lf 11879653543)) (node (lf 106115557187765) (lf 139104999932092) (lf 106115557187765) (lf 106115557187765)) (node (lf 1477220814650114056) (lf 116558433779736) (lf 1477220814650114056) (lf 1477220814650114056)))) (node (node (node (lf 13355786375) (lf 5436465223) (lf 1376291) (lf 13355786375)) (node (lf 1261038683667218440) (lf 14832853205) (lf 139652204838996) (lf 1261038683667218440)) (node (lf 12819226767) (lf 17114718415) (lf 12819226767) (lf 12819226767)) (node (lf 106115691405495) (lf 3490055) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 96216999387271) (lf 14027399313) (lf 12886278208) (lf 96216999387271)) (node (lf 1302681) (lf 14967070879) (lf 139654889193596) (lf 1302681)) (node (lf 103366241173668) (lf 1024121) (lf 103366241173668) (lf 103366241173668)) (node (lf 9371806279240076607646) (lf 3342667) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 99516071190675) (lf 188022327394326) (lf 125356405981236) (lf 99516071190675)) (node (lf 1026915284316102788) (lf 1053968771944571074) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35737953558581) (lf 16577781975) (lf 35737953558581) (lf 35737953558581)) (node (lf 125908377182341) (lf 3211631) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 47832447000599) (lf 14564384921) (lf 14228676692) (lf 47832447000599)) (node (lf 1433773) (lf 16711753897) (lf 1433773) (lf 1433773)) (node (lf 139100906021021) (lf 1148555360443678942) (lf 139100906021021) (lf 139100906021021)) (node (lf 1679555) (lf 136349643374616) (lf 1679555) (lf 1679555))))) (node (node (node (node (lf 1597573) (lf 1053962173398220994) (lf 116558702215196) (lf 1597573)) (node (lf 118207768879239) (lf 14564368537) (lf 16644595832) (lf 118207768879239)) (node (lf 12685025453) (lf 1925347) (lf 12685025453) (lf 12685025453)) (node (lf 103915996946589) (lf 8523849849) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 40133852209157) (lf 16040714439) (lf 13422362659) (lf 40133852209157)) (node (lf 120409073868947) (lf 14832803997) (lf 139652339056726) (lf 120409073868947)) (node (lf 11879702697) (lf 1958125) (lf 11879702697) (lf 11879702697)) (node (lf 140200686117047) (lf 3522847) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 7674638247921714299016) (lf 14430134419) (lf 14362673238) (lf 7674638247921714299016)) (node (lf 1581213) (lf 14966972575) (lf 1581213) (lf 1581213)) (node (lf 1396149973103861798) (lf 1024085) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1614019) (lf 3473751) (lf 1614019) (lf 1614019))) (node (node (lf 117108257235077) (lf 8191327264458147414166) (lf 116560447045686) (lf 117108257235077)) (node (lf 10846928735012479320070) (lf 196819494158374) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35737953542169) (lf 16980599003) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211393167559) (lf 3383707) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 106662426886276) (lf 14832771277) (lf 11275583518) (lf 106662426886276)) (node (lf 6715326495144419672198) (lf 16711885001) (lf 136352864600136) (lf 6715326495144419672198)) (node (lf 1433647) (lf 16980484325) (lf 1433647) (lf 1433647)) (node (lf 7084401006900703232156) (lf 3227907) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 92919001325701) (lf 44535388905489) (lf 15435874339) (lf 92919001325701)) (node (lf 12684861589) (lf 139103053717661) (lf 139653278580836) (lf 12684861589)) (node (lf 12953460905) (lf 2056439) (lf 12953460905) (lf 12953460905)) (node (lf 140200551866551) (lf 3506487) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 12013756563) (lf 990910679573217428) (lf 16644374648) (lf 12013756563)) (node (lf 303139) (lf 140202699579551) (lf 303139) (lf 303139)) (node (lf 105015642742935) (lf 696373) (lf 105015642742935) (lf 105015642742935)) (node (lf 1613893) (lf 3318163) (lf 1613893) (lf 1613893))) (node (node (lf 117110136283269) (lf 9076798001593970114710) (lf 13087801408) (lf 117110136283269)) (node (lf 127005875364007) (lf 16711999657) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819341499) (lf 139104127525053) (lf 12819341499) (lf 12819341499)) (node (lf 8486430125394151096454) (lf 10200834072) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 2617368583) (lf 13758931085) (lf 117658348077086) (lf 2617368583)) (node (lf 1253401) (lf 68725718605853) (lf 125358553464916) (lf 1253401)) (node (lf 16040468655) (lf 139104127590573) (lf 16040468655) (lf 16040468655)) (node (lf 69823350956087) (lf 3350935) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 918828892453707908) (lf 1712333) (lf 17046683683) (lf 918828892453707908)) (node (lf 12819095707) (lf 69825364418591) (lf 16644923512) (lf 12819095707)) (node (lf 12282388627) (lf 2056371) (lf 12282388627) (lf 12282388627)) (node (lf 140200551768223) (lf 3408201) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 29139004497941) (lf 1761367) (lf 13087703092) (lf 29139004497941)) (node (lf 125906229469349) (lf 1827025) (lf 125906229469349) (lf 125906229469349)) (node (lf 1107986125593821334) (lf 17114783975) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 117111747322053) (lf 3408231) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 47830433718291) (lf 119311441764505) (lf 136352327729216) (lf 47830433718291)) (node (lf 11879653541) (lf 2040009) (lf 11879653541) (lf 11879653541)) (node (lf 139101174472891) (lf 139104060407996) (lf 139101174472891) (lf 139101174472891)) (node (lf 1477224663142154248) (lf 117657945423896) (lf 1477224663142154248) (lf 1477224663142154248)))) (node (node (node (lf 11208417415) (lf 7449747535) (lf 12080021539) (lf 11208417415)) (node (lf 1261038683667202056) (lf 16980353243) (lf 125358687682646) (lf 1261038683667202056)) (node (lf 16040583343) (lf 17114718383) (lf 16040583343) (lf 16040583343)) (node (lf 106115691405471) (lf 3293455) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 113809185431687) (lf 14430150867) (lf 1376323) (lf 113809185431687)) (node (lf 1302673) (lf 14967038159) (lf 1302673) (lf 1302673)) (node (lf 103366241173652) (lf 991333) (lf 103366241173652) (lf 103366241173652)) (node (lf 1581121) (lf 3391821) (lf 1581121) (lf 1581121))) (node (node (lf 117108257235091) (lf 1540282755446259734) (lf 136351522422836) (lf 117108257235091)) (node (lf 1026919682631049348) (lf 1603340847750348836) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 31339772813337) (lf 16577781943) (lf 31339772813337) (lf 31339772813337)) (node (lf 8412634141899923931268) (lf 3244399) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 47832447049751) (lf 136903762043081) (lf 14362894422) (lf 47832447049751)) (node (lf 1532077) (lf 1117019166727536808) (lf 1532077) (lf 1532077)) (node (lf 106115557138605) (lf 1148555360443678910) (lf 106115557138605) (lf 106115557138605)) (node (lf 1794253) (lf 10469269532) (lf 1794253) (lf 1794253))))))
set_option maxRecDepth 65536 in
private def p2720930 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56225fc1630875 0x5520a8c1510666 0x6ac08141598262 0xf941e941a18342) (w 0xe6c1e1825e87a7 0x130e04e84c18742 0x13161ac82cd04c9 0xeaa1e1c3e70785)) (q (w 0x13261d084c787ce 0x133604d84cb8292 0x1f404d405b80b6 0xdc01f8046899f) (w 0xcd41be4037840e 0x4c0ef403f8662 0xdc4126824f061e 0xe82268c24106ce))) (q (q (w 0x135612d84d38786 0x135e1b88335049d 0xdc226cc07f0291 0xd6413444db86ca) (w 0x99c198826c89bb 0x9b615f81e704cf 0x137e230830f08b9 0x40a270c32f06e1)) (q (w 0xdd20cfc19f0352 0x1a412741a986ca 0x106c060847689c7 0x139e18784da89cb) (w 0x13a61b2818906e9 0x13ae1ec83e1078d 0x9aa1e0c3e50781 0x75c12641e983d2)))) (q (q (q (w 0x13be1b2837289db 0x4f2278c30f06ed 0xd4c1b144f381ae 0x13de075815689eb) (w 0x4fa27cc35506c5 0x71227dc063026a 0x6041ba44fd825e 0x140611f824e89ff)) (q (w 0xdd2281c35b02a9 0xabc12745058316 0x121e243800e8a0f 0x542284c31106ed) (w 0x6bc081415181d2 0x11560648454835f 0xa521eac3e707a9 0xaa416d43e786ce))) (q (q (w 0x14361a883628a17 0xdd2287c2ab0a09 0x104c0074511865e 0x144e0cb81468827) (w 0xec413083990795 0x14561b2837c84c3 0x145e0bd81890205 0x5f60be818d0205)) (q (w 0x40a0c6c3970729 0x50409f81ad0212 0xf221cac13102b2 0xd9c19d439787a2) (w 0x14661b681028793 0x21dcc3d10771 0x7121c7c391071e 0x4f2089c1190226))))) (q (q (q (q (w 0xe641d843918262 0x5d60ba81028733 0x5e60c381790205 0x16a084c109027d) (w 0xfa202dc0790336 0xf041d141878052 0xec6269825c8747 0x14621e0c07d099e)) (q (w 0x58421e43098612 0xd941bf44d38876 0x104603d84108a33 0xe6e1cd83ab0295) (w 0xcea1d5c1dd04a9 0x9a219dc243026e 0x5fc0ba451b847e 0xf0602c83c082eb))) (q (q (w 0x14760f182b704bd 0x26227ac27b09e9 0xa141b143a38746 0x1400180908a3f) (w 0x224123826a8123 0x37409e452186c2 0x37207fc0ff0266 0xf841ec4015802a)) (q (w 0xf8619b813e87b3 0x54a291c19d0205 0x146a292c35b034e 0xc3c1b9451b84e2) (w 0x6360c680008a4f 0x99a294c2b904cd 0x5bc0dd452b8582 0x6be0da81ae8a5b)))) (q (q (q (w 0x54a06dc0db0281 0x6d41bf852f8236 0x55a298c35b06ca 0x46609881590232) (w 0x46429645338206 0x4240a0452d82b2 0x137616084dc8213 0x14b229ac1e305cd)) (q (w 0x4c409f8119072a 0x69c1ad8158872b 0x4c4298851682b3 0x92e1d1824a8a5b) (w 0x24e04a80090125 0x40a04ac2a5049d 0x9620bbc18302ee 0xecc1d3425983c6))) (q (q (w 0xc3c00a81408747 0x95426b83390626 0x1a414382a509c6 0x40c0d88380802b) (w 0xcbc1c241b18612 0xc1419243098706 0x7be0e481ee864b 0x77a0e6c1cd05b9)) (q (w 0x9e413641df838e 0x7c60e481f084db 0xc6a073c0d101cd 0x1ec28e42dd8602) (w 0x16e0af805a8637 0xda1c1c20509a1 0xe4c00040378016 0x661ce80188003)))))) (q (q (q (q (q (w 0x7e21c2c3bb03f1 0xefc10541f9877a 0xa4e1e682928417 0xa4a105c3e50415) (w 0xf441d2429387ca 0x661e880188727 0xe7a1c2c3e30709 0xf3c000439d879e)) (q (w 0x806100800e8003 0x3a0e5c1cb001d 0x109400741c7838e 0x7260e4800e873f) (w 0x3a0fec1fd001d 0x11040074205840a 0xe9e241800e874b 0x3a1d9c47d001d))) (q (q (w 0x122400743bb88de 0xefe245800e877b 0x3a1e6c47f001d 0xfcc00743cf88ca) (w 0xf8e22b800e87a3 0x81a007c405001d 0x1c103400d801a 0x2e0058206800f)) (q (w 0xda103c1ff0705 0x1c0e540378006 0xfc18e83838016 0xb141c1403f8486) (w 0x9041818311007e 0xa9412784d70486 0x2c0068486807f 0x1362181c4b7000e)))) (q (q (q (w 0xb140054383832a 0x4341ba43e58576 0x4240c8813e87e7 0x140a0c8c33706da) (w 0xcfc24b436d835e 0x47c0dc44058682 0x6e61b285150702 0x744019822f0415)) (q (w 0x502019c30d0536 0xe2c25e41d181aa 0xcfc256420b871a 0x8cc16d422f867a) (w 0x1172186c2c50537 0xe92212c33f0686 0x4f2040c0850102 0x3fc09980858022))) (q (q (w 0xd4c13a836281ff 0x11061b2838084eb 0x4fc008810b01b9 0xddc1ba8337027a) (w 0x117619a826a88af 0xdd2232c3590881 0x79c262446f86d2 0x11fe15684ec88fb)) (q (w 0x4fa241c31309dd 0x46c28b44898262 0x6042444305860a 0x125e0c083908917) (w 0xe9a077c0ef02b5 0xe9e003800d0016 0x7a611f827303d1 0x120a256c31d0a29))))) (q (q (q (q (w 0x340e444d18312 0x1c00583cc8a07 0x712250c4a1001a 0x234135451d8346) (w 0x7d2298c36103d6 0x84c0ef41d583aa 0x14031824f04a2 0x14de1b4837284a3)) (q (w 0x119428a811f0361 0x13240a641b189a2 0x4a4081414d813a 0x13440d0412d825a) (w 0x79c0f585028993 0x140e03181c889a3 0x4fa0e6c3070399 0xab426d4085810a))) (q (q (w 0x5e409f43078622 0x1e420b417980da 0x1e40ca8148882f 0x14e610a81de832b) (w 0x87610f821d05c9 0x54a10fc3dd05b9 0x89c0f7453b81d2 0xa041b142e985d2)) (q (w 0xbc4224428186a6 0x14fe1c384528a7b 0x113a2a0c35b0a31 0xe242294543871a) (w 0x151e1c5844e8a8b 0x4c41b6810b09dd 0xc3c06e45498722 0x6ec0aa454b8216)))) (q (q (q (w 0x4c419783690232 0x6ec2a583728377 0xe4404280a10a92 0x2f4098844d027e) (w 0xd2c22441bb8192 0x4c4050808101b6 0x4641aa85468103 0x14b422284530102)) (q (w 0x10f40dd8517002a 0x13e2040c44d0192 0xa9412a40a18522 0x466187837081b7) (w 0x113c0b480c90879 0x20604084390142 0x1114050c34b0a79 0x113c21c801502d3))) (q (q (w 0x32421e84bf02ba 0x1512040c0810876 0x114414881bb8a1a 0x150c064843d0102) (w 0x20422880c9087a 0x12fe1c384508103 0x5dc0e2832909dd 0x96a194c519063e)) (q (w 0x47c297452d8786 0x14f611f826a8a5f 0x3c22a1c4c90651 0xabc0d44545803e) (w 0x7c1d24547830a 0x15260aa81530092 0x152e12f84eb05c9 0x4c404285490911))))))) (q (q (q (q (q (q (w 0x153619e84508a93 0x9c4280454f8302 0xbc41a284488a03 0x153c227818108a2) (w 0x153e1a384448893 0x15460d3835b0a91 0x11341a3854308a1 0x10ec0b2844f06a2)) (q (w 0x2041f884490aa2 0xd1c1428444868f 0x10ec0b2844f0a1a 0x112404083f10aa2) (w 0xa402c8098868f 0x32c06383e90802 0x14b22a1c08107e2 0x150c20783a1056e))) (q (q (w 0xfc403e852d8182 0x111c14784430102 0x150e1a3845309ea 0x694207807b0a59) (w 0x150c21d83550a92 0x13d414784470886 0x114c224808107e2 0x42c29941a5868e)) (q (w 0xdd41bb832f06d2 0xd1c29f428f8722 0xb6414784510a67 0x69422781650876) (w 0x1134224808107e2 0x21406380730092 0x59421d84890262 0xfc422281a5089e)))) (q (q (q (w 0x11120d2c4490102 0x1226227828f8682 0x110a0d2c1a509f2 0x114c03e852d05ee) (w 0x111427a8447068e 0x69421d8165089e 0x3720d2c08107e2 0x21409e810505e2)) (q (w 0x4160d2851f0666 0x3fc06e80fd0379 0x21409f813d05e2 0x594227851f0666) (w 0x21604083f10876 0xdda06ec28509f1 0x113c25f80ff854a 0x674081810b01ba))) (q (q (w 0x113404283910346 0x6941a384530892 0x4140e240858182 0x1442082c449010a) (w 0x10ec2288549054a 0x41422781650a66 0x112404083f1010a 0x31c2004085834a)) (q (w 0x147c1a78444820b 0x10ec0b5844f06aa 0xfc4042843902be 0x13d422340858102) (w 0xd5428f81688217 0x10f40b6844f09a6 0x20604083f1010a 0x21615f823105b5))))) (q (q (q (q (w 0x9720a3c0d1028d 0x1474291416980fa 0x4c127416d838a 0x15c04d41a5849a) (w 0x8c617c843e837b 0x138a1a3c31f0611 0x76412a434f850e 0xb14184435580d6)) (q (w 0x8c611884848893 0x134e132802104d1 0xb6a0f6c1ed04cd 0xc440ef44e38566) (w 0xa404e44f9861e 0x8fc139847e8a23 0x14b61ac81b08a47 0x10fa299c23f069d))) (q (q (w 0xcfc240443f85ea 0xc3c29b443f887e 0x14de08a832c8903 0x7b615f808703d9) (w 0xa521f3c2b907cd 0x72229fc2bb06d6 0xcd41b8454389a6 0x8442a8c24d0a93)) (q (w 0x65c0a44211841a 0x8c621f82308aa7 0xd8a21fc24509a5 0x99213fc35304fe) (w 0x914134455583de 0xa3614683628aaf 0x136a1b1c2a50499 0x1a40a04559854a)))) (q (q (q (w 0x12b616284ac8ab7 0x2c003800d0765 0xd7c0a943b38932 0x7a61ae81e886bf) (w 0xb94173811101cd 0x2c00683d085cf 0xf9a1aec3fb000e 0x15021e8c29f048a)) (q (w 0x1f40a443e7835e 0x4340b781028293 0x13b2086c37506e2 0x35c21643fb8546) (w 0x97e275825e81af 0x107224cc1e30a6a 0x68c29d44eb85f2 0x74603781d089db))) (q (q (w 0x10ca046c08d09ed 0x10ca27bc4eb070e 0x71229dc4eb071a 0x107407480f502ea) (w 0x14ec21181a70a4a 0x4c421884f7086e 0x34c07b816c81eb 0x10d42188181092e)) (q (w 0xf9a07bc41d01ea 0x10dc27484db064e 0x10cc21882a50716 0x108c07a843509d6) (w 0xd0421440f581ee 0x3d6275843301ea 0x3de02e8065073d 0xcfc21a830f0859)))))) (q (q (q (q (q (w 0x324211416d867a 0xf9e18884ee873f 0x10fc113817b0016 0xb0429581b90a2a) (w 0x10fe07a843106b2 0xe2c140c2810865 0x21c05e843f086e 0x135a21fc0c90846)) (q (w 0xd040b68429054a 0x13be152853289d3 0x13de1ac82c10881 0x144c0a384370326) (w 0x13a20a3c16301a2 0x3de140843f01ee 0x54216834b0851 0x103200ac2f905e2))) (q (q (w 0x3d4210807f017a 0x156c16f80d68503 0x135c19c81cf0616 0x1a4152809501b6) (w 0xeb41e983410852 0x108406780d10296 0xa0400a843301ea 0x33e07b842b083a)) (q (w 0x10840678163073d 0x5600a843301ea 0x10a414883410865 0x10aa00ac015050e) (w 0x3440a3814b00fa 0xb040d840cf82ca 0x1e4215840d06b2 0xffc02c809b099e)))) (q (q (q (w 0xe2c21b83650a1e 0xebc1c981650862 0x108400a83ef019e 0x5b426d40cf81ea) (w 0x10a4152838b086e 0x13cc20e40cf819e 0x10b415284ff066e 0x6041a0833f0852)) (q (w 0x5a2067c0cf0846 0x14d40f183db072e 0x13d4213842f0856 0x10cc20e82fd05de) (w 0x34400a83ef019e 0x77a00ac0f50842 0x9ec28640cf8006 0x13ac19e843281a3))) (q (q (w 0x5da00ac015086a 0xd0c21940d7863e 0x5600a841f09d6 0x25207ac31306ed) (w 0x84207bc23f04e2 0xd441c04147841e 0x2361b0808c82c7 0x6420b4c2a1040d)) (q (w 0x5840ca416d86ca 0x21613c80848323 0x125a0cac24304a1 0xf8428241b181a6) (w 0x81e157806d0316 0x972108c21506ed 0x26a03bc1e300ee 0x78c172425189aa))))) (q (q (q (q (w 0xa0615b841884f7 0xdda148c4a9074d 0xb6a157c3130312 0x97211dc23b0506) (w 0x1bc281425d83c6 0xbbe0ef825285bf 0x96a178c27106c5 0x63212dc07b056a)) (q (w 0x541c7418d802a 0x600a800085fb 0x600083a901cd 0x91c1b0808904d1) (w 0x39e1098210802b 0x94206bc0d70a31 0x4040c7421180f6 0xa2c12a421381fa))) (q (q (w 0x94a033c1d900ce 0x57c0a441d980de 0x91e1a8837e8293 0x9560a9854502a9) (w 0x722134c3930379 0xbc2009c0130096 0x8fc0d241c9847e 0xbd4226428b854a)) (q (w 0xbc419f84a885e3 0x12dc17c844c85e3 0xf0c12e42f185e2 0x1ae03583aa84bb) (w 0x122c24b801100e5 0x1ce0c084568023 0x40a185c0c1081d 0xbc40aa819d0346)))) (q (q (q (w 0x6be17881ae871f 0x40a0d0c2f10341 0xbc401b410385e2 0x67e178819e806f) (w 0x5d20bec2f102f9 0xbc40bb417585e2 0xe4e178851682ef 0xdb21cac2f10729)) (q (w 0xbc4003436d85e2 0x2e178800a800f 0xf92006c2f10019 0xbc4296439785e2) (w 0x5e61788178873f 0x4b2194c2f10651 0xbc4264412d85e2 0xeae17884d0874f))) (q (q (w 0x35a086c2f10219 0x1c1f140d785e2 0x1c00683ce85e3 0x3400582f0875b) (w 0x6041d384fc85e3 0x1c00683a4874f 0x6de0db8346874b 0x4cc0dc43478726)) (q (w 0xd1c0d441338666 0x49c09581028373 0x6f603d81bc8667 0x6b60d981ad0205) (w 0x1c006800b001d 0x6ce16481b8801f 0xeb20dcc00b0749 0x67408143478016)))))))) (q (q (q (q (q (q (q (w 0x4bc0e2851d033b 0x13fa1d2c1b10302 0x5421d6c18107c2 0x6260c48393035a) (w 0x6721e7c38708c1 0xbd406f419d8346 0x1641fe40df81f6 0x13b40ba41a38816)) (q (w 0xb1c18141758262 0xd9c188830287a7 0xc8419643e186ee 0xfbe1a584aa87cb) (w 0x106a1ffc0c908ed 0x62603a807b0312 0xfba206c2ed0965 0xfbe17c834105ea))) (q (q (w 0x38407685350965 0x10761c484b88833 0xc0a20fc1e30819 0xff2210c29f0552) (w 0x5742a943ff87fe 0x109e18981028847 0x1102214c2b70421 0x8a61b2837f0452)) (q (w 0xb660c082d908ad 0xdcc0e28313033d 0x10ae1f7844e86e7 0xc2216c0c10835) (w 0x120409640318036 0xc541588370825b 0x10be0b7818e8563 0xe7a145c2710515)))) (q (q (q (w 0x4c409942cf859e 0x69417b81de8267 0xcc4126821505c2 0xcbc1528371050a) (w 0x16421442158a3e 0x62c155845680b3 0xddc1b484268317 0x5f60be82ab86ea)) (q (w 0x27a050c3ef0141 0xcdc0ad409f8052 0xaf41e9415b865e 0x286050842a857b) (w 0x282170c39b0741 0xe2c23140a18682 0xe4c237810286ef 0xe7e05084448737))) (q (q (w 0x6e21e9c4c10135 0x141a1f7c2a1055a 0xea2213c0610486 0xfcc26d439d873a) (w 0xab418143a986ca 0x45408142a18542 0x83610681de822b 0xab6188854908fd)) (q (w 0x76c005800d038d 0x79426141db83ba 0x8240fa41dd804a 0x82603e841083cb) (w 0x110a1f9c1df06c5 0x13540de441185f2 0x8420dec07b02be 0xa54181421180ae))))) (q (q (q (q (w 0xc24198831d0542 0x10ae18383650882 0xeba0b5c16b0421 0x1fc0a4815f04d2) (w 0x1fc13084d88293 0x9841c142698336 0x10aa0aec15d00fe 0xea4086810302e2)) (q (w 0x34c09e438386ca 0xdcc0cf8337075f 0x67e0c0812f09fa 0xdce1f68029091d) (w 0x60415083e109fd 0x121c01580368543 0xabc1d6806300de 0x80c0fd812f040e))) (q (q (w 0xda015c2a1046a 0x68406b4037803a 0x120c0d040d78306 0x94a150c35101ae) (w 0x41c19643e18a72 0x1c4129442b8626 0x34003800b0396 0x52218ac31503b6)) (q (w 0x1d424c44318336 0x10ce0a9815501c2 0xf4c01380550001 0xc22000c1dd0986) (w 0x5dc0d0831f05aa 0x156415281a90626 0x34038405588a6 0x69418480c90576)))) (q (q (q (w 0x5dc0d08331063e 0x151c183803f01ae 0x6a42ac8313061a 0xfe02a8453054a) (w 0x30420782b702d5 0x113c1f880c70802 0xfe01f84390192 0x1560b880ad031d)) (q (w 0x90415284530a7e 0xd5c17f416b8626 0xa9418684ad0506 0x5ac0dc845303bb) (w 0x136c229416b8622 0x10f20b5c16b054a 0xfc0b582ff8716 0xbfc229416b889e))) (q (q (w 0xfc0b581a9089e 0x139c229416b854a 0x113c186c2ff054a 0x1ca01fc03f02d6) (w 0xf820b5c03f054a 0x8ec054800500c6 0x6e412082bb0a7e 0xc1c2ac81b303ba)) (q (w 0x5ec152820708a6 0x2e20bdc2a50352 0x114a05cc043058e 0x5ac01f82ff02f6) (w 0x604186416b889e 0xa9401f816b09e2 0x5dc155403f889e 0xd1c0de841282d7)))))) (q (q (q (q (q (w 0xbc4003800d001e 0xaec164839706ba 0x6ac1ad83090566 0x151c0d480d7063e) (w 0x5ac0648307074e 0xcfc257400f854a 0x1122007c00f02f7 0xc840bd81bd8356)) (q (w 0x3e152816b001e 0xbec048803101bd 0x32c0ce80e902a2 0xc607e812f0182) (w 0xc44048c33f0521 0x60427f80ff06ce 0xfe206fc2a5084a 0xcfc1404151867e))) (q (q (w 0x5440b2807d07a6 0x54419f846a82a3 0x80407c802303c2 0x144031806f027a) (w 0x44c0498337023a 0x13fc27e851d075a 0x37c2128181033e 0xa9412b816b001e)) (q (w 0x3e064803f025e 0x6ac18182bb0611 0xa940b58307063e 0x139415b82688047) (w 0x24e0af81bf03c6 0x31c27284310815 0x11b422f83fd037e 0x324152816b0062)))) (q (q (q (w 0x8e01184bb04ae 0x12ec17680930965 0xc8417d81bd091e 0xc422f846d0046) (w 0x5ac06483fd04ae 0xf0c18d4023854a 0x26417683a10966 0xfb424780510052)) (q (w 0x10b428e83ad0412 0x67c01584bb05f6 0x5ac01183a70302 0x4bc064800f07fa) (w 0xb6a007c2a5007e 0x18c1774023846e 0x14fc015c0a9000a 0x6cc04880938482))) (q (q (w 0xe6c0808207060e 0xbec0bd82a5055e 0xcfc23a4091884a 0x24604880df8716) (w 0x2bc0f880cf04a5 0x43408e842f0456 0xb1419883570612 0x6a4256831d0752)) (q (w 0x8cc0fd82a506ca 0xce40e881de819f 0xa1c1a7806901b6 0xdc0f84069854a) (w 0x33408e80378456 0x7ec16281b30612 0xe6c19082330406 0xbb40bd80db855e))))) (q (q (q (q (w 0xabc12b839b024e 0xa94212820700d2 0xfca089c2fb03f6 0x44a08ec2a5034a) (w 0x24a048c09101be 0x5c40db8055040e 0x90415d853f0706 0xc1c0d483a90606)) (q (w 0x8c1814055854a 0xa1c05e816905a2 0xb540b44023854a 0x2f612b809385a2) (w 0x1d403e815b08d9 0x78c08f811b0a96 0xc6417684b3064a 0xdc41b48333065a))) (q (q (w 0x2f415e8311046e 0xff424782a50566 0x130a05ec2570046 0x3141f68029083e) (w 0xadc03d82110816 0xc4c0c740c582ce 0xa541b8837502e2 0x37e15283670482)) (q (w 0x40c21582ed0649 0x3fc1b8821306d2 0x37c1818311046e 0x31420d80bb054a) (w 0x123c23b845f017a 0x15401183fd0976 0x78c2a540bd84ae 0x95c02a809281bf)))) (q (q (q (w 0x24e01f800f0122 0x152c03e818908d9 0xbb418c84b303c6 0xc4411b80ff065a) (w 0x123c1598093057a 0x95c02a802307fa 0x2f4157839b024e 0xfc152800f0122)) (q (w 0x90401582948127 0x12ca015c30306ce 0xcb4176831901be 0x1ec0158311046e) (w 0x81c247841b056e 0xabc1cd81270202 0x65c0a6402b854a 0x3a4236816100fa))) (q (q (w 0xfb4091802901c2 0x2d605f80b5016e 0xabc1cd8127091e 0x90414a8371064e) (w 0xd205bc2a506ce 0x7d40e7821903b2 0x9ec01483db0772 0x2fc25983ed03c6)) (q (w 0xcb417683350632 0xc0c188823706e2 0x49c049802b016e 0x2f410382af0736) (w 0x15425d802307fa 0x11dc1528257091e 0xbec007803f0122 0x1d412f4023807e))))))) (q (q (q (q (q (q (w 0x11b40a981550832 0x1fc13084228057 0xbb425981e30056 0xdc41ba8313085e) (w 0x47419883350672 0x11dc15282870186 0x2015c45f091e 0x12cc0f1849902ba)) (q (w 0x102c0be810f05da 0xff403d81670422 0xacc163841b0056 0x7ec23b8485054a) (w 0x33c25d845f091e 0xde4172400184ae 0xf5420681e304b2 0x15c04f83a10786))) (q (q (w 0x2ec05f840b07da 0xff40b380c50836 0x12ec00082db050e 0xa9412b845f019e) (w 0x123c011823308ee 0x601f800f0122 0x5c01d839d05cd 0xf6402281910166)) (q (w 0xf1c06683990746 0x1ec18d84990796 0xacc163841b0332 0x78c1fe84770436) (w 0xda00bc2ed0966 0xae10181fb0082 0x58403e83b10139 0x8405c81ad08da)))) (q (q (q (w 0x10c05a822b03e2 0xac1f680cd0052 0x36c0f184bb002e 0x49c19082ed0966) (w 0x1a41cd83fd021e 0x123c0008207055e 0x24423b82a504ae 0x8cc0fd800f007e)) (q (w 0xbd401f82fb0046 0xc8c0de4001807e 0x5e0248070801f 0xa940ed83150aa1) (w 0xac400581ca8043 0xd8c213806b066a 0x8615281db0042 0xe7c000c2150001))) (q (q (w 0xae06084148047 0x28400084050935 0x417c80228003 0x12c2000c02305ea) (w 0x87a011c30104f6 0x9ec29a83850222 0xc2c21e40238046 0xa0c15282ac806b)) (q (w 0xee01381d4806f 0x99201fc2a10651 0x712020c23f04e2 0xcac1b8404381e6) (w 0xa7c16d8367053e 0x128c17c8446808b 0x1a6000849480ab 0x1414035c34308b1))))) (q (q (q (q (w 0xa5203ac367053e 0x1d41208375015a 0xdd203ac29f06ce 0x1ee1b380a902e2) (w 0x2460ce80ef0205 0x244049c18301e9 0x29c027826f03de 0x31c03d8009009a)) (q (w 0xf4414f82030182 0x11413c824506c2 0xc40bb404d8572 0xd9c14f84ff06ea) (w 0x111a027c0c9009a 0x136026804f0002 0xa61f580290919 0xa941d2803102d5))) (q (q (w 0x67409681c48063 0x13e24b818101b2 0xb4c24a80150021 0x62c03982d9054a) (w 0x14e2027c001009e 0x11140e480ff03d2 0x55c07e818301e2 0x141b08089071e)) (q (w 0x422381370012 0x1ce0f38264800b 0x9c414580710129 0x31c223807b847e) (w 0x13c0008005088a 0x10400a8542800b 0x9c41458021057e 0x1342238361047e)))) (q (q (q (w 0x40278005088a 0x32010c031000b 0x55415f81c101ce 0x1ec09b8089002a) (w 0x9c40e483a5018e 0x14026802106c2 0x13d4035849a8043 0x44044838e8063)) (q (w 0x31c01881310362 0x14010849506c2 0x1ca002c0a10002 0x12008c2bf04f2) (w 0x2841d940058192 0xc61ac85148043 0x112026c1c70391 0xd0403540458572))) (q (q (w 0xdc4197845c809f 0x76c151824c80d7 0x1b6036850080e7 0xeea03dc00108b5) (w 0xa9c03640918716 0x54c021839080db 0x932021c13102ea 0xafc269409f8512)) (q (w 0x2a615c84d2814f 0x4c40ac801f0a49 0x8fc14e824e803f 0x2ce15c8556815b) (w 0x2d61218063049d 0xae4025832f0529 0x12e11f80ad0166 0x1c2056c2f908a1)))))) (q (q (q (q (q (w 0x93c0d280170096 0x12e122829d04e2 0x2de1d581e7000d 0xf8a05cc2f90871) (w 0x9aa05ec0870106 0xc03840bf816e 0x8cc11b82f08007 0x1ee03d83ce8187)) (q (w 0x22e1b0808b0a35 0xbc2062c0b908bd 0x9417e407380e6 0xb340184025804e) (w 0x30c16d4027863a 0x3141c684548063 0x30c14584608187 0x13741bb40bd817a))) (q (q (w 0x8fc13b80bd08aa 0x1cc21240bd818a 0x117c0ff823f03f6 0x2400140738172) (w 0x93400982948007 0xae415f82f08027 0x118415280308187 0x2e422f8031870e)) (q (w 0x2ac02580730186 0x1d4230404b817a 0x100c12483870062 0x117c03980c30096) (w 0x1452018c2710172 0xd941c0810d023e 0x5bc08381148097 0xfdc02b840880e7)))) (q (q (q (w 0x8e171802280af 0xe5203ac2450791 0x2ae098810906da 0x117a05ec0a107e9) (w 0x126a061c4590682 0xa8c0dc40c58142 0xb0c04540cf853a 0x3660bf83ae8117)) (q (w 0x2a206dc28307f5 0xb0426940a9848a 0xafc14d40df86b2 0x3c6000845081df) (w 0x8ba079c2a706a9 0x2b425c80f585ea 0x7940fb40fd88a2 0xf741ef8385004a))) (q (q (w 0x14bc12a402585ba 0x30e05c80c28203 0x13c23084df0ab1 0x2e422f833d067e) (w 0xc4061404f88c6 0x117c027807b009e 0x1cc19640318172 0xb1418e82330612)) (q (w 0x149c14f82a90942 0x13e1b28119061e 0x13c403dc33f093d 0xa941a180310302) (w 0x129205cc341092a 0x1ea061c0b9067a 0xe3425384a5009e 0x13e06184730716))))) (q (q (q (q (w 0x3d203dc1810061 0x29c00540c38002 0x5cc08140a78152 0x3d60b680308153) (w 0x8ba083c2f70821 0x1272086c2f3000a 0x2cc05b410f8682 0xd8413c80890a42)) (q (w 0xd6c1c38492816f 0x4c406c819d0086 0x124422183430062 0x1142021c10d000a) (w 0x2e2061c4a50186 0x28420340b98002 0x1f603e841681b3 0x272086c15f0999))) (q (q (w 0xae40dc40298052 0x4461f78374813b 0x91c15983370865 0x44e0d383510612) (w 0x40409883490061 0x69c22581070226 0xd4401f845105d6 0x147c1e08444807f)) (q (w 0x111c0f183510102 0x414175844b020e 0x40401f843a8203 0xa341cf403f888e) (w 0x3441a8803f07e2 0xfc40c384c2807f 0xadc03f80c90196 0x10ec185844703c6)))) (q (q (q (w 0x112c04080dd04ea 0xfc229810705d6 0x100402c810a80ff 0x32401a80c707e2) (w 0xfc22981bf0102 0x145201fc07f088a 0xd6416684c5044e 0x16406b811080b3)) (q (w 0x42238359047e 0xcf4078405986ca 0xfc2278271088e 0x1fc02c854c80ff) (w 0x166229803f089e 0x16602c803f0911 0x164223838701e1 0x113a03fc03f089e))) (q (q (w 0x12fa068c03f0682 0x3442228059006e 0x8ea01bc03f089e 0x11140678037013a) (w 0x12fa01bc07f01a2 0x1640688445054a 0xdc042803f089e 0x1b4018403780fe)) (q (w 0x11440dd843c80db 0xfe223803f0002 0x114401f82850a9d 0xfe27a84470002) (w 0x6e403fc2370a15 0x114c02282c1004e 0x113c1c6838b08a2 0x132c2884085807e))))))))) (q (q (q (q (q (q (q (w 0xd41f480790336 0xdc21d84430196 0xe1c1f88451000a 0x21421e80590192) (w 0xd601f844f0102 0x113c01a8271051d 0x16421e4035807e 0x111a01bc38d070e)) (q (w 0xdc2288001006a 0xdfa01ac03f089e 0xc201bc31f0a6e 0x34c018403f826a) (w 0x20609e803080b3 0xc2042c1410061 0x50c018409d827e 0x1c609c807081a3))) (q (q (w 0xc202ec05d0061 0x194018406380c6 0x1be037803080cb 0xc2069c0d50061) (w 0x4ec01840d58262 0x3c61c8803081af 0xc2080c1090061 0xb3c01841058726)) (q (w 0x4260ca8030820f 0xc2085c3050061 0x13fc018411182f2 0x45627780308227) (w 0x84a08cc2df0061 0x4cc018411b8272 0x4b60ba8030823f 0xc200bc139002d)))) (q (q (q (w 0x13ec01840b5816a 0x7e00f8030825f 0xa018c0ab0061 0xbe401a40038272) (w 0x8fc139847c8157 0x4ce160823a8263 0x27c23b838708f6 0x8fc291847903ae)) (q (w 0x36e11f80da826b 0x37411f81a5090d 0x8fc29881f30086 0x36c05b404384f2) (w 0x107425d40438086 0x4d404f820b01bb 0x2dc160852303ae 0x10c11f8279002a))) (q (q (w 0xe2c09984bc802b 0xe3402181350a46 0x4cc06e8043026a 0x148c0eb8135013e) (w 0x33204fc043047e 0x1c15c82db047a 0x9e404580f300ce 0x10c11f83610022)) (q (w 0x1341de4011813e 0x9fc24383870087 0x14c40088133077e 0x4600a8279047e) (w 0x9b413380130019 0xcbc0d2801700e2 0x4e06d823f04f2 0x29c04780b3017d))))) (q (q (q (q (w 0x14a4005401584f2 0x1360f5827904da 0x1c602682630475 0x540d2824d038e) (w 0x36c008823f04f2 0xae400985568117 0x2d4024826d001a 0x2606d82790012)) (q (w 0x2404582c30475 0x71c043804c8013 0x9e4033805f049a 0x1c2009c0db047e) (w 0x31c048404981b6 0xd640248487077e 0x18413c835506a6 0x52024c0130012))) (q (q (w 0x2403080490176 0x36c008823f0026 0x2611f8279049e 0x113a008c2fb0069) (w 0xa9417d8453097e 0x4e098827f0012 0x2400982fb019d 0xdac165837c8013)) (q (w 0x13e40e4401386b2 0x5600480ff0516 0x11a2024c03f0139 0x212026c20900fa) (w 0x4251405f80c6 0x26c07082e080c3 0x1c6154850880cf 0x128a03ec0b900c1)))) (q (q (q (w 0x57c10a834304a2 0x22e0608145009a 0x38409181250069 0xe840c984c70296) (w 0xda4081809b021a 0x23e07f8375062e 0x24615982bf0115 0x23e0af82a5011d)) (q (w 0x70c0bb80670245 0x514026808f0382 0x99a026c0c102be 0x1341458067802e) (w 0xb6c11282230442 0xa9406380c90122 0x8cc271404d80a2 0x13408e823f0116))) (q (q (w 0xa940fd801100a2 0x128c21484e4809b 0x1460af83430976 0x854028800100ad) (w 0x8fc1ba81c10452 0x1341278331066a 0xa9406481bf018e 0xa141388060809b)) (q (w 0x13413880b9009a 0x93c1108066809b 0x8fc13880c705b6 0x41fb82bf0516) (w 0x13615280c9009a 0x312028c0c9017a 0xb140b14057809a 0x52424e819306ca)))))) (q (q (q (q (q (w 0x364028804d0862 0x28427a80c7092a 0x2840158057009a 0x152026c343009a) (w 0xae418140518002 0xff402d849a80af 0x684232405b8192 0x16c27240618582)) (q (w 0x24c03084bb037e 0x16e028804d0842 0xc4419682e900d5 0xc0c0018017028e) (w 0x11404a81850252 0x8fc138801502d6 0x44210805b0516 0x13d402880c9009a))) (q (q (w 0x1272001c34300a2 0x5e0c9819b09ee 0xa61fa80cb0051 0xa426580170055) (w 0x126c06483f502ca 0x5e008806909ea 0xfd400b80790055 0x85403e40178192)) (q (w 0x29c0e34029802e 0xa2c13880e7016a 0xcbc19a80290392 0x1ec00b82a50226) (w 0x34c06840038006 0xe0508002802f 0xd2014c2f50069 0xbb401a402b81da)))) (q (q (q (w 0xc0028468809b 0x16e069803480a3 0xd200bc0170069 0xb401a405980b2) (w 0x18627e8034805b 0x19e02e803f0109 0x121a024c05d0091 0xd202ec083010e)) (q (w 0xcdc04e406981f6 0x1f6096803480d7 0x20e06a808d0069 0xef2043c0eb0069) (w 0x10c1e6408b8002 0x7f410280210116 0x2a403540218402 0xd2021c3370202))) (q (q (w 0x49c01a406b8256 0xbe01780348117 0xd2046c0e90069 0xc04012403581f2) (w 0x23e0558486804b 0x86047833d0041 0x1ae035808b0205 0x5a02bc2bf00ad)) (q (w 0x7429e401780ca 0x19c010401d8036 0xb6016802f006a 0xda017c1a700c1) (w 0xf9c1b88105041e 0x8201ac3650622 0x1e003800b001a 0x12c005c2a9053e))))) (q (q (q (q (w 0x13c1608359004e 0xe2c087400d8002 0x14233400d801a 0x341a084710006) (w 0xde035832c801b 0x334010801d008d 0x46c08b81150212 0xda401b83250242)) (q (w 0x13841b882c3015e 0x834183807f042e 0x3bc0ed811d0a72 0xa9407b823f002a) (w 0x1140e4828b0012 0x4027800d04e2 0xd0c03d4009809a 0x13c004800d002a))) (q (q (w 0x37c2aa40098002 0x8ba006c3590582 0xdf2004c0090052 0x89c08c800f0086) (w 0x9c4020800d01be 0x361608359047e 0x3e0a7807300d1 0x9c01a8013000d)) (q (w 0x11407780068027 0x14236403780fe 0xd3425540058006 0x9f40f640418052) (w 0x10605580408087 0x12ca025c3730131 0x294149404f809a 0x1423b4061856a)))) (q (q (q (w 0x8e400340658972 0x106004804080cf 0x54a028c05108e5 0x144252406b811a) (w 0x9c4152803680a3 0x146000805080e7 0x17a030c29700c1 0x126a01fc041007e)) (q (w 0x104040405f8012 0x1fe020808480f7 0x18a040c04101a1 0x10403740638082) (w 0x21602080d480df 0x3c2046c04101ad 0x104082408f8082 0x24e02080f48123))) (q (q (w 0x42a04ac041020d 0x10408840998082 0x276020811e8137 0x4ba036c04100d9) (w 0x10400f409f8082 0xc60208030803f 0x16a024c0410091 0x10402c405b8082)) (q (w 0xb6020802c80b3 0x5a01ac0410069 0x10404140178082 0x1f6020807c8107) (w 0x4a006c0410019 0x2b425c40138082 0x28605583fc8083 0x11e023823500cd))))))) (q (q (q (q (q (w 0x19e031806f0041 0x1fe037805b00fd 0x8403180890061 0xd84042808300fe) (w 0x1bc02d80808063 0x12e2031c09f0042 0x24255406f8186 0x2405584aa8103)) (q (w 0x10c01040838052 0x1c400b8049000e 0xf9200bc27d008a 0x244005836f0466) (w 0x23402e80a28017 0xb404c806900b6 0x15c16b8311065a 0x244045800b006e))) (q (q (w 0x3f413e84f5002e 0x2402a80a10712 0x5e05584768017 0x2c00480a10192) (w 0x138400e80468017 0x19c066808b007a 0x5a40488539042e 0x72407b82a5023a)) (q (w 0x9c403680150516 0x560148011047e 0x5400ec34b0935 0x13d400180970162) (w 0x1cc00e40038082 0x13d4001841b0586 0x2400580830082 0x11b4018801c8007)))) (q (q (q (w 0x2e0df808309ea 0x2c00b80ab0009 0x15400480410006 0xd1404140038012) (w 0x92a001c003000b 0x126c0d1829903a6 0x1ba005c40b012e 0x10200ac25700a2)) (q (w 0xc00483890002 0x5c0028014802f 0x18a001c0ab0006 0xa4040400580fa) (w 0x1c04e8074802b 0x13dc013803506f6 0x7340df83590026 0x128c25c84bb05c6))) (q (q (w 0x12ec04a80290006 0xc00484a30972 0xd1400484b90002 0x24c19d4001802a) (w 0x6d403540078042 0x1a009c35b010a 0x23a003c35b00ce 0x6c0d78059001e)) (q (w 0x1c043815702a6 0xd6c042807f0136 0x402740078026 0x6c00740018012) (w 0x21401f807b0042 0x60558000801f 0x4e00180090975 0x63407280390031))))) (q (q (q (w 0x8b401181f907b6 0x12c01d81f700a6 0xcc12e83a1076a 0x1e41f684b500c2) (w 0x123c0f184ab06e6 0x9200ac0290006 0x14d413d821d01c6 0xf5c0fb825b00ee)) (q (w 0x78c00a83b7078a 0x123c1b9800d0946 0x139420584b30022 0x32c03280c7009a) (w 0x241ff847708da 0x8c402f80130002 0x16400740038006 0xac1af8157035e))) (q (q (w 0x36042807f06b6 0x734003801f0009 0x17c001835b001a 0x2a001c0290026) (w 0x1e4008848f06e6 0x19423684ab09ca 0x11dc06383ff0196 0xc12480090002)) (w 0x1f401740038052 0x2423b800306b6 0x5580010026 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720930 : (runProg 5 (evenMask 217) (s2720930,get4 s2720930 0) p2720930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h58 h64 h80 h81 h92 h112 h116 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1894 101),(R Z3943 u20 20),(R (R u1 Z18 1) u5 5)⟩,⟨Z541,Z2259,Z4087,Z541⟩,⟨(R u85 Z1066 85),(R u37 (R u21 Z2716 21) 37),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1539,(R Z3260 u128 128),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1985 101),Z3985,(R u65 Z129 65)⟩,⟨(R u80 Z592 80),Z2361,Z4128,(R u80 Z592 80)⟩,⟨(R u85 Z1171 85),(R u120 Z2842 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1583,Z3432,Z1583,Z1583⟩⟩,⟨⟨Z336,(R u121 Z2096 121),(R Z4021 u20 20),Z336⟩,⟨(R u112 (R u80 Z813 80) 112),(R u112 Z2414 112),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u58 (R u57 Z2949 57) 58),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u80 Z1635 80),Z3708,(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩,⟨⟨Z492,(R (R Z2196 u41 41) u59 59),Z4048,Z492⟩,⟨Z936,(R u116 Z2579 116),Z936,Z936⟩,⟨Z1400,(R u121 Z3041 121),Z1400,Z1400⟩,⟨Z1765,Z3830,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u37 Z1906 37),Z3951,(R u65 Z25 65)⟩,⟨Z554,Z2263,Z4100,Z554⟩,⟨(R u85 Z1107 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1544,(R u64 Z3268 64),Z1544,Z1544⟩⟩,⟨⟨Z159,(R u101 Z1998 101),Z3995,Z159⟩,⟨(R Z665 u69 69),(R u112 Z2369 112),Z4143,(R Z665 u69 69)⟩,⟨(R u120 Z1217 120),(R u120 Z2889 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1587,Z3505,Z1587,Z1587⟩⟩,⟨⟨(R u65 Z434 65),Z2117,(R Z4026 u20 20),(R u65 Z434 65)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z2418 112),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R (R Z1364 u25 25) u59 59),(R u58 (R u57 Z2953 57) 58),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3722,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z501,Z2219,Z4055,Z501⟩,⟨Z967,(R u116 Z2626 116),Z967,Z967⟩,⟨Z1407,(R u121 Z3138 121),Z1407,Z1407⟩,⟨Z1799,(R Z3900 u20 20),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1934 101),Z3965,(R u65 Z69 65)⟩,⟨Z560,(R u112 Z2268 112),Z4112,Z560⟩,⟨(R u21 Z1142 21),(R u120 Z2793 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1550,Z3322,Z1550,Z1550⟩⟩,⟨⟨Z189,(R u112 Z2042 112),Z4006,Z189⟩,⟨Z724,Z2375,Z4148,Z724⟩,⟨(R u121 Z1265 121),(R u121 Z2937 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1595,Z3579,Z1595,Z1595⟩⟩,⟨⟨Z459,(R Z2167 u122 122),(R Z4032 u20 20),Z459⟩,⟨(R u21 (R u1 Z842 1) 21),Z2434,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1388 u92 92),(R u121 Z3026 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1724,Z3763,Z1724,Z1724⟩⟩,⟨⟨Z506,(R u112 Z2250 112),Z4068,Z506⟩,⟨(R Z985 u81 81),(R u120 (R u116 Z2684 116) 120),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u85 Z1481 85),(R (R Z3205 u122 122) u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1815,(R Z3922 u20 20),Z1815,Z1815⟩⟩⟩,⟨⟨⟨Z113,Z1957,Z3973,Z113⟩,⟨(R (R Z587 u16 16) u44 44),Z2348,Z4119,(R (R Z587 u16 16) u44 44)⟩,⟨(R u85 Z1166 85),Z2806,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1563,Z3339,Z1563,Z1563⟩⟩,⟨⟨Z305,(R u120 Z2053 120),(R Z4017 u20 20),Z305⟩,⟨Z776,(R u112 Z2409 112),Z4165,Z776⟩,⟨Z1288,(R u121 Z2944 121),Z1288,Z1288⟩,⟨Z1600,Z3658,Z1600,Z1600⟩⟩,⟨⟨Z472,(R (R (R Z2191 u41 41) u44 44) u59 59),Z4039,Z472⟩,⟨Z927,(R u112 (R u80 Z2474 80) 112),Z927,Z927⟩,⟨(R Z1392 u92 92),(R u121 Z3037 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1753,Z3789,Z1753,Z1753⟩⟩,⟨⟨Z518,(R u112 Z2254 112),Z4077,Z518⟩,⟨(R u116 Z1031 116),(R u120 (R u116 Z2691 116) 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1532,(R u64 Z3219 64),Z1532,Z1532⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3932,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1895 101),Z3944,(R u65 Z19 65)⟩,⟨Z542,(R u112 Z2260 112),Z4088,Z542⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 (R u85 Z2736 85) 101),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1541,(R Z3261 u128 128),Z1541,Z1541⟩⟩,⟨⟨Z139,(R u101 Z1987 101),Z3987,Z139⟩,⟨(R Z615 u92 92),(R u112 Z2366 112),Z4130,(R Z615 u92 92)⟩,⟨Z1180,Z2852,Z1180,Z1180⟩,⟨Z1584,Z3433,Z1584,Z1584⟩⟩,⟨⟨Z346,(R u121 Z2100 121),(R Z4022 u20 20),Z346⟩,⟨(R u112 (R u80 Z816 80) 112),(R u112 Z2415 112),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u58 (R u57 Z2950 57) 58),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u80 Z1646 80),Z3716,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨Z495,Z2215,Z4049,Z495⟩,⟨Z954,Z2594,Z954,Z954⟩,⟨Z1401,(R (R (R Z3101 u92 92) u122 122) u128 128),Z1401,Z1401⟩,⟨Z1773,Z3868,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1931,Z3958,(R u65 Z27 65)⟩,⟨Z557,Z2264,Z4102,Z557⟩,⟨(R u85 Z1109 85),Z2753,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1545,(R u64 Z3271 64),Z1545,Z1545⟩⟩,⟨⟨Z173,Z2009,Z3997,Z173⟩,⟨Z671,(R u112 Z2371 112),Z4145,Z671⟩,⟨(R u120 Z1221 120),(R u120 (R u116 Z2897 116) 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1588,Z3572,Z1588,Z1588⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2139 u41 41) u44 44),(R Z4027 u20 20),(R u65 Z437 65)⟩,⟨(R u112 (R u80 Z823 80) 112),Z2420,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R (R Z1365 u25 25) u59 59),(R u58 (R u57 Z2954 57) 58),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3724,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z503,Z2220,Z4057,Z503⟩,⟨Z970,(R u120 (R u116 Z2678 116) 120),Z970,Z970⟩,⟨Z1410,(R u121 Z3143 121),Z1410,Z1410⟩,⟨Z1800,Z3907,Z1800,Z1800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1936 101),Z3968,(R u65 Z70 65)⟩,⟨Z561,(R (R Z2299 u41 41) u61 61),Z4113,Z561⟩,⟨(R u85 Z1156 85),(R u120 Z2794 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1553,Z3325,Z1553,Z1553⟩⟩,⟨⟨Z262,(R u120 (R u112 Z2045 112) 120),Z4011,Z262⟩,⟨(R Z749 u16 16),Z2382,Z4151,(R Z749 u16 16)⟩,⟨(R u121 Z1268 121),(R u121 Z2938 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1596,Z3620,Z1596,Z1596⟩⟩,⟨⟨Z460,(R Z2168 u122 122),(R Z4033 u20 20),Z460⟩,⟨Z920,(R u112 (R u80 Z2465 80) 112),Z920,Z920⟩,⟨(R Z1389 u92 92),(R u121 Z3028 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1726,Z3776,Z1726,Z1726⟩⟩,⟨⟨Z507,Z2251,Z4069,Z507⟩,⟨Z1016,(R u120 (R u116 Z2685 116) 120),Z1016,Z1016⟩,⟨(R u85 Z1482 85),(R (R Z3206 u122 122) u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z1818,Z3927,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1958,Z3978,(R u65 Z116 65)⟩,⟨(R (R Z588 u16 16) u44 44),Z2349,Z4121,(R (R Z588 u16 16) u44 44)⟩,⟨(R u85 Z1168 85),(R Z2830 u56 56),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1572,Z3341,Z1572,Z1572⟩⟩,⟨⟨(R Z323 u5 5),(R u120 (R u112 Z2054 112) 120),(R Z4018 u20 20),(R Z323 u5 5)⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 Z2411 112),Z4166,(R u112 (R u80 Z807 80) 112)⟩,⟨Z1331,(R (R u121 Z2945 121) u122 122),Z1331,Z1331⟩,⟨Z1603,Z3663,Z1603,Z1603⟩⟩,⟨⟨Z475,(R (R (R Z2193 u41 41) u44 44) u59 59),Z4040,Z475⟩,⟨Z929,(R (R u112 Z2482 112) u128 128),Z929,Z929⟩,⟨Z1393,(R u121 Z3038 121),Z1393,Z1393⟩,⟨Z1755,Z3791,Z1755,Z1755⟩⟩,⟨⟨Z519,(R u112 Z2255 112),Z4078,Z519⟩,⟨(R Z1036 u92 92),(R u120 (R u116 Z2692 116) 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1533,Z3257,Z1533,Z1533⟩,⟨(R u101 Z1889 101),Z3935,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1898 101),Z3948,(R u65 Z21 65)⟩,⟨Z546,(R u112 Z2261 112),Z4097,Z546⟩,⟨(R u85 Z1103 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1542,(R Z3262 u128 128),Z1542,Z1542⟩⟩,⟨⟨Z150,(R u101 Z1988 101),Z3990,Z150⟩,⟨Z622,(R u112 Z2367 112),Z4131,Z622⟩,⟨Z1213,Z2858,Z1213,Z1213⟩,⟨Z1585,Z3437,Z1585,Z1585⟩⟩,⟨⟨Z353,(R u121 Z2102 121),(R Z4023 u20 20),Z353⟩,⟨(R u112 (R u80 Z818 80) 112),(R u112 Z2416 112),(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,⟨Z1341,(R u58 (R u57 Z2951 57) 58),Z1341,Z1341⟩,⟨(R (R Z1654 u92 92) u128 128),Z3718,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z499,Z2217,Z4052,Z499⟩,⟨Z956,(R (R (R Z2615 u49 49) u52 52) u59 59),Z956,Z956⟩,⟨Z1404,(R u121 Z3132 121),Z1404,Z1404⟩,⟨Z1774,Z3875,Z1774,Z1774⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1932 101),Z3961,(R u65 Z32 65)⟩,⟨Z558,Z2265,Z4103,Z558⟩,⟨(R u85 Z1111 85),Z2770,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1546,(R u64 Z3277 64),Z1546,Z1546⟩⟩,⟨⟨Z175,Z2018,Z4001,Z175⟩,⟨(R u80 Z700 80),Z2372,Z4146,(R u80 Z700 80)⟩,⟨(R u120 Z1223 120),(R (R u120 Z2909 120) u128 128),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1591,Z3574,Z1591,Z1591⟩⟩,⟨⟨(R u65 Z443 65),(R Z2164 u122 122),(R Z4029 u20 20),(R u65 Z443 65)⟩,⟨(R u80 Z824 80),Z2425,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R Z1366 u59 59),(R u58 (R u57 Z2955 57) 58),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3735,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z504,Z2221,Z4062,Z504⟩,⟨Z971,(R u120 (R u116 Z2680 116) 120),Z971,Z971⟩,⟨Z1413,(R u121 Z3144 121),Z1413,Z1413⟩,⟨Z1809,Z3915,Z1809,Z1809⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1937 101),Z3970,(R u65 Z71 65)⟩,⟨Z563,Z2325,Z4114,Z563⟩,⟨(R u85 Z1157 85),Z2796,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1559,Z3327,Z1559,Z1559⟩⟩,⟨⟨(R Z294 u69 69),(R u120 Z2047 120),Z4013,(R Z294 u69 69)⟩,⟨(R u80 Z752 80),Z2395,Z4156,(R u80 Z752 80)⟩,⟨(R u121 Z1271 121),(R u121 Z2940 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1597,Z3652,Z1597,Z1597⟩⟩,⟨⟨Z462,(R Z2169 u122 122),Z4035,Z462⟩,⟨Z923,(R u112 (R u80 Z2468 80) 112),Z923,Z923⟩,⟨(R Z1390 u92 92),(R u121 Z3029 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1728,Z3784,Z1728,Z1728⟩⟩,⟨⟨Z512,Z2252,Z4071,Z512⟩,⟨(R u116 Z1022 116),(R u120 (R u116 Z2686 116) 120),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1527,(R (R Z3207 u122 122) u128 128),Z1527,Z1527⟩,⟨(R (R Z1842 u44 44) u52 52),Z3929,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u37 Z1959 37),(R Z3981 u20 20),(R u65 Z118 65)⟩,⟨(R (R Z590 u16 16) u44 44),(R u112 Z2356 112),Z4123,(R (R Z590 u16 16) u44 44)⟩,⟨(R u85 Z1169 85),(R u120 Z2840 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1580,Z3347,Z1580,Z1580⟩⟩,⟨⟨Z332,(R u112 Z2055 112),(R Z4019 u20 20),Z332⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 Z2412 112),Z4167,(R u112 (R u80 Z810 80) 112)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u58 (R u57 Z2947 57) 58),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1605,Z3670,Z1605,Z1605⟩⟩,⟨⟨Z488,(R (R (R Z2194 u41 41) u44 44) u59 59),Z4042,Z488⟩,⟨(R Z932 u81 81),(R Z2537 u81 81),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1395,(R u121 Z3039 121),Z1395,Z1395⟩,⟨Z1758,Z3820,Z1758,Z1758⟩⟩,⟨⟨Z522,(R u112 Z2256 112),Z4082,Z522⟩,⟨(R u85 Z1060 85),(R u116 Z2693 116),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1536,(R Z3258 u128 128),Z1536,Z1536⟩,⟨(R u101 Z1890 101),Z3937,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 (R Z1904 u69 69) 101),Z3950,(R u65 Z23 65)⟩,⟨Z547,(R u112 Z2262 112),Z4098,Z547⟩,⟨(R u85 Z1104 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1543,(R u64 Z3265 64),Z1543,Z1543⟩⟩,⟨⟨Z156,(R u101 Z1996 101),Z3993,Z156⟩,⟨Z663,(R u112 Z2368 112),Z4132,Z663⟩,⟨(R u120 Z1215 120),(R u120 (R u116 Z2886 116) 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1586,Z3467,Z1586,Z1586⟩⟩,⟨⟨Z402,(R u121 Z2106 121),(R Z4024 u20 20),Z402⟩,⟨(R u112 (R u80 Z819 80) 112),(R u112 Z2417 112),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R (R Z1363 u25 25) u59 59),(R u58 (R u57 Z2952 57) 58),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3721,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z500,Z2218,Z4054,Z500⟩,⟨(R Z957 u20 20),(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1406,(R u121 Z3137 121),Z1406,Z1406⟩,⟨Z1796,Z3881,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u101 Z1933 101),(R Z3963 u20 20),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z559,(R u112 Z2266 112),Z4111,Z559⟩,⟨Z1129,(R u120 Z2790 120),Z1129,Z1129⟩,⟨Z1547,Z3321,Z1547,Z1547⟩⟩,⟨⟨Z181,Z2024,Z4003,Z181⟩,⟨(R u80 Z709 80),Z2374,Z4147,(R u80 Z709 80)⟩,⟨(R u120 Z1226 120),(R u121 Z2935 121),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1592,Z3578,Z1592,Z1592⟩⟩,⟨⟨(R u65 Z449 65),(R Z2166 u122 122),(R Z4031 u20 20),(R u65 Z449 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2427,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1384,(R u58 (R u57 Z2956 57) 58),Z1384,Z1384⟩,⟨Z1712,Z3756,Z1712,Z1712⟩⟩,⟨⟨Z505,Z2222,Z4066,Z505⟩,⟨Z980,(R u116 Z2682 116),Z980,Z980⟩,⟨(R u85 Z1475 85),Z3204,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1814,Z3920,Z1814,Z1814⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u101 Z1938 101),Z3971,(R u1 Z100 1)⟩,⟨Z565,Z2339,Z4116,Z565⟩,⟨(R u85 Z1159 85),Z2797,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1560,Z3328,Z1560,Z1560⟩⟩,⟨⟨(R Z298 u69 69),(R u120 (R u112 Z2051 112) 120),Z4015,(R Z298 u69 69)⟩,⟨(R u80 Z753 80),Z2401,Z4157,(R u80 Z753 80)⟩,⟨(R u121 Z1277 121),(R u121 Z2941 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1599,Z3653,Z1599,Z1599⟩⟩,⟨⟨Z471,Z2170,Z4037,Z471⟩,⟨Z924,(R u112 (R u80 Z2470 80) 112),Z924,Z924⟩,⟨(R Z1391 u92 92),(R u121 Z3036 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1749,Z3786,Z1749,Z1749⟩⟩,⟨⟨Z516,Z2253,Z4076,Z516⟩,⟨(R u116 Z1028 116),(R u120 (R u116 Z2690 116) 120),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1530,(R (R Z3210 u122 122) u128 128),Z1530,Z1530⟩,⟨(R (R Z1843 u44 44) u52 52),Z3930,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u37 Z1961 37),Z3983,(R u65 Z128 65)⟩,⟨(R (R Z591 u16 16) u44 44),(R u112 Z2358 112),Z4125,(R (R Z591 u16 16) u44 44)⟩,⟨(R u85 Z1170 85),(R u120 Z2841 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1582,Z3388,Z1582,Z1582⟩⟩,⟨⟨Z333,(R u121 Z2093 121),(R Z4020 u20 20),Z333⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z2413 112),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u58 (R u57 Z2948 57) 58),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1606,Z3672,Z1606,Z1606⟩⟩,⟨⟨Z489,(R (R Z2195 u44 44) u59 59),Z4047,Z489⟩,⟨(R Z934 u81 81),(R (R Z2564 u49 49) u52 52),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1397,(R u121 Z3040 121),Z1397,Z1397⟩,⟨Z1761,Z3821,Z1761,Z1761⟩⟩,⟨⟨Z531,Z2257,Z4084,Z531⟩,⟨(R u85 Z1062 85),(R u116 Z2697 116),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1537,(R Z3259 u128 128),Z1537,Z1537⟩,⟨(R u101 Z1891 101),Z3941,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720930 ok2720930)
