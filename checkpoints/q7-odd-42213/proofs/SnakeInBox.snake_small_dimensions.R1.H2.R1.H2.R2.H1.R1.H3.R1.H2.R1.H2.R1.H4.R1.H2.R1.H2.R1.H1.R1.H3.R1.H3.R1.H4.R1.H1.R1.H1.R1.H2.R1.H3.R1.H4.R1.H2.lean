import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2742718 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723839311925) (lf 66528037642281) (lf 12080930868)) (node (lf 14161240211) (lf 13893165191) (lf 141303419314353) (lf 136351656640566)) (node (lf 35736342749213) (lf 16175079633) (lf 9408965512754617893054) (lf 138554572243056)) (node (lf 15906250925) (lf 140202833862875) (lf 3473761) (lf 15906250925))) (node (node (lf 11074117765) (lf 35738356211759) (lf 893035) (lf 1925155)) (node (lf 47832446984211) (lf 127556637982856) (lf 1728691) (lf 15033172035)) (node (lf 15100813457) (lf 14765555860) (lf 141303419248833) (lf 15100813457)) (node (lf 62125695688745) (lf 9371954918371161129118) (lf 3359103) (lf 62125695688745))) (node (node (lf 1122313) (lf 7084410014100092207262) (lf 139104127590573) (lf 123156577386536)) (node (lf 7896026205551422750854) (lf 14832738501) (lf 16577650871) (lf 125358687682646)) (node (lf 125905424130181) (lf 16846135515) (lf 3490079) (lf 125905424130181)) (node (lf 846776247694688404) (lf 1876069) (lf 138548129792016) (lf 846776247694688404))) (node (node (lf 918828892453732493) (lf 1728707) (lf 140203773452495) (lf 126455917625396)) (node (lf 1286173) (lf 16040845519) (lf 1153060609606910172) (lf 15772450916)) (node (lf 1384489) (lf 15101304989) (lf 3506487) (lf 1384489)) (node (lf 2039989) (lf 127008828350631) (lf 92369580261406) (lf 2039989)))) (node (node (node (lf 1597573) (lf 106115557187765) (lf 136905372803303) (lf 12886237248)) (node (lf 12147925139) (lf 127008023109831) (lf 9445818464107209818288) (lf 13087801408)) (node (lf 53328528777233) (lf 8855446076609906966672) (lf 141304359002305) (lf 139654889193596)) (node (lf 15906349229) (lf 123710025162911) (lf 3359079) (lf 15906349229))) (node (node (lf 13221798021) (lf 69823350956063) (lf 1925347) (lf 16643981347)) (node (lf 12282159251) (lf 1695949) (lf 991285) (lf 15435874371)) (node (lf 303139) (lf 5839052823) (lf 9482761497348356702400) (lf 303139)) (node (lf 62126769446953) (lf 6510223393) (lf 3506559) (lf 62126769446953))) (node (node (lf 9731907719) (lf 1581121) (lf 9298226494919463764140) (lf 15771959336)) (node (lf 1319061) (lf 14832738445) (lf 17249018089) (lf 136353804124246)) (node (lf 6641602578041397330052) (lf 16846119067) (lf 3408169) (lf 6641602578041397330052)) (node (lf 170427993604118) (lf 130307497435301) (lf 92369446043676) (lf 170427993604118))) (node (node (lf 87420906365063) (lf 1876165) (lf 9372026984762365821102) (lf 136351522422836)) (node (lf 6936696433977169445004) (lf 1712209) (lf 1153060608667254972) (lf 139653278580836)) (node (lf 10920940892388331929608) (lf 16980353229) (lf 3440961) (lf 10920940892388331929608)) (node (lf 1116998272919437480) (lf 8781695141208057757862) (lf 10603749406) (lf 1116998272919437480)))) (node (node (node (lf 1335443) (lf 139101174472877) (lf 16175145189) (lf 14362001443)) (node (lf 10537312389) (lf 8486466157489704943750) (lf 2023651) (lf 126456722931776)) (node (lf 123705863954589) (lf 14698602707) (lf 141304358904033) (lf 123705863954589)) (node (lf 12819226791) (lf 140202699612375) (lf 3375473) (lf 12819226791))) (node (node (lf 11208302727) (lf 140200686117051) (lf 62129722662989) (lf 17046683683)) (node (lf 14429708439) (lf 1794255) (lf 17114800375) (lf 16107724912)) (node (lf 1466531) (lf 999917328870719638) (lf 3252619) (lf 1466531)) (node (lf 12282405043) (lf 1153045214564942032) (lf 10939924496) (lf 12282405043))) (node (node (lf 1122437) (lf 1441187619047604256) (lf 69826572574799) (lf 139649252048936)) (node (lf 32437673631771) (lf 6376005711) (lf 16980598971) (lf 126458870415456)) (node (lf 1368103) (lf 53332555702301) (lf 3244331) (lf 1368103)) (node (lf 16711606453) (lf 1062975421309026468) (lf 123155772080156) (lf 16711606453))) (node (node (lf 7674566190327676371080) (lf 13758931077) (lf 13577312605488510795824) (lf 12214362166)) (node (lf 86441664369572614550798358) (lf 14027448465) (lf 210015244501054) (lf 139653412798566)) (node (lf 1433773) (lf 1826911) (lf 3547567) (lf 1433773)) (node (lf 12550824091) (lf 1908841) (lf 125354929586206) (lf 12550824091)))) (node (node (node (lf 2483101701) (lf 9298023808194401697964) (lf 16712081641) (lf 15301640227)) (node (lf 10537312389) (lf 15638077639) (lf 2056403) (lf 138551351017536)) (node (lf 10805813393) (lf 14765670596) (lf 141304224686305) (lf 10805813393)) (node (lf 16040452239) (lf 122609976598687) (lf 3252619) (lf 16040452239))) (node (node (lf 11208417415) (lf 140200551866527) (lf 132507057823949) (lf 105564391079976)) (node (lf 100615985488019) (lf 7315529805) (lf 17114783975) (lf 16913031292)) (node (lf 29139809902597) (lf 9076798001593970114710) (lf 3383707) (lf 29139809902597)) (node (lf 1387141674136010772) (lf 1153045214564843680) (lf 13087408144) (lf 1387141674136010772))) (node (node (lf 24740957921293) (lf 1597507) (lf 132507192058031) (lf 13087703092)) (node (lf 981871590655615122) (lf 14027448463) (lf 141304224768221) (lf 136354475212896)) (node (lf 56628540203047) (lf 16980353243) (lf 3473717) (lf 56628540203047)) (node (lf 1581237) (lf 1612349146718330918) (lf 138548935098396) (lf 1581237))) (node (node (lf 10134659219) (lf 56630687948871) (lf 132507192074449) (lf 125356540198966)) (node (lf 8191210140627843072142) (lf 16174948557) (lf 9445881521099734106302) (lf 16644923512)) (node (lf 1532079) (lf 69825498701855) (lf 3539287) (lf 1532079)) (node (lf 35738222026781) (lf 62129454243881) (lf 139648580960286) (lf 35738222026781))))) (node (node (node (node (lf 1106053) (lf 35738221912093) (lf 132506789404901) (lf 12214255651)) (node (lf 7748434236364146507923) (lf 15503909063) (lf 9445818464107210014928) (lf 138550679928886)) (node (lf 35736342749201) (lf 15101206673) (lf 141304359002361) (lf 139654083887216)) (node (lf 12684992677) (lf 123710025195679) (lf 3490145) (lf 12684992677))) (node (node (lf 13221601413) (lf 35738356211743) (lf 909419) (lf 1925283)) (node (lf 47832447049751) (lf 127557309087880) (lf 1126035161941164210) (lf 15033983072)) (node (lf 15101075617) (lf 1761367) (lf 9482770506747171700928) (lf 15101075617)) (node (lf 62126769446959) (lf 9371954918370892693662) (lf 3383707) (lf 62126769446959))) (node (node (lf 22541129293831) (lf 9371810785588751548590) (lf 130307497500845) (lf 125355600674856)) (node (lf 1237141) (lf 15906480325) (lf 2039929) (lf 126458199326806)) (node (lf 125906229502117) (lf 14832853147) (lf 3522847) (lf 125906229502117)) (node (lf 1499191) (lf 128108474425541) (lf 86871887822876) (lf 1499191))) (node (node (lf 918828892453707908) (lf 1859779) (lf 131407143362735) (lf 12080472116)) (node (lf 85837127663781805736280084) (lf 14966972559) (lf 1153060609606910140) (lf 131956697071716)) (node (lf 10920688686960707141640) (lf 139103322218701) (lf 3522871) (lf 10920688686960707141640)) (node (lf 1581225) (lf 131407143297191) (lf 98966650126366) (lf 1581225)))) (node (node (node (lf 1204359) (lf 139100906021045) (lf 16175145191) (lf 1597475)) (node (lf 1220755) (lf 118211393151111) (lf 9445818464106941382832) (lf 117660629778496)) (node (lf 53330676293661) (lf 1761491) (lf 141304358969585) (lf 53330676293661)) (node (lf 15906218125) (lf 140202833862863) (lf 3424615) (lf 15906218125))) (node (node (lf 7231862348606289805445) (lf 69823216705591) (lf 2056427) (lf 16644333688)) (node (lf 14429642899) (lf 1679555) (lf 1024101) (lf 15436636262)) (node (lf 319523) (lf 52232641372183) (lf 3162371) (lf 319523)) (node (lf 62125695639569) (lf 12986944728738600452128) (lf 3539327) (lf 62125695639569))) (node (node (lf 1122439) (lf 11806208975238779502624) (lf 1957999) (lf 131952670539816)) (node (lf 1220745) (lf 15906480269) (lf 140754200477928) (lf 138552827412566)) (node (lf 8412526040113757855906) (lf 9224371956933029675162) (lf 3424553) (lf 8412526040113757855906)) (node (lf 1396149973036613654) (lf 1062977070778040516) (lf 98966515908636) (lf 1396149973036613654))) (node (node (lf 113809185431687) (lf 1613957) (lf 9372022478413690945710) (lf 138550545711156)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 2089087) (lf 15772467302)) (node (lf 10920940892388331913224) (lf 14832738461) (lf 3473729) (lf 10920940892388331913224)) (node (lf 12819341499) (lf 9076843046387410583718) (lf 13087522846) (lf 12819341499)))) (node (node (node (lf 1597587) (lf 139100905971885) (lf 16712016101) (lf 14362632278)) (node (lf 1286293) (lf 14027382981) (lf 2023635) (lf 15772155968)) (node (lf 10805829777) (lf 14430134419) (lf 141304224751857) (lf 10805829777)) (node (lf 11745419407) (lf 122610245099679) (lf 3457393) (lf 11745419407))) (node (node (lf 13355786375) (lf 140200686117039) (lf 62129722662957) (lf 17046986878)) (node (lf 12282159239) (lf 1925327) (lf 16712130791) (lf 16643981379)) (node (lf 1859747) (lf 1108007568553951382) (lf 3293443) (lf 1859747)) (node (lf 12148170899) (lf 1013431976714698912) (lf 92368640737296) (lf 12148170899))) (node (node (lf 1187977) (lf 1441187618913386528) (lf 69826572574767) (lf 100067638165556)) (node (lf 50029859676187) (lf 14027448519) (lf 17114816699) (lf 15033262176)) (node (lf 30239724216359) (lf 68725987057693) (lf 3309867) (lf 30239724216359)) (node (lf 1581239) (lf 1062977070777794724) (lf 125354795368476) (lf 1581239))) (node (node (lf 7674638247921714299016) (lf 125907840311429) (lf 13577312605488242360368) (lf 13087719478)) (node (lf 86441664369572614550765582) (lf 132506252353743) (lf 1720444884026638398) (lf 16107044971)) (node (lf 1532077) (lf 69825498701915) (lf 3293515) (lf 1532077)) (node (lf 16845856923) (lf 62129454243941) (lf 126454441230366) (lf 16845856923)))) (node (node (node (lf 10000343173) (lf 9298023808194401632412) (lf 16175145129) (lf 15302156388)) (node (lf 12147990677) (lf 15638077637) (lf 2056371) (lf 139650862661696)) (node (lf 15100813469) (lf 14765670548) (lf 141304224555201) (lf 15100813469)) (node (lf 8781505959783715618958) (lf 140202699579551) (lf 3449251) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 140200551833775) (lf 139104396091597) (lf 11274838056)) (node (lf 118208171532435) (lf 14027432133) (lf 17114783959) (lf 17046683715)) (node (lf 55528894308389) (lf 8120967255) (lf 3178761) (lf 55528894308389)) (node (lf 12685058213) (lf 1153045214430625952) (lf 117657408552976) (lf 12685058213))) (node (node (lf 42333143965709) (lf 581699) (lf 140203907735759) (lf 117659824472116)) (node (lf 981886983952629915) (lf 14966972615) (lf 141304224653533) (lf 138553498501216)) (node (lf 127005338427527) (lf 14832853149) (lf 3359031) (lf 127005338427527)) (node (lf 16711688373) (lf 1612345848116068390) (lf 139648446742556) (lf 16711688373))) (node (node (lf 10403094675) (lf 56630687883271) (lf 141303419363537) (lf 126456051843126)) (node (lf 8191210140077751713934) (lf 14027432081) (lf 9445881521099733975230) (lf 16913358972)) (node (lf 1925295) (lf 69825364451415) (lf 3227993) (lf 1925295)) (node (lf 68723839311931) (lf 66527500754985) (lf 11274616867) (lf 68723839311931))))) (node (node (node (node (lf 1204357) (lf 68723839311917) (lf 136904835916005) (lf 12215148598)) (node (lf 1220629) (lf 14430036103) (lf 9445818464107210014896) (lf 139650191573046)) (node (lf 53330676293663) (lf 16174948497) (lf 141304359002353) (lf 138555109113976)) (node (lf 11611185293) (lf 123710025162959) (lf 3514795) (lf 11611185293))) (node (node (lf 11074183301) (lf 69823350956087) (lf 1941739) (lf 16107044899)) (node (lf 47832446984199) (lf 127557309071496) (lf 1024121) (lf 15301640259)) (node (lf 8265006124671624773776) (lf 6376054855) (lf 9482770506746634698944) (lf 8265006124671624773776)) (node (lf 62126769446957) (lf 9371950412022486253726) (lf 3441023) (lf 62126769446957))) (node (node (lf 1188959098322862084) (lf 9371810785588751548574) (lf 8855504637150434525356) (lf 126455112319016)) (node (lf 1319063) (lf 13758931085) (lf 17249018103) (lf 15772336214)) (node (lf 125905692565637) (lf 14967070875) (lf 3227941) (lf 125905692565637)) (node (lf 170428463505446) (lf 130307766132933) (lf 10469269532) (lf 170428463505446))) (node (node (lf 1171471) (lf 1679557) (lf 140203773255855) (lf 15772057652)) (node (lf 85837127663781805736230924) (lf 16040714383) (lf 1153060609606779068) (lf 136354743648356)) (node (lf 10920940892388331929636) (lf 123709890863261) (lf 3375425) (lf 10920940892388331929636)) (node (lf 2040001) (lf 9076870068535266394310) (lf 100066161770526) (lf 2040001)))) (node (node (node (lf 1335431) (lf 106115557138605) (lf 16712016103) (lf 1335363)) (node (lf 10537312403) (lf 127007486173319) (lf 9445818463007429755056) (lf 123158187999296)) (node (lf 53330676293649) (lf 1794259) (lf 141304358969569) (lf 53330676293649)) (node (lf 11879702695) (lf 123710025097375) (lf 3457383) (lf 11879702695))) (node (node (lf 9597689991) (lf 69823216672815) (lf 1941613) (lf 16912449571)) (node (lf 10671546503) (lf 1794253) (lf 1024053) (lf 1925187)) (node (lf 1351843) (lf 1540282755446259734) (lf 3187075) (lf 1351843)) (node (lf 62126769446929) (lf 123710025212113) (lf 85771570872336) (lf 62126769446929))) (node (node (lf 9731907717) (lf 1441187619047702576) (lf 69826572574823) (lf 136350717116456)) (node (lf 87970997764232) (lf 8707854109071898083468) (lf 17114833147) (lf 139652339056726)) (node (lf 8412490009117514285188) (lf 1810525) (lf 3457321) (lf 8412490009117514285188)) (node (lf 9076653868811560468630) (lf 1062977070778040484) (lf 10469531676) (lf 9076653868811560468630))) (node (node (lf 113810124972175) (lf 15369543813) (lf 1974385) (lf 139650057355316)) (node (lf 8117414157133615939732) (lf 15101206735) (lf 210015244632158) (lf 136354877866086)) (node (lf 11342749833) (lf 16980353181) (lf 3506497) (lf 11342749833)) (node (lf 12685107355) (lf 9076870068535266164902) (lf 117658348077086) (lf 12685107355)))) (node (node (node (lf 873787397950718084) (lf 139100905971869) (lf 136904835899561) (lf 15033172003)) (node (lf 1220741) (lf 15637995717) (lf 2023603) (lf 131954281152576)) (node (lf 15100813471) (lf 14832787605) (lf 141304224751841) (lf 15100813471)) (node (lf 16040452263) (lf 140202699612319) (lf 3482023) (lf 16040452263))) (node (node (lf 10134610055) (lf 140200686117023) (lf 68727060930605) (lf 98967321215016)) (node (lf 14429642887) (lf 1794243) (lf 16712130775) (lf 16644595832)) (node (lf 1351717) (lf 1108003719927611542) (lf 3449251) (lf 1351717)) (node (lf 6863008549520194945170) (lf 1153045214564941984) (lf 98965710602256) (lf 6863008549520194945170))) (node (node (lf 11342585993) (lf 12953575613) (lf 140203907735783) (lf 105565196386356)) (node (lf 87421711769747) (lf 14966989007) (lf 2072701) (lf 15772418144)) (node (lf 30239321546759) (lf 15101305051) (lf 3375413) (lf 30239321546759)) (node (lf 16711688375) (lf 1892455) (lf 126454307012636) (lf 16711688375))) (node (node (lf 7674638256168252850312) (lf 15369543813) (lf 13577312604388730732592) (lf 117659958689846)) (node (lf 105014166282395) (lf 123709085573265) (lf 141304358887647) (lf 16108052592)) (node (lf 1925293) (lf 69825498701911) (lf 3424599) (lf 1925293)) (node (lf 1548349) (lf 57731273498665) (lf 136350046027806) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 16712016041) (lf 15435874339)) (node (lf 12147925125) (lf 127557309087940) (lf 1859795) (lf 14362001475)) (node (lf 123708011454621) (lf 14094467220) (lf 141303956250849) (lf 123708011454621)) (node (lf 1450033) (lf 140202699514015) (lf 3391869) (lf 1450033))) (node (node (lf 13356032135) (lf 140200551833759) (lf 139104396091565) (lf 13087604776)) (node (lf 100615985488007) (lf 14832771277) (lf 17114783927) (lf 17047249022)) (node (lf 88255274378863047984037892) (lf 23086432342) (lf 3293455) (lf 88255274378863047984037892)) (node (lf 12685058197) (lf 15504023779) (lf 131951059927056) (lf 12685058197))) (node (node (lf 112710479093893) (lf 1614019) (lf 140203907735727) (lf 123157382692916)) (node (lf 981886983818403986) (lf 16040714439) (lf 141304224522429) (lf 139653010145376)) (node (lf 6715398561535624495238) (lf 15101305037) (lf 3424567) (lf 6715398561535624495238)) (node (lf 1482921) (lf 13208364209916567142438) (lf 10603487262) (lf 1482921))) (node (node (lf 10403111059) (lf 14430101703) (lf 132507057856689) (lf 15772074038)) (node (lf 1318945) (lf 132506252353741) (lf 9445881521099197104318) (lf 17047576702)) (node (lf 1053944579064430754) (lf 69825364418591) (lf 3318163) (lf 1053944579064430754)) (node (lf 35738221977645) (lf 62129454227497) (lf 11275624488) (lf 35738221977645))))) (node (node (node (node (lf 1335429) (lf 68723839311901) (lf 15638257893) (lf 12885426211)) (node (lf 10537312403) (lf 15503777927) (lf 8892402629997261095088) (lf 12885450816)) (node (lf 35736342732817) (lf 132506252353681) (lf 141304359002337) (lf 139654620758136)) (node (lf 15906218149) (lf 140202833862871) (lf 3539297) (lf 15906218149))) (node (node (lf 13221666949) (lf 69823350956079) (lf 1958123) (lf 16107462768)) (node (lf 10671546515) (lf 12175328519692063703106) (lf 991333) (lf 15302418532)) (node (lf 1335331) (lf 6376054807) (lf 9482770504547611443392) (lf 1335331)) (node (lf 35737416572945) (lf 1843297) (lf 3473791) (lf 35737416572945))) (node (node (lf 9731907719) (lf 9371810785588483047582) (lf 9298240007368015970476) (lf 11275165736)) (node (lf 1237129) (lf 15906611405) (lf 16712130793) (lf 131955757547606)) (node (lf 125906229436549) (lf 14698569883) (lf 3375401) (lf 125906229436549)) (node (lf 170428463505430) (lf 130307766132901) (lf 10940022812) (lf 170428463505430))) (node (node (lf 9961593105863934074886) (lf 15369609413) (lf 8855513644349823500462) (lf 131953475846196)) (node (lf 121506840682651) (lf 8781650092566125265038) (lf 1139548160517701820) (lf 138553766936676)) (node (lf 10920940888539839889416) (lf 139103322218653) (lf 3408193) (lf 10920940888539839889416)) (node (lf 2039977) (lf 9076870068535266394278) (lf 105563719991326) (lf 2039977)))) (node (node (node (lf 1597575) (lf 139101174472885) (lf 136905372803301) (lf 1597603)) (node (lf 12147925139) (lf 127008023044231) (lf 2056439) (lf 125357211287616)) (node (lf 10805829789) (lf 1728659) (lf 141304358969537) (lf 10805829789)) (node (lf 11879702671) (lf 140202833862815) (lf 3539303) (lf 11879702671))) (node (node (lf 10134560903) (lf 69823216672799) (lf 68727060930661) (lf 16912769148)) (node (lf 12282224791) (lf 1695939) (lf 827445) (lf 16107044931)) (node (lf 1368227) (lf 1108007568553951430) (lf 3227907) (lf 1368227)) (node (lf 7084346957107568115856) (lf 123710025113761) (lf 9663963152) (lf 7084346957107568115856))) (node (node (lf 9731907717) (lf 1441187619047702560) (lf 62129856897071) (lf 138549740404776)) (node (lf 1269787) (lf 1695823) (lf 16980599003) (lf 125359358771296)) (node (lf 8412526037914533249156) (lf 53332555816989) (lf 3522857) (lf 8412526037914533249156)) (node (lf 1499317) (lf 1044961022799544484) (lf 13087506460) (lf 1499317))) (node (node (lf 113810124955783) (lf 15369609413) (lf 13577312605488510992432) (lf 105565330604086)) (node (lf 8117414157133615890572) (lf 16174948559) (lf 210015244632126) (lf 138553901154406)) (node (lf 10994736881380318609442) (lf 9298167940976811278492) (lf 3522881) (lf 10994736881380318609442)) (node (lf 12819325083) (lf 9076870067985174806694) (lf 123155906297886) (lf 12819325083)))) (node (node (node (lf 1089541) (lf 7084401006900703232156) (lf 15638241449) (lf 15033720928)) (node (lf 1482901) (lf 13356277897) (lf 2056419) (lf 136352327729216)) (node (lf 123708011454623) (lf 14832672917) (lf 141304224751809) (lf 123708011454623)) (node (lf 16040583343) (lf 140202699579599) (lf 3539313) (lf 16040583343))) (node (node (lf 13355835527) (lf 140200551866551) (lf 139104396091621) (lf 100066832859176)) (node (lf 14429905047) (lf 1053962173398220994) (lf 16712130743) (lf 16912449603)) (node (lf 29140078370853) (lf 1108007568553853078) (lf 3547567) (lf 29140078370853)) (node (lf 1482805) (lf 9445746397716005126304) (lf 105562780467216) (lf 1482805))) (node (node (lf 1384585) (lf 17248559265) (lf 132507192058063) (lf 12080144436)) (node (lf 837756402579759250) (lf 16040730831) (lf 1711436585126035516) (lf 131956428636256)) (node (lf 56628540153895) (lf 139103322218715) (lf 3391797) (lf 56628540153895)) (node (lf 2039991) (lf 1612349146718330950) (lf 136349911810076) (lf 2039991))) (node (node (lf 7674638256168252833928) (lf 1630279) (lf 132507192107241) (lf 123157516910646)) (node (lf 8191075032088930599054) (lf 15101206733) (lf 9445881521099734106334) (lf 16643981419)) (node (lf 1433763) (lf 53332690001951) (lf 3490135) (lf 1433763)) (node (lf 35738222026805) (lf 66528037642343) (lf 138549069316126) (lf 35738222026805)))) (node (node (node (lf 13221568645) (lf 35738356244535) (lf 9150666052579048063144) (lf 15436374118)) (node (lf 1237015) (lf 114362498449544) (lf 1859763) (lf 14362894422)) (node (lf 12953329809) (lf 120960373522580) (lf 141303956119745) (lf 12953329809)) (node (lf 35737416622121) (lf 9371954918371161194654) (lf 3416479) (lf 35737416622121))) (node (node (lf 7305658333200028598407) (lf 140200551768223) (lf 139104127590605) (lf 117659019165736)) (node (lf 118208171532423) (lf 15906513101) (lf 16577781975) (lf 123159664394326)) (node (lf 125905692598437) (lf 14967087323) (lf 3522845) (lf 125905692598437)) (node (lf 12148056213) (lf 8634112179769926238370) (lf 136349106503696) (lf 12148056213))) (node (node (lf 918828891648401540) (lf 1630403) (lf 132507191861423) (lf 125356405981236)) (node (lf 981886983952621714) (lf 13893165199) (lf 139104127525053) (lf 126459138850916)) (node (lf 8486322024707362447522) (lf 16980386013) (lf 3473719) (lf 8486322024707362447522)) (node (lf 16711590057) (lf 128108608413863) (lf 10940039198) (lf 16711590057))) (node (node (lf 12013756563) (lf 15503843527) (lf 141303419347153) (lf 131953610063926)) (node (lf 18144022470673) (lf 123709085556881) (lf 9445881518900173848766) (lf 136355548954736)) (node (lf 11879686309) (lf 123710025195735) (lf 3375457) (lf 11879686309)) (node (lf 35738221977629) (lf 66527500738601) (lf 12080021539) (lf 35738221977629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e0808223049d 0x7fc273836d0bad 0x8bc278470d83ea 0x60c0c280e88e1f) (w 0x8c4119817c8e23 0x12c02880148463 0x12ec1cb832e8467 0x1c562d1855a8e27)) (q (w 0x1672387c3790e1d 0x1134277459d8b3e 0x18c03580728e2f 0x126427b406b856e) (w 0x169427847198926 0x5229ac5750a6a 0xc6418d8027011a 0x1c6e24c831a8aeb))) (q (q (w 0x28c0e3471d89c2 0x1c8626684e08e3f 0x2c4391c4bb0665 0x1c9e2d185a08e4b) (w 0x1ca605380ad0029 0xcc61988493066d 0xc7219bc38504fa 0x1cb604e872b84d6)) (q (w 0x1cbe34b81e70c71 0x1cc628b85150d19 0x1cc436d851f0d31 0x1cce04b831a8e63) (w 0x1a6239ac1e50e5d 0x1a6a287c50f0a06 0x1cde28787090a2e 0x1cbc39a81e30c99)))) (q (q (q (w 0x1cbe18083b083c7 0x193239ac4cd09c9 0x132a39cc1dd03c2 0xa1401f473b8a06) (w 0x1c1c28486968e7b 0xf2a39fc7370e0a 0x1d0e1348741886e 0x160a3a2c4170795)) (q (w 0xa0c19a45838b0a 0x1d261c483328e8f 0x19a23a5c2650631 0x1ce639c863503ce) (w 0xcc23a6c4cd09c5 0x894278474f850a 0x1d4e2d185648ea3 0x172a3aac7150ac9))) (q (q (w 0x9941904757812e 0x1d6e2ad81c48eb3 0xf2a3aec3010775 0x12d4366475f89b6) (w 0x25c31a47618962 0x16242d185908ec7 0x1d9e04b86688ecb 0x19b23b4c43709d1)) (q (w 0x15f42b9476b812e 0xa9e0b782a70aa6 0x3322b9c08f0029 0xc2c18d476d8126) (w 0x1dc610a84e48edf 0x332392c39b0e49 0x24c3ab4773821e 0x1dd61b6831a8eaf))))) (q (q (q (q (w 0x1dde1ad836b056d 0x1de615082bb0545 0x522abc59f0aad 0xcd22cfc62b0d6a) (w 0x8dc0be46b5850a 0x16863a985a0846f 0x1d4e08d810f0bdd 0x1dee08a835f0769)) (q (w 0xd2a3bec5a30b11 0x154c0b7477f899e 0x4541c783b88aa7 0xcfc16082b68f03) (w 0xb061dc83bb05b6 0x1e0e29c858907ad 0x2ac2ef85eb0029 0x17b22efc0b1016a))) (q (q (w 0x177c309869f0e52 0x17ae3aa824e8bbf 0x15ca2bac7770ae9 0x740e04573813a) (w 0xda415e821b054a 0xadc00a82650642 0x86e250830d061e 0xadc0d983410945)) (q (w 0xc6c1358265002a 0x86e2b9821b063a 0xadc2b9c36b0eb1 0xaf419045ed861a) (w 0xadc1198265054a 0x1492119c30d061e 0xd042808449090e 0xa4c15b833f06b2)))) (q (q (q (w 0xc7418d826504d2 0x52119c25f0466 0x97c11980950116 0x121e02980cc8467) (w 0xc72394c1090755 0xc2c199477784ea 0x75c0f086528f0b 0x1e2611281c48f0f)) (q (w 0x17ae11285eb0389 0x1e2e2a5859b0ad1 0x158c19685370af1 0x4bc13f82328f1b) (w 0x6341f183df007a 0x5740b8817b0322 0xe9c0f281d703ce 0x12cc265803d025e))) (q (q (w 0x9a41e7423387be 0x15d404d85ec87c7 0x5740b881790436 0x4bc0ed81df03a2) (w 0x414114825083a3 0x15d626684f68437 0x15762d2859b0ab9 0x111a2f6c4f1038a)) (q (w 0x1e3e1e583cf030e 0x152a3c8c21302f9 0x82c3c8454b8b36 0x1e4613a878e8417) (w 0x90a3c9c43f0795 0x90e07c80f703de 0xa922bbc5850aed 0x4ec0b24795809e)))))) (q (q (q (q (q (w 0x8bc2f6479787fa 0x604241479986f2 0x60624184490916 0x2269c4d302f9) (w 0x1d6a297c5310a5e 0x14dc2a745318a72 0x14de29b85628a73 0x14020b7c55102dd)) (q (w 0x5f22a7c1c5043a 0x16542c942098412 0x1ba22b1c5810aa3 0x1c022c9c6e70a06) (w 0x1c0a3adc5030a16 0x1e6e3ad87090a26 0x6d23cbc1a90f2d 0x14ac000407f80fe))) (q (q (w 0x16542a641b58a5a 0x134e21584d28a57 0x13e2296c2230395 0x9fc0e8454d899a) (w 0xf7c01e84b304be 0x9d41e741d187c2 0x8f611e850087c3 0x194206ac0d501d9)) (q (w 0x1c2076c63f06ea 0x168c2a34071809a 0x122a2adc55b0f3b 0x69c2e0448b8a26) (w 0x1e860f3864e8f3f 0x8623d1c2230389 0x69c129421983da 0x82610682088f4b)))) (q (q (q (w 0x83612887550395 0xf7e25983df0995 0x1c223d3c4b30995 0x1b7428a87a9895a) (w 0x7423d5c3df0466 0x7463d5866d0dfa 0x78436d84ad0cb9 0x74428682330a06)) (q (w 0xc2c18e41d187be 0xdf411484f087bf 0x1eb622684ec8f57 0x34606880d3054d) (w 0xfaa069c59b0b49 0x1ebe2598405077a 0xcba3d8c385065d 0xcd23d9c31106fe))) (q (q (w 0xc2c19a47b58626 0x1ee618680dc8f6f 0x82610786fb0411 0x3ba3ddc2dd08d1) (w 0x1d941eb47bd830a 0xdec153476588de 0xae421a822b045a 0x11bc27784ed05a2)) (q (w 0x166c2c885a508e6 0xf742c4858b0b46 0xeea15cc44d02ae 0x1bd2168c36305ee) (w 0x34c2c5437b8832 0x13b62ca858c81a7 0xee22c6c2f30771 0x16222cac2f3070a))))) (q (q (q (q (w 0xdf42fb45898f3a 0xc722d1c6cb0e12 0x9dc1ed479d803e 0x1f0621b84e28f7f) (w 0xfaa3e1c4e30df5 0xdc407c47c58066 0x1f2604b831c8f8f 0x16406847cb8616)) (q (w 0x16607f80e301ca 0x8da068c37f0661 0x168427940e38476 0x1400180c0846f) (w 0x16a42bb832c800b 0x16a6226846e8477 0x16f60d481a70b79 0xb9a2b7c5710add))) (q (q (w 0x6ac380406d80da 0x166c2c547cd8b82 0x166e1af831a8b17 0x1a523e7c3bd07c9) (w 0x150a2dbc5b70356 0x28c34145438ae2 0x8e427d47d18bee 0x13fa269c4d302fa)) (q (w 0x30227ec4fd091e 0x57a060c1b10366 0x109c235415f825e 0xa4612f82908363) (w 0xefa233c42708cd 0x4bc0ae43bf84c6 0x11a6213846882bb 0x111a222c4250889)))) (q (q (q (w 0x10942244447884a 0x536096814c8893 0x53a0a4c12d0291 0x4b40a5414f825a) (w 0x11ae25a84ca8297 0x1eea03fc1f100fd 0x4a409e41f1884e 0x13fe051852c827b)) (q (w 0x1aa160c25d0581 0xfe415c406b801e 0x629980008573 0x14fa296c5850a81) (w 0x16642a245338ae2 0x15062cc857a8a7f 0x229ec57d0a79 0xabc00a40018afa))) (q (q (w 0x9861308014855f 0x5212ec25d0029 0x96400a45458c16 0x97e12f801484b3) (w 0x52131c2630029 0xad400a42ab8556 0x15c631e8014856b 0x522bdc6a70029)) (q (w 0x1ae400a457d8d12 0x166635e80148b0b 0x52305c6b10029 0x19cc00a463d8d3e) (w 0x1a2635580148ce7 0x5234fc6a30029 0x16e400a46598cb2 0x562e780148b73))))))) (q (q (q (q (q (q (w 0xada009c013056d 0x2415b45cf8c1e 0x3e00782b68013 0xefa15bc6230b9d) (w 0x4c403f43bf8266 0x1516093854480ff 0x98a12cc60d04b1 0x17f42b842638266)) (q (w 0x15ee30d857a8ae3 0x16122bec6090af9 0x18cc2cc45858c5e 0x173e313860a8b33) (w 0x19ca304c6130c79 0x187c344460b8c0a 0x184e30b869e8c1f 0x16e2311c6010cb1))) (q (q (w 0x171c00a45b18b62 0x1ae001806a802b 0x16e6007800904c1 0x171e187871908b6) (w 0x88c38f87550495 0x171c1c585b88497 0xc3c18684250876 0x16e61af831b0e3a)) (q (w 0xc84187826b04c1 0x17622e3c35f0636 0xa92319c1ff0402 0x18f6180841104d2) (w 0x2400780130b3d 0x9b415246598df2 0x167a339c4110602 0x1c7a344c0b30152)))) (q (q (q (w 0x14dc0e3469f8446 0xe2c00746a38b56 0x62427246a78702 0x1264358c4450d57) (w 0xc6c19086b98586 0x1c7a35ec35f0e3a 0x2542b847bb845e 0x65c12047d38116)) (q (w 0x1f56266857509f6 0x1f5e333844d0cc1 0x1f6611482230d09 0x1b9a358c6b109c1) (w 0xec23edc4a5094e 0x9723eec38b05e6 0x1f7e1908733061e 0x1f8625384a90cbd))) (q (q (w 0x188a125c1ff0495 0x13a23f1c0b30152 0x126c27247e586da 0x1f9e0c384448937) (w 0xf623f4c4cd09f5 0xdcc27847eb82ae 0x1fb60d4825286e7 0x108e210842308dd)) (q (w 0x11be095812902c9 0x1fbe20083fd0dc9 0x13923f8c3910cb1 0xb1403147f389a2) (w 0x1fd60ab83da858b 0xc6a3fbc281053d 0x13923fcc36d0136 0x9f438947fb858e))))) (q (q (q (q (w 0x1ffe1b4874a8ffb 0x20061cc83930cb1 0x4c2be48038666 0x722402c009001e) (w 0x3c2cc480782aa 0xf5a404c6fd0012 0x150c078480b889a 0x203639384f081e3)) (q (w 0x2fc35a480f8afe 0x204e1cc83309023 0xcba40ac5090e99 0x15d240bc4bf0506) (w 0x4a40b348198a0a 0x19c079481b8256 0x126e24d81c080cf 0x24009800f0af5))) (q (q (w 0x83c3178208903b 0x201634988048413 0x207e109843d0e99 0x97a410c5050e69) (w 0x141440f48238026 0x240078608903f 0x5a2412c6c50026 0x93a3c5c2510f16)) (q (w 0x8dc12848278ade 0x20a606984f2846f 0x1c540e3482b8fd6 0x20be1b48658905b) (w 0x205a418c2650639 0xbe432c48178616 0x1df43df483385de 0x20d626884e28f7f)))) (q (q (q (w 0x202241bc5370b1d 0x11aa404c6fd0026 0x140c3a648398a16 0xce424e83ea9077) (w 0x9f414288228673 0x4c00785ce9047 0x20b42b2483d8dea 0x158e2b183aa907f)) (q (w 0xa0c198484188ea 0x9f41cc832e9087 0x20b6112882c908b 0xfac1f2819502b9) (w 0xa8c3bc8308908f 0x212e16a82a29093 0x10a41df48499092 0xa8c00f829c877f))) (q (q (w 0x20b42b28250803f 0x55c106484d844a 0x2146047831c909f 0x119a3c5c1570f15) (w 0x1fec41d4853832e 0x215618982608ff7 0x1c820c0c45b0301 0x8da42bc43b06d2)) (q (w 0x132a42cc3790452 0x70242dc4b10a16 0x12c439d485d862e 0x11a616b84688e77) (w 0x217e11081590389 0xf9a430c391065d 0x13ac1f281d183a2 0x9a40a648638962)))))) (q (q (q (q (q (w 0xc7e1e4831e90cb 0xf261c682ed0771 0x219e258846709f1 0x9161228179048d) (w 0x1382123c4bd0a99 0xd7c19048698a32 0x21b621b84e090d7 0x1d22437c3c50d61)) (q (w 0xc43e247498162 0x21c600e83e08f8b 0x982439c2eb08e9 0x113427948758096) (w 0x2196135886490ef 0x8ce1f2823307cd 0x21e620283bd0795 0x15c2432c8650641))) (q (q (w 0x8ca04ec09d011e 0x21ee2598405077a 0x1fa243ec30b0631 0x9a418c487f8962) (w 0x220e06984ee9103 0xed2442c26b0631 0x14d419648878a3e 0x962445c37d1113)) (q (w 0x221418d888d80f6 0x8ea447c343068e 0x96c05187ab06fa 0x117622e84fc8477) (w 0xc82446c0951119 0x224e04c889184d6 0xf9244ac33b0d39 0x3c42bc489784fe)))) (q (q (q (w 0x15e6185872481e3 0x9a444cc4a70d49 0x223444dc30b063a 0x2276350833b0d3a) (w 0x227e08d811501b1 0x222e051825b1115 0x3c612d80f10659 0x227c03d80810635)) (q (w 0x33402b81e8913f 0x9ac12c87df00fa 0x130c44683210c1a 0x2236447889d113e) (w 0x227e22d838b09f9 0x2286009800904b1 0xd7c451c4a50d6d 0x223644e888d114b))) (q (q (w 0xcd244ec2690639 0x61c0a448a7897e 0x1d1e25f87469153 0x195a455c25b0fe9) (w 0x223644684a903b2 0x22b622d839d09f9 0x138a457c36d09cd 0x84622084cd0422)) (q (w 0x22c603d809904b1 0x134c3fd839d0011 0x3640b9817903da 0x12c4356860d01ba) (w 0x171a459c4cd0a06 0x13940f680dd1162 0x14541af88850932 0x2242458c2590c1a))))) (q (q (q (q (w 0x962448c09506da 0x18401548b584d6 0x7840f381130296 0x27c4444061819a) (w 0x1d7c265414b84b6 0x1440a580610826 0xc2c1b4869d06ea 0xc741908493093a)) (q (w 0x5cc35d8225116a 0x224406e80d91166 0x96445886a1012a 0x52e20686a880c3) (w 0x1acc44780610ce1 0x1acc0f28687111a 0x9f419a4061911a 0x1d7e25a833284b3))) (q (q (w 0x18ea444c113090d 0x106442d488f83ce 0x78425786569123 0xc7413488b18d4a) (w 0x195a459c08100f6 0xda43b748b583c2 0x22e60f28686916f 0x1e9a43fc50310fd)) (q (w 0x22cc03048bb881a 0x195a030c88d0d66 0x1adc459c1e1095a 0x22343598061117b) (w 0x223641f824e80c3 0x1de245fc1a704a1 0x132a460c283081a 0x1c7a461c4b10a1a)))) (q (q (q (w 0x1a7411180a30f1a 0x96c1c783870bd2 0x104c26548c586e2 0x1c5c06983d6918f) (w 0x132a464c25b089a 0x3c2465c4b30812 0x1e9a466c22f06fa 0x12ac35248cf880a)) (q (w 0x234e0a383e091a3 0xcba46ac4b10995 0xec19948d78616 0xa2c19848d9865e) (w 0x94205fc0bf0517 0x236246dc223020a 0x232246ec4b50616 0x2d435a48c987f2))) (q (q (w 0x237e18584b50d6b 0x1134112882907ad 0x140c35786870d76 0xf5e12d85130a2e) (w 0x3a46fc8df00c1 0xc4400748e185aa 0x1de419a833105aa 0xc401c84b50546)) (q (w 0x12d428e84ca8ef3 0x3c4111868691c7 0x3c605180fd023a 0x4761e784430291) (w 0x1a92221c5031179 0xa8413488e5895e 0x784143804b0cae 0x145445e48e7881a)))))))) (q (q (q (q (q (q (q (w 0x239e4738060917b 0x124c27281bd0b35 0x23a61af84cb091e 0x132a475c1bb0799) (w 0x1c744358493078a 0xb5417e800e878b 0x23b61da83bb068a 0x5e40f981ef10cd)) (q (w 0xd1416a80df074a 0x2c1da83bb11da 0xd1407880d881bf 0x3c62f480cf06e2) (w 0x7ce27b885309f5 0x233435d48678962 0xc04007834910ce 0x3c41d882f705da))) (q (q (w 0x33c35680df01fa 0x17a405186a10016 0x76c32b40cf8d3a 0x1aec11d84ad0d0e) (w 0x3c17683b90d4e 0xd9c1b280e70d6e 0x1ab4067834301b2 0x1a742f486a10016)) (q (w 0x1aec11d8686819f 0x17a4067850d0a3e 0x18ea067c6a10d3a 0x89432b88c903be) (w 0x1adc3578687095a 0x145428e851f0d76 0x89446440df8a1a 0xa8c16082a481cf)))) (q (q (q (w 0x1ab4180804b022a 0x39c44740f180c2 0x37c06780f10d5e 0x237c47386a90d42) (w 0x221a078c67100c2 0xb4400783450686 0x18ea160c1170792 0x106420e86af01ce)) (q (w 0x1adc160868701e2 0x37c06786ad1166 0x237c47386a90d42 0x219a078c67100c2) (w 0x132c07a84190792 0xe3c25884cd10fe 0x1adc20988d081eb 0x3d4353c4cb0583))) (q (q (w 0x37c07886bb0962 0x237c03086a1019e 0x33e47386a90ce2 0x37e11281570bd9) (w 0x7940f386870c76 0x235435d40f186ea 0xf2a07ac2c101e2 0x1d0c35242c184d2)) (q (w 0x157c27688ab07ea 0x55c07387890d5e 0x79434381e70c76 0x132c24884b10d76) (w 0x1a1c3cb865689db 0x14e40ab81e503c2 0x1abc31d88ab0b1e 0x104c20c841d0d4a))))) (q (q (q (q (w 0x1a7407a84ed07e2 0x239c354867111be 0xdd43a840f5819e 0x110e22186ba8e87) (w 0x1aa406780f501e2 0x19c446f869d11ce 0x3c613483de819f 0x1ffa07ac399001d)) (q (w 0xd2406e48878616 0x24c3ba434989a2 0x362464c30b09a3 0x221c198834501ea) (w 0x33207ac00b050a 0x134407a425784ae 0x1ab4451830b016a 0x233624c84e481eb))) (q (q (w 0x33c35980f500c1 0xd1c1a1831a81eb 0x1acc07a889491a3 0xd1c39940f5819e) (w 0x7b40c480dd042e 0xd7c1a484e509c2 0xe3412148958492 0x9bc0168179001e)) (q (w 0xd1c43580cd01ba 0x1a9432b8733012e 0x2c35684a70952 0x4541af80cf0d66) (w 0x18405680f50d42 0x90e14382a0805b 0x894445802d0bd1 0x92444a85070d76)))) (q (q (q (w 0x1a8433880610016 0x45c1da402d81ea 0x7b406e80d7068a 0xb4343851b09ca) (w 0xd2407a86a106be 0x2382016c0610016 0x13841dd83b50586 0x45e02580cc81af)) (q (w 0x89444585e9015a 0x146c28386870d76 0xc6c435849901ae 0x1ab408d809311a2) (w 0xb41b3867100c2 0x362016c0f50d42 0x2c46483450712 0x366112871681af))) (q (q (w 0x1a7405a80d70e9d 0x3d43508061005a 0xb445186b2805b 0x9a4190402d819e) (w 0x2202067c09700c3 0xc2c39940d78616 0x6cc189808281eb 0x2262041c0ab0112)) (q (w 0xc3c18d4089819e 0xd1e1858746868b 0x20d21a4c00f1141 0x1ab41a44367886e) (w 0x22645280888693 0x19ca145c0b50515 0x62c223438980a2 0x1ab6187889c8ce7)))))) (q (q (q (q (q (w 0x1d3e04f80410199 0x20d61bf83850691 0x13f2445c2250499 0xa7244ac2d505ae) (w 0xbb41a4489984fe 0x229625486569143 0x1e36051878d0f75 0x1382044c0891149)) (q (w 0xaec15f83190932 0xd24186877e8f77 0x12c148477f8f76 0xd7445e83b091a3) (w 0x238608a83a491bf 0x1454473c4ad0d6d 0xe9406488b691db 0x1a1c25688c50d6e))) (q (q (w 0x23b41dd8123022a 0x237c1ae81e10cae 0x22435982ad0552 0x6a442648b78ce2) (w 0xd74185874a918b 0x237e11281c68e97 0x1e9e04487a70d65 0x22e631d80e71171)) (q (w 0x224359867103ce 0x1a1a3d3c7a70d52 0x12c435d48ed81ce 0x22435984cb0f4e) (w 0x1e8c3c085e88f4f 0x14dc0f286710d0e 0xfc40ab88ab0b1e 0x19c404486b30f4e)))) (q (q (q (w 0x22435986bb111e 0x2240f386b29157 0x22ac04486b31172 0x1acc3d3814b0ce2) (w 0x1e342f4414b8112 0xe041c1878d8d76 0x1e323d3c37104b6 0x1e9c1a4838d0716)) (q (w 0x20d434e837104b6 0x81c08885cc8f1b 0x1adc11d85eb0bd2 0x238c35d869d11d2) (w 0x1a1c0ab841910b6 0x3f40ef81db0c76 0x195c1af88e68223 0x1e341d883b90222))) (q (q (w 0x52c35788cb0d52 0x19c404486b3116e 0x52e0c484468223 0x22435988bd0221) (w 0x76e1aa834a8223 0x1acc26a88bd0d4d 0x124c0ed41df8112 0x22840ef802d091e)) (q (w 0xac43bf41db8222 0x444016835f1142 0x1acc0ed86b70a2a 0x1e9c1a4402d8112) (w 0xb441a82d50d3a 0x1eea016c1110ce2 0xbdc0164089857a 0x104c458402d8222))))) (q (q (q (q (w 0x1aec47686a88223 0x132c25884b303ca 0x79c31d86710222 0xea42a884708223) (w 0x13cc11b842d0b4e 0x21ec134844b10f2 0x6a407386a911ca 0x7840f386570c76)) (q (w 0x794343822506ea 0x110c338802d0d42 0xc4c3a341db8222 0x211c3bc83ea83bf) (w 0x8ee2068283096a 0x1a940a88797111d 0x13cc225887b07da 0x20b429b85470b56))) (q (q (w 0x103404f8371038e 0x1a843a388170506 0x1a7418584b5005a 0x140c35d822503b6) (w 0x19c408885170d0e 0x1d7c04f81c68887 0xf5c2c783710a6e 0xc2c12d83f31016)) (q (w 0x1a1c28186bb044a 0x5b4150425b8a2e 0x136c1a483d304fa 0x221c134831906b2) (w 0x18ec12d86a5082a 0x1aec22186a901ce 0x44428b85030d0e 0x76c34e830b0ce2)))) (q (q (q (w 0xef411d40e791ce 0x39e07388b48223 0x132c27684b30d51 0x1abc28984190ce2) (w 0x39e45986b701ce 0xbbc20882690539 0x42c127416d84fa 0x39c44d86b283b7)) (q (w 0xb5414f425b8d3a 0xf5e05a83310096 0x2540458317055e 0xcec34e825b04fa) (w 0x18341ac83690692 0x39c359802d0d42 0x96e07386b31146 0x1a821a4c0950eed))) (q (q (w 0x39c359802d0676 0x39c25386b2805b 0x96c06b40e78d4a 0xb6073802d0d3a) (w 0x75c35981cf1149 0x32c44e40e7805a 0x1056188833284b7 0xf2a221c49d0795)) (q (w 0x1274238c3cf1152 0x145e18082a489db 0xc622e6c08b0d59 0x141c39045e986be) (w 0x6140a4460d86be 0x8f625e823c8c77 0x602027c04f053d 0x60628882a905e6))))))) (q (q (q (q (q (q (w 0xcc4199828f10a9 0xb744684671897e 0x522343c29d054a 0xf2c0c1869d8052) (w 0x138424b86a1879a 0x1a9628984370ed2 0x372036c2f100d9 0xbdc00741ef83de)) (q (w 0x38c12346a785da 0x6240f5817c848f 0x20f2354c4e509c2 0x2182357c6f50012) (w 0x3da188c4bb0622 0x201c09e41ef83de 0x5bc000853f014a 0xb94233413d8aa6))) (q (q (w 0x75c301453f8332 0x1ade25a87848d67 0x17b41b883750c22 0x4ac0eb8603044a) (w 0x3f406646bb8c0e 0x15940b182510082 0x8942af87150a56 0x17ec30181a90f12)) (q (w 0x4a409581e703ae 0x1aee0f286ba82c7 0x7843a3c4ad0bfd 0x18c4281875f8c5a) (w 0x18c235dc6bb0eef 0x1474286862502c6 0x79430386bb0c2a 0x7842ff4163810a)))) (q (q (q (w 0x181c3a187768d77 0x72429b85ab03ca 0x14543af47778256 0x180c30887770c2a) (w 0x2be04f80af0162 0x185431281051189 0x140c28a85130c62 0x17ec30184ad0c5a)) (q (w 0x2bc2ee81e703ae 0x1aec0f28607013e 0x16241ec40af82c6 0x1626080824e82c7) (w 0x1aee183812100e9 0x11ba2adc55b0f11 0x3d23afc4010352 0x156c3af477786be))) (q (q (w 0x146428386250c62 0xe3c3bd455b8256 0x1e2427f86310bba 0xe3e09585470e2a) (w 0x2400780130a89 0xeec17182c9067e 0xc1c35d80770772 0x6740d385af0242)) (q (w 0x206c23786250082 0x156c310838f0ebe 0x11641b3817c8593 0xf3424181bb0286) (w 0x186418083bd086e 0xfec1ff86250c3a 0x156c16483f10802 0x76431485fb0c0e))))) (q (q (q (q (w 0x1ddc30881e103ba 0x73c3018621024e 0x9a42538618824f 0x185419d86110f96) (w 0x49e0f08629024e 0x18720ddc82907b1 0x129431642c98222 0x49e0f08629024e)) (q (w 0xafc1e543678e8e 0xb2c0c58444871f 0x1e240f2860688b3 0x2140dc85550e2a) (w 0xc6c301863103ea 0x124c25b84b109ca 0x14541af84cb091e 0x49c2ff81290256))) (q (q (w 0x17b22a2c3670c5a 0x18c41ba8555844a 0x4ac25b84b10c06 0x79430385450c2a) (w 0x4ac2aa44b78996 0x140c31883750d66 0x18541b3862d096e 0x12de0f286070a8a)) (q (w 0x151609384af0bfd 0x15162a284130c31 0x23342cd44b7896e 0x12a4314455586be) (w 0x12de09385ff096e 0x17fa2adc2d50775 0x16be31481270952 0x18b2204c40910b5)))) (q (q (q (w 0x49c2ff8513095a 0x177420c846a8bbb 0x17122eec4b70c22 0x6e431681ff09a2) (w 0x49c2ff812906ce 0x4a625b86110616 0x1e5c1fc82c90c31 0x4a42ac852b08de)) (q (w 0x181c05785fb0352 0x11ac0f281e703ae 0x17fc310812b0a8a 0x189425b8611024e) (w 0x2ac0ef40af8bba 0x2be05785ae824f 0x121424682d70361 0x4ae06987ac8253))) (q (q (w 0x8420d8c2cb0ce5 0x14443ee41df8a12 0x8ce25982328423 0x92a164c3f31015) (w 0x13343fd424b8202 0x60615981808597 0x1f7a159c5110b71 0x41442c4367812e)) (q (w 0x12161fa882a88df 0xe7e1cf82b10745 0xe8e1f4849107d9 0xb2a1f4c3f50fd5) (w 0x103c35242cb8a06 0x123603c87b487db 0x13a424d8499063d 0x1c6c3b8431f89ca)))))) (q (q (q (q (q (w 0x207224dc36d0136 0x84c27444b78dc2 0x43c06e443d887a 0x72206ec0f901f6) (w 0x156c1da40fb8142 0x1426281857489d3 0x1516112883f0499 0x156e01780330661)) (q (w 0x16be11780a30395 0x132a027c26b009d 0x1622dcc4b50a26 0x2bc15c4059815e) (w 0x6d605781b48573 0x2297c0af0a5d 0x2bc2a94001815e 0x5be057816e8aa7))) (q (q (w 0x4f2153c0af054d 0x2342b840af815e 0x171619f83a0827b 0x13c22eec33505b6) (w 0x1b7a2fdc22906f2 0x209c2d545ff81e2 0x4142fdc2290bf6 0x11341f981ba8c07)) (q (w 0x6d60da853a87e7 0x1bc2284c4b10a11 0x184a29dc4b10966 0x1b540098009001e) (w 0x184615e829e8c0f 0x99441888850036 0x62c0c480ee8c2b 0x20604087b88313)))) (q (q (q (w 0x18660b88179042d 0x1c2a071c0e30a01 0x187611181c70eaa 0x188613580950641) (w 0x1896212842b09c5 0x10a421284070581 0x55c0e242c18dc2 0x18b60ab81688c53)) (q (w 0x5ec37d82090c49 0x82619d86f882f7 0x1896212842b09c1 0x5d41e6869d0795) (w 0xf420bac429084a 0x129c370442984ea 0x28c082884c8c63 0x9c03d825e8ce7))) (q (q (w 0x244043825e804f 0x17a203dc119019a 0xcac0e540878616 0x1a7625486648657) (w 0xd7c31246a583ba 0x1a940f386f88c4b 0x5d60f081748d4b 0x1b8425781e10cc9)) (q (w 0x14c151417582ea 0x5d635281748d67 0x1bea352c1570f11 0x6d4022471b894a) (w 0x7d410087c2808b 0xcaa0dac4250856 0x12bc370432b8a6e 0xdee1bd81748dc3))))) (q (q (q (q (w 0xc743a3c09306dd 0x10c4153475f8632 0x101437044318866 0x159438a86290dd6) (w 0x6a40da8771849a 0x78433e86490cca 0x79434981d703ce 0x1bf427c821d06f6)) (q (w 0x131c26484270856 0x8943c5437b82ea 0x1c5c2d0824c884f 0x5d420786e0898f) (w 0x1dc22d0c1e10cca 0x6d42d086f50352 0x19f43248665044a 0x75c0f381e10d26))) (q (q (w 0x5d4264837b03ca 0x6d61af84e682eb 0x5560b781550a5d 0x18321bdc1a90499) (w 0xb04375452f884a 0x1bec28d817a8583 0x9340fa81b482f7 0x19220dac4250856)) (q (w 0x15bc0da81a903ba 0x6d60bd86930df6 0x16ac06c84a70581 0x8940da81750df2) (w 0x5ec34981cf0cfa 0x1bd428c862482f7 0x1be20bdc6fb02f6 0x1a740bd8175094a)))) (q (q (q (w 0x5ee0ba86f90daa 0x5d437c852f0e35 0x5ee36a817b0dfa 0x5ee0bd81750411) (w 0x1b143e582690c61 0x1a740ba86f902f6 0x22fa0bac1750df2 0xdc07b417b821a)) (q (w 0x8260258584836b 0x1a0a160c1cf0ced 0x11041e84425839e 0x14be26f83d08857) (w 0x18ea2d0c1150b85 0x170e1e880218042 0x16121eec15707b9 0x1094335460d8166))) (q (q (w 0x18c620183ca8c4b 0x522050c0a1038d 0xef4318463b8882 0x8c60ba82308c63) (w 0x1aa0bec17502f9 0x5d43c8406b82ea 0x19960ba878e8c93 0x134a105c1750415)) (q (w 0x5d400444d382ea 0x3e0ba800e8013 0x208a009c1750025 0x5d4354467d82ea) (w 0x8ee0ba823a8d27 0x442123c175048d 0x5d4353411182ea 0x38e0ba80e28d3b))))))))) (q (q (q (q (q (q (q (q (w 0x188a0bac0a70b09 0x6a423a46a78012 0x1b1611085528d53 0x1b5600480130c15) (w 0x24370c0130b09 0x1bae17b82ed0d3a 0x1a9a37ac055053d 0x15c2353c013001e)) (q (w 0x117237cc0090026 0x1bee105845d847e 0x3e237ec23f02f9 0x1be056806f03de) (w 0x7be004800f0dc1 0x174227ec23f09f9 0x20822d0c7530b42 0x13da370c5050df6))) (q (q (w 0x1bee14882db05ba 0x24009800f0029 0x183630686828e37 0x1b5237cc00f0df1) (w 0x113c23946d5801e 0x2e405e86128ea7 0xe0c1c686a68173 0x1dc60f883e6817b)) (q (w 0x1cd23bbc1b10055 0x2b42cf47358a06 0x64407c4779814e 0xc1c1dd41918326) (w 0x1dee13b832c8327 0x1dfe16584451075 0xf623c2c44b07cd 0x188a0acc44f02b2)))) (q (q (q (w 0xec0da444f814e 0x1e2e0d18250836b 0xf4a3c6c4650a01 0x5d23c7c43904ce) (w 0xb4c1484175815a 0x14023c8c2a1054a 0xf3a07cc0f90a7e 0xbf41dd47a78922)) (q (w 0x1ee617584728f6b 0x1eee08681ad04a1 0x21ca3e1c55108e9 0x87c36247dd835a) (w 0x1f7e11488768d8b 0x8c2220c4410e99 0xb843f441df83be 0x134a27cc4cd09f2))) (q (q (w 0x1fa411f820b0882 0x134e22b83a28883 0x19523f4c1830291 0x18ec1e747eb83c2) (w 0xe41f5463b8796 0x1fee39387ac8073 0x166072805b00b1 0x134a02dc77107d5)) (q (w 0x99c3c940e584fe 0x134e11c817c87d7 0x120a3b8c457112d 0x1a843e0445f88be) (w 0x144c21b848f0922 0x8e437e46a1881e 0x1e4e39387508dfb 0x1be2233c4670a99))))) (q (q (q (q (w 0x157443b454d872a 0xafc35847c18c52 0x119e27c84669017 0x13820f5c1eb042d) (w 0xd8c05e44e19016 0x45428a83bb0772 0xb1601182c486c7 0x3923c7c4110f1d)) (q (w 0x102c3b840e58816 0x16a61fb85a88ee3 0x38a316c3fb0c59 0x12fc19c40e3897a) (w 0x11607380448673 0x10c2005c00b00dd 0xac4005406f8842 0x108628a88ba8017))) (q (q (w 0x1f52218c54b02c9 0x4541e444418882 0x6ee22681ba8793 0x1f7a25ec4130dd1) (w 0x1a1c24147d586fa 0x1c7c2ae87d48d0f 0x10443a0480b844a 0x205e02582a28e83)) (q (w 0xf6e0e2883707b5 0x1b61ce846100d9 0x59206ec23f01b9 0x112c1f4481b87f2) (w 0x140c2588440903b 0xe7411f878c8883 0x1e3602680cc847f 0xef4202846110c5)))) (q (q (q (w 0x208e28988ca9043 0xfde1fb83fb0c95 0x209e32084010dad 0x20a61ab83830769) (w 0x5f2415c28704bd 0x113a0bec20b0fe6 0x27c46f444f815a 0x20d626786b08fe7)) (q (w 0x61c26d802510c9 0xf8c26583cb0c76 0x94435483784d2 0x101c13483e30c76) (w 0xda437c483d877a 0x94190484d86b2 0x216613a83e110ab 0x1aae26686ab0e41))) (q (q (w 0x216e1de840707c5 0x9be21f826f07a1 0xf82417c359105d 0x154a0a0c3bd0282) (w 0x21a21f0c1f90406 0x10ee21d87ff0932 0x1a9a06ac08d01a9 0xe8a430c4e90112)) (q (w 0x1ae438e4863850e 0x1ae61b687750642 0x2ba3bac4991101 0x70c016813b026e) (w 0xd641b486a6815f 0x4ee1a882a6826f 0xa9e0d481ad0b65 0xd4604580950c25)))))) (q (q (q (q (q (w 0x1d72052c0a5100d 0x1fda403c51906be 0x79434d48658096 0x1044221889c90e7) (w 0x1faa221c43704d2 0xc3418c47eb83ca 0x21741e8488f86b2 0xadc18684a290bb)) (q (w 0x902098c1310266 0x1dfa120c17102e6 0x1064265477f83d6 0x226e35084ca912f) (w 0x1c8435882c30641 0x48c40348a1899a 0x201c064859a9147 0x11761ce845c914b))) (q (q (w 0xd7c15982110261 0x84625386e88263 0x124c24c82c30262 0x25c399886b0e3a) (w 0xda430348a986be 0x9a444748ab86b2 0x22ac390843f0c0e 0x21941a847218dba)) (q (w 0x22542498269113a 0x185c0ef872109f2 0xc620efc68d0dba 0x48c274435184ba) (w 0x56c14683ee8e43 0x3241dd415b88c6 0x133427088a107df 0x125c475486586be)))) (q (q (q (w 0x10dc436876907da 0x69c12543ed881e 0xd7c1e2859a892f 0x1da60d4824a878b) (w 0x5f215bc2b704c1 0x1174269417d887a 0x67c128443d915a 0x3341878874833f)) (q (w 0x97222ec6210636 0x117419080ad014e 0x24c1b6845d8c42 0x67e113819e89a7) (w 0xcec113c4a70d9d 0x2286254865c90db 0x110e45080970885 0x732456c33b10da))) (q (q (w 0x87411286770172 0x73619d84428173 0x13f20adc15b001d 0x19da221c20b08ca) (w 0x91c10e85ef0e3e 0x124c23284f9047e 0x9a406787c91156 0x1c5432e82130416)) (q (w 0x185c12985650952 0x2282109c4cd03ea 0x91e19d886d019e 0x17bc1ce84431141) (w 0xdb445585d10202 0x77c0d48213048e 0x190430b86dd10da 0x77e456833b0dae))))) (q (q (q (q (w 0x83e19d820f1141 0x33c109c33b1141 0x119644582c08887 0x1b440a880b90e2d) (w 0x4d40a3840702ca 0x128424e852f0796 0x1eac3e485ef0926 0x15a4393854b04d2)) (q (w 0x89c10984650aca 0x1a340d4824709be 0x19040fa81df041e 0x22b419d86d7104e) (w 0x19740ec868c8173 0x12c14082a083bf 0x7041e381470c26 0x173404b87c90942))) (q (q (w 0x12a432e886d04d2 0x133427288ab0e9a 0x83e19d80b90dba 0x77a109c097063d) (w 0x22620efc33b0952 0xba43688269080e 0x91e0d486a90b52 0x1c9c0e383270ea1)) (q (w 0x91c2cb85910a6e 0x91e160842d044a 0x138c24c80971139 0x197410988ab048e) (w 0x83c05c88270952 0x190445686d703be 0x1b1205cc86d0676 0x696129824f034a)))) (q (q (q (w 0x9a406786210c75 0x84e20382a4841f 0x91e17d82f11011 0x1e2a18fc10f09a5) (w 0x6960d283e10442 0x9a402b84170549 0xf1e24e83ea8443 0xa821f0c41707c5)) (q (w 0x15c2e682691056 0x50642d812d0282 0xa4400783c70ffd 0x88444782a105a6) (w 0x9821e3c26900ae 0x129c34744658012 0x205c14083a489a7 0x4542e382b3061a))) (q (q (w 0x1d7418080970e66 0x21b428c835f0e5e 0x186a271c3230fc2 0x138e27184fd894e) (w 0x134e43688a309a5 0x14be28c85eb1151 0x54429784a70cf1 0x11f41d282e30336)) (q (w 0xc3412281f508ee 0x4542aa871d0566 0x3f419180970e66 0xd7c28c817d0492) (w 0x1f841af872f0eba 0x21b428c84e309a6 0x66e0e6817d89fa 0x66c1af877510d1))))))) (q (q (q (q (q (q (w 0x1a1a0bec17d086e 0x66e21b82690822 0x66c0be81cf0fc1 0xc8c45685190602) (w 0x66e1af843a82fb 0x190a0e6c09509d9 0x12a431a4245894e 0x19041af8245019e)) (q (w 0xb5c2a743a58676 0xa0438a829f05aa 0x59430985470096 0x127442e8135028e) (w 0x1f240ab84930942 0x6a429388a10582 0x137426c81df0492 0x173422188ab09b6))) (q (q (w 0xfdc261886d04d2 0x5f436b80b9074a 0xa0425b41df8676 0xc3434e8265102e) (w 0x25c399836710d6 0x186c31084a90cbe 0x107c0ef835f094e 0x1daa0bec4c302fa)) (q (w 0x1fa427342c18952 0xa04007843f04de 0x188c025869d053e 0x9a44478621019e) (w 0x2204187849d0932 0xd9e254826f86be 0x1b7a0bec1df02fa 0x1b441b3817d094e)))) (q (q (q (w 0x16220bec33b02fa 0x28c41641df83fe 0x129c0ee865e86cf 0x221d2c17d0952) (w 0xf1a17cc2ef05f2 0x5f41d28323082e 0xe96283886482fb 0x1cbc3b8813111c1)) (q (w 0x9941af8519100e 0x1f9c0e0413190d6 0x56c10543f789ce 0x4c41fb84fd0b8e) (w 0x128424e830d04ca 0x1ccc43584930932 0xd7c0be8323012e 0x10a2098c86d0fc2))) (q (q (w 0x136c05c415b828e 0xf2c41e80b9841e 0x101c0a083bd04d2 0x2e2107c13102fa) (w 0xef413483cb04de 0x4c40be84070282 0x1ba205cc20f036e 0x4342d64131895e)) (q (w 0xd9c2b2417d8216 0x19441128636841f 0x22bc16183f684df 0x1fe419084990942) (w 0x26e1b6809b042a 0x191a10ac22b09e1 0x1bcc21181a9083a 0x115c3e743f787e2))))) (q (q (q (q (w 0x17dc31986028847 0x17da214c6990f36 0x17643cd86cb0ed2 0x10ee341864f0d32) (w 0xef41f381510389 0x12ac330844b0cbe 0x19b4333871709de 0x110e111850d0a3a)) (q (w 0x1adc33084f510f5 0x71404f865b02ae 0x12ac32f81c70d3e 0x110c32e870f0cda) (w 0x1c2c2b287150e4e 0x21e2221c2070446 0x11f6330845784d2 0x71426b8157085a))) (q (q (w 0x15942b387150b3a 0x134e255865f049e 0x59223ec15708f9 0x19841fc81690032) (w 0x11f407d800108ae 0x135c21684350d8a 0x1c542ce854b014a 0x94c2b285670ad2)) (q (w 0x15e4333865b0352 0x134c112866d0a16 0x198c07384ab0cbe 0x79c31a81e50caa) (w 0xd4c0f085e30f0e 0x1e1c22182070216 0x79432a81e70c6a 0x94e0f084c50992)))) (q (q (q (w 0x72c0ae809f0321 0xf941f38151007a 0xdc4225865f077a 0x1c9c3a884ef0956) (w 0x93433085650e2a 0x199c11281a9098e 0x143428e81150cda 0x110c2f182530cba)) (q (w 0x19ac31a8787040e 0x79426285cb0caa 0x7840eb84c903ce 0x54e0a98154807b) (w 0x13cc0cb81990f8d 0x1ebc1f3844b03e2 0x237c3c4809f02a2 0xef428681150e12))) (q (q (w 0x1b9c36d85f70dde 0x11b426484c5095a 0x1c543148727095e 0x18cc0d4824d0aca) (w 0x112c11b4155807a 0x54435b83e706e2 0x1c2446f8789013e 0x1b2c1de81010a1a)) (q (w 0x1b9c2ec86db0dde 0x1c5438f84c9098a 0x12b4319824d0aca 0x159438a862902aa) (w 0x18cc0d4824d095e 0x14743804155807a 0xf40aa84ad0db6 0x554256864e82ab)))))) (q (q (q (q (q (w 0x1b6a0aac03d03ce 0x132401e88c3095a 0xe0c1aa83b28323 0xc840e683188333) (w 0x1ea20e6c2690397 0xf40aa82250322 0x646256868282ab 0x55601e81d702aa)) (q (w 0x1c5431481110ddd 0x10ec111870b0aca 0x12b432785d90bee 0x75c01e81910c66) (w 0xe9c29284eb03ce 0x1b9a088c1e502aa 0x44425681f1895e 0x12b42144111807a))) (q (q (w 0xf40f2811108da 0x18f4373411182aa 0x124433243538db6 0xc0444084e08767) (w 0xec41868357099e 0x974043435786ae 0xef420283e4810f 0x14c2da43e58966)) (q (w 0x97c130832e87cf 0x129c134857a8853 0x10ee4068564886b 0xf3a221c1ff0c05) (w 0xe44353447d880a 0x2e432d44c5872e 0x11c62078470898f 0x1cec269c4ad0c5d)))) (q (q (q (w 0x1366257857a89af 0x182a26bc41309ad 0x1c00884e383ae 0x12bc31144fd801a) (w 0x44003800d03c2 0x10dc26945078c56 0x141c30d840f079a 0x7843118133025a)) (q (w 0x44003800d0c56 0x141e0f3862a825b 0x18a429b85ab0e2d 0x13f411285070ae2) (w 0x44003800d0afa 0x13f6315812d0c4e 0x14ac3cb84d70c35 0x13f42cc86290abe))) (q (q (w 0x55c31581e10c46 0x3400380110afa 0x119a26bc12d0c4e 0x134c233c4b10a06) (w 0x4b40bb84d7043a 0x188c27e859907aa 0x1c008862b03c2 0x79c2fe44d3801a)) (q (w 0x18ac271862b09a6 0x134e0088007001a 0x22ec206850300b5 0x12cc0bb8133025e) (w 0x134c30f84ad0c5e 0x18ac0f08623025a 0x16e00680070022 0x16c05c84a50c5d))))) (q (q (q (q (w 0x180421a87c8825b 0x44304830b0952 0x16c096800d000e 0x764254862280b7) (w 0x4402d81e50b3e 0x1f0a003c007001a 0x1134237400d885e 0x4b61b083208023)) (q (w 0x235a097c22f0f81 0xd541da4133870a 0x10be1aa888082ef 0x21a21ac4b5065d) (w 0x12942cf4087800e 0x98412f843509a7 0x10d60438585000e 0x188a269c4b509a5))) (q (q (w 0x14dc46f44d78f96 0x2dc30587510b56 0x16642698335013e 0x161421a8371070e) (w 0x1c130825f010e 0x98412f8334810f 0x23242c24435800e 0x10d425a859f094a)) (q (w 0x414085871b0bbe 0xabc15a80870c0e 0x21e19180070556 0x12ec30582250b31) (w 0x7fc31144358982 0x5646487cb002a 0x97419a80c30639 0x12ec003826104be)))) (q (q (q (w 0x13f6209866489c7 0x1bd2283c3710851 0x6a42d885710606 0x20b42b28251035a) (w 0x21c003825f04ba 0xe8430584e30b32 0xcd404f80b1016e 0xabc271826104be)) (q (w 0x93a1d0c007056a 0x562d5856f002a 0x134c307858510ee 0x9741b883a1097e) (w 0x1c2718599010e 0x161400a80d88743 0x1c043825d094a 0x196200ac4e30b32))) (q (q (w 0x182c3078015096a 0xe8421484c1097e 0x1c15a82af0556 0x8a42ef8334802b) (w 0x138c2cc8015086a 0xc8c003826104be 0x177c117860a802b 0x135a043c323016e)) (q (w 0x12d42cf80d98952 0x98412f825d066a 0x1612043c087000e 0x16ac3d643a18bd2) (w 0x75440244298a6e 0xad415582af002a 0x1a8c2784015800e 0x98412f8335013e)))))))) (q (q (q (q (q (q (q (w 0x5430584b5010e 0x1c25a8507000e 0x1c12e80d8802b 0x166200ac0150b3e) (w 0x211a00ac01509c6 0x12b41d04087881a 0x1c130825d01b3 0xbac0d5847483ab)) (q (w 0x12dc209863a8743 0x98c2568585095e 0xabc0b081b704ba 0x10d600382b50556) (w 0x181c21a833b0b3d 0xad400a882503aa 0x75600382ab055e 0xd46003826106a1))) (q (q (w 0xa7415080550611 0x167c05c874680ab 0x9742368055083a 0xad400a882504be) (w 0x15c400382ab055e 0xc7406c835103aa 0x56003826104ba 0x1c130825d0f91)) (q (w 0x21a00ac0150c46 0x60c3de40558966 0x1992043c18907a2 0xc7206cc29d071e) (w 0xd2413141d5812a 0x124419988d90156 0x2400a42ab893a 0x1a7400983498d5e)))) (q (q (q (w 0x4343d2435185ee 0x10d605886b6871f 0x132a1e2c3c50d79 0x124c24c82c310de) (w 0x130618d83210e3a 0x1ca269c1e10cd9 0x61c094406980d2 0x1fb2094c17102fe)) (q (w 0x5fe29582070ad6 0x2152103c4d30e0d 0x9a427644d38052 0x4a6207812889af) (w 0x12f426bc4d71139 0x1f942ed44e38782 0x141e10081ff0e12 0x6e60dc808509c5))) (q (q (w 0x60c283814f026a 0x1a6c0db8149030e 0x6a440d44e383ca 0x14ac09487030a0f) (w 0x1bc40ab84e30ab2 0x1a6c3288135119e 0x6dc0a4814f03ca 0x6e60db81b88253)) (q (w 0xdb4049810f01dd 0x17e40dc81ff0bb6 0x151c2ab87150f46 0x6a41fc81650a92) (w 0x55c34d87030a4a 0x12b43cd410f8ca2 0x43e1d3810f08da 0x4a408784570de1))))) (q (q (q (q (w 0x5240c38183030a 0x7940db8135029e 0xc22087c1d70d0a 0x9fc17c8247057a) (w 0x13241508791054a 0xc2c1868003074e 0x12f20a7c095063a 0x124c0a784cb095e)) (q (w 0xa42698095063a 0x4a2014c10f003a 0x1b7428a835f09a6 0x1a12014c7a90052) (w 0x1c1c014810f83ae 0xa40f387068053 0x4a615e82a48053 0x3c2014c029040d))) (q (q (w 0x211a0a7c0290582 0xa243d840398072 0x53c10841b9897e 0xd743da414f8052) (w 0x1e403e80e8840f 0x91e187885081d3 0x1b3405c84a50e11 0xb12014c029029e)) (q (w 0x864077414f830a 0xef423e40eb81d6 0x75613581d4830b 0x5b4404833f0555) (w 0xf8c24e83190f1e 0x86613480290822 0x132c065847f0549 0x864366833b0e0e)))) (q (q (q (w 0x124424e831d07a6 0xa420883e304d2 0x1c1a10cc1310197 0x86433681e1094e) (w 0x226a065c0cb0dd2 0x4b210cc40f0a26 0x10642dc412d8126 0x14ec0e883e48557)) (q (w 0x84c14841d1877a 0x522109c00300a2 0x40c45f42c18e22 0xb160e187868207) (w 0xdba184c0ab0669 0x221f2c2a90562 0x16d222bc67d04fa 0xaf4353447d85e2))) (q (q (w 0x1a9a25ec33f05aa 0xee41da82f306aa 0x218205ec207017a 0x14541af83631052) (w 0x45405e4363822a 0x12ac32f40bd8a3a 0x1eac2ae85ae89a7 0x230c471866d0cb6)) (q (w 0x55c05e840f0bc6 0x75c32981e70c6a 0x16aa05ec8cf0cc2 0x1c5c0dd82b90656) (w 0x2f433383f90352 0x18d40ab86630cae 0x196c467866103ce 0x19b411284cb096a)))))) (q (q (q (q (q (w 0x19540eb86531186 0x6ea05ec41303ca 0xd8c1fc85e306fa 0x2f433582190cce) (w 0x19b432a865b044a 0x132c46181e5096a 0x194c31a81570826 0x233c0eb81e70cc2)) (q (w 0xcae2618738817b 0x1c5c2d585370d4a 0x19b428f8655044a 0x2f428e86670a1a) (w 0xd8c0eb865286c7 0x9cc04380ea86c7 0xef4324405d80ba 0x21c1b2805c810f))) (q (q (w 0x52c074405d877a 0x6141e682c30362 0x174311807d0582 0x147401c80c30076) (w 0xef40f384b30a3e 0xf408d840503ae 0x2f428a83630cc2 0x1f1414b884680bb)) (q (w 0x12cc28e86650eda 0x10140eb83bd03ce 0xd8c330803d0236 0x1f602e80bd0a2a) (w 0x1f4133811d10f1 0x19841de840503ce 0x21c4066407d86c6 0x46c02e807d0122)))) (q (q (q (w 0x198420283bd007a 0x17605e851506c6 0xfa203ec4ab0cd5 0x17426940879106) (w 0x3a625a88d6817b 0xd7c03e411d8cb6 0x64a03ec05d0cbe 0x124c44b414b8242)) (q (w 0x201c064831b0327 0x2f4335851500fa 0x22426786a68583 0x3241dd84e909c2) (w 0x145403e805d078a 0x17616080bd0cd6 0x1f605a80ab0c45 0xc3c01c803b0c45))) (q (q (w 0xd6c01e4089893a 0x15bc3dd403d86b2 0xeac2da86670b0e 0xa8c17482f105de) (w 0xd3401e86a704fe 0x41404488310636 0x132c32a80c70446 0x194c0f384b303ca)) (q (w 0x1f432d83770fc6 0x17432e844f0bc6 0x2f63958089881a 0x1a9c13881290c41) (w 0xc3401c823305ba 0x75c06380bd093a 0x79c259805d0cba 0x203c1d540898112))))) (q (q (q (q (w 0x2262068088817b 0x13da094c22507e5 0x15941ce877d103a 0x8743bf82510482) (w 0x172c353810b09f2 0x130435c836906b2 0xf0425884cd0a06 0x19b41ba812884e3)) (q (w 0x1e1c0d4815704e2 0x75c39c81e50fd6 0x11b402e865d0986 0x1bc3ee41298cd6) (w 0x1c9c2a88373042a 0x15942b5845308a2 0x16d40be87bb046e 0x19cc2f1831f1112))) (q (q (w 0x1cec3368375044a 0x75c20681a90ca6 0x79431a865507fa 0x4a433081e70112) (w 0x17432e86570c02 0x894043406f8cd6 0x1ce43f58087889a 0x85a094c7870986)) (q (w 0x5c40bc82cb063e 0x13e423383950d4e 0x12ac335850310fe 0x11b410e82230bc6) (w 0x1fac0f283d5000e 0x4a433684b10f0e 0x14c42b2412983c2 0x6a43ab810b04a2)))) (q (q (q (w 0x17432e87eb00de 0x1be261873902ae 0x1042b287bf0545 0x122c0ce842704a2) (w 0x13941ac86a705de 0x112c08585eb03ea 0x1ffc26884850b96 0x19b4247849306ea)) (q (w 0x144c4488419112e 0x19743f5806f0cce 0x55c1fa866b00ba 0x199a037c4c30e72) (w 0x894094866d1122 0x11aa037c7eb00de 0x4a633585030826 0xd6428483970d4d))) (q (q (w 0xb2c3a684e508ee 0x232412081eb0efe 0x11ac26681d70af2 0x4a6094866b0a06) (w 0xb2c1ac87fd0d4d 0x4a411882550d56 0xc2c33585030c02 0xe4444386a68253)) (q (w 0x12c4094887f09f2 0x1982094c66b0a06 0x196c3c3806f081a 0x19ac39d865f0252) (w 0x19ac28184b1118e 0x5f628988968253 0xdd42f184350cb5 0xfe40dd846f06e2))))))) (q (q (q (q (q (q (w 0x89433387d70352 0x19840ab805d0cba 0x196c037865e842b 0x198410a82ab0432) (w 0x18d4094866d0cd6 0x1592037c7870caa 0x42c10ac2510f26 0x19cc2f1831f0b96)) (q (w 0x1e1c112860106ea 0x4a4336805d0cba 0x19ac41186670352 0xd1c06180888253) (w 0x195403781290cb6 0x6ea037c1e50c6a 0x2261fc822502ae 0xf62037c1e700dd))) (q (q (w 0x103c32f40c38b16 0x4a603784ab0996 0x16920ddc1e50cd1 0x4b2061c4ef0186) (w 0x10e4318421784d2 0x8c604a82b48433 0x75212ac4c50e45 0xb0603e82718616)) (q (w 0xb4c26384bd0662 0xbb43534363826e 0x134a1b2c2bd06aa 0xaf41b7809301e2) (w 0x8c21b9c3a70cd6 0xa14149831d0116 0xd8c1b9830b0c02 0xcc40ea807c8463)))) (q (q (q (w 0xcec32d830b0462 0xd9432e4231897a 0x7ca118c2310527 0x12c427b8479081a) (w 0x19a4158834111aa 0x2f20f9c4bd0462 0x1e1a05ec3790452 0xd062bf87270e86)) (q (w 0x105405880bd0bc5 0xd041d540bd896a 0x2f605e865b06ea 0xd8e25a80b10829) (w 0x2f4085835b0b95 0xd3417481f30cda 0x19543348293097a 0x1ce205ec2310376))) (q (q (w 0x19b444a821d02f6 0x19542c383410ade 0xa4c05e86a70376 0x7ce1188669057a) (w 0x1c64265829b0ebd 0xeac1ba866d0962 0xd34174810d03e6 0xe9c0dd8655097a)) (q (w 0x19a403784d50526 0x2f435382d70462 0x2f4353847d057a 0x19a425e811d057a) (w 0x2f435382d30462 0xf435340bd857a 0x2f41188669057a 0x9a424e84fc807b))))) (q (q (q (q (w 0x135404984d3113a 0xf41f2846d00de 0x135414983a7057a 0x2f6118866900de) (w 0x199a01ec2ef0079 0x1ca201ec03d017a 0x5b409b40bd85d6 0x1bc33484c701ae)) (q (w 0x2c4444411d89aa 0x54025829e826f 0x1734118809508ae 0x3c4443826906b2) (w 0x19a4263860101ae 0x47433384d500de 0x135403786690fc2 0x7ce0288874823b))) (q (q (w 0x116c1cb84bb1031 0xa4e28288568463 0x19a2147c28f114d 0x2d419a84b5094a) (w 0xc2c08e866b050a 0x474252866a8537 0xd0604a879c85d7 0xf7a03ec05100f9)) (q (w 0xcc311808b052e 0x19a425a8341066a 0xce03e830b05d6 0x97a03ec11d0cd5) (w 0x1d5c3b9411d8536 0x22c08e42978b96 0x19b412a8831012a 0xb0425a83350c02)))) (q (q (q (w 0x47617586690616 0x22433088cf09a5 0x14940eb86530e72 0x1adc1b884d50cce) (w 0x6ec32a805d0582 0x19a4037811d09d6 0x171418d408985d6 0x4a212ac757052e)) (q (w 0x13ac044825504a6 0x17412c865d023a 0x19a403784b50d6e 0xc2c01982c105d6) (w 0x1adc03c825e8067 0xd2a03cc0e911ba 0x15d2013c319004e 0x133427d8693032e))) (q (q (w 0x221403c876e8113 0x141404440798616 0x4a6112817a823b 0x1cc03a811900c5) (w 0x1d605a811680c7 0x34e3ef80d30591 0x1c0208bc5c30599 0x85c2ec411986a6)) (q (w 0x65e05c86e70db6 0x65a10bc69f0c49 0x88c3124197894e 0x1c5410b4255836e) (w 0x95412842178aca 0x193c0d481b7042e 0x1b2a12ac0b90e02 0x23c0e042598496)))))) (q (q (q (q (q (w 0xa5e00a85ce811f 0x10aa14dc36909cd 0x16f42db41438286 0x22c04a82ae8583) (w 0xd541ae86f88593 0xd06252864e859b 0x19321a5c63f0172 0x84c0a44353894a)) (q (w 0x74620281d08427 0xd6e1aa835d0cb1 0xd8a0e8c3d503a1 0x105c0a043638726) (w 0xd9620184228283 0xc221b9c5150789 0x5041e343098626 0x16607f80588283))) (q (q (w 0x3fe32784010e01 0x84075818301dd 0x6c40c480ea8307 0x6c6133821881d7) (w 0x86637383ff0c9d 0x1c12189c5110f01 0x11a414e4197832e 0x1034119827f08c6)) (q (w 0x1994146836486fb 0xb1c1868261001e 0xef4190831d048e 0x2360468344851b) (w 0x1b7a083c107117d 0x2e43274345895e 0xf060f0806e86cb 0x454375838302ed)))) (q (q (q (w 0x1f34074825882ef 0x176417982f505a6 0xaf41aa836103de 0xc2c12c42f3875a) (w 0x1f3409683190bb2 0x4b617e82ff0576 0x1f442ec86330c39 0xdfc18d86cb0126)) (q (w 0xed427481ef061a 0x78433581e50d32 0x9662fb81d70d06 0x1adc2e084970d95) (w 0x31409083af0bb2 0xbcc09682590236 0x1e840eb86830bee 0x78433581e50d32))) (q (q (w 0x96620c88e2825b 0x115a15dc41303e1 0x1e4074835d06aa 0x92a03cc3870c5e) (w 0x92e2ec81210f3e 0x7ba179c1770f01 0xe2c1c082f586ba 0xbcc09683b90776)) (q (w 0x4b408d824a825b 0x1a0c0f285f70d32 0xf043d081d705e6 0xbd203cc0790d96) (w 0xeec1dc8383071a 0x462096c11502ee 0x124c25786e704b6 0x1bbc3ef8701112e))))) (q (q (q (q (w 0x1c7c29b85ab1176 0x1a641d386cb0b46 0x1e4384822f03ca 0x75c341812d0bee) (w 0x11aa03cc1e10cd6 0x1e40f0866b0576 0x12741e681f080f3 0xd8418d80eb0306)) (q (w 0x1324335811b0126 0x147428f81e102aa 0x5841d380790e62 0x9d41ef40798f42) (w 0x3ae03c87050fb6 0x10ba08cc0f10fb5 0x6ac022411b861a 0x822022c16702ca))) (q (q (w 0x2a4306412d80a2 0x55619d86da8153 0x2272054c0a90d05 0x7bc2c2830d004a) (w 0xa9415082ef050e 0x9a442d85cd025a 0x193c1fd86ef0362 0x3fe1f880ff0432)) (q (w 0x5de05a80ab0b09 0x7020aac1550e09 0x16140608247029e 0xc1c35d8077006a) (w 0x9440fa85c1033a 0x95436d870b020e 0x784382833b107e 0x77432780c5018e)))) (w 0x88c08081770d96 0x27c05481750bee 0x3581c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(2,963870386419851397),(3,163),(4,119860593524869),(5,8191286701821508419719),(6,128452980529036716476596272),(7,119860593524871),(8,38387564200849226951163935),(9,119860593524883),(10,80273342496881),(15,127557309087877),(16,98967322140813),(19,5071152112789361013403091452731526),(20,17047003262),(22,1491011),(25,14429880372),(26,623976489264752536100538949661),(28,609136625549358428175966994583),(30,121510062096436),(34,6003873048563357055581494565715972),(39,114362498031749),(42,75264155684695099590377606),(44,386578382959305066761281567924922548912145),(45,1573027),(46,136904298627124),(48,15369732244),(49,515044718053547153251739172996),(51,389327891109150983242244042177918649106438),(52,62870636590026727588167815),(53,4422080338314117699579800034803847),(54,9408879922918536241297),(55,136901278269492),(56,7674566190327676371077),(58,118208238616711),(60,138555177050236),(61,60150036978055297937506438),(62,12080611380),(63,100067639189659),(64,116010960257179),(65,118209647952019),(67,38387564200851425974476841),(68,77380661434359819607441570),(70,14765236371),(71,846776247694688403),(77,1139542662422372509),(78,815243901531111464),(80,1396163717401862163),(82,1396163716931985415),(87,421967749017621098016838501415330152333316),(92,16979533911),(94,106389641527148872808505361),(95,999917328669073543),(97,4685968447862754230310),(101,139654150996065),(103,15369732277),(104,1013430327111630998),(105,314470925933374897526839713823),(106,8117414157133750182035),(107,15369732311),(108,76171182117838041390825668),(110,5172564160201938812958670295548046),(111,4685936917165254303785),(113,77078245444448234050519202),(114,132506654990502),(115,67),(116,136904097587398),(117,9298172441273205563516),(118,9371909852130196578344),(120,15369691284),(122,14765711541),(124,42374213577184149730500987348122329238),(125,1396163716931960851),(127,1134999473396588649),(129,11806208975237504294929),(131,11806208975237504278545),(135,139654687866934),(136,9482761497892609032257),(139,4787215711312213236697871265726632),(140,138552894718073),(141,15369773275),(142,77078356160951921304895650),(147,15503909011),(148,96718751479049957876768785),(149,1616862092798517342),(150,138548264116348),(151,38387564200847577012576287),(152,139653278580789),(153,1108009217821368518),(155,118208171507857),(157,17614238568165740544017971682778382365),(158,6198813155830516449320),(160,1139538264443240617),(161,9335083949869669720237),(164,810742502202318980),(165,1153054010859290769),(166,1026915284316102788),(169,2150098843603716459575852614696964),(170,1135043460572610647),(172,13208377720715449131055),(173,1062975421308903557),(174,819750800968704134),(175,1035927981531660455),(177,1337629569448730662),(182,132506520838351),(183,1783483730447679532),(186,1134994527406293116),(187,1135025313731870844),(189,11806353092076256960529),(190,139104933036273),(191,89767354301347138382331933),(192,77078319244940828349309135),(194,1121523316177797284),(196,8744747577974843482260),(200,138550679355445),(201,140754200436947),(203,9298275974033365983260),(204,1013430326641557663),(205,139104395993293),(207,11806488200064071442464),(210,1000352269977598010409147957277),(216,132506655170765),(218,8191250673024489439367),(220,1040455223410835663),(221,106114952658996),(229,8560320695475333660840),(230,1044961022396760232),(232,1121527164602982526),(234,1720453),(237,11806353092076257116189),(239,11806208975238309601309),(241,8053588008),(245,7084410015749225414812),(247,1135026966690889852),(249,116009349562505),(259,1153054010859167904),(261,1139514621721690274),(262,19647332212727234408218646),(263,11843381700307326525471),(264,139653278580857),(265,38053492330043721684457495403789877413),(266,38386863053418398023548960),(267,97025594741581327796437023),(269,11806488217657465503775),(272,15369633961),(275,125359358943328),(280,1148557009375387855),(281,9187550532977523703905),(283,38387453479834795660148768),(285,9187519004480523124904),(286,9408965508355497320607),(287,9408965512752537133215),(288,864796144030818462),(289,1044962120297414791),(290,125355600846888),(297,9482747918919911505949),(298,4868226489950081970734947128049695),(299,1157531217173840008),(300,136905372737751),(302,887298196832829572),(303,896305396087570564),(304,950348591616016516),(305,124804368744580),(311,9371765736939972976680),(312,1761413),(325,122060220784775),(326,343045504424681907401763277617015179870340),(327,1040449725516660871),(328,1035945575865442438),(329,140204713058509),(331,131951194325124),(333,1139548160517578940),(339,756683909819277361),(341,139104932995287),(343,932334193106534532),(345,9408979020803848028308),(346,986377388634980484),(347,65894242622850078675615876),(348,172884213875445638383925584918761343156265),(352,1080969473349263401),(354,16711606324),(356,113810326331526),(357,1148557009912176828),(358,1013431426019033128),(360,1153060607928934560),(373,12080586804),(380,132505782591621),(388,135254360244371),(392,140202431144134),(393,1148550411231821983),(399,139099093852317),(405,16710533160),(408,122060220711062),(411,123709488226454),(412,70126220933327874010955926),(416,138549740380200),(418,126459138850869),(419,15503909014),(420,8855419053362740609158),(421,117659019452456),(424,1080987620258488526),(425,136350717157416),(427,1153060607929073883),(429,1117016417478754424),(433,136903896260767),(434,756672915240050728),(435,15237582609869884022815),(441,1139547611030364308),(445,11806425149670295044137),(446,628948804444721801468095004769),(452,132506520920197),(455,11806353092076122742801),(463,1144037465621446814),(464,111225344855152483302187025),(465,1071984270166769830),(466,1148557009308385505),(473,76171440408285519812329668),(479,15436906723),(484,140752589545631),(491,968387732627292295),(493,3837386676580274069542),(494,108202919607636518030991401),(496,125909249368228),(497,127558718603428),(498,1135030266232430748),(499,98965240840208),(501,1139538264443338957),(502,77380587629366377950445736),(503,1153045214430625941),(507,13577925166514477817921),(516,140204444623079),(522,1108007568822427798),(528,139104932913377),(530,138550612820022),(532,1400689310684733534),(536,15532626910815719833636),(541,176480139853886),(542,77380661380295180246335647),(544,42374274431837276079937585243319869602),(545,4685909879623765975069),(546,1080994217999302828),(547,1135039063399170220),(548,1135037413527748780),(555,981902929958592674),(556,131957302001805),(558,990880989202079892),(559,77380144848956864553672879),(562,65894242622850079749456006),(563,77078356174462170967818414),(564,1144046262788169902),(567,4685968444011913281567),(568,616566985794377865346520776836),(579,87970997764241),(582,1108003719121903763),(589,140754468380829),(603,1026940575633997924),(608,9445872513350320750740),(616,16980263069),(617,125356406186036),(619,8560320673483221794948),(620,1026900988382969909),(630,70126147096801536703266948),(639,11437373174605322436639),(643,89464680079549715785760804),(644,1148557009912447198),(647,1157565308677881920),(651,1085495068646211720),(662,3514655),(664,227053312335910),(665,3547421),(666,188574767759422),(667,3547447),(668,3547433),(670,3318031),(671,131957436235919),(672,3252569),(673,3547423),(674,4685765761687045406742),(677,3449129),(678,77077249176143169047486504),(680,3481969),(681,1819512527466643500),(685,122060220211335),(689,13614134027244725207072),(695,3547457),(696,756685010740740136),(697,13758603412),(698,9445881522749001547998),(699,3514711),(700,17114521759),(705,3514721),(706,1134987379439861884),(710,9445818456959444705440),(713,9482747975546707083364),(714,9445818456958974943392),(717,139103322128532),(719,1116972980930379896),(720,88517128732700),(739,1139534411655708806),(742,1876115),(750,5152341173534926836467689682354326),(757,4685765761687045324832),(758,572008833883758630),(765,4685909879624235745311),(767,1035946121728147556),(771,1008926177124515936),(776,995408230879887496),(778,115462479855749),(780,864795044384989340),(784,1802373),(785,810728206269186100),(788,1396172513494884393),(790,89464975227449398050234376),(804,76171182117838041390874757),(818,76171182117838041390874820),(824,8523395679379461947524),(825,38386973832963681350451231),(836,1116993323036344440),(846,123709689569415),(847,1396163717603188767),(848,76473745681695617137934504),(849,210560637919254),(853,1153061709319733421),(854,15369142419),(856,77380587633869427754893516),(857,127557309087889),(858,135254360342663),(861,8892344050210917433480),(874,981897982156128310),(880,631425893485965129097560735903),(885,1135030815786934396),(892,981897982156013608),(893,633902378359595182179548192902),(894,1148522919883980959),(901,11806208974138932191261),(902,626473226892776309469433274421),(905,1148536116574019782),(906,3383607),(908,1153061708313116883),(912,1153045214430617793),(914,140202162667679),(915,3383679),(917,14094073989),(918,14094344325),(919,1153054010859307228),(921,14765670581),(922,1148557009912299708),(923,1157562001888608320),(924,8053489704),(925,140204713124072),(926,7932847631706153353351),(927,1157494381789249600),(928,1139543212245663940),(929,14093884482798926438455),(930,1062975421309026473),(932,1108009217821393055),(933,15101255885),(935,87970862522377),(936,1720444882952658999),(937,111225344837137533896097839),(938,2629943),(939,9999646748),(940,14765629588),(941,1157565308677881968),(944,136905774579798),(945,92368976379944),(946,34156213174255431560249392),(947,136349442048052),(951,14765711508),(952,1108018014988288207),(955,623994324093648022934819766405),(956,1116980128896811128),(957,1540340480276619286),(958,3383655),(961,1860047126223708230),(962,9076843046387410321519),(963,16710549556),(964,1396185707835744294),(966,720658413684662405),(968,8560325195776425787526),(970,1044949475913769093),(971,89464680070542517336350758),(972,572010482681298975),(976,138555176222760),(979,1112516666678870180),(983,1121523316177813670),(985,1108009218089869510),(987,135254360244374),(988,111225344864159682556985361),(989,11806425167262682431505),(994,9076843046387410083975),(996,14094467253),(1001,92368977051688),(1002,115457101755155196991250463),(1004,1144014365272825887),(1005,16913301625),(1012,851279296895164548),(1013,16710631476),(1014,11806425149670160670752),(1015,1117018059497611305),(1016,77078171589914098054824056),(1017,1396198906136109111),(1018,13208337187766832390185),(1019,936862535100989575),(1021,1860056472676524126),(1022,140202162667727),(1023,16980263117),(1024,9150589481488032718968),(1025,614092616356500735821922615416),(1027,139104395993248),(1029,38387564200843729393082399),(1032,1108003719927292039),(1033,968387732626989206),(1034,1148557009039663292),(1035,127557309087879),(1039,1148557009375109293),(1040,1148554809681158351),(1041,139104932995303),(1046,1860056469454905366),(1047,1139547059999326328),(1048,14094540948),(1049,1117025213370474616),(1050,77380587588826833874542796),(1051,626472924587516475052981125288),(1052,1148554810352271575),(1053,1148557009912430780),(1055,176475777458198),(1056,2292179711696774801765023678332960),(1057,127008492937366),(1058,1108003719927685279),(1060,72544109475056877080543368),(1061,1044957722989609096),(1062,1139532215585407016),(1063,255035295425001063863829135382),(1065,1080995317645164735),(1068,1044961022799741061),(1069,15504023716),(1071,1396172513696210991),(1073,1071984270166507655),(1075,633902378359608698477062373582),(1077,139103322013844),(1081,139654687866944),(1083,14093884491596093440062),(1084,1121526065091354820),(1085,1121527164602982497),(1086,14765711556),(1087,1148557009912316094),(1088,15369732306),(1090,14765670533),(1091,16980304077),(1092,87421241950353),(1094,2398355985748178763798),(1095,16980336836),(1096,17114800369),(1097,14765236357),(1099,140754200477937),(1102,15369650324),(1103,9445881516150522241214),(1106,139104395993298),(1111,1139548160517439645),(1117,17181909223),(1120,1121523315238346888),(1123,140754200477925),(1124,16980304029),(1127,140754200355045),(1129,1044961022799421573),(1132,1108007568553951367),(1133,11806353092075787255839),(1135,1396185707835744278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742718,get4 s2742718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c2e08121090d 0x6dc3278223042e 0x1de0ec8699084a 0x1f6c377813510b5) (w 0x2a62a5862d02d6 0x33409685cd0fb5 0x7843828097022a 0x31604b88888183)) (q (w 0xb7c1e484810d75 0x9ac02781ef0a2e 0x5d4063862106ba 0x45418380c50332) (w 0x20fc3a780a8809f 0x176411281070ad2 0x117418983610e12 0x69c08a862f0602))) (q (q (w 0x1a64212804f0b82 0x77407f864f03b2 0x13e0f08705012e 0x107c0a3877702b5) (w 0x1bac14f82a504fe 0xd741aa849d03de 0x18bc22e826b0e5a 0x4540f0809703ba)) (q (w 0x13c06080c702ea 0xc341aa8732809f 0xd7404b87588153 0xd601a80768183) (w 0x1a6407a86cb012e 0x13c2fb81dd03b2 0x1e407a86cb032e 0x9d43ed40778db6)))) (q (q (q (w 0x1c1404b832100ee 0x1f6a03bc6db00f2 0xd403c87050712 0x1c140ee809704aa) (w 0x13c2fb810100f2 0xd842ec81d90d32 0xf6a01ac6db00ee 0x3ac0bb407782ae)) (q (w 0x1bbc03b82770662 0x1b2c18581b9070a 0x3fc2fb8223006a 0x77402786990c9e) (w 0x1c1404b842503b2 0x2a406081ef00f2 0x46436540358db6 0x25c0f087050676))) (q (q (w 0xc041894035806a 0x197c255807c809f 0x1ea062c41300fb 0x4a203dc28500a6) (w 0x72a075c5ab0ade 0x9a4152803d03ce 0xf603784d30826 0x3640c382bf0425)) (q (w 0x3660c288790cca 0x1f2075c0eb0e85 0x12c02886230d5a 0x76a028c757007a) (w 0x3ac336407d844a 0xf426583e70962 0x196c0dd8655018a 0x1e1c26187390066))))) (q (q (q (q (w 0x17432e805104a6 0xbac334403380de 0x2443c640338066 0x1461c5858c807b) (w 0x30a02ec1d90065 0x246112806f82ae 0x12da062c33b0dc9 0xe5c3f840eb85aa)) (q (w 0x41e05a828e81ff 0x11c208cc1e10065 0x9a444e83e3004a 0x11540e8412d8832) (w 0x79425486fe829f 0x2e4380416b80ba 0x4ce13e813282eb 0x1b0a00dc01b055d))) (q (q (w 0x2e435f41838172 0x65e05c86c0830b 0x1a0c0ccc4ad0065 0x6fc14688788373) (w 0x12cc42d826911a6 0x6e43028405077a 0xdf444786d48373 0x144c1de826907d6)) (q (w 0x145433b84050e76 0x21e20dcc8cf0372 0x21643248275058e 0x6e20ddc405077a) (w 0x9cc00441b983ae 0x72e03c86da837f 0x1e1c0dc84af0cf1 0xcd406388488373)))) (q (q (q (w 0x8ec141849d065e 0x75c0dc41d18966 0x1c608f80708373 0x5208fc4ad0d95) (w 0x12ac33c4015809a 0xa8c23d8468809b 0x1ebc02a81950062 0xc61de81b90386)) (q (w 0x1560f084af0065 0x656014885b0dd2 0x23a0ccc1e10331 0x1f14130408f8366) (w 0x11c13041b3893a 0xce201ec0cd007a 0x237c3c4809f02a2 0x76605a8296808f))) (q (q (w 0x1faa0f8c4210d19 0x8940f881cb095a 0x72a0f8c1b9032a 0x72a104c4ad0842) (w 0x4642818213895a 0x7940f882179176 0x5c0d980cc83e3 0x24c1b680d509a2)) (q (w 0x17440a9809f0bde 0x7f446f87890d3e 0x78401981ff03ee 0x70c01684b30142) (w 0x2860fa81b90da6 0xcc0ff88c90ba1 0x28434f85a081ab 0x78401981ff0372)))))) (q (q (q (q (q (w 0xf401d80388143 0x624011805f04c2 0x159412880fd01de 0x22bc16180a10e2a) (w 0x13441908499093a 0x1744049836d011a 0x10340f0803303fe 0x6e432081c30966)) (q (w 0x78406a402383ea 0x6a40ca80230d7e 0x190434688230dae 0x181c21f88788047) (w 0xa2420a8671037e 0x1a3425980470fe6 0x13ca01cc4050372 0xc9c01ec1510f0a))) (q (q (w 0x6e425985450f12 0x11e20283bd032a 0xe41b8803d0f11 0xef420280470d7e) (w 0x1c9c38a81950966 0x1b5c0d4824d0aca 0x190434680231046 0x15436740238372)) (q (w 0x85c0cc81cb0046 0x7c40f2805b03ce 0xe625786e28047 0x19c2011c2090045) (w 0x8c08c403d83b2 0x22c083825c8047 0xc2c3b7887d110a 0x1a3c25787ea808f)))) (q (q (q (w 0x79c259883680bf 0x17c0f08405077a 0x78406c405f8d32 0x208413483bd081a) (w 0x17e0cc805e811b 0x6ec01e80ab0ce1 0x24c2b9403d89ea 0x35625686988143)) (q (w 0x230424e80c70669 0x70c259823b0506 0x12bc34740c78372 0x11e19f804681b3) (w 0x17a077c0b11025 0x9fc036405f83ca 0x25e04b803280db 0x6640a9c5931175))) (q (q (w 0x1cec01e418989d6 0x624202887b119e 0x92402d80230812 0x1cec046403d80be) (w 0x13ac0a7840503ce 0x13ac0cc803d02a6 0x23641b81ee807b 0x2341f581b10a49)) (q (w 0x21ec467803105ba 0xe9c0f384b3077a 0x66402f82490046 0x1ffc25b4031881a) (w 0x8cc1d1849d04fe 0x8dc2f5844b02a2 0xc7c2e9810b03fe 0x16c1ba86730be2))))) (q (q (q (q (w 0x6540dc82250492 0x1b8c0d480330046 0x17c0cc86e71046 0x10340f080310c86) (w 0xcba046c1e7007a 0x74424e86b301d6 0x1b0411d8283018e 0xc43738823011a)) (q (w 0x70c259840d03c2 0x8c1d381e70372 0x1052018c03d0332 0x1594416809f008e) (w 0x12cc1b185f10436 0x6540dc824900b6 0x6a40188023007a 0x66437388230dc6))) (q (q (w 0x11e0f3864300be 0xad4225815110c5 0x7fc04582370bd6 0x9ac2e9831b0216) (w 0x223c18f83590066 0x10340f085f1061a 0x11c36083750ce6 0x190c41186e30352)) (q (w 0x79c124805b0dce 0x6540dc82250332 0xc4011805f007a 0x20dc09686648047) (w 0x7841568269061a 0xef401881e70966 0x852011c023080a 0x8a018c2250352)))) (q (q (q (w 0x1a74232402380aa 0xada01ec2f705da 0x3c1a440478012 0x3c023405b8026) (w 0xd641b4805a808f 0x2363ff86b080bf 0x77401940c79102 0x4b628a835681d7)) (q (w 0x135a0a7c1570a0d 0x7cc0f087910006 0x9a42098023063a 0x12b43b141538b9a) (w 0x65625a87b28313 0x1be20ccc26b0f21 0x130c0f141b186fe 0x9c18d41b38492))) (q (q (w 0xa42013c4cf06b2 0x12d409941b5836a 0xd6415688348267 0x1c4c16e85748373) (w 0x18fa0ddc4bb072e 0xe742a641bf8676 0x6cc1a5864c83a3 0x19340cd834083b3)) (q (w 0x6c4397419b8366 0x76429082cd0336 0x66c09185948337 0x9120cdc52103b2) (w 0x190419d863f02da 0x5b60d9864d0336 0x9120d8c27d01dd 0x2d42b841d981ae))))))) (q (q (q (q (q (q (w 0x1932093c347024e 0xd020eec1b303b2 0x6cc32681dd109a 0x6cc32681bf02da) (w 0xd4a0b6c19b0c82 0x1d8c078419b8366 0xd940ec863e837f 0x7660d9864d0336)) (q (w 0x12c145841f1095 0x18fc0b6827d024e 0x6cc326819b06ca 0x2ee05d8330824f) (w 0x18fc3e980f10489 0x66c0d9864d06ca 0x77613e83d682db 0x5b4001812704d2))) (q (q (w 0x18fc32781d9109a 0x6cc326819b06ca 0x26604c813c824f 0x20c430a848d0ae1) (w 0xbc308413d8616 0x1edc132813d0632 0xc2c3fe84bb0df2 0x190c25481be805f)) (q (w 0xc44017413d894e 0x8943518876805f 0x27c07483710c72 0x194409384b50f6e) (w 0x19340118645005e 0x1eda074c277027a 0x4f432684b5016e 0x4f63998032816f)))) (q (q (q (w 0x9dc05b80e90c6d 0x193c256832a816f 0x5b60c4864e81d3 0x190a0c4c3990df1) (w 0x5b432780f10956 0x5b6256873881e3 0xca0cdc1c10065 0x73c01941bd837a)) (q (w 0x51e0a38032837f 0x5220e0c1b703d1 0x6dc03f4149836e 0x73e3e4803280ff) (w 0xca0ecc20b0065 0x27401941e1903e 0x33e0678032813b 0x13b2041c0830065))) (q (q (w 0x3d401941e9836e 0x7c624d803281eb 0xca0fbc1b70c31 0x110401941fd8dc2) (w 0x82e0db86a08413 0xca0f5c1b703d5 0x6dc238415b82b6 0x26e04d8032842b)) (q (w 0x8210bc1b70fd1 0x6dc08b4021836e 0x50e0a18032822f 0xca054c0a90065) (w 0x23c0194035806a 0xce0608032811f 0x59a060c1b70399 0x58e1fc844d02c6))))) (q (q (q (q (w 0x36a0b3c2ed06a1 0xdd43fd40db8686 0x25410b83d0836f 0x25618c8321093a) (w 0xa1419b80d1001d 0x1c18c825d016a 0x1d2c18586210116 0xcda045c30b0636)) (q (w 0xd741aa80130156 0x156c16440d18116 0x1b94134889d053e 0x1c18587050956) (w 0xa7c2ad801a839b 0xc2c134889d0037 0x6e18b801a842f 0x73210cc16b0d29))) (q (q (w 0xe1400382170fb6 0x16c0b384570266 0xd741aa835f000e 0xaba099c0d10116) (w 0x9f4185801b0e56 0x22c1c2828b000e 0x6e099830101a2 0x6c1ad84a503dd)) (q (w 0xd541ae813304b2 0x223200dc08b06be 0x61c0a4408b83fe 0x1e9c1e5831d004a) (w 0x47a012c4910926 0x1a2a068c4cb0a26 0x794345413380ba 0x89422680c2839b)))) (q (q (q (w 0x7be0f386c88187 0x1b2210bc1d70d91 0x1d8425786c1118e 0x86e36486cd0a06) (w 0x1b04207820b0995 0x30c3638513095e 0x85c33a81570436 0x18fc36480230d86)) (q (w 0x47a10bc11f03de 0x1b1c36080d10416 0x85c1f883f907ea 0x18fc36480230d86) (w 0x734364811903de 0x137c22340d18d92 0x736049889c823f 0x7020f7c2570381))) (q (q (w 0x160f78005046a 0x5141e8818b0055 0x140407180048057 0x148a0a2c6fb000b) (w 0xae20c5c52710d6 0x1a042df87050356 0x12a437b86c90dda 0xf44010802900e2)) (q (w 0x127401580e7088e 0x2bc02240218616 0x8ac2a380fb014a 0x1bc0db8429045a) (w 0x1b64226815706ea 0x1b2437686810e0e 0x842e384a90dee 0x9dc1f8812702d6)))))) (q (q (q (q (q (w 0x12641858145002e 0x97c24e802b0926 0xb6c16f82810592 0x101c154829f05ba) (w 0x88415284130822 0x1c13485cd03e6 0x9a415284130382 0x1c2e681f30442)) (q (w 0x862568704802f 0x7fc3f681b70ac9 0xdb436c85d70216 0x1a5c38380210b8e) (w 0x1b24376864d0dfe 0x51403084110952 0xb2412f849d0056 0x101c16e828105b6))) (q (q (w 0x9a414f82a50826 0xc2c2e681f30442 0x74c00384930932 0x47c0cd4017802e) (w 0xac00b814702b6 0xa04164825f00c2 0xa7c24e84a10552 0x1c0f982a50822)) (q (w 0x53a00bc2690b9a 0x1bfc34b85d702fe 0x129437686810c9a 0xf4407e805d026a) (w 0xda416380cd006a 0x6fc067809706d6 0x10442098221093a 0xa4401d830d008e)))) (q (q (q (w 0xa94203830b002e 0x1c0f98269053e 0x55436540458b9a 0x104c1b4835d095a) (w 0x7cc13482a50616 0x5c0238045000e 0x82030c5cd061a 0x18408b843f0952)) (q (w 0x104c00b8047008a 0x12741348221054a 0x173400381f3061a 0x1162098020802f) (w 0x302030c2bd06dd 0x5c01e8061008a 0x11600385cd061a 0x4fc41982bf088d))) (q (q (w 0x9a41f081e70e8a 0x1c600b830d093a 0x11404981530041 0x116038830b000e) (w 0x112038c2d30011 0x6843a940458952 0x3061a7813a814b 0xa8415f82d3008d)) (q (w 0x127413484170e8a 0x173400381f3061a 0xfac03840cd802e 0x1c624e82a103d2) (w 0x17c15f80950535 0x45e1868499008e 0x1ba04ac09509cd 0x11342fa8681045e))))) (q (q (q (q (w 0x95c39f87790d12 0x2cc01f411f8492 0x18a40b2868102a2 0x15a410e87150a96) (w 0x1c341c785010aca 0x135408f86970316 0x124c13086ff0356 0x158c23940b38932)) (q (w 0x1c1a08fc44d06ea 0x2cc015811f000a 0x16fc2eb81090356 0x193436c86ff0dda) (w 0xc2c24984a901a2 0xd3424e83d1026a 0x126404a836d062a 0x4240d5811e800b))) (q (q (w 0x1bfc37685bf0bae 0xae068864d0db2 0x142ba80290952 0xf4404a834d06da) (w 0xc2c24e84990926 0x1cfc10e817a800b 0x6dc38385750a02 0x11d42cb85910ade)) (q (w 0x1bfc37685bf0356 0x12a4068864d0db2 0xbc416a8005085a 0xa6408b82d705b2) (w 0xfc42098411080e 0x9a402284d500e2 0x7cc18584990926 0x1c00b803d05d2)))) (q (q (q (w 0x1606685cd061a 0x1160ab80a30419 0x87437e86810bea 0x15d428080e30e7e) (w 0x175c01581090e0e 0xd3426a814306da 0x6ac37686d901a2 0x1c632686ff0b7e)) (q (w 0x43427b811f0e0d 0x1c402e86970a52 0x1b64068834d05d2 0x1bfc2df81ab0dda) (w 0x129401a40718c9a 0x24433a40958172 0x1b1c36681bf089a 0x254099863f0d86))) (q (q (w 0x4d40ab84308123 0xf4433a82c10ad2 0x38c31f85bb02f6 0x2e40c1818509b6) (w 0x25612485290286 0x4cc05c805d0a51 0x13dc280821d012a 0xfc420380710122)) (q (w 0xbc416982d50542 0x54c02382ef05ae 0x140678097057a 0x7cc00b803d019a) (w 0x126424e830d0616 0x173413480070926 0x1a743fb805a800b 0x2204134811b06ba)))))))) (q (q (q (q (q (q (q (w 0x7542e682970096 0xbc43fb4017800a 0x1c62038242807b 0xa7c02f833f00c1) (w 0x2d414281dd0662 0x12a40e740618096 0x82048c269000a 0x73c20b814103ce)) (q (w 0x173414b801700c2 0x140e6888103aa 0x8204ac09104d2 0x44406a40b3918e) (w 0x3dc059802103ca 0xecc19f83430192 0xec01b805f00b6 0x22740e7829905a6))) (q (q (w 0x7340ea85cd052e 0x220415e809104d2 0x17c0104037800a 0x57c0bc80dc8077) (w 0x205434b40b3847a 0x29402c81f503fe 0x160421685330aa2 0xddc1d588410b0e)) (q (w 0x16608481ab0dee 0x17d43bc80b3007d 0xac38384cd00b2 0xf9416b82d90b7e) (w 0xac416782f105aa 0x1bb42eb864d0076 0xfc420986d90dfe 0x39c17480370542)))) (q (q (q (w 0xd3444e8085039e 0x244068804b00e2 0x173414b801700c2 0x140e6888103aa) (w 0xea00bc09504d2 0xa9414f84130502 0xa5c0258091002e 0x75413481cf0b9a)) (q (w 0x97a00bc0051102 0xae152829d0096 0x98c15080570429 0x1734003825f0b3e) (w 0x140ea8269039e 0x1e6201bc0170822 0x179c348868d02ae 0xa408886390cde))) (q (q (w 0x11fc06483d3036a 0x75c0f380250996 0x7340e781e51122 0xcfc0388301113a) (w 0xaf400783590686 0x17340ea802b05de 0xa140028881000e 0x5c208804b0542)) (q (w 0x3c1ac802104d2 0x220415e81cf006e 0x754208802b05de 0x1c13485cd000a) (w 0x140e784a9002e 0xc34023400584d2 0x1240344017861e 0x137422f81d88043))))) (q (q (q (q (w 0xa6024803c804b 0x84039808f0029 0x20ec1048459030e 0x16cc0fa81ff033a) (w 0x1eec127825105ae 0x87442982390dfa 0x17f4284887f0a7e 0x6cc31c810b0046)) (q (w 0x5623680b90c9a 0x9bc12781ff0e71 0x6cc31c810b002a 0xb1200ac0b90c9a) (w 0x8643f821d03be 0x8432884430589 0x2e432681b30c72 0x9e413d80668043))) (q (q (w 0x14d42d5832d0a86 0xae11180a30faa 0xb2c12088c70889 0x12c443f85031076) (w 0x154c29e802b0ca2 0x7e410181ad0346 0x18dc38588db03ea 0x191c2f083770042)) (q (w 0x18e408580230c8a 0x11b405c864d0366 0xae288889e8043 0x91201bc3930311) (w 0xe44013403b800a 0x17f4017828508ae 0x9c197402f8ffe 0x2114408803700b6)))) (q (q (q (w 0xc2c2fe817d0ffe 0xde01d864d096a 0x26404e84430b91 0xec32681b30c72) (w 0xbe185802e807b 0xf4069889d0c85 0x2dc017865106f2 0x5f400d864b0c82)) (q (w 0x6cc31c80230c8a 0xec32684b50616 0x213201ec0370bc2 0xa9c06b82690052) (w 0x1134069846f0c86 0x192c3208651016e 0x19140be801b005e 0x17840d986390046))) (q (q (w 0xf446c8371006e 0xc2c01d864d096a 0xec0b6402981e2 0xec0eb864c805f) (w 0x193428e872e806f 0x59c1d8403d8076 0x14541af812d007a 0xec326802f00f2)) (q (w 0x88c051808a807b 0xc741e183be807f 0x20403f87d30946 0x133401180f70016) (w 0x12c4044884d05ca 0x1cec28485030bfa 0x21fc11c873903ae 0x2e01d864d01d2)))))) (q (q (q (q (q (w 0x44c2d982a70f71 0x17842b585510016 0x22c01f81db013e 0x75c39c863703fe) (w 0xa431f873b07e2 0x6cc31c810b01c2 0x192c225887f043a 0x12c4044884d08b6)) (q (w 0x3a428485030bfa 0xec326803d0c82 0x15bc00a80208017 0x8c32288770b56) (w 0x3b432880e90c7e 0x9bc01e86410052 0x6cc31c800b006e 0x190a005c03b0c9a))) (q (q (w 0x5f408c820b095e 0x1934074800b0c96 0x124c268400b8076 0xc7c2f0401582fa) (w 0x130428186511016 0x8c32285fd0126 0x192c31b836d0c72 0x3a400585c9002a)) (q (w 0x19340d980290c7e 0xec32681d70076 0x6e40b383ee8017 0x14541af83730043) (w 0x1401d864d08da 0x76c0ff8118807b 0x16ac18f856f0b92 0x13ac112839f10ee)))) (q (q (q (w 0x18e401186450bfa 0x2c1b880290366 0x190431b803b0c9a 0x4643264047807a) (w 0xfc2f040498076 0xda42e481d10216 0x18fc0d9863906da 0x2c01d864d0052)) (q (w 0x7dc0f584668053 0x1cd435584c10126 0x194428180490052 0x18dc01e8641008e) (w 0x193423681b30046 0x120a014c0370076 0xfb442682d505c2 0x144c005840f086e))) (q (q (w 0xec32680290c96 0x2c02a86428017 0x193a005c03b0c9a 0x16a005c00b005e) (w 0x1439088070372 0x146c09182d106be 0xbe08a88068053 0x1b0201bc4c301a1)) (q (w 0x34401dc005094e 0xfe17c829e807b 0x19e2023c0050dc9 0x9c22b4049800a) (w 0xcbc142830b110e 0x2e433a40278616 0xe441cb805a80ab 0x16e003825c80b3))))) (q (q (q (q (w 0x16c1318741052d 0x16c0e7858509b2 0x2a030c00704c2 0xc040b340678836) (w 0x1c61cc80be80d3 0x92039c02310cd 0x4e4057402589be 0x2060f3800a80ff)) (q (w 0x2a042c41d0015 0x3ac005405780ae 0x2260b0815e8017 0x532045c16102b9) (w 0x5840a4409182c2 0x2660b081ae812b 0x25204ec161083d 0x2561e583cf030e))) (q (q (w 0x1a3a04fc1190102 0x19c15040a5800a 0xa5c003825f00ae 0x1294030405780b6) (w 0x46404a84d880c3 0x1842cf826300b6 0x167c14b841900ae 0xaac345405780c2)) (q (w 0x16e10c81e50d32 0x18601181e50d21 0x6a4314875511b5 0xc0cc40678446) (w 0x2be00282268007 0x29e05680a700ad 0x2b605781190db1 0x1b3a03fc21f00fd)))) (q (q (q (w 0x53a057c005095e 0x71407d885f00fe 0x2b605780ac80ff 0x1f6a057c77d0fe9) (w 0x127404a40b3800a 0x2de0ab80c2812b 0x25418c40bf87f2 0x26204ac41304d2)) (q (w 0x3c02b4099831e 0xeda004c0090026 0x2ba007c3550702 0x3e2009c33104ee) (w 0x1fb41bd80fd043a 0x30e02e868e815f 0x12ec4438059004d 0xd640044027800e))) (q (q (w 0x2ac0ea805680b3 0x12ec18588d90666 0x33604b88308193 0x28400440cf8616) (w 0x28606483970722 0x332069c6b500ad 0xe44004830b0952 0x3fa064c0c9072e)) (q (w 0x1c25d811d0526 0x35604985d4819b 0x222023c4af008d 0x1437340d7831a) (w 0x38e00d86ce81bb 0x1d92073c43b049d 0x9dc00e83d3085a 0x76136801f054a))))))) (q (q (q (q (q (q (w 0x6542c882770f05 0x74174806908e6 0xde4097401d8826 0x8c441780cc81d3) (w 0x3ae00381d8819b 0x115a076c0070565 0x1c0fe40f1800e 0x3e6003831e81ef)) (q (w 0x1ea07ec00708b9 0x1c012407b800e 0x1e003843c804b 0x17a07fc4ab0dc9) (w 0x5ba02fc08d0376 0xc2c02f408d8a82 0x7fc03e405f899a 0x42600d867680fb))) (q (q (w 0x7416083030f29 0x7620983f904da 0x59415282fb0581 0x163c0b185390082) (w 0x10fc1e983d9026a 0x106133844d07f2 0x743a4849d013d 0x2413380410a4a)) (q (w 0x8bc2f381b106c6 0x104c337815700de 0xfe425a81d7118e 0x8640f2869b089a) (w 0x79404080d900c2 0x143c02f8698803b 0x7400284ad03ca 0xde40828030803b)))) (q (q (q (w 0x17e01183448083 0x1a0a037c0bf0261 0x75c037804d110e 0x17c0d883630012) (w 0x1792026c01d0102 0x1340eb86850022 0x20402f806f0352 0x1bc084404d803a)) (q (w 0x134040801d00be 0x11c0eb8047000a 0x1bba026c0050072 0x17e01184ad004e) (w 0x2bc3cb82010b25 0x1cc00985650a8e 0x6c4392839b0932 0x13ac25a80230162))) (q (q (w 0x4e02f815707f2 0x19c00984af0be1 0x9c341401380be 0x740eb8013095a) (w 0x12bc07140138102 0x1402680390026 0x12b402d4013808e 0x5da00ec32308da)) (q (w 0x1acc152807b04da 0x17042ec8053060a 0x12bc094807d0dce 0x55c3c487150aca) (w 0x8c25686ef0e12 0x20400e84190556 0x7615581d70322 0x20e400e82ab0425))))) (q (q (q (q (w 0x4e02380130832 0x9ac186877b007d 0x894073401d83aa 0xfe00280fe804f) (w 0xa638280290d2d 0x202026c01301a1 0x794002869b00de 0xdd437887030d0a)) (q (w 0x124c063405b8046 0xd1202fc4cb091e 0x19e0238023000a 0x11a039c00500dd) (w 0x4ac1ee407b8102 0x27e21481c90652 0x55c1fc8873089a 0x16c033808100e6))) (q (q (w 0x122039c04d008e 0x1ce03980af895e 0x1c0c33f81ff004d 0x13402d80730432) (w 0x55c04f4027808e 0x19ba02dc3f9089a 0xdd40f1805b03ca 0x42c030821910e6)) (q (w 0x9e023804d004e 0x231c25781e50d1d 0x1e8202dc4b10a1e 0x1fa030c0850e76) (w 0x231c1fb86df02ae 0x12c401185030e76 0x1c542a5855101ba 0x1fb42b285690ad6)))) (q (q (q (w 0x7fc0238061095e 0x1d6c463803880c3 0x11c258805b00c2 0x42c02d4039815e) (w 0x13402380270072 0x9c0eb8046804f 0x12bc00286e2804f 0x9e25680268073)) (q (w 0x9c00284af0ba5 0x104c0104027815a 0x14541af837300be 0x11c1d381cb0043) (w 0x11a013c4ad004e 0x3a4337404d83ca 0x13040eb85e70e6e 0x1a641b6809301f2))) (q (q (w 0x8c026868d0d22 0x8640f18027008e 0x16e4498094809b 0x75c2f986730cf5) (w 0x140c378802301f2 0x11c01180d50982 0xdb405681a901c2 0x3e4013405f804e)) (q (w 0x1840eb85e480c3 0x2b40d480bf0022 0xdc026807b00be 0x1302008c013008e) (w 0x1bc030c0930a06 0x43a02dc36d00b6 0xdb4008805b00c2 0x13403d805f004e)))))) (q (q (q (q (q (w 0x460098047006e 0xe400884af01b9 0x1e404983728023 0x12b401380470022) (w 0x4e0eb80488023 0x14367851d112d 0x79425780a4804f 0x542e94037808e)) (q (w 0x12bc03e800501ba 0x19c31487150aca 0xdc112807b008e 0x4a00ac0110196) (w 0x12b40238015095e 0x72c0c988a48027 0x4400980ad0a3a 0x11c44884ad008e))) (q (q (w 0x60c37740118022 0x5602a86828027 0x162008c4a90021 0x17fc009403786d2) (w 0x1ba406486c08027 0x1c405d80568073 0xdc13580f10732 0xc2c3b7831d06b2)) (q (w 0x13600d803c808f 0x156055827100ad 0x17c2023c887008d 0x3c0044059800a) (w 0xc1c2888051040e 0xde42f6400f8242 0x1dc13b80ef00b2 0x124009822502ae)))) (q (q (q (w 0xd407a8037012e 0xc2402b40138022 0x12625f81070512 0x172028c0110231) (w 0x440df40598022 0x176008819a80b7 0x4f202fc0110379 0x443b340618022)) (q (w 0x1be008878680cf 0x3aa038c011039d 0x440f040738022 0x1e6008808280ef) (w 0x7c203dc01101e9 0x4407b407d8022 0x20e008809a80ff 0xd2042c011012d))) (q (q (w 0x4404740358022 0xce0088032811f 0x92049c0110151 0x4400540258022) (w 0x25600880c28017 0x14c2008c011019d 0x72c382409782ae 0x88c08082508137)) (q (w 0x35c0b8806a813f 0x12c39e81250112 0x244047404b80ea 0x1e406d817303da) (w 0x12a035c00500f6 0x15c05a828b05c6 0x21413882ef00d6 0x23419e404b8022))))) (q (q (q (q (w 0x15bc0cf84a50dee 0x13c410281fb0b56 0x4143ec83790bf6 0x12ac2f8405789d6) (w 0x1a5a02bc057000a 0x1403ac68f094e 0xd402bc05700f3 0x1ec005836d0113)) (q (w 0x12c1388048811b 0xdc1ac800b0616 0x2c046808900f6 0x1b8c25386fe8093) (w 0x22024c0050092 0x12401e404b8ee2 0x2140234049815a 0x4dc2df40478166))) (q (q (w 0x1bb404b85650252 0x2c4400800b1086 0x1a0411280850022 0x1403a803d008e) (w 0x12602d80ad0092 0x4a02ac0b500a9 0x143f78057094e 0x12fc2ee88428027)) (q (w 0x13ac009807b0616 0x11c02a80490016 0x17d405888028027 0x21c37684bf0082) (w 0x1a0418580110016 0x12400980050dca 0x4401d86c88023 0x16402d8079015a)))) (q (q (q (w 0x14062401180a2 0xee05c80348027 0x242020c37501bd 0x94045805d02e2) (w 0x9fc1778025902e 0xc6c0ea803701ca 0x11e0028493092a 0x127418682650095)) (q (w 0x92024c0610642 0x1dc4177849f003e 0x12401b80e504fe 0x7e2058005008e) (w 0x19c37f80410dda 0x960e180110172 0x94020c05b0d01 0x2c01a80b90d2e))) (q (q (w 0x2e434c40258022 0xcec07f40478d2e 0x14401280050022 0x5600a8680804b) (w 0x92024c1750dfd 0x42c018402580b2 0x2c05c807d0bae 0x441ba8047006a)) (q (w 0x13ac012846d0a4e 0x1b940cb86e68097 0x16c00a4055800a 0x12e00883230096) (w 0x32020c33b0081 0x6a401885a70752 0xdd419d86970ea2 0x4400980050fde))))))))) (q (q (q (q (q (q (w 0x104012800b0096 0x2b402c80510022 0x14360801b001b 0x139402f859a8023) (w 0xd7c013848f0926 0x1464008832300aa 0x1b8c00683a70dce 0x1b92008c4a5000a)) (q (w 0x46002801100a2 0x1340064013894e 0x1a02013c03b004b 0x16c1148103041e) (w 0xbc0a585f50b7e 0x1a5c006851906be 0x12ac01a402f80b2 0x44012800b005e))) (q (q (w 0x1a5a008c0510026 0x4c37f402f80b2 0x2dc008c0510022 0xd7c04280fc8027) (w 0x4c36f4031822a 0x9a009c0050cf2 0xfe40094027894a 0x1b9401186df0022)) (q (w 0x1b92009c005004e 0x4c00280270102 0xd9c2b2809e8027 0x20c01885d70bea) (w 0x9c012846d0d02 0x4400581a9001a 0x12ac04d4023800a 0x4c01383a70046)))) (q (q (q (w 0xa2009c051001a 0x341d3809b0042 0x4c013801108da 0x4c2558094801b) (w 0x3602d8005001a 0x34437f80cd0e0d 0x99400b4011801a 0x19c41780610642)) (q (w 0x241ca807e8027 0x141403b8007006e 0x32c38140078526 0x15200bc00d0dba) (w 0x1402886e50192 0x1ec02486c68043 0x8e03e836d0a0a 0x4619180c90021))) (q (q (w 0x18a012c4a70d91 0x2e400982ef003a 0x16fc079806500a6 0x6740d3852d0aee) (w 0x28c1bb884f0ac2 0x42c2fa822309fe 0x175c03b80070526 0x9405c8049008e)) (q (w 0x44056805902ae 0x7a003c00b006a 0x1b1c361801d810a 0x74376401f8016) (w 0x1c00f80b90092 0x8401a80230022 0x4400a800b002e 0x1e01a801700a2))))) (q (q (q (q (w 0x14372833b0071 0x10c0004011801a 0x2b425580108003 0x5610e81c68023) (w 0x34a003c011000d 0x284138857900d6 0x112008c00b0616 0x1a00bc00b0446)) (q (w 0x1f6a003c05b00a2 0x1b34383801d8172 0x34003801b00a2 0x32401e401b800a) (w 0x122404c82e6803f 0x9040388449052a 0xac22d81810e32 0x164288800f009e))) (q (q (w 0xcc004838b00d2 0x26002800b0126 0x1400d801d003d 0x2140768008801f) (w 0x3c02886ff00b6 0x842003c01b000e 0x1c1a004c005001a 0x34004800f80a2)) (q (w 0x3425380388037 0xc053401d800a 0x2b419d801c8007 0x4625d8010803b) (w 0x200bc105002d 0x3ec0a781690032 0x15bc29b8539034a 0x600581570352)))) (q (q (q (w 0x2f4427821f0181 0xe8419283290866 0x163c2cb87f502b2 0x42c0d480010b0e) (w 0xc44440018016 0x16fa001c08500a6 0x3e42eb80030002 0x1bb404e80170bea)) (q (w 0x1bdc3f781a908da 0x2c00982cf0dca 0x88c41f4001800a 0x52001c0a311b6) (w 0x139c1a680bd064e 0x15442c183a1085a 0x15942b5856d0e2a 0x175c039821d0f76))) (q (q (w 0x3e411f85bf0a02 0xc2fa806d073a 0x4c00084b908c2 0x2c3f781a9099a) (w 0xfc01a4001800a 0x14406880ad0002 0x403786808003 0x1c00e8011005a)) (q (w 0xe92000c05b0036 0x1423687db000a 0xe0048001000e 0xd2004c00d001d) (w 0x3fa005c005074a 0x24005800500a2 0x1c23680010006 0xbc25380948003)))))) (w 0x2880050002 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742718 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1513,Z2665,Z3984⟩,⟨(R u65 Z450 65),(R u100 Z1798 100),Z2903,Z4062⟩,⟨Z780,(R u100 Z2054 100),Z3263,Z4163⟩,⟨(R u85 Z1106 85),Z2411,Z3761,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1558,(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨Z528,(R (R u100 Z1868 100) u108 108),(R u121 Z2944 121),Z4085⟩,⟨(R u76 Z821 76),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3310,(R u76 Z821 76)⟩,⟨Z1189,Z2432,Z3880,Z1189⟩⟩,⟨⟨Z141,Z1600,Z2797,Z4025⟩,⟨Z564,(R u101 Z1936 101),(R u121 Z3041 121),Z4125⟩,⟨Z925,(R u101 Z2310 101),Z3465,Z925⟩,⟨(R Z1339 u122 122),Z2541,Z3916,(R Z1339 u122 122)⟩⟩,⟨⟨(R Z297 u69 69),(R u101 (R u65 Z1703 65) 101),Z2849,Z4043⟩,⟨Z671,(R u101 Z1998 101),(R Z3205 u122 122),Z4143⟩,⟨Z989,(R u106 Z2368 106),Z3578,Z989⟩,⟨(R u92 (R u76 Z1436 76) 92),Z2636,Z3963,(R u92 (R u76 Z1436 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1527,Z2678,Z3988⟩,⟨(R u76 Z488 76),Z1808,Z2909,Z4066⟩,⟨Z792,Z2061,Z3294,Z4167⟩,⟨(R u85 Z1111 85),Z2415,Z3784,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1563,(R u101 (R u85 Z2745 85) 101),Z4011⟩,⟨(R u76 Z541 76),(R u101 Z1889 101),(R u58 (R u57 Z2950 57) 58),Z4089⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2179 44),Z3316,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1200,(R u44 Z2453 44),Z3885,Z1200⟩⟩,⟨⟨(R u100 Z174 100),Z1606,Z2804,Z4029⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 Z1940 101),(R u92 Z3096 92),Z4130⟩,⟨Z930,(R u101 Z2322 101),Z3509,Z930⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2586,Z3943,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z331,(R u106 (R u100 Z1752 100) 106),Z2856,Z4047⟩,⟨Z718,Z2011,(R Z3210 u122 122),Z4147⟩,⟨(R Z1014 u28 28),(R u106 Z2372 106),Z3616,(R Z1014 u28 28)⟩,⟨(R u92 Z1442 92),Z2643,Z3967,(R u92 Z1442 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1541,(R u100 Z2685 100),Z3997⟩,⟨(R u76 Z496 76),Z1817,(R u121 Z2936 121),Z4072⟩,⟨Z807,(R u121 Z2102 121),Z3298,Z807⟩,⟨(R u85 Z1166 85),Z2420,Z3826,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1583,Z2765,Z4015⟩,⟨(R u76 Z545 76),(R u101 Z1895 101),(R u121 Z3026 121),Z4096⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2218 u108 108),Z3322,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u121 Z1265 121),(R Z2482 u108 108),Z3899,(R u121 Z1265 121)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z1631 u28 28) u64 64),Z2814,Z4033⟩,⟨Z621,(R u37 Z1960 37),(R u121 Z3138 121),Z4134⟩,⟨Z936,Z2344,Z3521,Z936⟩,⟨(R u92 Z1424 92),(R Z2592 u122 122),Z3952,(R u92 Z1424 92)⟩⟩,⟨⟨Z401,(R u106 Z1756 106),(R Z2883 u64 64),Z4051⟩,⟨Z747,(R u100 Z2044 100),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4153⟩,⟨(R u85 Z1060 85),Z2382,Z3620,(R u85 Z1060 85)⟩,⟨(R u85 Z1490 85),Z2647,Z3973,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1548,(R u100 Z2690 100),Z4001⟩,⟨(R u106 Z503 106),(R u100 Z1850 100),(R u121 Z2940 121),Z4077⟩,⟨(R u76 Z814 76),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3304,(R u76 Z814 76)⟩,⟨(R u85 Z1171 85),Z2426,Z3854,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1595,Z2791,Z4019⟩,⟨Z550,(R u37 Z1908 37),(R u121 Z3036 121),Z4100⟩,⟨Z897,Z2222,Z3341,Z897⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2486 u108 108),Z3905,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨Z261,Z1659,Z2839,Z4037⟩,⟨(R Z666 u69 69),(R u101 Z1988 101),Z3187,Z4138⟩,⟨Z954,(R u106 Z2361 106),Z3568,Z954⟩,⟨(R u92 (R u76 Z1432 76) 92),(R (R Z2616 u49 49) u59 59),Z3959,(R u92 (R u76 Z1432 76) 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1782,Z2891,Z4057⟩,⟨Z775,(R u100 Z2049 100),Z3259,Z4157⟩,⟨(R u85 Z1066 85),Z2392,Z3724,(R u85 Z1066 85)⟩,⟨Z1503,Z2654,Z3980,Z1503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1514,Z2674,Z3985⟩,⟨Z455,(R u100 Z1799 100),Z2906,Z4063⟩,⟨Z785,(R u100 Z2055 100),Z3291,Z4164⟩,⟨(R u85 Z1107 85),Z2412,Z3762,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1559,(R u37 (R u21 Z2716 21) 37),Z4008⟩,⟨Z531,(R (R u100 Z1869 100) u108 108),(R (R u121 Z2945 121) u122 122),Z4086⟩,⟨(R u76 Z822 76),Z2170,Z3312,(R u76 Z822 76)⟩,⟨Z1191,Z2433,Z3881,Z1191⟩⟩,⟨⟨Z147,Z1601,Z2798,Z4026⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1937 101),Z3052,Z4126⟩,⟨Z927,(R u101 Z2311 101),Z3467,Z927⟩,⟨Z1341,Z2570,Z3940,Z1341⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1704 65) 101),Z2851,Z4044⟩,⟨Z694,(R u101 Z1999 101),(R Z3206 u122 122),Z4144⟩,⟨(R Z1010 u28 28),Z2369,Z3579,(R Z1010 u28 28)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z2639,Z3964,(R u92 (R u76 Z1437 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1533,(R u100 Z2679 100),Z3990⟩,⟨(R u106 (R u76 Z489 76) 106),Z1809,Z2910,Z4069⟩,⟨Z793,(R u121 (R u106 Z2093 106) 121),Z3295,Z793⟩,⟨(R u85 Z1112 85),Z2416,Z3787,(R u85 Z1112 85)⟩⟩,⟨⟨Z87,Z1566,(R u101 (R u85 Z2746 85) 101),Z4012⟩,⟨(R u76 Z542 76),(R u101 Z1890 101),(R u58 (R u57 Z2951 57) 58),Z4090⟩,⟨(R u21 (R u1 Z842 1) 21),Z2188,Z3317,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1201,(R Z2459 u64 64),Z3886,Z1201⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1627 u28 28),Z2806,Z4030⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 Z1941 101),(R (R Z3099 u108 108) u122 122),Z4131⟩,⟨Z931,Z2325,Z3510,Z931⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z2588 u122 122),Z3944,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z333,(R u106 (R u100 Z1753 100) 106),Z2858,Z4048⟩,⟨Z719,Z2031,Z3211,Z4149⟩,⟨(R Z1015 u28 28),(R u106 Z2373 106),Z3617,(R Z1015 u28 28)⟩,⟨(R u85 Z1475 85),Z2644,Z3968,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1544,(R u100 Z2687 100),Z3998⟩,⟨(R u106 (R u76 Z498 76) 106),(R u100 Z1845 100),(R u121 Z2937 121),Z4074⟩,⟨(R u76 Z808 76),(R u121 Z2106 121),Z3301,(R u76 Z808 76)⟩,⟨(R u85 Z1167 85),Z2421,Z3829,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1588,Z2766,Z4016⟩,⟨(R u76 Z546 76),(R u101 Z1896 101),(R u121 Z3027 121),Z4097⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2219 u108 108),Z3325,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 Z1271 121),(R Z2483 u108 108),Z3900,(R u121 Z1271 121)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z1632 u28 28) u64 64),Z2815,Z4034⟩,⟨Z622,(R u101 Z1985 101),(R u121 Z3144 121),Z4135⟩,⟨Z941,Z2345,Z3524,Z941⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z2593 u122 122),Z3953,(R u92 (R u76 Z1426 76) 92)⟩⟩,⟨⟨Z402,Z1757,(R Z2884 u64 64),Z4052⟩,⟨Z749,Z2045,(R (R Z3236 u59 59) u64 64),Z4154⟩,⟨(R u85 Z1062 85),Z2385,Z3668,(R u85 Z1062 85)⟩,⟨(R u85 Z1493 85),Z2648,Z3974,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1550,(R u100 Z2692 100),Z4002⟩,⟨(R u106 Z504 106),(R u100 Z1856 100),(R u121 Z2941 121),Z4078⟩,⟨(R u76 Z816 76),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3306,(R u76 Z816 76)⟩,⟨Z1180,Z2427,Z3861,Z1180⟩⟩,⟨⟨(R u65 Z129 65),Z1597,Z2793,Z4020⟩,⟨Z551,(R u101 Z1932 101),(R u121 Z3037 121),Z4101⟩,⟨Z898,(R u44 Z2229 44),Z3351,Z898⟩,⟨(R u92 Z1325 92),(R Z2487 u108 108),Z3908,(R u92 Z1325 92)⟩⟩,⟨⟨Z262,(R u37 (R u1 Z1672 1) 37),Z2840,Z4040⟩,⟨(R Z668 u69 69),(R u101 Z1995 101),Z3198,Z4139⟩,⟨Z981,(R u106 Z2362 106),Z3572,Z981⟩,⟨(R u92 Z1433 92),(R (R Z2618 u49 49) u59 59),Z3960,(R u92 Z1433 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1785,Z2893,Z4058⟩,⟨Z776,(R u100 Z2050 100),Z3260,Z4159⟩,⟨(R u85 Z1068 85),Z2394,Z3727,(R u85 Z1068 85)⟩,⟨Z1504,Z2656,Z3981,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1515,Z2675,Z3986⟩,⟨Z459,(R u100 Z1800 100),Z2907,Z4064⟩,⟨Z787,(R u100 Z2056 100),Z3292,Z4165⟩,⟨(R u85 Z1108 85),Z2413,Z3763,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1560,(R u101 (R u85 Z2736 85) 101),Z4009⟩,⟨Z532,(R (R u100 Z1870 100) u108 108),(R u58 (R u57 Z2947 57) 58),Z4087⟩,⟨Z827,(R u44 Z2175 44),Z3314,Z827⟩,⟨Z1197,Z2434,Z3883,Z1197⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1602,Z2802,Z4027⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 Z1938 101),(R u92 Z3085 92),Z4128⟩,⟨Z928,(R u101 Z2317 101),Z3491,Z928⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2579,Z3941,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z300,(R u106 (R u100 Z1749 100) 106),Z2852,Z4045⟩,⟨Z697,(R u101 Z2000 101),(R Z3207 u122 122),Z4145⟩,⟨(R Z1011 u28 28),Z2370,Z3614,(R Z1011 u28 28)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z2641,Z3965,(R u92 (R u76 Z1439 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1537,(R u100 Z2681 100),Z3991⟩,⟨(R u106 Z492 106),Z1810,Z2911,Z4070⟩,⟨Z797,(R u121 (R u106 Z2096 106) 121),Z3296,Z797⟩,⟨(R u85 Z1156 85),Z2417,Z3789,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1571,Z2753,Z4013⟩,⟨(R u76 Z543 76),(R u101 Z1891 101),(R u58 (R u57 Z2953 57) 58),Z4092⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2196 u41 41) u59 59),Z3318,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1202,Z2463,Z3896,Z1202⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1628 u28 28) u64 64),Z2811,Z4031⟩,⟨(R (R u76 Z613 76) u108 108),Z1957,(R u121 Z3132 121),Z4132⟩,⟨Z932,Z2329,Z3512,Z932⟩,⟨Z1393,(R Z2589 u122 122),Z3947,Z1393⟩⟩,⟨⟨Z335,(R u100 Z1754 100),Z2859,Z4049⟩,⟨Z720,(R u100 Z2042 100),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4151⟩,⟨(R u92 Z1029 92),(R u106 Z2374 106),Z3618,(R u92 Z1029 92)⟩,⟨(R u85 Z1481 85),Z2645,Z3971,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1545,Z2688,Z3999⟩,⟨(R u106 (R u76 Z500 76) 106),(R u100 Z1847 100),(R u121 Z2938 121),Z4075⟩,⟨(R u76 Z810 76),(R u106 Z2150 106),Z3302,(R u76 Z810 76)⟩,⟨(R u85 Z1168 85),Z2424,Z3830,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1589,Z2768,Z4017⟩,⟨(R u76 Z547 76),(R u101 Z1898 101),(R u121 Z3028 121),Z4098⟩,⟨Z883,(R Z2220 u108 108),Z3333,Z883⟩,⟨Z1282,(R Z2484 u108 108),Z3901,Z1282⟩⟩,⟨⟨(R u100 Z186 100),(R u92 Z1633 92),Z2837,Z4035⟩,⟨Z645,(R u101 Z1986 101),Z3158,Z4136⟩,⟨Z944,(R u106 Z2356 106),Z3563,Z944⟩,⟨(R u92 Z1427 92),Z2594,Z3954,(R u92 Z1427 92)⟩⟩,⟨⟨Z404,(R u106 Z1758 106),(R Z2885 u64 64),Z4055⟩,⟨Z753,Z2046,Z3245,Z4155⟩,⟨(R u85 Z1064 85),Z2388,Z3719,(R u85 Z1064 85)⟩,⟨Z1500,Z2651,Z3978,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R u100 Z2693 100),Z4003⟩,⟨(R u106 Z505 106),(R (R u100 Z1865 100) u108 108),(R u121 Z2942 121),Z4083⟩,⟨Z819,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3307,Z819⟩,⟨Z1182,Z2428,Z3874,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1598,Z2794,Z4021⟩,⟨Z555,(R u101 Z1933 101),(R u121 Z3038 121),Z4102⟩,⟨Z906,(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3388,Z906⟩,⟨(R u92 Z1326 92),(R u121 Z2516 121),Z3914,(R u92 Z1326 92)⟩⟩,⟨⟨Z291,(R u101 (R u65 Z1692 65) 101),Z2841,Z4041⟩,⟨(R Z669 u69 69),(R u101 Z1996 101),Z3200,Z4140⟩,⟨Z983,(R u106 Z2366 106),Z3575,Z983⟩,⟨(R u92 (R u76 Z1434 76) 92),(R Z2619 u59 59),Z3961,(R u92 (R u76 Z1434 76) 92)⟩⟩,⟨⟨(R u65 Z443 65),(R u100 Z1796 100),Z2898,Z4060⟩,⟨Z777,Z2051,Z3261,Z4161⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2401,Z3756,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1511,Z2660,Z3982,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1516,(R u100 Z2676 100),Z3987⟩,⟨(R u76 Z486 76),(R u100 Z1801 100),Z2908,Z4065⟩,⟨Z791,Z2057,Z3293,Z4166⟩,⟨(R u85 Z1109 85),Z2414,Z3764,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1562,(R u101 (R u85 Z2742 85) 101),Z4010⟩,⟨(R u76 Z539 76),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2948 57) 58),Z4088⟩,⟨Z830,(R u44 Z2177 44),Z3315,Z830⟩,⟨Z1199,Z2435,Z3884,Z1199⟩⟩,⟨⟨(R u76 Z172 76),Z1604,Z2803,Z4028⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 Z1939 101),(R u92 Z3087 92),Z4129⟩,⟨Z929,(R u101 Z2320 101),Z3508,Z929⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2580,Z3942,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R Z323 u5 5),(R u100 Z1750 100),Z2855,Z4046⟩,⟨Z701,Z2009,(R Z3209 u122 122),Z4146⟩,⟨(R Z1013 u28 28),Z2371,Z3615,(R Z1013 u28 28)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z2642,Z3966,(R u92 (R u76 Z1440 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1539,Z2684,Z3992⟩,⟨(R u106 Z495 106),Z1811,(R u121 Z2935 121),Z4071⟩,⟨(R u76 Z804 76),(R u121 (R u106 Z2100 106) 121),Z3297,(R u76 Z804 76)⟩,⟨(R u85 Z1158 85),Z2418,Z3792,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1572,Z2764,Z4014⟩,⟨(R u76 Z544 76),(R u101 Z1894 101),(R u58 (R u57 Z2955 57) 58),Z4095⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2217 u108 108),Z3321,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1229,Z2470,Z3898,Z1229⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1629 u28 28) u64 64),Z2813,Z4032⟩,⟨Z618,Z1958,(R u121 Z3137 121),Z4133⟩,⟨Z933,Z2333,Z3515,Z933⟩,⟨(R u92 (R u76 Z1423 76) 92),(R Z2591 u122 122),Z3948,(R u92 (R u76 Z1423 76) 92)⟩⟩,⟨⟨Z344,(R u106 Z1755 106),(R Z2881 u64 64),Z4050⟩,⟨Z723,(R u100 Z2043 100),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4152⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2379,Z3619,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1487 85),Z2646,Z3972,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨Z35,Z1547,(R u100 Z2689 100),Z4000⟩,⟨(R u106 (R u76 Z501 76) 106),(R u100 Z1848 100),(R u121 Z2939 121),Z4076⟩,⟨Z813,(R u106 Z2161 106),Z3303,Z813⟩,⟨(R u85 Z1170 85),Z2425,Z3832,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1592,Z2790,Z4018⟩,⟨(R u76 Z548 76),(R u101 (R Z1904 u69 69) 101),(R u121 Z3029 121),Z4099⟩,⟨Z894,(R Z2221 u108 108),Z3339,Z894⟩,⟨Z1288,Z2485,Z3903,Z1288⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u92 Z1651 92),Z2838,Z4036⟩,⟨(R Z665 u69 69),(R u101 Z1987 101),(R (R Z3182 u61 61) u64 64),Z4137⟩,⟨Z945,Z2358,Z3564,Z945⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R Z2615 u49 49) u59 59),Z3958,(R u92 (R u76 Z1430 76) 92)⟩⟩,⟨⟨Z405,Z1765,Z2886,Z4056⟩,⟨Z772,(R u100 Z2048 100),Z3258,Z4156⟩,⟨(R u85 Z1065 85),Z2389,Z3722,(R u85 Z1065 85)⟩,⟨Z1501,Z2652,Z3979,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1554,Z2695,Z4004⟩,⟨Z512,(R (R u100 Z1866 100) u108 108),(R u121 Z2943 121),Z4084⟩,⟨(R u76 Z820 76),(R (R u106 Z2168 106) u122 122),Z3309,(R u76 Z820 76)⟩,⟨Z1187,Z2431,Z3875,Z1187⟩⟩,⟨⟨Z139,Z1599,Z2796,Z4024⟩,⟨Z556,(R u101 Z1934 101),(R u121 Z3039 121),Z4124⟩,⟨Z922,(R u101 Z2304 101),Z3458,Z922⟩,⟨(R u92 Z1328 92),Z2537,Z3915,(R u92 Z1328 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1698 65) 101),Z2842,Z4042⟩,⟨(R Z670 u69 69),(R u101 Z1997 101),Z3204,Z4141⟩,⟨Z984,(R u106 Z2367 106),Z3577,Z984⟩,⟨(R u92 Z1435 92),Z2630,Z3962,(R u92 Z1435 92)⟩⟩,⟨⟨(R u65 Z449 65),(R u100 Z1797 100),Z2899,Z4061⟩,⟨Z779,Z2052,Z3262,Z4162⟩,⟨(R u85 Z1103 85),Z2409,Z3758,(R u85 Z1103 85)⟩,⟨Z1512,Z2662,Z3983,Z1512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
