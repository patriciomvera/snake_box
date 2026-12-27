import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2297815 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 88521223381137) (lf 12027664488512367419398) (lf 69826572574823)) (node (lf 92919001325701) (lf 1417261) (lf 100949364644900102929432590) (lf 140754603065566)) (node (lf 15944596496389) (lf 106114751733905) (lf 118761685827734) (lf 3244331)) (node (lf 12550643867) (lf 103916332482716) (lf 17114587343) (lf 3178845))) (node (node (lf 10000343173) (lf 303109) (lf 1477224663142154308) (lf 140203773452463)) (node (lf 112709673787525) (lf 15906349229) (lf 53331750412305) (lf 3227907)) (node (lf 30238247673863) (lf 169328817504276) (lf 6241869907) (lf 3473719)) (node (lf 121506572230797) (lf 106115691372719) (lf 141302345441441) (lf 3457381))) (node (node (lf 11208302727) (lf 100617059377319) (lf 1695949) (lf 9445818464107210014928)) (node (lf 11745222791) (lf 16040583343) (lf 123709085573265) (lf 3211535)) (node (lf 118209782161559) (lf 106115288604825) (lf 123709890977949) (lf 3547567)) (node (lf 14966546575) (lf 1441187619047702560) (lf 1612349146651181126) (lf 3457393))) (node (node (lf 40133852209157) (lf 101716705222823) (lf 15906513101) (lf 8523833435)) (node (lf 7674638247921714299016) (lf 62126769446929) (lf 6107586579) (lf 3391773)) (node (lf 1261021641035644936) (lf 35738222026781) (lf 12913288357382577635406) (lf 3260747)) (node (lf 35736342700049) (lf 5167980613) (lf 131957033582760) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 1572928) (lf 1204357) (lf 1204357)) (lf 123705863938193) (lf 127008023060679) (lf 69826572574767)) (node (lf 110511187435657) (lf 7315267629) (lf 14027448463) (lf 140203706269886)) (node (lf 10182728842672787832836) (lf 8855234388183685070992) (lf 14564384969) (lf 3178801)) (node (lf 12550627475) (lf 69823350956091) (lf 53332690051105) (lf 3293535))) (node (node (lf 11074117765) (lf 11544076420) (lf 1477224663142137864) (lf 62129856946225)) (node (lf 95118293049477) (lf 3288719399) (lf 62128917192781) (lf 3326211)) (node (lf 47832446984199) (lf 1396149973036711958) (lf 14832853147) (lf 3522875)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 9445746397716005126304) (lf 3408231))) (node (node (lf 13355835527) (lf 127004935774343) (lf 1679437) (lf 9445818464106941382832)) (node (lf 1187857) (lf 35737416622121) (lf 114912724066449) (lf 3227925)) (node (lf 12282159239) (lf 105565532782744) (lf 123709890863261) (lf 3342661)) (node (lf 999887088542466190) (lf 106115691421881) (lf 131407277777095) (lf 3391859))) (node (node (lf 40134926016521) (lf 8560118009301034123428) (lf 14832738445) (lf 7315628093)) (node (lf 1204243) (lf 106114751783081) (lf 120960776175764) (lf 3293473)) (node (lf 119309428007063) (lf 4362575917) (lf 123710025162959) (lf 3490125)) (node (lf 10625612834976674545680) (lf 13758963909) (lf 925805) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 1835104) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 127007486173319) (lf 13503584177088541343790)) (node (lf 7379454317793297612932) (lf 7315234829) (lf 16040845519) (lf 141303419248833)) (node (lf 86321931657349) (lf 3959873587) (lf 119311441666201) (lf 3391797)) (node (lf 1286173) (lf 69823216705591) (lf 1585320401457348640) (lf 3440993))) (node (node (lf 1105927) (lf 30239321546759) (lf 8560262142083443769540) (lf 13577312605488510795824)) (node (lf 918828892453707908) (lf 7449468967) (lf 62127843385361) (lf 3482023)) (node (lf 10268893331) (lf 855785096552431766) (lf 6510321755) (lf 3326271)) (node (lf 8117414157133615890572) (lf 17114325179) (lf 7315431461) (lf 3211631))) (node (node (lf 7305658333200028598407) (lf 1035923583082487942) (lf 5436448781) (lf 1007667)) (node (lf 82208726765350394861289480) (lf 62126769446959) (lf 132506252353737) (lf 3375385)) (node (lf 7896026202252887867526) (lf 8254906427) (lf 53332690034775) (lf 3375433)) (node (lf 999903581216882830) (lf 141300197695665) (lf 1071984270166769830) (lf 3449251))) (node (node (lf 92918464454791) (lf 8560118009301034107016) (lf 5436465223) (lf 1711434935858593852)) (node (lf 10134659219) (lf 132504104607919) (lf 1540282755446358086) (lf 3326247)) (node (lf 7969822186296669536392) (lf 4362575917) (lf 15101321423) (lf 3359063)) (node (lf 12953329821) (lf 112163609419908) (lf 893005) (lf 3539327)))) (node (node (node (lf 2483200005) (lf 2751766533) (lf 1035941177416278150) (lf 132507192058031)) (node (lf 42333143965709) (lf 12684992677) (lf 1712209) (lf 141303352131776)) (node (lf 702645114753925252) (lf 169328817618980) (lf 123709622395033) (lf 3522869)) (node (lf 85837127663781805736280076) (lf 11732696719070832541742) (lf 123710025212113) (lf 3539297))) (node (node (lf 2617434119) (lf 56628540137479) (lf 8560262142083443753096) (lf 141303419363537)) (node (lf 96216999387271) (lf 16040468655) (lf 123709085573321) (lf 3178761)) (node (lf 12282175639) (lf 104465886920854) (lf 6510321693) (lf 3440961)) (node (lf 14966595735) (lf 17114325167) (lf 195720318058532) (lf 3342703))) (node (node (lf 22541666164743) (lf 1333091880732508196) (lf 7315496973) (lf 1666398938913718322)) (node (lf 114908697059469) (lf 62126769446957) (lf 8855446076609906966728) (lf 3490073)) (node (lf 18143619751945) (lf 12819325083) (lf 69825498701903) (lf 3539273)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 132506789404873) (lf 3391869))) (node (node (lf 110512261111943) (lf 1433773) (lf 7449731143) (lf 1720444884832075870)) (node (lf 1220629) (lf 132503030833321) (lf 12617996332616565440534) (lf 3457321)) (node (lf 1270046982634954770) (lf 106115557187741) (lf 17114587355) (lf 3490135)) (node (lf 15100813465) (lf 56630687899719) (lf 16108069036) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 1490998) (lf 155655) (lf 155655)) (lf 106113677893785) (lf 12027736546106405347334) (lf 62129856897103)) (node (lf 110511187370117) (lf 3288703013) (lf 14027448519) (lf 140754603065534)) (node (lf 1946361877) (lf 132504104607913) (lf 999917878962077846) (lf 3260715)) (node (lf 14698127515) (lf 105565801250972) (lf 9371954918371161194702) (lf 3277149))) (node (node (lf 11074084997) (lf 95119098552453) (lf 12101424440460528091144) (lf 1080995317645164718)) (node (lf 95118293082253) (lf 15906218125) (lf 53331750395977) (lf 3252619)) (node (lf 47830433718279) (lf 1499191) (lf 8255152219) (lf 3506487)) (node (lf 121508719730843) (lf 12953575607) (lf 9445746397716005191888) (lf 3506533))) (node (node (lf 13355786375) (lf 127005338443943) (lf 1794253) (lf 9445818464107210014896)) (node (lf 13892706439) (lf 16040452239) (lf 132505178595473) (lf 3457297)) (node (lf 12282159251) (lf 105565532897448) (lf 14832853149) (lf 3178821)) (node (lf 12819030159) (lf 11806208975238779502624) (lf 1612349146651181094) (lf 3482023))) (node (node (lf 40134925950981) (lf 128105521160359) (lf 14027432077) (lf 8523833403)) (node (lf 7674638256168252850316) (lf 91880723694654925561987088) (lf 1810649) (lf 3490077)) (node (lf 1261025489527685128) (lf 4362575931) (lf 123710025195735) (lf 3293515)) (node (lf 53328528744465) (lf 42336097181701) (lf 128108541313192) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 118210990497927) (lf 69826438291535)) (node (lf 110512261177481) (lf 4094009381) (lf 14966972615) (lf 141304358904033)) (node (lf 86321931657363) (lf 450611) (lf 14564384921) (lf 3211569)) (node (lf 14698111123) (lf 35738356211759) (lf 53332689952801) (lf 3318163))) (node (node (lf 13221601413) (lf 1368103) (lf 110514274869385) (lf 1657386792662171728)) (node (lf 112710479093893) (lf 4228259887) (lf 53331750395921) (lf 3350935)) (node (lf 10256632912558071889926) (lf 1396146124410372118) (lf 14967070875) (lf 3211583)) (node (lf 8117414157133615939732) (lf 17114341567) (lf 9445746397715736690848) (lf 3424615))) (node (node (lf 11208417415) (lf 100617059360903) (lf 5436448837) (lf 9445818463007429755056)) (node (lf 26940249612297) (lf 26941189333009) (lf 132506252353741) (lf 3211543)) (node (lf 14429642887) (lf 4228358203) (lf 14832738461) (lf 3211591)) (node (lf 999903581619568790) (lf 141300197744825) (lf 131407143297191) (lf 3473779))) (node (node (lf 40134926082057) (lf 8560081976655523119240) (lf 15906480269) (lf 208915397443676)) (node (lf 1543675923) (lf 97318524493969) (lf 1761367) (lf 3211559)) (node (lf 6789122479188201341064) (lf 4362575901) (lf 140202833862871) (lf 3359055)) (node (lf 10625756967207516209168) (lf 112713432342661) (lf 7584194637) (lf 3441023)))) (node (node (node (node (lf 2483101701) (lf 1884262) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 127008023044231) (lf 13503584176538181550126)) (node (lf 7379454317793767399558) (lf 12685025453) (lf 14966972559) (lf 141304291786976)) (node (lf 10537345173) (lf 3691405331) (lf 15101272265) (lf 3424565)) (node (lf 51129505521685) (lf 69823216672815) (lf 12986944728738600452128) (lf 3473761))) (node (node (lf 1543577607) (lf 56628540153895) (lf 7969930299079227113608) (lf 1657386792661942320)) (node (lf 1171471) (lf 4228243471) (lf 62128917192721) (lf 3514795)) (node (lf 100615582834835) (lf 104465954168998) (lf 6241869853) (lf 3350935)) (node (lf 10805797015) (lf 12819292335) (lf 195720318304324) (lf 3244399))) (node (node (lf 1122313) (lf 1035927981531652230) (lf 6241755205) (lf 811091)) (node (lf 82209907429036952849072136) (lf 35737416605737) (lf 123709085524113) (lf 3408153)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3408201)) (node (lf 1318945) (lf 7121298999747529801888) (lf 127558852591782) (lf 3187075))) (node (node (lf 110510650499207) (lf 385069) (lf 6376005711) (lf 208914457788476)) (node (lf 10403094675) (lf 132503030849681) (lf 1540282755446358038) (lf 3375401)) (node (lf 7969822190145161576584) (lf 4362575901) (lf 17114603743) (lf 3408215)) (node (lf 15100813469) (lf 1630279) (lf 892973) (lf 85771570872336)))) (node (node (node (lf 4630683653) (lf 335909) (lf 1035945575462789254) (lf 140203907735759)) (node (lf 9887797121270329483268) (lf 11611185293) (lf 53331750412361) (lf 3162371)) (node (lf 1237015) (lf 169328817618964) (lf 1008925627905540248) (lf 3359031)) (node (lf 85837127663781805736230924) (lf 106115691405495) (lf 141302345490649) (lf 3375461))) (node (node (lf 4764917767) (lf 10846928735012546469894) (lf 647245) (lf 141303419363505)) (node (lf 113809185431687) (lf 12819226791) (lf 132505178595529) (lf 3227913)) (node (lf 14429659287) (lf 106115288719529) (lf 6241755165) (lf 3473729)) (node (lf 10403111055) (lf 1581121) (lf 1892455) (lf 3375473))) (node (node (lf 40133852209159) (lf 1333088032240467976) (lf 100344827939109294114897932) (lf 1040507)) (node (lf 114910844559503) (lf 35737416572945) (lf 8855378520966094717072) (lf 3522841)) (node (lf 10330320810210796666888) (lf 104466222637210) (lf 69825364451415) (lf 3162443)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 132506789404841) (lf 3416479))) (node (node (lf 84122371432581) (lf 1532077) (lf 5302181903) (lf 1720444884832075838)) (node (lf 15944596496403) (lf 106114751766673) (lf 122060287959238) (lf 3522857)) (node (lf 1270064574820999186) (lf 106115557073053) (lf 140202699579599) (lf 3539287)) (node (lf 12953329809) (lf 47833655336967) (lf 131957301805228) (lf 1277980))))) (node (node (node (node (node (lf 141838207991812) (lf 139650191573046) (lf 141838207991812) (lf 141838207991812)) (lf 123705863938201) (lf 118211393167559) (lf 62129856897071)) (node (lf 110512261111941) (lf 4094042157) (lf 14966989007) (lf 140754602934462)) (node (lf 1677893637) (lf 132503030800529) (lf 122060220711062) (lf 3309867)) (node (lf 120407060603027) (lf 1564735) (lf 1843297) (lf 3342685))) (node (node (lf 13221568645) (lf 11544101029) (lf 1477220814650114056) (lf 1144045712428351662)) (node (lf 112710479126669) (lf 8707709976289488437388) (lf 62127843418185) (lf 3260675)) (node (lf 47832447000599) (lf 34638307581975) (lf 6376087635) (lf 3522871)) (node (lf 121506572181645) (lf 140200686117047) (lf 8302034753247350751392) (lf 3539301))) (node (node (lf 10134610055) (lf 100616656707719) (lf 1794255) (lf 8892402629997261095088)) (node (lf 13892968591) (lf 8781505959783715618958) (lf 123709085556937) (lf 3490067)) (node (lf 14429642899) (lf 105565532897432) (lf 15101305037) (lf 3227973)) (node (lf 14966513807) (lf 1441187619047604256) (lf 1612345298024710182) (lf 3539313))) (node (node (lf 22541666230281) (lf 128105521225897) (lf 15906480325) (lf 8255135803)) (node (lf 7674638256168252850312) (lf 91882494582086001678942224) (lf 14564237461) (lf 3522845)) (node (lf 1261025489527668744) (lf 499771) (lf 140202833862875) (lf 3342667)) (node (lf 53330676293657) (lf 4899512325) (lf 131957033337000) (lf 3359103)))) (node (node (node (node (lf 9798992004) (lf 1638472) (lf 9798992004) (lf 9798992004)) (lf 106113677861009) (lf 127007083520135) (lf 69826438291503)) (node (lf 110512261243017) (lf 7315234853) (lf 16040714439) (lf 141304358904001)) (node (lf 10268876947) (lf 483379) (lf 123709622509769) (lf 3326257)) (node (lf 14698373275) (lf 69823350956087) (lf 53332555735073) (lf 3375457))) (node (node (lf 11074183301) (lf 30239724216359) (lf 114912455598217) (lf 1657386792662171696)) (node (lf 112711552966797) (lf 7449485359) (lf 62128917192777) (lf 3416479)) (node (lf 10256777027746147745798) (lf 1396149973036613654) (lf 122060556427418) (lf 3277119)) (node (lf 8117414157133615939724) (lf 12819325111) (lf 9445746396616225063072) (lf 3457383))) (node (node (lf 13355901063) (lf 127005875364007) (lf 6241787981) (lf 1007715)) (node (lf 44532435656713) (lf 62125695688745) (lf 123709085556881) (lf 3277079)) (node (lf 14429905047) (lf 4094124083) (lf 1008927827197264028) (lf 3227975)) (node (lf 999903581619568782) (lf 106115557171377) (lf 130857454854342) (lf 3539315))) (node (node (lf 79791760605864921497911300) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 208915397443644)) (node (lf 1812127763) (lf 132503030849705) (lf 47834326425623) (lf 3227943)) (node (lf 7969714099905612644488) (lf 532541) (lf 15101321431) (lf 3178833)) (node (lf 10805813401) (lf 13490495621) (lf 7584194637) (lf 3473791)))) (node (node (node (node (lf 4630585349) (lf 1966192) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 1035945575865450695) (lf 140203907735783)) (node (lf 7379454317793767399556) (lf 11879686285) (lf 16040714383) (lf 141304291786944)) (node (lf 10268876933) (lf 4094058533) (lf 15101272217) (lf 3473717)) (node (lf 85835946946058649289785356) (lf 11732417495893935570990) (lf 1585320401457250336) (lf 3490145))) (node (node (lf 2617319431) (lf 56627600613383) (lf 8560262138234951729288) (lf 1657386792527724592)) (node (lf 1216014783430647814) (lf 7449600047) (lf 101553901283135817486237712) (lf 3547567)) (node (lf 118207768879251) (lf 104465954168982) (lf 6510321741) (lf 3375425)) (node (lf 14966595739) (lf 140200551833775) (lf 195720318304292) (lf 3285391))) (node (node (lf 13745036271623) (lf 1384489) (lf 7315497029) (lf 811059)) (node (lf 82209907429036952849055752) (lf 62125695672361) (lf 132505178546321) (lf 3424537)) (node (lf 18143619768341) (lf 12819341499) (lf 53332690001999) (lf 3424585)) (node (lf 18143888220177) (lf 9445602264933595545776) (lf 1071984270166769830) (lf 3219847))) (node (node (lf 92919001325703) (lf 483375) (lf 7449747535) (lf 2089087)) (node (lf 10403111059) (lf 106114751766697) (lf 1540278906820018198) (lf 3408169)) (node (lf 7969822190145161560200) (lf 499757) (lf 140202699612375) (lf 3424599)) (node (lf 10805780625) (lf 47834058006599) (lf 7315497005) (lf 1179664)))) (node (node (node (lf 4630814725) (lf 3020201989) (lf 1646665) (lf 140203907735727)) (node (lf 86321394720901) (lf 15906218149) (lf 62127843434569) (lf 3187075)) (node (lf 30238247673875) (lf 169328146415636) (lf 1794139) (lf 3408183)) (node (lf 121506572230805) (lf 12953575611) (lf 141302345474257) (lf 3391845))) (node (node (lf 4765048839) (lf 10847144907794660253702) (lf 745549) (lf 141303419347177)) (node (lf 11745239183) (lf 11745419407) (lf 114912858284177) (lf 3244301)) (node (lf 100615582834823) (lf 106115288719513) (lf 12839366271999406604316) (lf 3506497)) (node (lf 12819062935) (lf 35738356162593) (lf 61029808365607) (lf 3408241))) (node (node (lf 13745036271621) (lf 1333091880732508168) (lf 14027432133) (lf 1007707)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 6107619411) (lf 3195163)) (node (lf 10330320810210796666888) (lf 1548349) (lf 69825364418639) (lf 3195211)) (node (lf 53328528777233) (lf 9445602263833815416992) (lf 128108608430249) (lf 3441021))) (node (node (lf 92918464454789) (lf 1532079) (lf 7449862223) (lf 1720444884831944766)) (node (lf 1677893651) (lf 132504104607917) (lf 999917878962077846) (lf 3162411)) (node (lf 1270064576834265106) (lf 105565801365676) (lf 14967038159) (lf 3359067)) (node (lf 15100813457) (lf 56630687948871) (lf 15906472108) (lf 123156577386536))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 106113677893777) (lf 127007486189767) (lf 69826572574799)) (node (lf 92919001391241) (lf 3288702989) (lf 16040730831) (lf 1153061708313116862)) (node (lf 1946329093) (lf 132504104607889) (lf 15101272279) (lf 3326251)) (node (lf 120409073885339) (lf 35738356244535) (lf 53332690051153) (lf 3211615))) (node (node (lf 10000375941) (lf 11275640964) (lf 1477224663142154248) (lf 1974385)) (node (lf 112711552868493) (lf 1433647) (lf 44535388905489) (lf 3293443)) (node (lf 47832446984211) (lf 1396149973036711974) (lf 104576584825608357357961242) (lf 3391803)) (node (lf 6936696433977169445004) (lf 12953575599) (lf 9445746397716005191840) (lf 3359079))) (node (node (lf 11208351879) (lf 127005875314855) (lf 14631420108) (lf 9445818464107209818288)) (node (lf 927837190414786694) (lf 1450033) (lf 132505178579145) (lf 3178773)) (node (lf 118209782145171) (lf 101717040758936) (lf 15101304989) (lf 3293509)) (node (lf 855771900466610318) (lf 1441187618913386528) (lf 1612349146650951718) (lf 3359091))) (node (node (lf 40133852274697) (lf 6789194545579406164104) (lf 13758931085) (lf 8255283261)) (node (lf 7674638256168252833928) (lf 91882494649641645491191824) (lf 1777813) (lf 3277089)) (node (lf 101715094462613) (lf 4094124061) (lf 15101321435) (lf 3391821)) (node (lf 53330676293649) (lf 1459208065542299652) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 1753174) (lf 1089541) (lf 1089541)) (lf 123705863905425) (lf 127008023109831) (lf 13503521126143398363182)) (node (lf 7379454313395251101828) (lf 7315365933) (lf 13893165199) (lf 141304358772929)) (node (lf 10537312403) (lf 417811) (lf 123709622509721) (lf 3375413)) (node (lf 981886983818403986) (lf 69823350956079) (lf 1585320401457348688) (lf 3408225))) (node (node (lf 7231862348606289805445) (lf 56628003282983) (lf 128106595131529) (lf 13577312605488510795824)) (node (lf 918828891648401540) (lf 4228243495) (lf 53331750363153) (lf 3449251)) (node (lf 10256777044238822162438) (lf 105015777091751) (lf 1810525) (lf 3309887)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 843875) (lf 3539303))) (node (node (lf 13356032135) (lf 127005875298439) (lf 7315529805) (lf 1007699)) (node (lf 44533509398537) (lf 35737416622097) (lf 132505178579089) (lf 3326231)) (node (lf 118209782145159) (lf 4228341787) (lf 1826911) (lf 3293511)) (node (lf 999903581619536014) (lf 141300197728441) (lf 130857454854310) (lf 3252619))) (node (node (lf 84122371432583) (lf 8560118009301034123400) (lf 1695823) (lf 208915397312572)) (node (lf 82814444134824463330082835) (lf 106114751783057) (lf 52232641372183) (lf 3309863)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 140202833862863) (lf 3293521)) (node (lf 10805813393) (lf 13758931077) (lf 7584194605) (lf 3506559)))) (node (node (node (node (lf 2483134469) (lf 2080894) (lf 2483134469) (lf 2483134469)) (lf 3020234789) (lf 963883583378350214) (lf 132507192058063)) (node (lf 1155085) (lf 15906250925) (lf 8781650092566125265038) (lf 141304291655872)) (node (lf 10537312389) (lf 4093943829) (lf 14564270233) (lf 3506485)) (node (lf 85837127663781805736280084) (lf 11732696719620923932718) (lf 1585320401323032608) (lf 3514795))) (node (node (lf 4764803079) (lf 56628540203047) (lf 8560262142083443769480) (lf 141303419363561)) (node (lf 9731956871) (lf 11879702695) (lf 101553901350691461298487312) (lf 3383707)) (node (lf 10268893319) (lf 101167352037526) (lf 53332555702301) (lf 3408193)) (node (lf 10805764239) (lf 17114325175) (lf 195719646969892) (lf 3309935))) (node (node (lf 40133315338247) (lf 26940786663461) (lf 7315628109) (lf 679987)) (node (lf 97316511015053) (lf 35737416605713) (lf 132506252353681) (lf 3473689)) (node (lf 13745439023113) (lf 12685107355) (lf 69825498701911) (lf 3457353)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 130857387475110) (lf 3375485))) (node (node (lf 110511187370119) (lf 163831125229612) (lf 6375989319) (lf 69826438225983)) (node (lf 84672462880915) (lf 97318390276241) (lf 1540282755446259734) (lf 3424553)) (node (lf 1269787) (lf 499741) (lf 14967070935) (lf 3473751)) (node (lf 12953329817) (lf 56630151028807) (lf 132507057627309) (lf 1245208)))) (node (node (node (lf 9463472261) (lf 368677) (lf 40136939708425) (lf 140203773452495)) (node (lf 95117487743109) (lf 12684992653) (lf 62128917192783) (lf 3195139)) (node (lf 47830433718291) (lf 1387141673934684180) (lf 6376104027) (lf 3424567)) (node (lf 103914386186381) (lf 140200686117051) (lf 141302345441489) (lf 3424613))) (node (node (lf 10134560903) (lf 10847144912193109417990) (lf 181425459019852) (lf 141303419314353)) (node (lf 13892722831) (lf 12819226767) (lf 132506252353743) (lf 3293453)) (node (lf 118207768879239) (lf 101717107875993) (lf 15101305051) (lf 3522881)) (node (lf 12819062927) (lf 1441187619047702576) (lf 61029808136231) (lf 3441009))) (node (node (lf 22541666164741) (lf 1333091880732491784) (lf 14832771277) (lf 1007675)) (node (lf 7674566190327676371080) (lf 62125695639569) (lf 5839151123) (lf 3293467)) (node (lf 1261025489527685140) (lf 4362575931) (lf 12913288357932669026382) (lf 3244363)) (node (lf 53330676293661) (lf 1613893) (lf 132506789159081) (lf 3473789))) (node (node (lf 110510650499205) (lf 12483674284) (lf 7449731087) (lf 1720444884026638398)) (node (lf 1946329107) (lf 132503030833297) (lf 122060287959190) (lf 3195179)) (node (lf 10537361555) (lf 105565801365660) (lf 17114587351) (lf 3490139)) (node (lf 15101075617) (lf 56630687883271) (lf 1957999) (lf 1376296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13c240cc3f909e1 0x1e4240dc3fd0aaa 0x164440ec6d50fa2 0x208632d867c903f) (w 0xe7e1cf83a904fd 0x1e72411c64f0cf9 0x20963de879d8fb6 0x1b4435b877109ed)) (q (w 0x15ec27d482782c6 0x20ae3f387709053 0x20be27b882d8ea2 0x1c8c2e286550655) (w 0x1de435886b30f5a 0xfe411984f70eee 0x20c63f3871a8d63 0xc2c0af83290da2))) (q (q (w 0x20d63ed87d89067 0x20e633588378f1e 0x17c429a883b8b22 0x20fe16180c6907b) (w 0x1b42420c6010cf5 0xca2421c4f31056 0x1c8c422c67d0ca2 0x1de435786b30fd6)) (q (w 0xb6c3ff46af8eea 0x211e03780750fea 0xca2424c65709e5 0x4ec27f484b8616) (w 0x213e3f387e4909b 0x20d43de48518fae 0x2156315866b10a7 0xdac42bc1030635)))) (q (q (q (w 0x7e40b948598cae 0xe741d3827e90b7 0x217e0fb817290bb 0x2032430c5af0b81) (w 0xd0442f48638a2e 0x219e3ed86e090cb 0x7fc40448698f1e 0x1f6c39b486b9022)) (q (w 0x1d72370c6e110db 0xd043ff486f8faa 0x1e32438c8090683 0x21d63f288738fce) (w 0x1f1c32c48778b2a 0x1a3c2d347c78d6e 0x21ee0ff857310f3 0x13fa389c7d10e25))) (q (q (w 0x2194403487d8afe 0x1ff60b981f90ffa 0x201e2bf83ab0d09 0x21963d687c30eed) (w 0xcd243fc8310e1d 0x21cc3b84881876e 0x1e52439c4f10ee3 0x220e39e87958f2e)) (q (w 0x21b438848858b2a 0x202c4408800910f 0x202e20485009003 0x13fa444c8710fed) (w 0x193c33c488b8ada 0x140a447c4f1111b 0x22462bf85038816 0x1cd2449c38d0cf9))))) (q (q (q (q (w 0x1f5436e48958fce 0x225e3f387d68dbb 0x1cd2095c6cb0255 0x7b40e346cb9062) (w 0x226e17a827e9133 0x72244ec3e909d1 0x1c6c193489f83da 0x228e3f387ba9143)) (q (w 0x1acc37148a58f4e 0x1b8e3ed87bc8d67 0x1d8a453c8250c69 0x9dc21f87050f16) (w 0x11ec23f888e9153 0x11fe205800c88f7 0xf6a447c3850669 0x1c1a455c1f70756))) (q (q (w 0x73a383c2770d56 0x19542db48ad8756 0x21362bf884c915f 0x22c621a845d086d) (w 0x1c42367c6ab0d9d 0x1e5c38b48b38fb6 0x2034288880e916b 0x22e62058500916f)) (q (w 0xfa42a5810f09d1 0xebe1d7827e9177 0xf1a44ac8950fc9 0x8140b648bd910e) (w 0x23063f387a6917f 0x71a461c5c50f36 0x1c1413b40f381e6 0x7e42b985aa8e0b)))) (q (q (q (w 0x1f9645187e4918b 0x123431248a38c66 0x6160c2852c918f 0x22b60ff85731159) (w 0x13ca464c8951081 0x14e40cd48cb9046 0x1b2e36583c0919b 0x1c6e35b871b0655)) (q (w 0xc6c389c7130fb9 0x40c29c83770cde 0x23463e887dc919f 0xc84469c7130cdd) (w 0x235e29c866e91ab 0xc6a46cc54b1139 0x2240b648db910e 0xc9c41887d691bb))) (q (q (w 0x237e32d838d0cde 0x23861c686cb064d 0xf04436c86d0fb1 0x1c443ed86f491c7) (w 0x239e088817491cb 0x23a637b87d10e71 0x122c295c52b0b05 0x1f8a475c1cf038e)) (q (w 0xc62476c66f0d6a 0x23be1bb853911a6 0x183c21f886f0f61 0x1dd63e8877491e3) (w 0x23d627888f38fd6 0x1e4447bc7d10ea9 0x165447dc42711f3 0x1fac3e8871e91fb)))))) (q (q (q (q (q (w 0x23fe33e83270e3f 0x1438087cf0d41 0x1bde3e886f69203 0x20e42c749038f7e) (w 0x19ba482c5351073 0x19ba483c6ad0fb2 0x242e2cb8909906e 0x16d2486c30b0631)) (q (w 0x155c278490f8c9a 0x244e18583269223 0x1aa248ac21b0b6d 0x1e542c746a98d56) (w 0x20ac3eb46ab8fde 0x1de63cb8778922f 0x86c12c49198e46 0x247632d866e9237))) (q (q (w 0xf5a48fc8370b2d 0x220c1e049218736 0x21cc2c849238b22 0x24961ae83d890e7) (w 0xf02493c8e30cdd 0x24ae18d8929910e 0x111a496c4ad0b2d 0x192432184830bee)) (q (w 0x24c64848590925f 0x24ce32482970c81 0x17f249ac7710b21 0x19b2499c6411266) (w 0xdb41e3893790da 0x246648c832a9273 0x24ee092830b09ee 0x59436dc6b50db5)))) (q (q (q (w 0x24fe1bd885c927b 0x25060f883dd07b6 0x124a1c4b30b29 0x2282350c6a30d42) (w 0x207c0b246a38d6e 0x192423085fc8d6f 0x6040e5481f8c86 0x251603281629143)) (q (w 0x1ee24a3c06b0849 0x179c32249498e0e 0x1bee35a86fa9297 0x19ea392c6b50e49) (w 0x12b4213494d870a 0x6b24a8c06b129f 0x1ad438c49538302 0x240648082768d6b))) (q (q (w 0x9da4aac4ad0841 0x19342d947018e02 0x1d7e3af843e92af 0x1f024acc86d0ce5) (w 0x256e3c987c18f86 0x14b24aec5970c6a 0x25862bc895f8306 0x258e38887db0da5)) (q (w 0x1b5c3abc7c30ead 0x3724b3c16512cb 0x2740d849698382 0x1ac4b3894e92d7) (w 0x59440e859692cf 0x25be328867c92db 0x1a6e34e869b0009 0x1be234ec17f0395))))) (q (q (q (q (w 0x25c636b86f98f86 0x13d24b9c1d90b21 0x46c27b49759232 0x25e62bc868892ef) (w 0x1ce436ac7d10da9 0x25224bec15f12f7 0x19f415a860f0712 0x258c18e497f8cf2)) (q (w 0x1840b2498182ca 0x2616185832a9307 0x261e35687110635 0x58a4c4c65709e9) (w 0x26361e3898b92f6 0x1cfa4c7c06b02c5 0xe3449348ed91da 0xedc34449918cb6))) (q (q (w 0x265608281649327 0x244a4cbc21b04b5 0x5fc0d546cb8d96 0x266e05180e29333) (w 0xc6c4cec6510cdd 0x1ab438887d9133f 0x1b2a388c78f0d5b 0x22d418d46cb86da)) (q (w 0x2a40d848b58db2 0x13dc3b885949343 0x65c43386d29347 0x269e4b28162934b) (w 0x265a4d4c2ff01c5 0x5fc07b49ab80d6 0x1a224d7c10f135b 0x24f43cc49b18762)))) (q (q (q (w 0x1f8438b899e927b 0x26ce4418596933f 0x13624dac07b01bd 0x118e07280dd08c6) (w 0x6aa4dbc7e70de5 0x24a418c49b98306 0x26ee2f4866a9253 0x26f62f783750cd9)) (q (w 0x1e1a4dfc4a30b1d 0x15862b0843f10de 0xdf2437c09d1369 0xaf406349b586ae) (w 0x270616d83c6818f 0xe0a4e1c1391101 0x18b21bfc37f04f6 0xb341c1c6790fca))) (q (q (w 0x21fc18d49c58c12 0x271e2b685a490ff 0x16cc4e4c3df09d1 0x16924e5c64d0a5e) (w 0x240c12e49cd8906 0x25f64be83c6939f 0x27461b981d7078d 0xc744e9c6550b69)) (q (w 0x1f4438c879f13ab 0x1c663f187dd0e82 0x190e32484610c85 0x17024ebc06b04b9) (w 0x276e27a89d98ca6 0x7324eec4b1084d 0x2f407249df818a 0x278e300867893c3))))))) (q (q (q (q (q (q (w 0x1faa451c8a30cf1 0x28c0d849e58fa2 0xae4149830893cf 0x1e7a15cc3db07ae) (w 0x2346336830991a2 0x13ea4f4c56909f5 0x51c00649eb8ac6 0xde41bd827e93db)) (q (w 0x27c62b9868493df 0x19b444bc8970f4d 0x27ce2d785e90b86 0x22a2400c11b1001) (w 0x17124fac60b0c1a 0x1f443df49f78ca6 0x27ee3dd863293f3 0x27ce32d860113e5))) (q (q (w 0x27ba4fec8250c59 0x27fe1ed83dd0742 0xbc413f89ef1241 0x1702490c9ff05fa) (w 0x13142d64a018c9a 0x1e7e3e8879e9407 0x16aa4f2c9e50f55 0x196c4514a058a9e)) (q (w 0xf7417e885c9147 0x1f0c3d64a0787ae 0x28262b685aa8f5b 0x282e25f85690b55) (w 0x28362b185410b4d 0x239a3d3c9b70f4d 0x17a433648e78106 0x1e863e187a0936f)))) (q (q (q (w 0x283e0b9802102dd 0x1d52508c02509d1 0x10a431a875593f2 0x21724fcc0690962) (w 0x284e1eb83dd05f6 0x9fa50ac0bd0589 0xf741cd83a105fa 0xfcc2e94a1787ae)) (q (w 0x286e12683329433 0x9fa50ec9f709e9 0x6041ad4a1f8736 0x288e1d283329443) (w 0x6aa512c50709fd 0x214c31a4a278302 0x12c42144a298cd6 0x1aa635480049457))) (q (q (w 0xcda516c65b1451 0xfe42e34a2f849e 0x28ce05e81ce9463 0xeba51ac0b701c9) (w 0x1d5421343af876a 0x12c43008633076b 0x28e62d785c2946f 0x28ee11583850661)) (q (w 0x18b251ec6010c59 0x1a22371c7d90dc6 0x1d0439f47d98bfe 0xcc415e81ce8e7f) (w 0xadc1984a3f8766 0x290e25886349483 0x6c2522c4d701cd 0x16bc2e240298052))))) (q (q (q (q (w 0x2fc24b4a4787f2 0x10402380dc9493 0x1eae3e887aa9497 0x9f613c827d0701) (w 0xe061d08a4107b5 0x19ea3e8c82d084d 0xec43424a418cb6 0x125441f4a4d84fe)) (q (w 0x11e02380c6907f 0x21ba063c14b1121 0x494400486f8402 0x22460fd8a129003) (w 0x27e223dc55d08f5 0x1a9c00249f985be 0x1a7e34f80048d4f 0x3ba002c6a50009))) (q (q (w 0x1bf413b40ef8d8a 0x1b1637f82768d4b 0xd4a13bc70304ed 0x1ca41a946fd8e4e) (w 0x1bfe3ad843e86a7 0x10fa381c75d087d 0x1d8c21f47278ec2 0x10fe3b2843e8e53)) (q (w 0x116a3adc76708b5 0x1dac240445b8ed2 0x1d763be85268903 0x1962293c77f0a4d) (w 0x1f3432c47618f92 0x19663e586588ec7 0x1d72240c7e70901 0x1f6c37e475d8fce)))) (q (q (q (w 0x1d6e3ed875a8dfb 0x1b0a3b0c7db0ec1 0x1e5c36c46c38f86 0x3be3cb80ee8db3) (w 0x149a22dc79708b5 0x1d0437245278f2e 0xd4e3a083528dcb 0x1bfa352c7d30d49)) (q (w 0x1f5434f46ff8fa6 0x1b163ea86c48d3f 0x1aea381c7d50e05 0x1f3c36446bb8f9e) (w 0x1bb63e786ec8d93 0x1d323a0c7cf0e89 0x1ed400247458f9e 0x9de3da8276800b))) (q (q (w 0x1afa393c7b50e4d 0x1e2c36f46bf8f16 0x1ba63c586e88dbf 0x1d3a3a3c78b0e8d) (w 0x1e2c3b7474d8f16 0x1d963c587888e9f 0x1ca2353c78b0d4d 0x1ccc39847298f16)) (q (w 0x1bc639986f08e63 0x2752386c7330e19 0x86c2dc47338436 0x86c45783188ecf) (w 0xc3c18689008ed3 0x22cc3ce87688ed7 0x4f4099800c8ed3 0x1e7c4e983188edf)))))) (q (q (q (q (q (w 0x19b43f187dd0d6a 0xca23bec21b0bd2 0xcd23bfc7f10e4a 0x17a45214789875e) (w 0xfec350478b85c2 0x13cc27b84df0f2f 0x264253875a8f6b 0x1d6e2f8853b07c2)) (q (w 0x1f0e2b784bf0b45 0x20d433989cb136d 0x1e2c2f487bd0f3a 0x1f2e48186348f93) (w 0xb7c03284b304be 0x1c543d085b48f9b 0x86c3be83190c9a 0xea41ed47cf8bd2))) (q (q (w 0x1f5645e83188fa7 0xf5c17782fb143d 0x132407347db87ba 0x1df432887ce8fcf) (w 0x1f3e0f2892c8efb 0x20d42da864d0cd5 0x8d448048bd8f3a 0xbbc13f4235845e)) (q (w 0x474350490385f6 0x127c254843e9397 0x284e2f5862a93ab 0x28e250fc10102c9) (w 0x19dc2ca4a438466 0xb741e346778c66 0x294636d87c4949f 0x1fd2529c14501ed)))) (q (q (q (w 0x1f1433b4a559206 0x1436646778f32 0x1642366c12f000b 0xc4c1944a5790ea) (w 0xe8c1d5880494b3 0x296e2ba8446900b 0x13ea52ec0b7039d 0x8cc2e24a5f8afe)) (q (w 0x298e202882894c3 0x29962be8577088d 0x1702533c0fb0d4d 0xcaa534c5af0c02) (w 0x1fc0734a6b8462 0x1cc51a4a6d813a 0x29be1d583d8946b 0x165a538c0a301b9))) (q (q (w 0x4844e54a738952 0x140e0a585029397 0x1e34392884f1089 0x17a42d948458f32) (w 0x29de32d89b694eb 0x29e61cb82770e59 0xac1f84a7b8696 0x15f427e4a7d88ce)) (q (w 0x2a0632f866e94ff 0x28d4006436786ce 0x52c0064a3594da 0x53c4f64a6d828a) (w 0xaac156867a93db 0x2a160f88a6e9507 0x1c22537c68d14dd 0x2a1e17387098d4a))))) (q (q (q (q (w 0x12d625a86ff0ed9 0x1d223b6c40909f5 0x6c544c3e70d52 0x2a3628484fe9517) (w 0x1b3c21f4a8f829a 0xaac154832c8d9f 0x2a461428672865b 0x29ba549c3631501)) (q (w 0x7c45374a9583f6 0x2a6601d85c4952f 0x2a6e15682a91471 0x2a7623b847d0b81) (w 0xf9a54cc0391531 0x18543244a9f8896 0x2a862d785b28c93 0x1a1a551c14d0671))) (q (q (w 0x1ac2134aa58c2a 0x165423a8678954f 0xa143364aa98ab2 0xe241e04aab8be6) (w 0x2abe4ab866c955b 0x2aaa558c49b084d 0x96a555c5f3121e 0xa245484ab38032)) (q (w 0x1a2430a86989523 0x14244054ab58d0a 0x2a3e2bf8a8e956f 0x2ae60b2897104bd) (w 0x2aa22eac6150ba9 0x153c27e4abb8c9a 0x2afe3468684957b 0x183a55ec3f31579)))) (q (q (q (w 0xeac55f47b38f66 0x2b06331867a957f 0x2b0e05f84c301c5 0x130c30b840f092d) (w 0x183a562c57d017e 0xe7c3414ac78f72 0x176430a85ce9593 0x2ab61b18aac9597)) (q (w 0x2b3616482d30e09 0x19f247cc8f90851 0x28d2567c735109e 0x1cb41cc4a3583de) (w 0x2b464f684fe8733 0x53e205814f0a01 0x111c26383e90865 0x13ec2808575007e))) (q (q (w 0x1412569c40b14c6 0x23ec2cb4ad587e6 0x2b5e56783c091f7 0x2b6619c822b04b5) (w 0x2b6e36a87390781 0x13f256ec97b02c9 0x2b2256fca6d14ca 0x1092564c68d05fa)) (q (w 0x8cc12d442587ca 0x19ac18485b295c3 0xf62184c5f10896 0x1712571c30703f6) (w 0x8cc2d78a4308f2 0x176430a864295cb 0x2b9e34686151592 0x3823b6c5090ed9)))))))) (q (q (q (q (q (q (q (w 0x13f20dbc0e7036e 0x131c2234ae987e6 0x7bc06f44bb8976 0x111405f84c30a9a) (w 0x238e471891c8a9b 0x24c252bca571041 0x1c943d74aeb8cb6 0x2bbe1dc868495db)) (q (w 0x249e29c8373124d 0x1ca249bc9370781 0x1d7a578c5590aa6 0x1bca579c5590aa6) (w 0x220c2c846a38d46 0x2bde36c815a95eb 0x58a57cc14d1101 0x17a431a497192e2))) (q (q (w 0x2bf6255859695f7 0x9fa57fc5390b21 0x2b52580c2fd05e2 0x20742ca4ad58236) (w 0x163a582c1651607 0x101422348f991f2 0x1cd44188328960f 0xfae1f584389613)) (q (w 0xdc42f78959078d 0x2c2e43683c692b3 0x2c36202857d09f5 0x2c3e03984d5086d) (w 0x2c4621b80250861 0x10ca160c2c10c45 0x23241e24b13807e 0x95c31648c98cb6)))) (q (q (q (w 0x2c563e085b51472 0x2c5e2c888750cf1 0x24ca58cc65b0cf1 0x2940d849338c36) (w 0x2c7630e86829637 0x2c7e17980bd01c5 0x58a590c0b701b9 0x17c42d94b2380b6)) (q (w 0x2a742ca4b2587c2 0x2c9e30885c0953b 0xc9a200c03d0801 0xcaa594c38b046e) (w 0x1a9c4e58b2b8472 0x1702596c7050e02 0x2a7654e847508e2 0x38a308c7b10c21))) (q (q (w 0x111a00fc0e5003e 0xb5c1e34b2f88ba 0x2cce2ba84fa9663 0x2cd630a85d90b99) (w 0x106259bc36d0cd9 0x16522e4c5c9091a 0xcc259cc1e3095e 0x196c42a4b3b8236)) (q (w 0x196c1c14b3d8c02 0x4340b743838c02 0x11a40d280b0967f 0x37c0728295004e) (w 0x2d060a0816e834b 0x28da564c6151591 0x10c20c4a3787f2 0x143c09d888a9687))))) (q (q (q (q (w 0x2d1632784f29117 0x1dc62c8877109e5 0x1fa25a3c14109fd 0x2084483c65b120e) (w 0x71a5a4c53906ee 0x5042804b4b817a 0x2d3e2598634969b 0x7d45a8c13702e5)) (q (w 0xfdc2e04b5380de 0x180433f4b558c06 0x5bc01f817496af 0x2d6e327877096b3) (w 0x1a344554b5d9262 0x247e48f86729157 0x13ca4fbc9f71031 0x1ec0b54b5f9056))) (q (q (w 0xfe427b4b618222 0x2d96115833096c7 0x2d9e1bc89031281 0x2da608f81230d51) (w 0x2dae3af843f0f6a 0x181c1fa847b0901 0x170223dc84f1056 0x2db627b848190ca)) (q (w 0x171253ac5af14e9 0x1f94315486590ca 0x2dbe30089e30fcb 0xf4a448cb671121) (w 0x28aa5b3c1fb1206 0x23044ed4b7180ce 0x1d4421349db9056 0x2dd6268864a96e7)))) (q (q (q (w 0x16d25bbc9e50cf5 0x13743b84b798b5e 0x19ca3b8c5310aa2 0x14d42f6892d106e) (w 0xdc454883c696f7 0x2df626885aa9523 0x1df25bfc12509e9 0x7642cb4b8186da)) (q (w 0x2e160f2815e9707 0x73a5c3c61d0d0d 0x13a25c4c6870586 0x16925c5c11707da) (w 0x135c2d44b8d83fa 0x2e4620385cc971f 0x1a025c9c0c5039d 0x142c4264b958c2a))) (q (q (w 0x27362b489cc909b 0x186c5cbc56f0d0d 0x2e6e34588c49733 0x2e4a5cec1f702dd) (w 0x15cc3434b938ae2 0x186c2c08686973f 0x2e8e35a831a9743 0x1e925d2c4c10b55)) (q (w 0x122c2804ba78d6a 0x7d446e448b89fe 0x2ea637a825e91bb 0x2eae38a87a10b6d) (w 0x169a5d6cb090781 0x196c4494baf8a8e 0x2ec610585a89127 0x13fa5d9c1fd0b55)))))) (q (q (q (q (q (w 0x1412026c4fb009a 0x12c2804bb58296 0x16cc412862a976f 0x2ee60338162904b) (w 0xb0634082c10d09 0xc6a5ddc5571125 0x78c4a14bbd8616 0x2f0642e83d2977f)) (q (w 0x16a25e1c56d0a05 0x15cc2d44bc58a8e 0x2f262b585a2978f 0x16922fdc2a30bf5) (w 0x121c3434bcb8ae2 0x8442d54bcd890a 0x15240f985a4979f 0x2f4e1c6832897a3))) (q (q (w 0x2f5e0928bd58616 0x1ce25d9c5731765 0xb743194bd991ee 0x2f7641584f097b7) (w 0x39a5efc8770cfd 0x2f8e2678be1814a 0x10da2f1c2550bc5 0x77c1e04be5880e)) (q (w 0x2fa609d816c97cf 0xce25f5c41909f5 0x4540b84bed870a 0x2fc6268843897df) (w 0x5ba5f9c3b70671 0x10c5a64bf583f2 0x2fe6376823e97ef 0x2fee2e2822b17e5)))) (q (q (q (w 0x24ca5fec36d0781 0x24ce3458441097e 0x6a25ffc8490655 0x226a600c549014a) (w 0x147c21f489b85d2 0xe4c4544c0388ae 0xac411d4c058722 0x2922603c5c10b8a)) (q (w 0x1a3c4034a49897a 0x30261ac818e900f 0x20c409288490651 0xd5413f4c0b9056) (w 0xcf409c833086ab 0x841334c0d808e 0x1dac18d402d805a 0x302660481c88ed7))) (q (q (w 0x235e32d837711ad 0x19ca607c3750cdd 0x12543114c11851a 0x304418c4c138586) (w 0x304641a88b306ea 0x24c260ac5e90b69 0x57a60bc53906e6 0x50455b4adb95b6)) (q (w 0x135c10780e49833 0x223644684f29837 0x5ca60ec06502c9 0x1c7c33d4c1f97ee) (w 0x19e2611c38d1843 0xcaa612c65b0aae 0x15fc5124c278e4a 0x30ae25788fc9853))))) (q (q (q (q (w 0x2f02616c4af0b2d 0x7540b24bc183ee 0x17ee23585fa985f 0x16b24e4c0f91391) (w 0x193c4884c31890a 0x13a2554caa908e2 0x278a53ec1b114fa 0x14345e149e593ca)) (q (w 0x1f0e34587c29787 0x300254ac3071529 0x77c4934c018412 0xc262268308924f) (w 0x2aaa569c50915a5 0x11042a64aab8506 0x256616c89588a9b 0x25223dc55d08f5))) (q (q (w 0x11ea049c093000e 0x22c3fa4095893a 0x1e4006447b8ffe 0x16bc48a4c338ffe) (w 0x4060808a66922b 0xd2c0758a991201 0x96418e83190556 0x1bec35a89130656)) (q (w 0x299e119830b0e4a 0x299c12c82850631 0x8cc18586fb0d6a 0xad4351825894cf) (w 0x1a8e52182331536 0x6c54c80eb0d4d 0x20c418e85b70656 0x1bd437988b30f3a)))) (q (q (q (w 0x8cc10d85af0616 0x299c008831c9487 0xf9a533c30b0d6a 0x16d400a841f08aa) (w 0x96c53387a50b6e 0x171438287471486 0xc2c35185af0466 0x13843b146a38436)) (q (w 0x1d041f344e18cca 0x1d8e22a86658ebe 0x1a8c3b184e11511 0x16d420f84550512) (w 0x2b9453387a50b6e 0x171412d803704b2 0xc7220fc5af0466 0x1a2c5c744558442))) (q (q (w 0x20c44158bfe89c3 0x137c08f84f48ec7 0x2eac18e4a4387f2 0xd2c1a6832694cf) (w 0x12b42f4891e869b 0x2a6e1fc85c09513 0x4940b04ae58b5e 0x134428985a2971f)) (q (w 0x2ffe08f84f29757 0x17a449688bd0f1d 0x1c0c3c3855e986b 0x30e61fc84f4986f) (w 0x194c1f085eb0b65 0x49c189832a9877 0x30fe1588612987b 0x310628a821102e9))))))) (q (q (q (q (q (q (w 0x26da621c6210d11 0x17a459e4c45921e 0x30c661885a6988f 0x312626585490b51) (w 0x312e15482b10c65 0x1cca626c3ab13e1 0x21dc4f14c4f8f3a 0x2cc60f08b3098a3)) (q (w 0xefa4efc3b913bd 0xe341858b099612 0xafc14f835498a7 0x72c44f81a90356) (w 0xc9c01c812c853f 0x51427f412d8652 0xd5620489ea857f 0x227e330855b0cf1))) (q (q (w 0x31562ad855d1151 0x315e2ca844d0b21 0x203a62cc49b1151 0x16ca62dc7f70a16) (w 0x3262ec8a907c2 0x10fa62fc10b0222 0x1bbc11e4c6198ae 0x18943224c638d4e)) (q (w 0x1b434d86b898cb 0x1c04376823a8d73 0x31a6256863298cf 0x2b32635c6a9087d) (w 0x31b61e083c7070e 0x244a57fc1df15fd 0x8dc30683931842 0x6bc0da81b08c1b)))) (q (q (q (w 0x6d610d831c835f 0x8e137802304d1 0x3086108850f0b59 0x31be15182a10361) (w 0x1bfe37f87810a79 0xe62095c69f0255 0x15443af439984ee 0xebc34447818aaa)) (q (w 0x45428b84e898e3 0x842194c7387da 0xca263ac3ed09d2 0x22a263bc30b024a) (w 0x86c12f4c7986ca 0x1d7c3a2840298f7 0x2ed62098bb498fb 0x5d263fc141066d))) (q (q (w 0x244a640c17301e2 0x196c4204c838466 0x2ba657485c6990b 0x1a8a643c5ef1151) (w 0x320c18c8391051e 0x230441888b30616 0x1bd43ce85b50de6 0x3102644c5af0436)) (q (w 0x322412c4c8b822a 0x3236089816a84b3 0xc62647c2130b59 0x86c185825f11ca) (w 0x324e09287629923 0x25da64ac12509ed 0x18b24bbc33907e6 0x195c5bf4c978bd2))))) (q (q (q (q (w 0x137c3b04c998656 0x327609384f29937 0x5c25a0c33d1681 0x16d264fc135021a) (w 0x1c1a145c28b051e 0x2062650c35f06d2 0x328e415884f1046 0x32960d680270355)) (q (w 0x962653c887077d 0x2faa12cc2330436 0x46c19c4ca9809a 0xfe44fb4cab870a) (w 0xffc0948a1c93ef 0x32b61db89f0943b 0x2d0e2808b4302d9 0x2cea657c3851545))) (q (q (w 0x13c5db4b3b870a 0x20ac46089f6976f 0x32c6027841893ef 0xf1a659c6051151) (w 0x1e9c51c4cb5862e 0x20ac61c47a79236 0x301c35386ee996f 0x2de412b85c29973)) (q (w 0x2c5265dc79d0f56 0x1f743ef88c10f3e 0x2a6a58ac5af0fae 0x1dd43d588190ca6) (w 0x32f62ab8c250fd6 0x12b465fc5570b1d 0x330e089816e9983 0xf1a57acaf5078d)))) (q (q (q (w 0x21243bf4add95ba 0x49444986af8d5e 0x23d44f1477f871a 0x194c3d58a9a91eb) (w 0x18044f188f50fd6 0x86c18c47ab87f2 0xf1c474825e91eb 0x24f649e892c91d3)) (q (w 0xf1c464873f0ced 0x106233bc1e5095a 0x86c60a48c98092 0xeac3414c158b5e) (w 0x331e03089ca998b 0xf6a664c0fd1659 0x272c3804ccb8746 0x32562ab8c94999b))) (q (q (w 0xc62667c3cf0361 0x182c33c4cd1861a 0x4141f34cd38ab2 0x15b428385a499ab) (w 0x2aae555890099af 0x13c266cc54719ad 0x336e1fc84dd0ab6 0x2b3266ec2350b89)) (q (w 0x50c4d74cdf8d4e 0x10a42298596935f 0xe245604ce18946 0x339628985a499c7) (w 0x10a24e3c50d138d 0x134c2d24ce780d6 0x1a82675c51319d3 0x19aa676c7010462)))))) (q (q (q (q (q (w 0x2752677c65d0a3e 0x33c62c885950a62 0x33ce32f83650cd9 0x15b45124cf59152) (w 0x278a67cc14d19ef 0xa243154cfb8cb6 0x7945fe4cfd8c66 0x25ce29c897299ff)) (q (w 0x39a680c2d10e09 0xd464c4d03812e 0x1baa01ac125006e 0x1c1264cc23d0d8a) (w 0x2102682c38f0712 0x19342e148419402 0x341e30089e31403 0x27da684c069084d))) (q (q (w 0x14d457e4d0b8466 0x343615a863295fb 0x422687c1290d41 0x287234dc69b0d8e) (w 0xad42e146c78472 0x95c18c4a1d855e 0x1c9435a83bf1226 0x140964d118e7e)) (q (w 0x4b61478634800b 0x330a147c4ad0b1d 0x11cc3194d138406 0x11e458c4d1588fa) (w 0x16b268bc55d09e2 0x15cc2704d1983fa 0xedc345868689c3 0x19b268dc6150ae6)))) (q (q (q (w 0xaa411f4d1d8be6 0x97a68fc25b04be 0xf412d4d2180ca 0x349632f866c9a47) (w 0xc82693c181038d 0xc82694c21b06d6 0x3472695c369043e 0xd8c6924d1d86e2)) (q (w 0x2fe65fc87009a4b 0x34b619e83a50669 0x28ee6838a3b16ad 0x34be1cd83a104fd) (w 0x445594d31866a 0x34ce3758d1e9567 0x11c623884790c55 0x11e469ac661087d))) (q (q (w 0xf5a69bc67f0cfa 0x182433f4d398746 0x14605b80509a77 0xd2e331834b0cf9) (w 0xb3412e82b10c5d 0x34f619e816e8c5f 0x34fe16a82cd0e01 0x12da668c36519a1)) (q (w 0x1bc411f44b78e9e 0x8fe1fa83f9087e 0x1f1a05ac2b30169 0x1a22159c32706a2) (w 0x2df2193c1cf092a 0xedc34243518a32 0x1bc601b8d22892b 0x13d401c803304b5))))) (q (q (q (q (w 0x49c07746f18de2 0x1d3e30a868281df 0x29623e3c3a50d09 0xc441594a59824e) (w 0x4ae075812a8567 0x18d25bec1490661 0xe2c3824d4185ba 0x35166028c369a87)) (q (w 0x351e0f881ff0ff1 0xf5c1ee82f5073d 0x15e02b84269a93 0x157a6a5c033084d) (w 0xf6a21ec43b087a 0x2e1a1cfc39f1136 0xee413f489b8772 0x30c60481ce970f))) (q (q (w 0x2a646034c09826e 0x301e1b686729533 0x1c126a6c6510631 0x19ba1afc35f06d2) (w 0x304c0e74d4f9a9a 0x2e261dc8b889aa3 0x29326a9c3b91885 0x7e43fc4b899712)) (q (w 0x7d43f947f983da 0x17a42dc47f383da 0xde41bd839e8b73 0x3721bcc68f1a92) (w 0x1540b1439f817a 0x355628c8ce89a93 0x355e1d983ad04fd 0xa7a340c48d0d01)))) (q (q (q (w 0x87c18c429f82fe 0x201419a4d5986d2 0x18ca400c11b1002 0xabc11e48058c0a) (w 0x296661e8a59047b 0xa7a6adc0450395 0x182433d429f8262 0xa6e14d82289abb)) (q (w 0x16a26afc28d0631 0x1a444904d61897e 0x355c450827e9ac7 0x359e54183be9acb) (w 0x10826b4c6090c59 0x46c5f94d6b889a 0x2fd609c8bf49adb 0x35be0a481430019))) (q (q (w 0x326b8c853136d 0x173a6b9c131026e 0x15042234d758c32 0x130426684469aef) (w 0x35ee4ed87ba9af3 0x2dfa616c1e71859 0x15c4223486590ca 0x35fe2bc84469afb)) (q (w 0x2dca6c0c1e30fe9 0x13e26c1c09507ea 0x81c1e944f99056 0x255e4ab89ba9b0b) (w 0x1e02363c6c70d51 0x1cfc3e24d878d42 0xb6129802c9b13 0x268a129ca831ad1))))))))) (q (q (q (q (q (q (q (q (w 0x127e2aa849f07fa 0xf12643c5ed190d 0xac433d4d699b12 0x36360c184469b17) (w 0x363e31a84750c59 0x109a6c8c2d10789 0x16c3e84d938eae 0x2bbe5778a4c8fa3)) (q (w 0x111a6bbc5491aed 0x35fa6cac5650ade 0x187440f4d7f8b02 0x359a6cbc9ef06f6) (w 0x16c0b04d67871e 0x366e2ff85d09b33 0x1fd26cec3f914d1 0x304c3444d9f83c2))) (q (q (w 0x220c1e34da1839e 0x258c0af4da38b2e 0x28e65bb8a389b4b 0x10ca5bbc1bd0355) (w 0xabc53d4da7891e 0x36a663b832b14f7 0x12026d5c9d50b1d 0x1eac1fc88190c9a)) (q (w 0x78c25985968903 0x22861d888a09b5b 0xce26d7c4bf088d 0x132c2d64db18766) (w 0x36d6263864a9b67 0x6a26dbc7a9148d 0xdd453d4db98306 0xde610583789b77)))) (q (q (q (w 0xf7610189ef07b9 0x31ae1ff83fd18d5 0x3926cdc3f31b35 0x1d543154dbd817e) (w 0x36fe6c681ca8eab 0x24061c3838b1201 0x2d3a6e0c4170bad 0xe1c6a14b4f85c2)) (q (w 0x370e6ab83389a87 0x250a492c3851249 0x1804240494383ce 0x18ac4ad85948903) (w 0x3716460841e92b7 0x25d248cc91909e5 0x37126e3c23107f6 0x16d43d2879b0df6))) (q (q (w 0x371618585af0436 0xaca6e4c069129d 0x78c4a242b39062 0x30760f18c1c928b) (w 0x5826e5c6170ba1 0x30413f4dcd92c6 0x34e60fb8d389b9f 0x10ca6e8c0770019)) (q (w 0x213c683448d891a 0x258c1904d079182 0x372e2038dca9ba7 0x27826eac5d91019) (w 0x2b422349e185e6 0x2b60d581b10306 0x2e426e8c0831ba1 0x22544b74b918c2e))))) (q (q (q (q (w 0x366e1158d9a9baf 0x3376187830d19b9 0x209a5c3c3b1170d 0x355c0e74dd987e6) (w 0x27f64fe8b789bb7 0x16526eecd570669 0x4e40b94ddf8942 0x1bd43b986f09bc3)) (q (w 0x378e02c81628de3 0x22a24b3c1e512cd 0x9346d84de5861a 0x1ac0eb8adc9b63) (w 0x25430389fa9bcf 0xb441af49fb893a 0x32ce3018cb29bd3 0xedc09c8d511325))) (q (q (w 0x37ae052846c9aa3 0x79c6f6c885078d 0x37c610b83189bdf 0x24aa4b5c11112d5) (w 0x329c18d4dd79bae 0x326f9c30b071a 0x4a46e34df580de 0x3041618dc09b8f)) (q (w 0x14341aa40c1818a 0xb0e2858b46818b 0x2a2a1aac5d91b95 0x16044ef4a8b88a6) (w 0x2d1e3478c4c93bf 0x1382626c50b193d 0x7cc66c44e183fa 0x33661078d54993f)))) (q (q (q (w 0x3ba5c8c5d91721 0x82c6b140ef8626 0x2e0058c088627 0x2002060c2bd0181) (w 0xc52c42bd8646 0x296624e8d829003 0x8fa20fc21b083d 0x1a346cb423f87f6)) (q (w 0x3be26f80ee9813 0xa7a005c4450015 0x1ac5c7429f8216 0x7840338164971f) (w 0x230437c841e9aab 0x360e04e8d6e9ac7 0x35926cbc5671af9 0x1712519cd571466))) (q (q (w 0x187c5244dc195da 0x75c0af4a498b02 0x1c6e38d86d09b97 0x72a4a4c9490c25) (w 0x86418e4df78306 0x375e6eb83c09bf3 0x494432865512e9 0x37ee26085a890cb)) (q (w 0x37f60f98d970b51 0x58a6ffc7c10e41 0x20c441586d5006a 0x1c1a01ac7350e72) (w 0x2f2a700c2d905a2 0x28644884bcb8972 0x46c5ea4a199056 0x260610d89809c07)))))) (q (q (q (q (q (w 0x210c0af4e0580d6 0x47c6d2831c9087 0x47c4214da5861e 0x8843b5484389be) (w 0x13c2703cd2b0642 0x22cc6274e098a42 0x382e68283c0989f 0x142706c4c10b49)) (q (w 0x93c206814900e6 0x384640e815e9c1f 0x3462554caa90b29 0x33aa68cc51309a6) (w 0x37a41e24ceb83e6 0x6c26f4cd050782 0x73a709c09d022e 0x385e2b88e15817e))) (q (q (w 0x2fc0e7848501c9 0x105e20b85d0890b 0xf026c9cd930dad 0x32ae0eb8dcb1956) (w 0x32aa70cc2d91a09 0x25dc2e84cab86d6 0x208c33c83850bfe 0x20ac2ab8a190c9e)) (q (w 0xdbc3824977909e 0x38641e3436186c2 0x129422d436f8782 0x22ba22dc5eb07c2) (w 0x22be110845507ca 0x1ed426e8c3b0ebd 0x11741f84a1989e6 0x16de00a85b69877)))) (q (q (q (w 0x37a41b7827306bd 0xdbe186831a84e7 0x22341f985ff0bad 0x37a6415884f09ee) (w 0x318a70cc4d30871 0x366c4464e1b89be 0x387664a87631b37 0x324ccc10f1331)) (q (w 0xe4c70d4e1f821e 0x20ac605876309e6 0xa0c1e34e1b824a 0x3872710c3690642) (w 0x155c092882b109e 0x1c943f8867c9c3b 0x389618581b49c47 0x1eca713c03d09ed))) (q (q (w 0x13dc44687b508f2 0x16c1fd88268f67 0x34ce34f8d329c53 0x38a26f1c1231bc5) (w 0xad44114e298246 0x1ece3d9888d09e6 0x4943b18e271c35 0x32d412f48239056)) (q (w 0x1b6437c873d196b 0x386e16e81630dae 0x1ece415884f0f65 0xf1c1e083891599) (w 0x386e0358e1a9c4f 0x32d639f86fb1969 0x1e644a884ef0b29 0xb7470d8cb50eb2))))) (q (q (q (q (w 0x32d603584ad03ca 0x264a581cb0302c5 0x12c402b4e1b8bfe 0x38ae26e84f280af) (w 0x137c64e4e2d8ab6 0x4ac26f84f2993b 0x8b4489412b8d36 0xb746f64e2f8726)) (q (w 0x2dc06f4ded895a 0x38ce5de88029c63 0x38d622e8487088d 0xc82535c12914d5) (w 0x2b1a3b4c7691392 0x239419049c98e0e 0x5bc02980f904be 0x329c47a48e582e6))) (q (q (w 0x329e18588f4958f 0x2ef271bc10708a9 0x2a8271cc15f12c6 0x22d40af4e3b87be) (w 0x4940ec81031c7b 0x212418d4e3f8616 0x1b4c36888b31056 0x14ac0e74e4182be)) (q (w 0x390e05e8485038e 0x39163fa80671019 0x1bec35a8ab30369 0x86c6e28b790f4a) (w 0x24426e2c2330616 0x22cc71249118cae 0x364c0b24e478da6 0x374e6e981649b27)))) (q (q (q (w 0x109a724c36b0206 0x22d45c249a7934e 0x22d6185836b0206 0x25d419586531b81) (w 0x2e167238b8e92eb 0x2196432865712e9 0xc826e0c3df0ecd 0x15945ca4e47974e)) (q (w 0x2e861d58ba09c97 0x2192726c1251c71 0x8cc1fc8865824a 0x46607881189c9f) (w 0x168a728c1030ff5 0x31da2d1c513098a 0x3014194487f90fe 0x75c10d8e489ca7))) (q (q (w 0xb7c0328ba89cab 0x395e02481ce9753 0x3966251849b087d 0x31b272dc7291599) (w 0x14dc2cb4e5d86c2 0xf1616483c48a6f 0x69272ece5d0716 0xe3c1e241a5817e)) (q (w 0x397e179827e878b 0x10e2730cc9d0d35 0xf6a731c5170112 0x1202732c20d067a) (w 0x34e2240c7ab0c9e 0xb646a147ab867a 0x14da69cc3c70782 0x1bc0b545378952))))))) (q (q (q (q (q (q (w 0x39a602f8b689ccf 0x265250fc05f143d 0x20ac5544e6b80be 0xad43074aa9909e) (w 0xec63e46798cf2 0x13a2736c4f109e6 0xe8c19a4e6f8226 0xbce1798e429ce3)) (q (w 0x1a6a739c601113d 0xe2c6c84e758032 0xd863948d3906c2 0x343a50cc3f51431) (w 0xac43084d0f824e 0x18465728a470e06 0x34e2523c4bd17c9 0x1aa25f2c72906be))) (q (q (w 0x36f26c8c10501fa 0x1d343774dbd897a 0xc5618a8b788e9b 0x16de4ca82210b6d) (w 0x251a655c1031955 0x145c737494787f2 0x39de0fe85a89cdf 0x39e621c80430861)) (q (w 0x2caa73dc1490671 0x350c38086a71a1e 0x1842124b2b870e 0x48c1ff84f6884b) (w 0x2ffe26f8bfe9cfb 0x32e61fc8a431971 0x276a674c20919d1 0x348273fc12307fe)))) (q (q (q (w 0xe6c1ad4d2185be 0x286650c84f68737 0x40608089830d4d 0x1a6a127c24f1cf5) (w 0x2d944fb40eb81d6 0x2d962ab84809307 0x1e3441588c11971 0x23f42ca805b00c2)) (q (w 0x32d44b34cb987f2 0xf1c44388f492cf 0x19f265ac1df06d6 0x9fa331c6630722) (w 0x1a343a7492f925e 0x16a273dc3a50e9f 0x20c5f74e818412 0x3a0e28384fa97df))) (q (q (w 0x13fc1c2854f0cfd 0x1a445d8467f8662 0x14e41bb89309763 0x33b2743c1d91d0b) (w 0x14cc34d4ced845a 0x2cda34dc6a10ebe 0x213c3f1867b0c52 0xc6c6f9870f0d6a)) (q (w 0x23d2314c65b0616 0x3832744c30b0d6a 0xb7465a4e0d8ae2 0x3a3641a86729d17) (w 0x9fa04dc4590135 0x72460d835905fe 0x12fc4f08e17017e 0x79c2ca4359841e))))) (q (q (q (q (w 0x14042be841888b3 0x3a4629c8a889d1f 0x28e61c982371471 0x1062318cd890c61) (w 0xcc0b24e93809a 0x3a5e2b287c69d2b 0x97a74cc40509f5 0x86c03589970552)) (q (w 0x15a42868e989d37 0x2e962b48ba49d33 0x38fa74ec54312c1 0x440af4e3f86ee) (w 0xffc4324e9f82c6 0xdc44744ea18472 0x1c02474c1e505a6 0x2c22751ca911526))) (q (q (w 0x32ec3f54b099a86 0x33ec30083830fd2 0xc4a1c1c5e90b5e 0xdd46f84cbb867a) (w 0x4ae730812a9be3 0x321a509c4a91425 0x18aa730c65f0cba 0x17fc5b64ea59966)) (q (w 0x30e429286109d4f 0x1e7441588c1164a 0x269c36986d108e6 0xfe42d7882702c6) (w 0x18464f783d68a4b 0x270263cc37518f1 0x11746324ea983c2 0xc2c43f4c658882)))) (q (q (q (w 0x20ac42c8c3890ff 0x372c36986d11166 0xdb41df4eab8206 0xfe425689a29d5b) (w 0x3ac628785aa9d5f 0x35aa5e8c4cd17a1 0x14bc3394d6b88a6 0x3a3c1614eb389d2)) (q (w 0x3aca285c50b0282 0x235a2d8c3df0b62 0x120c20c4e8f8e26 0x280e2a28a029d67) (w 0x18046428b3b13b5 0x15ac7584b3b909e 0x35a46344eb18d1e 0x331e66381649ad3))) (q (q (w 0x1df275ac3f509ed 0x1c241714eb786ee 0x1c3638682e28e13 0x1702560c3911581) (w 0x1152200c5c30802 0x884459879d13a6 0x1c3c6b187148b83 0x151c27449d38616)) (q (w 0x3ae622f85a69ac7 0x180432d8d710c59 0x14fc2d34d718bd2 0x3af60a68bf29d77) (w 0x3afe17081e1078d 0x2f1e34781ff178d 0xce2760c3170b71 0x271a761c14d0746)))))) (q (q (q (q (q (w 0x53451949c789a6 0x3b1e2bf85049d8b 0x3b26185836d1759 0x27ba765cb551151) (w 0x87c6a64ecd817a 0x2a6a6a6c9bd06ea 0x94c4544a9b8c02 0x173412385e49d9f)) (q (w 0x33bc27845d78bae 0x14546b145e589ba 0x15c40fc800a99df 0x358e2b4804c8017) (w 0x21e2768c5630099 0x1a2c5ca48798422 0x3b5632784f49da7 0x1c1276bc6071631))) (q (q (w 0x323a69dcd051a76 0x1a7a647c69109ae 0x1cc7184ed981fa 0x20d44ce88f480e7) (w 0x79c4e0499d9166 0x22cc41a8d4e9383 0x3b6e326866e9a9f 0x97a76ec53b1151)) (q (w 0x14d42cb4edf92e2 0x2c0a771c4a31dc3 0x75c7244b0380d6 0x261611989849c93) (w 0x1226073848901b9 0x353c3c74ee5840e 0x24344b181629dcf 0xbbc4f74ee9824a)))) (q (q (q (w 0x3bb62bb84fe9dd7 0x2702494c36d1251 0x25d24d9c4af1366 0x3ab2777c23307f2) (w 0xb5c6a14ead85ba 0x3bce76a866a9de3 0x1c3c35a882b0fc6 0x155424d89a29deb)) (q (w 0x1c6e38d81629def 0x26da77cc05b0472 0x1ad43ef83190ca2 0x17a45bc87a50f42) (w 0x2b860358ae09df7 0x3bf602d803902c5 0x25c60358971132d 0x152c2a18ee5088d))) (q (q (w 0x152c2a184469dff 0x3c0e20789e89e03 0xc826d9c5451b65 0x33b2782c10306ee) (w 0x35241724f0786ca 0x1b14353870b0246 0xf1c1e082ab0e0a 0x3c2e15583989e13)) (q (w 0xa7a786c17f0351 0x26d40d8429f83da 0x76c1e349b58352 0xcf460f4f0f86e6) (w 0x245411988c2983f 0xf944e948c38b5e 0x230e18588f51186 0x142677c11319dd))))) (q (q (q (q (w 0x2dc4758e43056e 0x23ae2a38ce4856f 0xa0e14282830641 0xc2c0eb81031255) (w 0x224c23e867a99cb 0x3fc01c884f0d36 0x2eb429d87350032 0x26441e089291256)) (q (w 0x339432d830b11c2 0x36d234dc373071a 0x155c57548e18bee 0xdb4483889295d7) (w 0xae615c8682920f 0x20c25e8da710dd 0x2bcc33089e28d07 0x19863a587450e06))) (q (q (w 0x13fa3a2c4cf163d 0xbc43124ce594da 0x24242c746418c82 0x369e4f783d89213) (w 0x2afa721cbcd0b55 0x1f4c1ee4f118afe 0x190432543dd8406 0x100633084008c83)) (q (w 0x207a330c8c1109e 0x1f4e4f7837b0c32 0x732357c6af1041 0xbc44f74f138306) (w 0x3c564a081f1140e 0x1aba16ac2d50c69 0x2c6278bc557024a 0x3bac3ed4f198bfe)))) (q (q (q (w 0x38442cb47db93fe 0x38467498b3293ff 0x1a82749c14d0a09 0xfc2775c06100b6) (w 0xfc6274845d085a 0x10b60a681f10395 0x3c6e1e98ecd0399 0x20a278ec68d1729)) (q (w 0x206c45444838906 0x230442788409037 0x134c5d948298c02 0x2ece055846c9083) (w 0x38c233cc6790cf9 0x7bc7624f1f80de 0x156424d858e9d8b 0x192c34686249e43))) (q (q (w 0x104c2804f238c8a 0x3c9e0a383369e4b 0x22e60a585091171 0x39a508c1151421) (w 0x18aa106c20d060e 0x44c45f48a5914a 0x22a41b88394917f 0x19f458c82b50696)) (q (w 0xd2e394872f0cb6 0x257a397c6911b65 0x272c3af495f8a86 0x36e62a18db89e53) (w 0x38a5dcc1e31771 0x27bc4a94f2b816e 0x2a924a9c2ef1206 0x8242d24aa58d1a)))))))) (q (q (q (q (q (q (q (w 0x3a1632d8e849e5b 0x2abe3ce8835155d 0x3cbe2f4862b0f7a 0x3cc61f689ed156d) (w 0x157468284570e51 0x2c6433d866d0cde 0x1ad442787e3113e 0x3b62799c65b0e1e)) (q (w 0x4ec42f4ed9820a 0x2aa62ab8aa89e6b 0x349a039c4c900e5 0xe760f78903073a) (w 0x60419c8047038d 0x305e0ef8c169a4f 0x2a6279bc01507cd 0x20ac27b84f10ca6))) (q (q (w 0x2842364a999182 0x262c5274f3987de 0x3cee1d183329317 0x3cf616882d90731) (w 0x3cfe05f84c101c1 0x2fba7a0c2db1e1d 0x4540064bef8a2e 0x131c21c4f43821a)) (q (w 0x113c4544f4587d2 0xf1c1e086730556 0x8f2549ca911526 0x30ba3a6c4030e9a) (w 0x378c3504c2f8206 0x4dc7334a1f943e 0x399e26b8e80826f 0x16442ca853118b1)))) (q (q (q (w 0x8f41954c5998ae 0xf942104e818652 0x1a82210c72908ea 0x22a421084751a96) (w 0x13dc27884dd09be 0x1c143808c551632 0x2c62210c84f1056 0x111a6a5c821056a)) (q (w 0x7327a3c53f0a8a 0x254c0734f498302 0x2e863468ba09e97 0x25aa04dc2910135) (w 0x7f470b42918402 0x168e2a285a292d7 0x39c270bc2111d61 0x7f44e34e71829a))) (q (q (w 0x22fe28a88be938f 0x307a193c581064d 0xe8c2164c1f827a 0x1d3601e874c885b) (w 0x28ca20fc30b083d 0x11946324a3383de 0x31961fa8ef688cb 0x36924a9c20712a5)) (q (w 0x15c41ac4da581fa 0x2d0e2458b4286b3 0x26ca758c1211df1 0x43c44e49b383ce) (w 0x17ec63789b49def 0x27bc0c3839a8bf7 0x1a441088350830f 0x1a446a385a886a3))))) (q (q (q (q (w 0x1fe42d24d478b0a 0x392a3fcc5850a32 0xebc3424e4b8d16 0x2cc61b88b30875f) (w 0x1ee421f855b0cf1 0x147c3374d359a6a 0xa640174ef98cba 0x117c22e89b50362)) (q (w 0x3d3632d89ba8533 0x1ca42bc37710ad 0x28c0d64073814a 0xe9c42e89ef035b) (w 0x540088a66874f 0x3224486825b13a6 0x86c2d7830b0466 0x562b5804c8023))) (q (q (w 0x31dc27984771a89 0x494418882b16fe 0x15b475c8a0893a7 0x13042b485a49413) (w 0xabc15a85c68983 0x2dfe0f68df68b8f 0x159c75d4d458af2 0x2bde57b87169d73)) (q (w 0x3aee2d3845f0b55 0x19c5b8896502c1 0x6d4082841e92cb 0x1eb437c871d1166) (w 0x3d3e195841f8e42 0x14b27a8c5471715 0x22322a0c1830a82 0x152c0d445bf8b7e)))) (q (q (q (w 0x1e9e11987a69ea7 0x1b4436d87991551 0x2cae5948b2a9eab 0x1a1215cc3a50571) (w 0x8643544f578af2 0x192634686489eb3 0x1ada09bc1f5026d 0x39a40b246b780d6)) (q (w 0x27547704e6982be 0x33c42aa8551087e 0x3b861c28ab499e3 0x17f27adc4d11735) (w 0x352a151c2a308d6 0x1a2c5d5446b8aae 0x3d761708f0e9757 0x1d1e3828747153d))) (q (q (w 0x17a425288a71649 0x2ac61fa8ab0914f 0x2eb27afc5570efd 0xd21b1c3630622) (w 0x26241944035824a 0x13a24c4c8311056 0xbfc72f4f6187de 0xb4c5858d1c9cbf)) (q (w 0x1e54554437186e2 0x3a42585c7350e7a 0x368a748c1df06e6 0x368e0ef83730a72) (w 0x21ca7b1c38d17cd 0x269a439c55109ba 0x1aa47758e290b0e 0x28c4d44f6596d2)))))) (q (q (q (q (q (w 0x14ae29581c69353 0x3a5a7b3c6210589 0x14e45c14e978d1e 0x3da624d85949707) (w 0x19aa684c4af1a11 0x113e29a858f089e 0xae27b5c1411a59 0xae634783790fb6)) (q (w 0x3b4a16ac5ef05a9 0x4846cc43798ae6 0x3b4e2a38f2c9b33 0x15cc796c1f311d5) (w 0x18cc14487089edb 0x123c4644f6f8c56 0x69c0c08b669193 0x3dce32d88ee9ee3))) (q (q (w 0x111a6b0c56f1ac1 0x19926b1ced11ac6 0x186450a4ed18036 0x5bc0438342942b) (w 0x254c1cf4f7582da 0x150c4dc4f7793de 0x67c5a589ee9373 0x21747a44b4b83de)) (q (w 0x296a7bcc90305f6 0x3cc421a457b8af6 0x3cc6792800c94b7 0x3c927bdc5451ec1) (w 0x345c736413f827e 0x1dc5a84d178aae 0x2a1e0328a8680ef 0x3d3a5a8c1171c3d)))) (q (q (q (w 0xd345434e6d8466 0x4412d82891c5e 0x371412c8c89083e 0x966119830b0436) (w 0xd36185841f1905 0x30ba1e6c3cd0fa5 0x2bca20fc85712c6 0x1c4c60747d39396)) (q (w 0x27d44e44a879be2 0x32267478f049907 0x1502736c30b1cd9 0x51454645418ace) (w 0x2e2c5868f009d1f 0x140c7478f25801a 0x61423f4e8f8a12 0x82c5d741858aea))) (q (q (w 0x4ae00c812a975f 0x14bc3348dc109d1 0x3d3e2ba84fe9b83 0x377a44ec5451139) (w 0x71a6efc43f0f02 0x326a249c1cb0926 0x178421c4c9b861e 0x3dec63a80210812)) (q (w 0xfb428684c50a8a 0x238617e88e08bc3 0x106020803f0661 0x289a44ec5131139) (w 0x2e41624f7d822e 0x1cac1ca40b98496 0x3dfe14683208497 0xbc458089ef144d))))) (q (q (q (q (w 0x1b1412542f183e2 0x18c631883c68497 0x1ad43ba89110631 0x244661287f10fd6) (w 0xd7e1e2835f1c4d 0x1362513cee70b21 0x15e46fb4487890e 0x1cdc32889868af3)) (q (w 0x194459b49879272 0x389e2b286849bef 0x26d2773c713166d 0x24d427b4f8183e6) (w 0x384c4cc800c926b 0xdb40f28a889f07 0x3f43cb8f649f0b 0x2bc41394797820a))) (q (q (w 0xb7c3e58d209ecb 0x313c07c8dc08f97 0x370610d879d117a 0x16b27c3c9c51151) (w 0x154441d4f89899a 0x1f946124f8b8cba 0x193c773831a9f1b 0xc6a773c36d0cae)) (q (w 0x82c15c4df79bee 0x86c45987688573 0x1da4297899c8ed3 0xe861d08a1a9f1f) (w 0x1d7c21f87971cd1 0x165462b85310936 0x33844ca8d870b22 0x27b479847979bc6)))) (q (q (q (w 0x1d4c3c7879693db 0x36940358f8f0da6 0x1aa467847978436 0x315e1b58de69437) (w 0x3a125bec3a316f9 0x20d46224ce183ba 0x2722622c5e90f3a 0x225441042b5856a)) (q (w 0xa842fe489599fe 0x17f61858e8a8543 0x16e26c3c5511c55 0x20d44ab4ba7974e) (w 0x2eb24abc5e90f3a 0x3ad45b54de79a86 0xcac6dd831a9c57 0x494391871718ee))) (q (q (w 0x3c047b04dbb8616 0xdb45de4e8b888e 0xd8e1c383629d6b 0x37ba798c3fb134d) (w 0xfec27b4def85c2 0x19744844f618252 0x38d421b49098a62 0x4aa71ac4350ba2)) (q (w 0x2f5418c831b0252 0x1fac39286b50eea 0x4ae5dd8b490fe2 0x4a43bac0190d4d) (w 0xc6418d8d591a86 0x1ad4489832b187a 0x33d25ddc30b0e4a 0xe2c4a44c3d937a))))))) (q (q (q (q (q (q (w 0x187c5cb4cf5871a 0x3d746c4878a972f 0x34461858d108f17 0x11f447882c9158d) (w 0x224c33d851f08ae 0xa2c62e42c98cda 0x1fc4164891c8517 0xc2c32d8d110fc6)) (q (w 0xdd478342c986da 0x29fa563c3191127 0x101c5244a7f8276 0x2abc2d88c44880f) (w 0x3c7a2d8c8350bd2 0x18ec0734a4983ea 0xb261c682c8988b 0x3176185821b1251))) (q (q (w 0x732487c90f166d 0x38d26c4c0bd0772 0x2e3a025c03f0096 0xa540584e358da6) (w 0x3e22058c0e501be 0x2e9422342958412 0xa561048295141a 0x16ce2d987a10cb1)) (q (w 0x36340d4809d09b5 0x196625887ca89b7 0x15541fa882f1561 0x2e963038c86905f) (w 0x1844ca896308a9 0x1c8c36c81609b1b 0x36360828d8c9e0f 0x8c6090823112e1)))) (q (q (q (w 0x20c40da81550655 0x265c37a86f31166 0x6d24cbc06b0616 0x1c647a641b59b9a) (w 0x196c6118bd49e3f 0x3e2626284469847 0x3e46082805f0369 0x112e3b3844b0c69)) (q (w 0x1c9435a8ac70655 0x181c6024ac78616 0x3f447489009f27 0x381410d8c5d0462) (w 0xc2c0f28d8d00d6 0x1e843f1890e91d3 0xdb418c87150d6a 0x1b6c5918e809203))) (q (q (w 0x6d603581b4921f 0x2ef2591cc4f1751 0x35725d4c66d0e26 0x31761c986090fca) (w 0x18ac31a82ad0e09 0x20d43e08d4d19e6 0x17a438e87211166 0x381677581629abb)) (q (w 0x32624e9c65d13a5 0x1b44418832b055e 0xc07e883302be 0x373442b40038616) (w 0x274c3874f958206 0x274e7738bbd1752 0x3b9e08183771751 0x19c4449899712e1))))) (q (q (q (q (w 0x1a841fa875f0a3e 0x19343298dc709ea 0x28643b385b507c2 0x2b1c3bd87a50fc6) (w 0x6d47c8821b01fa 0x6d6092830b0bd2 0x105e2ff846f082d 0x13d61ba8d5f0cd9)) (q (w 0x32a2338c38510fd 0x1a062b584fb0d02 0x357e67d885114ed 0x1a6c48e81930635) (w 0x1d1a6e3c3730616 0x2dbc5508cf30442 0x18042f48b791472 0x20d432d89bd0f3a))) (q (q (w 0x32ca3a3ccfb0fd2 0x28e63168635089a 0x3b227c8c65b1271 0xe344954f97871a) (w 0x12a43304f998616 0x17a44dd88550fae 0x198632d85af0c02 0x14d42c388a50801)) (q (w 0x16bc67d8cd30cc2 0x100630085e90cb6 0x33ea330c54f157d 0x181417146ab8d56) (w 0x3d3242ac62b0c6a 0x100620088a590a2 0x2e72533c22114cd 0x44c46c4b9d8276)))) (q (q (q (w 0x81c1838be09f37 0x152c2848ef697c3 0x15fc0a2869c9def 0x14127cec1f10756) (w 0x34327cfc1cf0092 0x160470a432d865a 0x7c24386889a1b 0x1840828160890f)) (q (w 0x331630a8cc49f43 0xd2a53fc40514fd 0x2ba7d1c821180a 0x7c44dc8db906f6) (w 0x10c75940af8886 0x2324051899b01ba 0x3e967808e128887 0x2bba7d3cef91525))) (q (q (w 0x14c44394aef8afe 0x3da62aa8f6890e7 0x195c18682ab1035 0x38842988cff078e) (w 0x1ab4415873d0636 0x1b4c36886d91166 0x1ab240dc1e506da 0x3ea6369881b0a6a)) (q (w 0x15d622285751c21 0x206e0f2881b02c9 0xaac7108de50635 0x24c26f2c3c1078e) (w 0x247a708c65d0a62 0x24aa255c5f10956 0xdac49381df0ca2 0x145408a8f7a9f57)))))) (q (q (q (q (q (w 0x3eb61db8f569ef7 0x18ce3048a830c65 0x2a0e0eb81031c41 0xbec4cd81bf074d) (w 0x120c70b41bf90ba 0x120e26780e6874f 0x224a7d7c50f0ae9 0xe043084fb18432)) (q (w 0x184610b83208703 0x30ba7d9ce9b1151 0x152c2234c2f80ce 0x24f6035893c9f6b) (w 0xc2c1958e2f1999 0x3c1e783832a999b 0x33326fcc1051bf1 0x86410b89130722))) (q (q (w 0x1c5441886f915c2 0x196c4674ae18e1e 0xe943478e42919f 0x1774523456f8ade) (w 0x40c0cd4ccd8116 0x1ffa721c0df012e 0x38ec2194fb7949e 0x390c666848f1026)) (q (w 0x3d743fa4ccd8ff6 0x1b943cf8fb7199a 0x19cc3f187dd0e7e 0x144c2d2852f1e8e) (w 0x75c1b988150bd2 0x3d72666c8090ff6 0xdcc2d88e3b8e6e 0x390e3fa88090ff6)))) (q (q (q (w 0x1fdc66681fd0a26 0x333644e8d95102a 0x3edc7dcc5b10e6d 0x144c72185130116) (w 0x20243fd81d706e6 0x33342698e4286e7 0x205428987f706e6 0x1fd47dc8ebe86e7)) (q (w 0x3654289854719d2 0xdcc1b68809113a 0x2d1c40a87f71012 0x333639b8f0e86e7) (w 0x2c8a25cc4b91f11 0x261c75f4b238436 0x261e1b681e105c2 0x2dc674c17f0019))) (q (q (w 0xedc6b781cf0396 0x1ffc16e89d09c87 0x3bea787c809102a 0x387a7c4c375043e) (w 0x14245314e1f9716 0x3ee07d88429f6f 0x37de45988351bed 0x8a4e9c9d3101d)) (q (w 0x29b42e484190b96 0x271c283801509f6 0x11bc1a289d31852 0x1fd41cc88a90646) (w 0x20547878ebf05b2 0x54c4f886890d16 0xaac16383850776 0x37dc39b83c113a2))))) (q (q (q (q (w 0x197c32e81d70206 0x205c2b9853b0a5e 0x19cc29c88110cb6 0x194442b86b50fc6) (w 0x27ac25c402386d6 0x29a22e4c50d18ea 0x204c1f98a77112e 0x31440945cb8812)) (q (w 0x32062ce99088e 0x17240788433007e 0x22744098ab70812 0x143406284c507d2) (w 0x102c5898500818b 0xa5c1a2802c8b93 0x335c2fc81ff04f2 0x31cc01385e108da))) (q (q (w 0x16ec67c80f1001a 0xfa42e4889d018a 0xb667b850d098a 0x31cc062c10d0019) (w 0x10e431e846c81e3 0x289408c8021004e 0x3c4016856d0b46 0x143426283e90b92)) (q (w 0x9e2628c9f113a 0x28940d9852d088d 0x205a016c0271d32 0x261c2e58809168e) (w 0x1fec3fa85e906ee 0x169426887f7102a 0x271c2b68e83005a 0x32016c0f90a1a)))) (q (q (q (w 0x31cc013850d1ac6 0x2f0c00640f1821a 0xb4087850d1716 0xfb4006402d81e2) (w 0x9c0168d6309d2 0x3d4296402d8a1a 0xb4223856309fe 0x9e28680271d32)) (q (w 0x14342238b0713d1 0x9e01385450a7e 0x13da016c1f31891 0x213c41587631b36) (w 0x1fd452a8a7081e3 0x117c43c41b384f6 0x2eb213cc56b1c2e 0x3162262c30b06d6))) (q (q (w 0x79c6b444ff95e2 0x18045ed450d85c2 0x172619e8e328a8b 0x1ab22e5c2cd1009) (w 0x208a2f0c3770a72 0x4946498c950b7e 0x16fe427882b0aae 0x223231ec68d1639)) (q (w 0x3072402c82b109e 0xb7c259863514a2 0x225e440880290f3 0x271e7348de31b21) (w 0x33c24e9ca651d1d 0x276427849e9938e 0x180c1fe882b1182 0x3a7c50d49d98aaa)))))))))) (q (q (q (q (q (q (q (w 0x1de473e86d90f2a 0x65400b832093d7 0x223200bc8671166 0x656427882b0aae) (w 0x2e62433c5631951 0x4941ca488d8d16 0x34d426e873109e6 0x12bc22c473191e2)) (q (w 0x29403d829888b3 0x27c62a58b1a8533 0x26f250dc4ad17bd 0x196c35a8f330fc6) (w 0x29465ec8426944b 0xb6418c828d0c59 0x79450d436986d2 0x295626b8e769437))) (q (q (w 0x3b2a500cc4b1401 0xdb47d34a1d943a 0x33c1e3447388e6 0x1af404d40cd819a) (w 0x1af62b88dfa819f 0x29c64068b63101d 0x32589cd7b0c55 0x27945344b63853e)) (q (w 0x213c6c5891293cb 0xd7a489c3931062 0x32534ce6b0d4e 0x2e663ff807d00e2) (w 0x14f21a9c30d06a5 0x294a5e1c7070f0a 0x77448f4a5382fe 0x124c023889897b7)))) (q (q (q (w 0x17c6e9404783da 0x1f9433d4c75820a 0x1f9628c8f5a8cf7 0x10ca64ac1f51c29) (w 0x9c43ff44338976 0x32a605b800c84e3 0x33de0068d7314b9 0x1e3c41a85e90ce5)) (q (w 0x358e0fb80769a6b 0x308203ac0750ffd 0x203a2a4c5490996 0x30862a785570586) (w 0x19ca6bdcc1f0a15 0x1ffa6c5c3770a72 0x144479a426d84da 0x33163468cc49b37))) (q (q (w 0xf1c1c482d30e0d 0x32861e28ca10782 0x39c294845f088d 0xf440d881a71dca) (w 0xa92294c09d079e 0x143c1d342fd85fa 0x26f450e8c84874f 0x20d4460884f19e6)) (q (w 0x14d429887bd0f76 0x17a42d78b3d0c56 0x287630084ad0cb6 0x37ee2f685351679) (w 0x212a075c01901d5 0x144c7a84e159c46 0x365c0528e309c2f 0x26a46ab8a330082))))) (q (q (q (q (w 0x1fda711c4d7016e 0x204a718c7fb03ae 0xe0e40b88150706 0x38425e4c68b1791) (w 0x177c3ff4e339df2 0x29fe2888a7e8bbf 0x1ca5b0c20116c1 0x1a2c6b0407383de)) (q (w 0x39a608b8e8a9ac3 0x3832501c5131405 0x133c5f04e0d83fa 0x33ae2a38cea97c3) (w 0x1af213cc50f04f1 0xea431e46bd83fa 0x18f610387da8753 0x3bfa3edc1ef1f05))) (q (q (w 0x7c47bc4e77813a 0x2d2e49f8b4a9d17 0x37da5d2c6091749 0x41c00b4df786da) (w 0x18a61b68628802f 0x349a74cc1fb1e95 0x14c47c543ad875a 0x359e32d8d669a4f)) (q (w 0x37ba74fc1fb1eed 0x7ec78d4def8966 0x3bfe0f78f709d97 0x112a1e6c3cf0799) (w 0xc2c584444b8bd6 0x2c266e08f8e8bd7 0x1ffa17ac2f50ffd 0xbe43ff42f785ee)))) (q (q (q (w 0x88e11187fe85f3 0x1ffa174c2e90ffd 0xc0c3ff43018602 0x176e2ed87fe8607) (w 0x1ffa2eec5dd0ffd 0xc143ff433b8676 0xbb617687fe860b 0x1ffa175c2eb0ffd)) (q (w 0x9843ff426584ca 0x21e04387fe84c3 0x1ffa045c08b0ffd 0x2043ff408d811a) (w 0x1f603e87fe8103 0x1ffa038c0710ffd 0xcfc3ff407980f2 0x98e13187fe867f))) (q (q (w 0x1ffa120c2410ffd 0x9243ff42438486 0x91e12387fe8493 0x1ffa042c0850ffd) (w 0x9a43ff4245848a 0x99e13387fe84d3 0x1ffa137c26f0ffd 0x954128426b84d6)) (q (w 0x89e12a822684a3 0x24a112c2550449 0x954047409384aa 0x24612a8090811f) (w 0xd1a1a4c2550691 0x9541a1434784aa 0xe08e800284ab 0x9ba1a1c36d1f51)))))) (q (q (q (q (q (w 0x91c2e947ff8606 0xf761a083dc8ba7 0x2f6e1bb853917b5 0x2642405c13b1015) (w 0xe45554dc186da 0x26ac74d8c7b19a2 0xcc2555c06b0436 0x39c274dc2470676)) (q (w 0x9044f74e718676 0x5341d1833107a6 0x1a2c3404f0f8676 0x3c6e28380270d03) (w 0xf6e181833b07b5 0x3cce1638c7b0605 0x2cc60f08b311c15 0x128c29a85f5123d))) (q (q (w 0x17d6353843f1a86 0x3a8c17285351bbd 0x3b6435086a90e16 0x38cc703810501fa) (w 0x33fc15581e506da 0x29161048a449bbf 0x318a705c09d060a 0x318e01e83f91f42)) (q (w 0x4140b080130639 0x91c2ed826a9c67 0x3408b84da9d47 0x3cfc07380b7099a) (w 0x1ffa79fc54701ba 0x88c69747ff8676 0xcce19d826d0666 0x39a63fc33f18fd)))) (q (q (q (w 0x34be04f82f700fa 0x38e2241c3050905 0x1fdc3fd8e310206 0x18cc4544f4b86da) (w 0x196c29a85590b0e 0x4ec45b84fc8c67 0x21863058860916f 0x3d4617c82ed04fd)) (q (w 0x31ec37d87c515f5 0x3d6e257806905be 0x5c462f840b1699 0xcfc04685110282) (w 0x5b412a808c82e3 0x236c69c440b82de 0x2342ef8436969b 0x91c19d8a22886f))) (q (q (w 0x1fd472289dc9447 0x254c79549dd901a 0x27745ec8ebe9ee3 0x45c6b74bd98fea) (w 0x26bc7b8800c9eef 0xf4c2d083d49ef3 0x8601080908b43 0x322a7c1c10d1a79)) (q (w 0x4f40064c8b8102 0x3e0a09ecc8102e6 0x1040064c818266 0x46c19b4041827a) (w 0x3209ec2471bd2 0x2d045078c1f0216 0x42e0a0833d0406 0x3cd2584c5e91611))))) (q (q (q (q (w 0xe341a64c1f80ea 0xc3c18e434d84b2 0x3c045c54de981fa 0x2ccc2a181849f07) (w 0x24820c2cfb71f06 0x343c2f54921867a 0x17b43af85eb8e52 0xdb433786730cba)) (q (w 0x1f8c76d8a609667 0x298638786b51182 0x103620682490ba1 0x296a76dc47f0a01) (w 0x1ff252dc5dd0812 0x2ba23fec0750682 0x28ec33f854f0456 0x19fe30088c1109e))) (q (q (w 0x28ee19e8bf71e69 0x8a21a0c341183d 0x9bc13682f50666 0x20a2114c5dd048e) (w 0x9b64278b57157a 0x13c135829b01c1 0x135458783050092 0xaec12840e1800e)) (q (w 0x51e0a38f27066a 0x5fc0c08dcf0019 0x2892128c1cb039e 0x21c0b5429b8c02) (w 0x91c2ed826e8577 0x20a619f89c28667 0xb3464b82b11235 0x35346798a788563)))) (q (q (q (w 0x3c043ed491b8bd2 0xdbe1b2836e944b 0x17b46688f59087d 0x25243154abd990e) (w 0x4cc696494985aa 0x2ba612383368267 0x28c587c0711641 0x26bc519800d05ee)) (q (w 0x37341904b2183de 0x17cc10f85b496af 0x23461ba85f311a2 0x14125fbc22304d5) (w 0x85413344198832 0x177c12287fe84cf 0x18542064c1f80f2 0x2346cd440d8bbe))) (q (q (w 0x176c1218d74992f 0x366e2ef8db49aeb 0x2fae2b5801517d5 0x15bc0208f7b088d) (w 0x145419e82110266 0x13da099ce97074a 0x111a2b7cbff18c6 0x31225cbcb971c4e)) (q (w 0x3ebc2234c498416 0x369a13cc279074e 0x190c6d743a78416 0x392c2ed83030c92) (w 0x14545e746498c2a 0x191c13e8624979f 0x14fc2234c6387b2 0x2f3c6d985a7097e))))))) (q (q (q (q (q (q (w 0x111a5e7c5150422 0x28265048eb91416 0x28226d3c50703fe 0x37e45b54a098a0e) (w 0x36d640c865709ba 0x111a6beceb91af9 0x8445058a0d0a92 0x93406082c48a93)) (q (w 0x3061d183a70c32 0x16ac2d3853f0971 0x280c6ca83a78a26 0x1cbc6be85aa8a7f) (w 0x1d4040800c8b57 0xa5c14e82708103 0xaee07c82ba852f 0x10fa505c57f0929))) (q (q (w 0xa140964a0d9c02 0xc9c2bc8446825b 0x29405d8446850b 0x2ee6bc8f2b01ca) (w 0x111a2bcc22b1461 0x2236345888d1eae 0x1bf26bec0bf088d 0x1b140bd865f0622)) (q (w 0x5ee172870b0dba 0x31a215cc33b0571 0xb961e982c70fb2 0x14c429a86691d49) (w 0x4ec7a784468623 0x368237ec51114fe 0x34342234a7f8236 0x28e26a2c1f51a8a)))) (q (q (q (w 0x17a44db8c070cba 0x199251cc38706da 0xc041354da1801e 0x36161808d849b9b) (w 0x1224152846109b1 0x2e52230c0a301ce 0x173a6e7c68b0ad6 0xbdc07345cf848e)) (q (w 0x9ba6fcc1ef0146 0xbb62ed82ed0486 0x924038814b00a1 0xfec02b414b8826) (w 0x2f417582c480af 0x92631082430772 0x282a1dcc2011635 0x1fc29444138d32))) (q (q (w 0x282e29a8a728c43 0x2422020ca0f0081 0x2fe411f83650aa2 0xfec1fc84ad1896) (w 0x8fe25682d51356 0x17b4679862f1291 0x254455883f9047e 0x8fe41a84ad00d6)) (q (w 0x240c0dd89ef0735 0x7c40db80df05de 0xe6e1d28e6485df 0x37c217ec0a305f9) (w 0xd94540462f8616 0x283e09c8d449293 0x34420e0c1c1034d 0x2ac46da4a7386da))))) (q (q (q (q (w 0x1f40064a8180d6 0xb067db82c09637 0x11fa5fcc7c10621 0x2345f78501189a) (w 0x1406284833f0282 0x1c403e8ce90351 0xc145f1854b014a 0x11401f8462989b)) (q (w 0x1bfc60888a8807f 0x33a6347868488c7 0x61423f88bb160d 0x22ee7db85091f06) (w 0x3af2688c31702c9 0x186c6584df1848e 0x373e6e78f1a9963 0x3a4a700cde91555))) (q (q (w 0x110e76281ef0886 0xee2713c68f175d 0x2347a243b98226 0x387c08c4e658bbe) (w 0x12c042845f07e2 0x102455b84350862 0x1774025c3e90a12 0x10c61238c7e8233)) (q (w 0x7bc5f18d7d01c9 0x21c63fc305086b 0x10d426184469afb 0x1c0a74bc30517c6) (w 0x6040234ea58a3a 0x151625685449e37 0x2fc4d4857d1bb5 0x376e0f7814d0986)))) (q (q (q (w 0x128c2c58ca1087d 0xb346344ca18aa6 0x2e1c1284c698c12 0x3882795c09d0146) (w 0x3a5a710c73f0d6a 0x3d3e0298f3583de 0x1b64459873d1bc9 0x3d3c3fa4de58da6)) (q (w 0x2f7a6aacd5502ca 0x3d3e2ac849b0c16 0x1ebc3f88abb1539 0x1b5474a4a9d8f32) (w 0x2b6c1878739025e 0x1fd2097c92b0782 0x2aee24c84af1afa 0x12ec23d8c7f0fe9))) (q (q (w 0x3d3c367812e98ff 0xb1c22187f4825f 0x286c6b4850d0a9e 0x204c300880d03ca) (w 0x1cfc36d8caa8887 0x3bac5068adc8a1b 0xc3e3af830f061a 0x236a00bc0170e6d)) (q (w 0x4fc00646cf861e 0x21343fb48db821a 0x3ad44b18d549437 0x39140f7848292c7) (w 0x106408d89a700a6 0x15fc40680070156 0x24a47a8826695bb 0x9ba133c3850762)))))) (q (q (q (q (q (w 0x1a1434486370c76 0x1064027804304ce 0x111c56e8a6d1d8e 0x1d7c237849b07ee) (w 0xeec1a28d8d0d42 0x3f42bf8eb102a6 0xc2c4098e9d12c6 0x14d40f2880d1006)) (q (w 0x14e450d87fb0a62 0x264c6588ebc8087 0x205c2bf8e930afe 0x111a021c8170086) (w 0x298c0c28e1f11b2 0x1b2a027c50915a6 0x24a410a82690456 0xd1477081e50616))) (q (q (w 0x54c2c283bb1006 0x26c47a88df10bb6 0x13c02186150afe 0x1fec29788171436) (w 0x7b45a140438a72 0x1fdc62d81130276 0x414794426789d6 0xe347cc8f971e9e)) (q (w 0x190a134c1e506da 0x90413182610c4a 0x22541c28339066a 0x19d42a78a650afa) (w 0x1712130c14d04ce 0x1b5435085af1dfa 0x1cd439c875f1182 0x33fc7a7810501fa)))) (q (q (q (w 0x7941b68385025e 0x231c497412f84d2 0xce419a824104c6 0x7440c081831ea2) (w 0x14141f988c9025e 0x9a4401814d04c2 0x19d4275881304ce 0x294c006412f901a)) (q (w 0x4fc2458eed1cd2 0x1fdc62d81130276 0x4143e9413f89d6 0xe347cc8f97112a) (w 0x2f7a0e8c1e506da 0x192c2ff849917da 0x153c53285f70c86 0x294467f4261829a))) (q (q (w 0x1fd42578aa3070a 0x88c751805300fa 0x14145da83f3001a 0x5346e182f904c2) (w 0x7444018247135e 0x4bc2ed813f03ca 0x5c4205412f901a 0x5c6284811303da)) (q (w 0x53c130c9af0019 0x1fdc0e882639006 0x14245c58a6d02e2 0x10c33a8697025e) (w 0x14d42c283bb0a5e 0x10e29c87fb0a62 0x1fd4043820117d1 0x17a42d887bd169e))))) (q (q (q (w 0x13ac3fb8c5b0226 0x28320b8c81506da 0x2bec2ca862b08fa 0x1f043ca85e919e6) (w 0x1cdc39d873d106a 0x12b4342838517fa 0x20340b881e5102a 0x91c55142018afe)) (q (w 0xe142f4893684d3 0x1564506426984d2 0x110c33b8c510712 0x74440182691026) (w 0x79410088170cb6 0xdb440684ad02e2 0x357c4094171902a 0x153c2bf8ab7102e))) (q (q (w 0x14245c58e8f14da 0x10c40a869902e2 0xdb429a85310ff6 0x16141dd852f0a72) (w 0xb6400c8cc88087 0x2ca44868eb5070e 0x1c9435a8cff078e 0x5c6185836d0e7e)) (q (w 0x2af2100cd8d1395 0x345401d8c4b01fa 0x253c4eb81650c6a 0x23dc37b86d50f82) (w 0x1cdc39c873b1166 0x12b44c58a4f1bda 0x794035836d05ba 0x77))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,252557299467942016686489804819),(2,6287759921559154487898967522721796),(5,1013423726082072711),(8,572013781551865897),(10,1148541614534877319),(11,11843079928893306781701),(15,7674638256168252850309),(16,7379382258549992243241),(17,554002132156784665),(19,15101255881),(20,66497856797758229383905413),(22,9445818456959444689053),(26,11843201538727830822919),(29,34155733477827676838633497),(31,4868332964281059952614886916366471),(32,534847527736942039470343110802),(33,968327252440260648),(35,57430138351365318950174864),(37,574474001738247995158714056744),(38,122060287959175),(39,9408924966062776721565),(40,7305658333200229924999),(43,12101573066945013620743),(56,79723788034088),(57,923348435066822791),(58,84121834545192),(59,7969898764533436194951),(60,110510113611816),(62,79723788017704),(64,84122438541352),(66,110510113595432),(67,84122371432488),(69,110510650499112),(70,110511187370024),(71,7379346223155702169641),(72,7379382251952721133609),(73,900803498022608937),(74,15237582624165011775561),(77,1207024624592855044),(86,66498520984134821384265876),(87,8080543185334462185604),(88,515044717463179285298995593348),(90,1216014784571498502),(92,71938096854073946101915783),(93,557138910629564697202163515527),(96,42540184497828096108800296699320205469),(98,84122639843460),(99,1148536666665328775),(102,11806281034482084618249),(103,1783485376896278532),(112,596757224602989684084859527208),(117,1365185175439756402694),(119,15827698258648691277843),(120,1022608598670229526448183894038),(121,7010483406423381401742),(125,3468379716619109343251),(128,1002816059321899812604786917382),(133,7969961819877565243545),(140,69823509831547605520416808),(149,21103462059576117614963155579089338392),(150,1657386790648520749),(151,348489191081627295433014448224004582416424),(153,1148541612991111321),(155,828746454008995975),(158,1022608294705032899583736995880),(159,127008022700056),(163,69521167556555819269013545),(165,1040449721154461736),(167,972895730502393991),(184,1072090229976009595422668750873),(189,38091635387179729846165406332181463869619171377168),(194,9408825884671951315101),(195,8080543201829485658269),(202,15237582622516415488022),(210,66800826311576018872311944),(214,66497856833787026402918545),(215,8228238752157111845004),(217,58337054090517622757064720),(218,4169356013961805635609),(219,7674638251220450508936),(223,66498594793639009963974801),(224,67404551139949553256620172),(232,4685909885671885430809),(256,119988581069112176627884055),(262,72845455346594921403482248),(273,95118829854760),(274,11544076329),(275,11074043945),(276,69822882543158361513328680),(280,2693472355283235971079),(282,31131979875570177766735876),(286,10847144917140509089798),(287,4650206324042094278847692664151046946476597273),(288,100617059360808),(289,127005338427432),(290,100616522227752),(291,127005875298344),(292,1148544910317723688),(293,2361467000100808409132),(295,127006345191559),(296,67102393526067036201074820),(297,115465993148859566883962927),(298,105565532897321),(300,38387527307342936919056409),(304,100615851131012),(305,7969961824273866719286),(306,128105521225768),(307,1035946125218258968),(309,8560081975006121230376),(310,1022603762376758858507896021054),(312,8560118009300698333224),(313,14906410433264648462368),(315,220455974060076),(316,77077507516134643362963609),(318,12685009052),(321,169328079380500),(322,9408758316380198248598),(325,7220805243570483658877189371674670),(327,12987016787982040137801),(328,8117414155484079988869),(330,77379554481080116186423441),(331,8744801627218558124072),(332,4239531220613649131272735672115333),(333,93394205547188214552862780),(335,999920074092650643),(336,15906472125),(337,1941645),(344,1657487398176940073),(345,15237452002731508555814),(346,33854018585804027585839148),(347,42207532655818064186526375102639046791),(348,77077876451004021784944680),(349,55616491349509745183883285),(350,55617339778105305832038423),(351,122060287959187),(352,77380661375804228358561993),(353,122060220588185),(356,4685977453959947149353),(362,1657386790648389673),(370,500938017753159896708284458108910631133257),(372,106114751782952),(373,97318524297256),(374,8892371076208741384232),(375,515041393765730079357768138888),(376,8892321541560777023636),(377,42207877481547381159018757182532493448),(378,106114751766568),(379,97318390079528),(380,132503030833192),(382,596758432680200539923281059985),(384,106114751537192),(385,132504104607784),(386,132503030603816),(388,67076786626637),(391,153822585245432903825111716198839669170196),(392,7464206539726112154260466481709100),(393,8892344059559383851165),(394,1603340847884509235),(403,1148531717184946326),(406,911217564834384499353651109910),(409,72846303856306410151280680),(413,106115288719400),(415,101717107744808),(416,7969961819875551797288),(417,84930839294103880663769108),(419,101717040627753),(420,105565532651561),(421,945824576877196547209141133366),(422,4685977454509031759897),(424,8892344075503443386521),(425,15975429841075898376218),(426,1085494517682479270),(428,72846082598943822647009416),(431,14906410433261427040288),(432,6490650874821122007319212233850909),(433,292766415063351318),(435,208913383776285),(436,111232539107862524551643181),(439,20670013460),(440,549474891687338016),(441,9408920465210988494996),(444,140203907670241),(447,12886450332),(448,633883637795502617563149607062),(449,1144046262183247913),(460,4648863265240792809516),(461,77380661164109204261380241),(462,7121240435907661799566),(463,6494042131851214160008),(464,1040437629144195247),(467,1153045214564786336),(468,140203907358895),(470,62266579616683673146015888),(471,1153061707239055532),(474,1661872247864344584),(476,8117490733720444018833),(482,11806488200064071442464),(486,72846340961469238487752861),(493,77380144655278989154451496),(494,77380661164105354695614504),(501,70125667467949770584162437),(504,8117540284860613075076),(512,38387564200849228763414600),(515,1148544912465666193),(517,534850852578089381280299008148),(518,9408924972109150609448),(521,9408920464662172532919),(523,574474001590606467129653715023),(527,225195925964988424),(528,68628048227209346605855202657771569196),(530,1477220814649761797),(534,8191322748762079862938),(536,1040449723704746024),(537,72845824385085578860331144),(538,72845824349043035194138760),(539,72845750562080487002808360),(542,1576329145255452749),(543,224306412503116),(549,13578406981845148631081),(551,14021110830164813267021),(554,169328146284549),(556,12986944728737325260817),(557,15827815372583391010828),(560,326708294684930341953505692676495208751240),(561,8458002516413998335508900412243996),(562,628946386297930151885222052014),(565,1720444883154165807),(568,1657386792527716423),(569,114859759207489493281546272),(573,110510112833552),(575,968384434159108228),(576,4685981958111276752969),(577,72845344517507293060857896),(578,62568921720526574835605640),(579,2843671721107785633520373361497867699417628805),(580,7637744768020833730696),(582,72241287652276471152017544),(585,932349587209011350),(586,140754602934455),(591,34155954870289456265691158),(597,3579082723800595562513),(602,33853243727977340482420752),(603,122407871739043814562168848),(604,123709689569481),(605,132505782591689),(608,68010194893611054184792209),(610,2398355982997856165910),(621,39881302521181483182778978484463239301),(624,1148550411231920273),(634,1711537191379157037),(636,15237433991083321770006),(639,67299307009257940687590600306583765024),(640,968384433085423656),(641,999917878962102407),(645,8486470657789723353222),(646,15975704617828107919385),(658,2555860939761960315924824438521864),(659,129661795582611912733114394),(660,5213057168912366278167256118657157),(661,5152286703870634715870868393869454),(667,12987016787980898795549),(671,1153061707440529568),(672,15101288605),(674,911162256478240731553243602985),(676,633898146196754211055391187097),(678,72846045768535756489457800),(688,4649007398023202455628),(695,56830176127253200250016389260233613334),(698,9408875425917187055816),(700,13208620918393862283337),(701,140202699579596),(720,68010084109550075327742128),(721,1153045214564819145),(725,77380144799408472559460512),(728,1878119801802334268),(729,4501491996626459852850),(731,13135342842255081938949),(732,195720653602852),(735,1022576859423557065249462099972),(736,229255422312453),(739,1612345296145604655),(740,11364063645848260018196),(741,13577312601638340780073),(743,1071984270166646824),(745,1044962120432017448),(746,9408924972660920205478),(747,8855509139098915356855),(749,132506789404712),(750,128108608430120),(751,132506789158952),(752,229254684188692),(753,128108541313065),(754,14021065786471555457094),(757,540383354250165637419221810291125193637892),(762,37269373460594766694689929807651667559747386654724),(765,72544293924466170686316692),(766,4169401045560032829469),(774,572024229798010927),(776,1387141673599180820),(784,5213076978371768834200345217474693),(788,4685981937218408079380),(791,169328482033705),(792,279807698323392388059114111008),(793,63478101039934802457859746213006884908),(798,9445602261634724896913),(800,5192925804921273141655915116216513),(801,9445818464106941358256),(804,77380661380308377942892584),(812,34156139229618510651138065),(816,140203907358815),(817,1720444882952609847),(818,3320765255824928448516),(824,7047048082313669976084),(828,945896811412547764048678862926),(829,38387896287285699708321854),(831,8377170021391663199715618162876519),(832,77077913367027761742012616),(833,534852666298923245296348700805),(845,571992890495205405),(846,8191210140627708854419),(847,216055242866692),(848,218254266122244),(849,13208332659427186671657),(850,213858904293420),(851,222652312633348),(852,224851335888900),(853,38387564200849228897681488),(854,229254348898324),(855,4685896380920115945494),(856,31133308234815862091358230),(857,3514653),(858,3547445),(859,240188780772654411993527296020),(860,21762140573662811898560516),(861,3252489),(862,1153045214430617745),(863,3318029),(865,3481873),(866,216057927548972),(867,1012743163614333439190019227652),(868,3252501),(869,292768064330842144),(870,3173083187703512612868),(871,436941336297535454970740709774932912054292),(874,3449113),(876,3514649),(877,3547417),(878,3219739),(879,3318043),(880,2629917),(881,1715933587817988144),(882,3547421),(884,3318049),(886,3252519),(888,15348082927576656674823),(891,3449129),(892,3481897),(893,3547433),(894,1148536116171317401),(895,3542193746400837730332),(896,217707194990636),(897,216060075294796),(898,222105241501740),(899,224854020571180),(900,19344953156848290564997136),(902,123615026459538941398024208),(904,194069976809492),(905,3121461),(908,209464213143572),(909,16624574865262901811396616),(911,3137847),(914,3547447),(915,220458121805900),(916,222657145061452),(919,8892344072205176938656),(920,2341909112827699605143623500257158086568273095956996931609),(921,1603450799382667284),(927,3547457),(928,3252549),(930,8892253977669620867212),(931,4685981958111276630071),(934,30830486416546752706707495),(935,1148550411634352318),(938,1481746407194722384),(939,3481929),(941,1878043380710350865),(942,124826092304153396034289690),(943,217709342736460),(944,1878068121400131634),(945,15237433991081509568534),(946,3318111),(947,195720318058537),(948,1878122005388558377),(949,93089501926805065055649796),(950,127008492937417),(951,100615582834820),(952,436899197472735254),(954,1823978191459598342),(956,3514711),(958,7583793193),(959,4685896380920317272089),(960,1783478785128718412),(964,1148519072331563158),(965,508946894429593617),(970,3514721),(971,534819416632472198100268875801),(974,3416421),(975,3449189),(976,3481957),(979,495452587550965801),(981,1153027620096893081),(982,3481959),(985,8376949636931804880066891426742276),(986,119998505593084561550655492),(992,3481969),(993,9408924968811891458255),(995,1153061707239137463),(996,65287455004382687891259409),(997,34156139261143708042731537),(998,34156139337704901708029969),(999,106389641527147772022104089),(1000,12654826762671814287367),(1002,2398346973050896154656),(1004,140202632265839),(1005,990895282651799686),(1010,1148550411231764633),(1011,61964864639088881522802824),(1017,88520953921552),(1020,68010268698597898839072796),(1022,534848433287459985336807456808),(1023,72846340790326953545629736),(1024,93702598165064096694992915),(1026,15237582622516214161430),(1027,140202833797313),(1029,1040450275608436889),(1036,12618036868861838114889),(1037,255044967753989769519654141960),(1038,2892057),(1039,9445818464106941120684),(1040,210015244501054),(1041,8376949633909195151582347344945156),(1042,4169459615997574643780),(1043,28412966809682178847457288),(1044,140200014716968),(1045,3383639),(1046,2810185),(1047,3579060206902842671112),(1048,3383607),(1049,2287643980713353723924),(1050,3416445),(1051,3121505),(1052,4501491996077509541968),(1053,4501491996077509541920),(1054,549492487162011680),(1055,131401304367238),(1056,9445881507353825190033),(1057,3468379716618840866835),(1058,13023973324872827199510),(1059,689126068594417713),(1060,1540282755446104086),(1061,170428463505430),(1062,17114521753),(1063,3383679),(1064,3137917),(1065,3121521),(1066,61150653938432733937399144193888419856),(1067,169328146358297),(1068,1387154319324979225),(1069,8302007711854148894856),(1070,12953575596),(1071,7969862735735947444360),(1072,1612358492499861574),(1073,14563876936),(1074,3800421130838347137049),(1075,69521536649081426923864264),(1076,2892061),(1077,10805313600),(1078,3121473),(1079,7674552683927042113669),(1080,101715093749800),(1081,436899197473046560),(1082,3137889),(1083,1724931989905735712),(1084,34156139337704900969791505),(1085,1148541614803321025),(1086,140202229817494),(1087,3210012724991398977556),(1088,140200082071702),(1089,2892097),(1090,1445708813008764960),(1091,2629941),(1092,101709120864280),(1093,15101255833),(1094,1148550411231789246),(1095,101167351906367),(1096,1153027619828244625),(1097,2250750497514676436996),(1098,4685909895567490138137),(1099,140200081801270),(1100,7010469897823791005838),(1101,1153061708514443439),(1102,123708817088660),(1103,1720444884026613847),(1104,9408839379524223475862),(1105,4685981961959567392816),(1106,210565000470620),(1107,508960639130607664),(1108,3320765255823988736044),(1109,9408924951217289167001),(1110,1148541612990840974),(1111,1603450797033684997),(1112,8560262140434176327816),(1113,3416373),(1114,3578961114513948221462),(1115,8191322751508845084744),(1116,14430052487),(1117,1148536115969974429),(1118,229255422902308),(1119,1013396238090027144),(1120,3383655),(1121,3800358080443899633705),(1122,9445881507353825247385),(1124,126457260597391),(1125,115465033918152339079282710),(1126,85837312131222542831747084),(1127,572010482345680921),(1128,8188084269),(1129,169882734526524),(1130,549489736100904980),(1131,208915732897821),(1132,972890232944042132),(1133,8523368657781093736580),(1134,7969898747490334834833),(1135,38386789266441003673731110),(1136,77380144830927622167339181),(1137,4685887361626233339936),(1138,4381456084685895995358423942504484),(1139,65289410679057909577621637),(1140,3578997148810270285849),(1141,8302034746649273958557),(1142,176479804293180),(1143,549492484208885789),(1144,33854018585810625662386222),(1145,3137879),(1146,169328817618985),(1147,3449161),(1148,29319919527915765965029384),(1149,29319845686892427106058248),(1150,29319919473868721944264712),(1151,38387896201690914952200230),(1152,59377990385700),(1153,106115355779217),(1154,4501491996077509443661),(1155,572008835897106487),(1156,436900847009005628),(1157,4501442453731889610784),(1158,169328817659940),(1159,589420573055183069515170739829043942858774),(1160,38387453493357689707135012),(1161,1860056473280110639),(1162,195719982514217),(1163,3121495),(1164,28412966863738020437475350),(1165,114859316625254856432017454),(1166,208915732856892),(1167,3984933619668022165536),(1168,77380144655275139320225945),(1169,29319919527907518889558048),(1170,9445602257235134111805),(1171,549492485215731741),(1172,292768063995281440),(1173,2398355985747843219476),(1174,12987016787981905764384),(1176,4501442454832206544928),(1177,1148550411701723343),(1178,29319919527919614054105110),(1179,4501491978483175751712),(1180,549498532529569824),(1181,3468379737511575207961),(1182,279803768724151291762180300820),(1183,106115691421853),(1184,1153027619828400285),(1185,12987016787982039916561),(1186,10330613552982870114321),(1187,99135717629532080812924953),(1188,25502122043),(1189,8892402627796626964589),(1190,1720480069539807342),(1191,12101573072442572193800),(1192,99136086609449551411879961),(1193,8117436684477601554572),(1194,12101573072442572193860),(1195,229255758446660),(1196,508957339790188576),(1197,34156213174251582665654304),(1198,34156139337732942207516704),(1199,14899962013),(1200,140202498285725),(1201,40047415327049424365521431046616457236),(1202,34154847935006555813085201),(1203,279803768539683866970218111001),(1204,67404108418090684514402440),(1205,1013423728363749521),(1206,29319845686869884097691656),(1207,1720444882952634419),(1208,2693409303239185342486),(1209,1585320401456832537),(1210,31133049903827740552118294),(1211,1022608598670481767612419940439),(1212,140203706245310),(1213,2629913),(1214,19647258394216945212899348),(1215,7748194942241286616875219410231340),(1216,1844859072549541281800),(1217,8377105639140408215795171444056137),(1218,1396172513025007638),(1219,4169450585153920466961),(1220,15237402456538739040278),(1222,19647258394216945212899336),(1223,10330505466592283009046),(1224,4685887361626099081248),(1225,140203706269879),(1226,1261025489527570437),(1227,2693472355283638689817),(1228,990895282853224595),(1229,62870636653085369849487502),(1230,229254348898345),(1231,235301662851092),(1232,66497856833787026402869381),(1233,29319919505397767626555414),(1234,84930433299070833855250452),(1235,24181209932196912868540424),(1236,72845455256526777952116878),(1237,1333105624627855385),(1238,86321730322579),(1239,12282208403),(1240,140203706269883),(1241,29319845655362830996938769),(1242,66498004403236016451911820),(1243,208915397484604),(1244,986391683225854100),(1245,208915397484636),(1246,208915397484589),(1247,12986944728738600427593),(1248,11806353092076122742801),(1249,140200082071705),(1250,38387896287284599256899625),(1251,15090697708021584494617),(1252,33854018585804027250196524),(1253,1787959290313760772),(1254,68010194893611054185111712),(1255,1661854653530554376),(1256,1441187618107924505),(1257,118211191840925),(1258,1837530776884428881),(1260,15237519568273341603919),(1261,15237506057473788264470),(1262,12101964911451361034265),(1263,1148531716178313370),(1264,8892267488468502978696),(1265,14093884496544566927454),(1266,4686022496006085263430),(1267,66497856833787026402869393),(1268,871594416633681795224934023193),(1269,71282143441296294335518267652475895826),(1270,8523368657783106977924),(1271,106115557081245),(1272,7564011834922329342097),(1273,572019281995726886),(1274,38387490413869084560539692),(1275,15237474527328594370598),(1276,4169450589554852831249),(1277,4685981949314176983088),(1278,4169459615997909925924),(1279,29319845686869884097708052),(1280,911232072313303401007386591279),(1281,1153045213423935648),(1282,9445746394416664543327),(1283,9445818439364976771232),(1284,1153054010859249824),(1285,1585329197751574560),(1286,34155475169369098644045873),(1287,77076548127799228436258961),(1288,990910675546087557),(1289,1657386792662081613),(1290,72846303883324159557943441),(1291,77380144655277889710121120),(1292,881516675298155353379600252932),(1294,572019281996030025),(1295,983009019209883096316450643986),(1296,104466222637213),(1297,1148544911525994536),(1298,927844887868612742),(1299,3579091739246187544608),(1300,4501514520122826031152),(1301,12101573059248096681992),(1302,4685981960859921547312),(1303,1040432681274491015),(1304,13208364209365737611302),(1305,8191178622027387027601),(1306,7674750854955835474065),(1307,314470925933311835585707646984),(1308,7708226807412503527143353683935276),(1309,7969961819877565210759),(1310,13577375657532561612848),(1311,8191183131675536392342),(1312,210015244632126),(1313,12618036865012607426579),(1314,72846082459334432886194312),(1315,70126220906301878401376392),(1316,936832844864520327),(1317,6494006103054195196039),(1318,1153061707238981804),(1321,118208037290131),(1322,9445818456959444811921),(1323,4685909895569302077472),(1324,4685981949314176983048),(1325,69823436044569110450864168),(1326,8191210140627239051399),(1327,140202229817542),(1328,93393320008878940565725225),(1330,14967038156),(1331,441390150233260037),(1332,6491064357976327382776301045825542),(1333,11437373169107428777991),(1334,14429642884),(1335,9408924951217557602464),(1336,12618536826695666352150),(1337,1950094376940527657),(1338,195720653889604),(1339,208915733028924),(1340,4648867771589467684908),(1341,4648867771589668995111),(1342,66498889973067737440952468),(1343,77077876473537963310186519),(1344,465560782542908202461412303364081827782681),(1345,11807303351596491186201),(1346,9445881489759759892637),(1347,549489735429890089),(1348,4169401060404647919648),(1349,3431418694817707868166),(1350,122060220735638),(1351,140202162593975),(1352,14020966698481915109408),(1353,7708107958821392034380084798783520),(1354,1148550409084174481),(1355,9408924951217557602461),(1356,1022627332297918447693611843624),(1357,108203546837467422681391177),(1358,15938558893469087686688),(1359,1459210814321369092),(1360,195720318345284),(1362,9408924972110560370878),(1363,12101424440460527869977),(1364,124834577955048838641868832),(1365,63145551100262931361456788573318692868),(1366,1441221704109482016),(1367,229255422705724),(1368,12101501009351378804744),(1369,1333088032240345093),(1370,9408879932265995960510),(1371,127008023060630),(1372,14508622630536774728974344),(1373,596752991185689033010936619048),(1374,6247261965320142336255855782150150),(1375,140203907596481),(1376,1720444884026351671),(1377,8892262985418631422092),(1378,1085494518219399313),(1379,130868249299799093620654084),(1380,1148550411634352305),(1381,1148550411634417830),(1382,1819489987478298665),(1383,1445725307562344510),(1384,999917878961954948),(1386,122060219670551),(1387,38387896201692564689485856),(1388,89467521238471766490513416),(1389,19647332235236435579551764),(1391,972895730703843460),(1392,765085331473495846560242909209),(1393,9445818439365111021713),(1394,1612349146651091017),(1395,9408924972109419585729),(1396,1040432681274490920),(1397,4685909894469454888992),(1398,2941239),(1399,140754602877100),(1400,1824027674583752780),(1401,1783495277937418316),(1402,29319919527907518755242016),(1403,11400231966485950660616),(1404,140202162454711),(1405,202317723467824),(1406,1585320400316006417),(1407,1585320401457127453),(1408,132504104681649),(1409,240188780329932554224498057238),(1410,29319919473846178935898120),(1411,981902929958609095),(1412,229262670831657),(1413,11843381705806361255968),(1414,118761685901513),(1415,6493974569610130808872),(1416,8560262142083443769477),(1417,279807698323495982946513895446),(1418,14056927951404959326249),(1419,38387896273767753061204000),(1420,210015244632158),(1421,657605269384118312),(1422,1153061708514181295),(1423,8892267488468502978700),(1424,67102135204090511493201960),(1425,4169450571959780933649),(1426,195719647043657),(1427,7424248318089935559899494610419758),(1428,11437445232199360462895),(1429,51509674140275880401838574466934915076),(1430,51509674068472335329081600336944316420),(1431,119860794867909),(1432,122113314269277611589050385),(1433,63140621939875980844760169882960887812),(1434,1148550411634417862),(1435,208915397443649),(1436,12986944728737324933137),(1437,8377090783557078043452415968731206),(1438,4685981960860659843152),(1439,7969822190145161576595),(1440,65289927228437014676447380),(1442,1540298698834763798),(1443,17114603713),(1444,572010485298741277),(1445,7121294479103190245517),(1446,1000289706295338351192487231508),(1448,10537312390),(1449,972878684850626695),(1450,13208377720165357969481),(1451,2213771432177103437832),(1452,7969822190145161560199),(1453,37178048044889095121666070),(1454,29319919527919613383016470),(1455,1860038328989663254),(1456,6789108968389319204997),(1457,8191345246966993961092),(1458,4685981958111478079561),(1459,7121298999747664085137),(1460,1842020078028251140),(1461,6936816844380297962602180143947780),(1462,33249260510085932839911446),(1463,38387896287284599861264464),(1464,12101573059248096747537),(1465,1855527031841275912),(1466,77380144848956865694474416),(1467,66497967581805463070761108),(1468,195720318345252),(1469,4169401052158310711328),(1470,869295895434543239),(1471,8191340761509577040022),(1472,7583834153),(1473,1585320400517308441),(1474,3210062261837581459476),(1475,17114325164),(1476,9445881505701604622486),(1477,990910678767476869),(1478,8302034753247350751377),(1479,84628017435285879810891796),(1480,132506654990537),(1481,8301967182757513920662),(1482,1153061708514517214),(1483,9445881510652964077758),(1484,80274080735272),(1485,9408924968811622957209),(1486,7969961819877632319636),(1487,1153061708313141438),(1488,140203907473601),(1489,238048294354964),(1490,4685981962510329921594),(1491,169882130350116),(1492,549498532194082836),(1493,9408924968812025708745),(1494,19647332235249081641074710),(1495,9445746397715736567965),(1496,72846082666534654589804701),(1497,71334740861516989099909253),(1498,127008492937351),(1499,118761685573767),(1500,10330613570575056158737),(1501,15975272216738207817766),(1502,169328817659924),(1503,12987016787982039588881),(1504,7121289990348714901657),(1505,237712598388855291637267791900),(1506,9445746397715199426717),(1507,1148541614803255489),(1508,77077913344507014826090704),(1509,8302025743848468717728),(1510,1153061706366836926),(1511,9445818456959444590745),(1512,8302034751047588880529),(1513,11437553318590417354774),(1514,1396185707835744278),(1515,11437553330685716389913),(1516,60451604151969932248580121),(1517,486442091438907409),(1518,1860038328989663302),(1520,8892253987565024190600),(1521,72845344589573134576918664),(1522,6490650874821122007319212233965600),(1523,11806353092076257116189),(1525,77077507516135194125517000),(1527,905324690440110213),(1528,72846340934460285912645768),(1529,140200014823574),(1530,8302007711856162185364),(1531,70124191570776442023223336),(1532,8620303887134257368425459805012012),(1533,108208269519228105101426758),(1534,175926223028256),(1535,1540282755445891091),(1536,8301958157414907936913),(1537,1837528577726980174),(1538,38386715538020300621275180),(1539,208914457788481),(1540,77077913376017366998450333),(1541,15237433991081979469849),(1542,62266801009150399167463567),(1543,208915397312557),(1544,229254348816429),(1545,131957436235919),(1546,195720653889577),(1547,549492487161913373),(1548,1040449724912951449),(1549,72846082459332233862955144),(1550,10330613552982870097937),(1551,8892235973168259457064),(1552,824242852971946079),(1553,572017630178107414),(1554,1720444884026662999),(1555,1950088878576943126),(1556,140202833797270),(1557,29319919442341872734969864),(1558,12986944727637813633041),(1559,1261048029784514577),(1560,9445746396616225054880),(1561,905303798645293096),(1562,4169401060404647723040),(1563,4649011904371877331020),(1564,12618036865013211799574),(1565,114912388489348),(1566,940871306263837854014535991342),(1567,13503584176538181550119),(1568,8301904129062719357064),(1569,1148544913472209071),(1570,636374026791797746632246788232),(1571,572019281995989072),(1572,77380144799411770893017245),(1573,1657386790648406055),(1574,72845344517513890667569192),(1575,229255422484500),(1577,4685765761687045406742),(1578,38386900045993434027507756),(1579,22065294500891888728612884),(1580,871539107576350048805588402208),(1581,14563328024),(1582,38387896287284598317441071),(1583,86321931657350),(1584,123323420545420914286247968),(1585,2854841152344492026797793007770124924033958044),(1586,3579060206902842753046),(1587,17531416839961858464342022),(1588,111225861386500695405223977),(1589,31133160660864922755940356),(1590,122113313990051685577596960),(1591,8744747577974843482260),(1592,1148548761762848940),(1593,120959769190533),(1594,2213793956223225372677),(1595,1396163717401862169),(1596,405366852517601326),(1597,162730942472200),(1598,30830929165428868883472390),(1599,8892312538758225657872),(1600,7969862735186661417107),(1601,2576143351783574328584661903982636),(1602,1720444884228038718),(1603,4169455102501000265774),(1604,572010481406156825),(1605,8301904129062719234088),(1606,6789122481387425939592),(1607,8892344074404938391697),(1608,270246217433554952),(1609,15237433991081509568537),(1610,8191286718313780134033),(1611,7933005281335430029352),(1612,30829748429675369062522886),(1613,1878068121400172563),(1614,1540282755446136851),(1615,123709488234653),(1616,6490685539258469394116162760482857),(1617,124826276812127629019258942),(1618,8117414157133615939717),(1619,169328817659945),(1620,80274080784516),(1622,140754602959031),(1623,118209782267967),(1625,34156250045217882449068076),(1626,3578961111766444351517),(1627,15237474523479968129046),(1628,140212620182001502745039476975381722169369),(1629,8892344059559316529305),(1630,4685968447312595968073),(1631,12987079838376689066064),(1632,106390158108042179981795401),(1633,7969822190145430036630),(1634,140203907670209),(1635,983009018693437312647097933844),(1637,9445602261634725052576),(1638,1873533182335492113),(1639,636367678234040732257176682636),(1640,20670013476),(1641,14093884496543895789647),(1642,11953832472922518921237),(1643,1013430876867526816),(1644,8302034753246343667857),(1645,12618144960200965808201),(1646,886396201584064471990509314052),(1647,19647184611749197334495236),(1648,572010485298470929),(1649,1720444884026400827),(1650,122060287959172),(1651,12101424440460393652249),(1652,1148541614937350334),(1653,1013431975439212689),(1654,17531453724441157293981700),(1655,123708212748441),(1656,15054128493344745775136),(1657,25502253115),(1658,274853519207739438184538759212),(1659,67102393472019991643693188),(1660,15101255863),(1661,1720444884228038750),(1662,1657386792661942317),(1663,1441205211435089945),(1664,14905478154053231190060),(1665,7674638256168252801037),(1666,1819524072808636460),(1667,15237582624166085640230),(1668,12101501001654193168401),(1669,124825391327875845084078121),(1670,9408771827179080302737),(1671,1787976884513071108),(1672,10330451421197731307528),(1673,7969862735736215904406),(1675,63477573697281782968402262057034547272),(1676,1153045214430568593),(1677,1148550411634614455),(1678,208915397091373),(1679,732949363068065805943653335046),(1680,10920981420936351916049),(1681,10920792269752002215943),(1682,208914457567291),(1683,486442092177580064),(1684,1387144422109716500),(1685,169329153122324),(1686,1148524020133732502),(1687,7674624745369370665000),(1688,869295895434592406),(1689,6003845798770920023015486570676228),(1690,194071386357820),(1691,123324527485173324740878398),(1692,122113314206227216806109216),(1693,1000371008844342412366204846124),(1694,65289115526649130328965268),(1695,1783487578738401321),(1696,13577312604387119996969),(1697,1819489987813892140),(1698,77076548127784934516637841),(1699,72846082666534654589804572),(1700,10330320810210796642311),(1701,210015244501039),(1702,208927879733293),(1703,229254348898340),(1704,77077876473537962840424601),(1705,140203236507823),(1706,46527868452975845764568483178251231252),(1707,12819292332),(1708,169329153163309),(1709,8191210140627507470471),(1710,222122220593232),(1711,572019281996005436),(1712,9408924968811891384480),(1713,7969898769482849132679),(1714,67102135280663800793243798),(1715,14094753694018206924847),(1717,1477231810236194886),(1718,140200014823447),(1719,12282159236),(1720,572019281995726896),(1721,10268893316),(1722,132506654728232),(1723,123709890871453),(1724,123709689569425),(1725,569517707998534894164766883993),(1727,17114587340),(1728,79171347030041),(1729,824245053606207629),(1730,58337681405931762861875240),(1731,1540284404982276118),(1732,9408839372927153684625),(1733,208914457829405),(1734,328790262736429061),(1735,1657386792527716400),(1736,224851805773830),(1737,24181209932196912868524040),(1738,140202833862860),(1739,15101321420),(1740,10330505474288394600455),(1741,77380144848942020676681768),(1742,13208440776058034905161),(1743,79169199546393),(1744,4907239290459258421317),(1745,436893148682518557),(1746,391832960938221587),(1747,1153054010859249857),(1748,51510140635696462085016445301582667798),(1749,123323420617480157860167770),(1750,12987016787981905371153),(1751,1085491219885859020),(1752,127005875363990),(1753,9445818456959042035872),(1754,56830744057007139340762399377944027161),(1755,1873554075674026022),(1756,986376289861664908),(1757,129359711670120252145082388),(1758,7637857366808617689224),(1759,67102983966009075858382998),(1760,572007734573457440),(1761,100616858026134),(1762,59380540563497),(1763,14020912674527840231453),(1764,99136086609449551411879953),(1765,10330469431197724491796),(1766,70124818728548651848761384),(1767,140203907621079),(1768,110511187443849),(1769,2213771436025595461640),(1770,132506789404744),(1771,38386863053418398358962196),(1772,60147527905544420282515464),(1773,8892299031259624218769),(1774,101167352086678),(1775,34714589253376492905519439830797327216700601606150),(1776,7969822202790015082632),(1777,10330568516987066195975),(1778,695749505787359428458263609364),(1779,1000275199001013014157976666134),(1780,169327206801427),(1781,71334740861516989099909265),(1782,279803768797938281253037219872),(1783,4169401061503622676497),(1785,4685765761687045406740),(1786,689131017068421252),(1787,229255422681108),(1788,7674624743720103247912),(1789,4685981958111478022221),(1790,9445746396615688159389),(1791,3023159),(1792,63145551100262931361456794620766904324),(1793,1396198906136109111),(1794,119996218102213589600485394),(1795,11363487116369298882566),(1796,12617996335915704442950),(1797,72846082373759442292351016),(1798,1013430876934627473),(1799,1040442027123286151),(1800,436900847008841760),(1801,8117414157133615865989),(1802,4686022485557973016598),(1803,123708548292741),(1804,70125999545369695016329352),(1805,140202632208495),(1806,1022608598670229528097451335705),(1807,8117540280463170642054),(1808,1950094375799488532),(1809,4888617843115070924561174007783559),(1810,169328482000916),(1811,9408852909568317464733),(1812,3468379739159299039239),(1813,6936816844380297953593328400515076),(1814,1540300897656692758),(1815,1396185707164590121),(1816,85772108046369),(1817,11364455384790216130565),(1818,125731495302183271750901780),(1819,169328146358277),(1820,2213857004418515517460),(1821,1873559571755409425),(1822,2213834486420378664980),(1823,436896996301971481),(1824,28412966764646182573752340),(1825,77077212179048040204738692),(1826,109960826658825),(1827,196266852384788),(1828,292753768934744072),(1829,1148550411634614491),(1830,3210003715041821663252),(1831,3800421132487614603289),(1832,10469187605),(1833,6287861441105705293721939002884118),(1834,292756517713813512),(1835,8191250689517230932103),(1836,1837521980321570889),(1837,27203708975713964821717033),(1838,122113313990048935858929693),(1839,132503634845841),(1840,554004883889045550),(1841,8560226109437798195345),(1842,8892303533760947888168),(1843,77380144799411771899355281),(1844,981903479848280197),(1845,1261030437799796741),(1846,463901000940593174),(1847,990902432094724249),(1848,118210453495848),(1849,14093884491596093415511),(1850,1365185175439622160390),(1851,66800272769640569601327237),(1852,8560262142083443753095),(1853,1148550411634352311),(1854,12618036868861837647879),(1855,15237506057473787895815),(1856,767611684168060962188527058950),(1857,123709958054086),(1858,572010485298495517),(1859,549492487161618457),(1860,238048294395945),(1861,8191223660772439761038),(1862,229255422902332),(1863,122060220735645),(1864,508960089106292765),(1865,122060220711095),(1867,72845824132859806914510888),(1868,66498594793620317259530376),(1869,8523265061247782141992),(1870,17114554525),(1871,66498041373283707463499912),(1872,463918594066161671),(1874,216068732338252),(1875,72237118192657723724185622),(1876,11806208974137992618001),(1877,31133049917344035582976022),(1878,1441214007528112169),(1879,279805582297442755326731616278),(1880,31132533327436932286980103),(1881,1035942826683719814),(1882,169329153204244),(1883,7583637533),(1884,1153045214363582624),(1885,9445746397715736666272),(1887,11806425149670160539665),(1888,1603343594314768405),(1889,118210453495974),(1890,8191322743263783526545),(1892,292768064330792982),(1893,549703715124096755021517111441),(1894,869298642468610191),(1895,520012603719168189491677058108938988765228),(1896,3320765255824928448533),(1897,8302034751047790207121),(1898,1540298698364862486),(1899,1720444884227965007),(1900,216055712751622),(1901,7969961824273397072004),(1902,28110846071286055890681885),(1903,14508622630536774728990728),(1904,9408879932265995960383),(1905,1585320400316342304),(1906,62569032400989367489888392),(1907,549498531858325529),(1908,26296350433624802558418952),(1909,1787969185918369801),(1911,31133049917338539434254358),(1912,14905261980171404451857),(1913,114860570922775532060327958),(1914,11400574276895632834582),(1915,968386633316671635),(1916,208913585365052),(1917,62129319673892),(1918,10330505465492771381255),(1919,477902286077393001364684152972),(1920,14832746653),(1921,1040455223477985487),(1922,169327206834201),(1923,16624574865259053319356424),(1924,29233155003406809704853298819714185436689856610308),(1925,4648863265240792834092),(1926,8117288054694178087052),(1927,64986884071754269598130216),(1928,140203907539137),(1929,8191340761509778399374),(1930,1153054008711512221),(1931,4685909891718998056985),(1932,210022760964190),(1933,57430876266165912873386128),(1934,1148550411634589889),(1935,4685981960859921186836),(1936,12987079838376689000521),(1937,4888645092304779248445423617441966),(1938,7969961824273866834054),(1939,968375087236694163),(1941,77077212075463599038013581),(1942,1013431975909335197),(1943,508967236401659964),(1944,215425748045417224110983938055),(1945,1333197993806274568),(1946,8892312514568165326888),(1947,1459208065542299657),(1948,8707854109071897665669),(1949,106115221610662),(1950,38085332574790091650023473),(1951,39881403910937512166840002585920897160),(1952,1441187617638162449),(1953,10268876934),(1954,8892375597402568597640),(1955,15101305038),(1956,8191210155471317213326),(1957,702645109116035094),(1958,208915733028956),(1961,7563885732483294199948),(1962,10367642179909597126688),(1963,140754602909886),(1965,508960089106096145),(1966,1441214007527841809),(1967,4685909891719199383577),(1968,12617996332615961337863),(1969,96718751479049958212427805),(1970,792320012706817202465853153312),(1971,77077544251975361669415054),(1972,12986944724889437282336),(1973,1148536115432972441),(1974,1148541613997891741),(1975,7464206541841105018671076584259600),(1976,544756488549351156386360295559),(1977,572010482345738269),(1978,534848132125961283850170695825),(1979,100615851270293),(1980,4462645154197133236861850468057220),(1981,123708816695429),(1982,8117414171977224265861),(1983,1387168612640727060),(1984,68010194785501020272361612),(1985,972890782699856005),(1986,4169401060404647960601),(1987,172883715414952168080658009878034727141417),(1988,7584145453),(1990,38387564232380473804513360),(1991,229262670397481),(1992,572016530666422304),(1993,314470926228473253214216970284),(1994,225195925965029384),(1995,571992890495205398),(1996,4685765761687045275668),(1997,972890232944042137),(1998,1148536115432759443),(1999,8191322747111268860039),(2001,945824576877196547209141133356),(2002,7600905323069748420741),(2005,436884902143827988),(2006,140754602909879),(2008,2250750497514676592658),(2009,6003816095464823530317002570014745),(2010,121510666289309),(2011,140202162643145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2297815,get4 s2297815 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2297815 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a657c88e91005 0x9be1dd81530692 0x3f43668efd1355 0x1b54735898f02ca) (w 0xcd603584eb0dee 0xd7c1e282d309fd 0x1ce43c88aad078e 0x9bc40b81d1066a)) (q (w 0x746406836d03ca 0x744133c13f04cd 0x200c4d78eda83a3 0x2adc40b88130022) (w 0x2e0440a8a6d009e 0x1fec0e885091716 0x391c48a41d186da 0x14d40e8426f8436))) (q (q (w 0x10e021852f0a72 0x9b20e8ce890f49 0x9b61c688311c06 0x2faa1a2ccf91005) (w 0xd7e3e1868b172a 0x132c25f8867088d 0x141c01385bb193e 0x39a21d8c0431022)) (q (w 0x3c0c2b68ce512be 0x204428383b11026 0x17a47c843b18086 0xa543fa81e105c2) (w 0x19d41d888150d2a 0x141c3fb83bb0a5e 0x35e21d8c0431022 0x3afc3fa8ed312c2)))) (q (q (q (w 0x2d4440a85b10e6e 0x205c2b580151b9e 0x14bc283836d0762 0x563fb80431022) (w 0x122405d809d0019 0x111a05dcb990412 0x35e405d80e7014a 0x111a05dcb990412)) (q (w 0x7cc6b0868b005a 0x204444580148763 0x1a6c1a240158086 0x1fec0218811078b) (w 0x141c40843f7802a 0x38c41fb44198086 0xd7c40b43f7802a 0x15b420c802707ee))) (q (q (w 0xd7e29780431022 0x1ad4009805b0ed5 0x1c6416c82d102b6 0x19b449c86d30fc6) (w 0x46c2f480231bee 0x205c0138c29101a 0x40c1af881507ee 0x10c40887f71c62)) (q (w 0x4e00a87fb06d6 0x56e021856d1021 0x76c2d284d70fe9 0xb0c401869b03a6) (w 0x4c287852f02b6 0x543fd80431022 0x200c0e9869a82b7 0x1a542b682c30b4e))))) (q (q (q (q (w 0xeec297867502b6 0x4c28780150ff6 0x15d200ac0431022 0x134426584471c96) (w 0x205a021cbc90f86 0x4c00a815b909a 0x1e7441a8aaa8027 0x41407e86fb0d6a)) (q (w 0x2c1458187990f1e 0x2b8200ac4af1672 0xbac1cf42d18466 0xd7e300867a85d7) (w 0xe8c0a681f10701 0xe7e50e87468703 0xdbc1fbc3751151 0x33f43194419977a))) (q (q (w 0x1c5442787c11582 0x3ac46c884190e1e 0x16242c3830b0c02 0x14d421f865b0c1a) (w 0x1842221c5590aa6 0xa0c371448b86ea 0x1b5a141c5ef137a 0x38e40af836517f2)) (q (w 0x91c683881289ff 0x21461945758456 0x16c612382291e4e 0x5fc4cc893f0395) (w 0x272c48787e28b8b 0x35746c68c5d187a 0x14c418584430bd2 0x16242c388150cb6)))) (q (q (q (w 0x2bc43778af30ab2 0x1fec747880d0a6a 0xe02221c54f0a72 0x110c1c0c8030676) (w 0x14e43fd80131012 0x2c647c988208887 0x1e3441a884f137a 0x2992308c65b0f1e)) (q (w 0x20347478a351dee 0x18ce40a8499095a 0x1f5c162884f1e31 0x24fc53b80bd0486) (w 0x52c3ed835d13de 0xe7c40946378602 0x18445df87f50c6e 0x14d400988090a5e))) (q (q (w 0x205429c87fb0a62 0x4c40484430702 0x17121c0c5390ff6 0x1fd20a2c1f1028a) (w 0xd1c448839f9eb6 0x1a4c1c088150646 0x3a3c40687f70cea 0x204429c87fb0a9e)) (q (w 0x30f2221c0131012 0x1f743df8c690bd2 0x3a3c4068443066a 0x14d42a785890ab2) (w 0x196c29c87fb0a62 0x19d43498381102a 0x1fd2221c8110fee 0x18441a38bbf1122)))))) (q (q (q (q (q (w 0xe722e2c7f70646 0x1fd41ec87db016e 0x86c3be87cd06ba 0x7c41d1814d0bd2) (w 0x1fec00988090a5e 0x171440188150a72 0x14d400988090886 0x205429c87fb0a62)) (q (w 0x1fdc33a86930702 0x268442e43819022 0x7c478a83cd07b2 0x20cc1ba8c048887) (w 0x13d472945c59c72 0x1b4445988351062 0x3f477581630da6 0x196c6c689cb0b8a))) (q (q (w 0x140c00646378616 0x18dc40685091716 0x7c478781451006 0x153c2c4855915e6) (w 0x14d400988090a5e 0x140e29c87fb0a62 0x19de24d887719a5 0x1c5c36c8cc70b89)) (q (w 0x10fc3af8d910832 0x196c758860d0cee 0x11fc27e44198616 0x11fe2848b8b028a) (w 0x299477b8c331e89 0x2e2c2ef8a6d08fe 0x18dc3af44fd8a12 0x18de4e581628b8b)))) (q (q (q (w 0x198c00187011dd6 0x20d4427891309ea 0x1e3c3c686db0d6a 0x171424d85950f32) (w 0xc2c32d8d8d0832 0x27403e8e9e8833 0x6a233dc1f11c26 0x43c0bf89991696)) (q (w 0x299478946d583e2 0x6cc5f08e9710ba 0x1b5400680b700e2 0x78c3fa867b14da) (w 0x7c427e880d0832 0x10660f88f0e80e3 0x20343fa8e451855 0xdec10381ac8dc7))) (q (q (w 0x1c420c8802835b 0xc0c28183031022 0x14d400988090a5e 0x204429c87fb0a62) (w 0x1e740078e0080e3 0x1d4c00686fb0d6a 0x2a9c4d380490eb2 0x5343ee83f3039e)) (q (w 0x200c19a8e930746 0x12610d806b0b8a 0x14245c58a6d08fd 0x7c40a28049101a) (w 0x153c2c385890ab2 0x14d400988090a5e 0x12629c87fb0a62 0x3dc20a2ce571d25))))) (q (q (q (q (w 0x11fe0f884cf014a 0x126c5818ad511f9 0x2852281c06b0b8a 0x8ac70989ef127e) (w 0x140c0f189970fea 0x7c4313834d1026 0x27ba1a6c11705e2 0x2ac0d885039b62)) (q (w 0x60c464848f088e 0x534749842d039e 0x10741a688030746 0x2e2a1a6c11703e2) (w 0xd34406842d8a12 0x200c1d18144869b 0x345da881304b2 0x7c4313834d14da))) (q (q (w 0x14c429c87fb0092 0x14bc00988090a6a 0xbc3a28092828b 0x14244f7837b044a) (w 0x2ac1f78e69035e 0x15dc2be81f1022e 0x1940f180148127 0x5445c880c802b)) (q (w 0x24c006847f0fea 0x1c4024814514ca 0x1fdc29c87fb0702 0x14bc40880131012) (w 0x1240878a528093 0x12640885390ff6 0x11f423b875513b9 0x13ac747867b0ac2)))) (q (q (q (w 0x256a038c54f102a 0x1c43fa81e30fb2 0x205c2bf83ab0cf6 0x10b44068815095a) (w 0x14d43fb80131012 0x20542f480490a62 0x14bc40885390ff6 0x29b47cf800c80e3)) (q (w 0x15fc1d58f9d03e2 0x12440b80710127 0x202440885390ff6 0x2f8472240718026) (w 0x3c44038414580a6 0x4c4048049102e 0xd743ed87f480e3 0x17a410d877d0f96))) (q (q (w 0x12b4003c093000e 0x22ec52f41af902a 0x6bc4068509044b 0x1fec00988090a5e) (w 0x3c4440441af8a72 0x1c40d78013069b 0x204402488170fee 0x17a477383448093)) (q (w 0x1243fd865b0fee 0x33cc13b4071902a 0x1ef435a88351a9a 0x181c3c1862b0f8a) (w 0x6be2f486ff0a7a 0x204c7818e6919c9 0x141c28e851f16de 0x136c4e684fa84ef))))))) (q (q (q (q (q (q (w 0x141c2d28027022e 0x6bc2248ce50703 0x33e44018c5d04ee 0x12640c8865b0b0a) (w 0x82c29785070b4a 0x205400988090bd2 0x9de1d089ee835f 0x13408b8eb314fa)) (q (w 0x9c19d8ad11d06 0x13610585070b4a 0x205c038856d035d 0x141c43d40718092) (w 0x12400988090a5e 0x3b34071407180e2 0x82c2d281bf0b42 0x1a446d340e392a6))) (q (q (w 0x1c400988090092 0x1c619d83128093 0x5d40b781350101 0x4d6024801310e2) (w 0x74209fc13f1025 0x4fc6e289150cd2 0x13a440183df026a 0x316c08982030216)) (q (w 0x13ac40885390ff6 0x202402481530a5e 0x322c062413f8026 0x21c409a850f0682) (w 0x12409f82110a1e 0x200a062c0131012 0x204c6bd88170022 0x143c08a88db04f2)))) (q (q (q (w 0x9c1bb80c50422 0x4fc00988090092 0x6be3488a08826b 0x1c543d085b9102a) (w 0xf7c18588f50436 0x4d45a084e91006 0x844287852f06ee 0x31400988090092)) (q (w 0x1a442a44135827e 0x86c5d341d18a1e 0x29f41ef835d11ea 0x14bc089802719de) (w 0x200c18580c50422 0x74440a850f0216 0x202409f81350ff6 0x2032009c0490026))) (q (q (w 0x22a2024c5b11512 0x1f045aa8cb31402 0x197432f85ef1182 0x247c3c687930c9a) (w 0x12b44968b7b1216 0x2a3c40140c5901a 0x362c3f186b5177a 0x107420085e9102e)) (q (w 0x4c2758813018a 0x42e1bb810303b2 0x1ad43f185e91b15 0x4d61bb8103177a) (w 0x4d4401833b0091 0x1fec0ec83770216 0x205440887f70026 0x27403e8ee48093))))) (q (q (q (q (w 0x7c405f81cf14da 0xbd46ee410b8602 0x4fe19d8419029a 0xd941ba8dfb1151) (w 0x3a3c40680c5095a 0x2c5c2a785530ab2 0x2054300865b0026 0x3214428894883a3)) (q (w 0x154c2ac8c051152 0x37ec59e86ab0bde 0x78c3fa83010c66 0x2054306801303a2) (w 0x18da0e8c8130cb6 0xc3808eeb132a 0xd941ba86db1226 0x24b448587990f1a))) (q (q (w 0x12a13cc65b095a 0x1db42ee8a650aee 0x29b436a800c8097 0x1f40d943138cf6) (w 0x42c282885d14da 0x3c04532840f017e 0x1fd40a583130a96 0x78c13c41b383e2)) (q (w 0x4c025880d0366 0x7442dd87f7102a 0x7463fb88110092 0x3245dc8ad513b9) (w 0x2e642944279901a 0x1f0417282790fea 0x1e4c34286db11ee 0x24b41ae87990f22)))) (q (q (q (w 0x3a3c08b880d018a 0xeac7ce81f10126 0x9e600988150afe 0x24c33d810b1e01) (w 0x78c3fa857f0756 0x12440982790127 0x74440b87f71022 0x30d436d8d1084f3)) (q (w 0x19c6d687991512 0x4c02581b3101a 0x9e404988150fee 0x1243fb81d1102e) (w 0x4fc40140939022 0x1260248093027f 0x24e25d8b1115bd 0x17dc0fd8d9b1c89))) (q (q (w 0x3d5c0bb84470396 0x15fc1d58ba115de 0x1b643598165032e 0x205c38b811b0d1a) (w 0xddc46788571c7a 0x40c0ec83030026 0x200a0d9c30b0ff6 0x1fdc40881b31ce2)) (q (w 0x234c5de41b38092 0xc2c100883283a3 0x3914257896c8403 0xc4a13cc80d0fea) (w 0x111c7898543016e 0x42e0f88a650216 0xb962a5847f0625 0xb9408583850401)))))) (q (q (q (q (q (w 0x806406801304f2 0xc4e22385430625 0x21740518ac3161e 0x78c3fa82e50216) (w 0x1c040f883030402 0xd94409860d06ea 0x3c4440b865b03a2 0x1fdc40880490366)) (q (w 0x2c1c04942018026 0x13f4284854b0a86 0x2145fb40938bbe 0x12404982008683) (w 0xb9408542018366 0x52c17283128217 0x4c13c814b958a 0x204402481b30fee))) (q (q (w 0x52c3fa43138402 0x6cc18981e30297 0x12410087f71022 0x1c02025c2010096) (w 0x2bca100c36506ea 0x804498890b0946 0xc2c3068eb10d42 0x272c10043138cb6)) (q (w 0x1e3436d89131772 0x12bc48585970f32 0x204c0a583a18cb6 0x3c4440b80130626) (w 0x111a049c093101a 0x26e4051814b9586 0xb94085893f10ba 0x3f404981e30fea)))) (q (q (q (w 0x1fdc02580f9020a 0x7c402483031022 0x6147da40498366 0x12e284804f1f6e) (w 0xfb422284050865 0x4fa027cf83010a 0x1fda024c1b30092 0x2032049c815026a)) (q (w 0x202440a80131f0a 0x464409410b9022 0x6143f1844702e2 0x17a440b8c071f6e) (w 0x4c284836d1322 0x202440a87f703ca 0x1fec08588110092 0x204402487f70126))) (q (q (w 0x20d41b6891c8127 0x205440687cf0f1e 0x42e00988091022 0x200c0858413102d) (w 0x3d9416088168217 0x11ec2c88a5b0a9e 0x12a4259873f0f2a 0x301c48f87e30fc2)) (q (w 0x142434c836d0bd2 0x202440a81e50026 0x24c401810b1022 0x350a049c7f70092) (w 0x8c08089d10512 0x48408e87370da6 0x3d2c7d585e103a2 0x20241b581e50026))))) (q (q (q (q (w 0x8e3fb87fb0206 0x267a080c5e10da5 0x1b3407681970d66 0xcc030801309d6) (w 0x7940808dcb02ca 0x8c404810306d6 0x20443fb80490ff6 0x4c6e04023901a)) (q (w 0x3a746aa403383ca 0x3b61b686ad0da6 0x1e642c884730b2d 0x1b6436d88350e7a) (w 0x3cac561410b8da6 0x313403e844714da 0xc1474e81ef086a 0x165c3fa854f0932))) (q (q (w 0x1f60098c2d0b22 0x2ad4409411983ca 0xe141c58b2d0afe 0x20d46088cff1292) (w 0x1e643c7873f0e4a 0x3e408280fd0232 0x4c019881701da 0xc2c408880903ca)) (q (w 0x128c09740ed901a 0x196c498890b0aa6 0x4c33a869706da 0x2034408880903ca) (w 0x12646fc8ec48233 0x14c2c885970a9e 0x9e435681650f1e 0x4c0f2810b06da)))) (q (q (q (w 0x25245488f0a823b 0x1cfc41a8cff078e 0x4c03e87990f1e 0x3e440b836d03ca) (w 0x20444048119023a 0x8c0768803101a 0x8e3fb80490126 0x3e6408d887d102d)) (q (w 0x40c1b58509116a 0x3a1203ec80903ca 0x3b60a68a8d0a9e 0x14c5468f450af5) (w 0x4046e581650236 0x79428480ed102e 0x1f440181031012 0xcc404407d8bbe))) (q (q (w 0x142440b804f04c6 0x8c03e87fb0096 0x12440887f70126 0xce49e880c8047) (w 0x8c024ceb70ff5 0xc5c61a404f902a 0x203425680331216 0x2fc780895280fb)) (q (w 0x1df2049c39d01ae 0x24c1ec810186ba 0x22441a3814d0746 0x1f40e981e30fea) (w 0x4c40b86930cb6 0x204402788150046 0x2aac4c741198fee 0x1bec35a879d106a)))))))) (q (q (q (q (q (q (q (w 0x3f43cc878f0db6 0x4c019892d020a 0x68c1e94033901a 0x5340e68e8b068e) (w 0x152c7808285017e 0x1fd41d5857f000e 0x46401981d303c6 0x20443fb880d095a)) (q (w 0x1e02788150046 0x3e43b688d914c9 0x3d3420087191026 0x142420e801309d6) (w 0x89440b40338bd2 0x1c284821b0066 0x20540118811009e 0x2e0440a40079012))) (q (q (w 0x1e01180070067 0x1b7c04d800102f9 0x3d044e88acd0d7e 0x362c337865d069a) (w 0x1f8c0cb819b06ce 0x1cdc40b86b50d66 0x17846448f05133e 0x764081821b06ee)) (q (w 0x20443fb80130ff6 0x3eca000c0070046 0x1e64245836f1dc6 0x1b5c36d88b30df2) (w 0x5942a985590da6 0x200a027c06b0d6e 0x8ac4d5409b9c4a 0x1be404d81199d86)))) (q (q (q (w 0x1fdc36986d71166 0x86c190411d901a 0x19bc3f186b50243 0x3c4440b865b0026) (w 0x217410a82fc825f 0xd1c18583d3063a 0x4fe18381f11006 0x1b340188fa50019)) (q (w 0x376c10d8de9115e 0x179c09f8323135e 0x22cc3ce88350cd6 0x7c4406801309d6) (w 0xd7478888170cb6 0x253209fc7f7025e 0x38bc1e982d11392 0x1fdc40183470136))) (q (q (w 0x1e3c3f48f210232 0xdd409f871d0dea 0x584097835d06ca 0x78c3fa8307023a) (w 0x7c440b865b009e 0x203403586271e22 0x204401180070002 0x3c92027c0130fee)) (q (w 0x26e28489af029e 0x2adc5868f8314d9 0x26c40182591026 0x46602588170a12) (w 0x8c3fb8809009e 0x13e00080070c4e 0x1ac08ec10b02c9 0x4be0f28013101a))))) (q (q (q (q (w 0x4c04d8dc11005 0x4bc025c04b102e 0x20443fb804f03ca 0x13e00080070046) (w 0x1c044d589130de5 0x26e07e810519da 0x9d41b282e71921 0x3b64350870b0136)) (q (w 0xc2c1d08a870462 0x3f408286270026 0x205c32d880d00d6 0x1e4204dc8091e22) (w 0x20340098597066a 0x341ae8fa4825f 0x1b3437a8031133a 0x3b0c11589711356))) (q (q (w 0x4bc25787f51bb6 0x13ac04d8803135e 0x203407e81050026 0x252204dc80903e2) (w 0x265c5638ced0fc6 0x4c1858a870436 0x3c4440b865b101a 0x27c4223412f9012)) (q (w 0x1bd44ce835d1372 0x376c761822b1356 0x5543fa812f1006 0x4c0f8809b03c6) (w 0x202407e810501f2 0x189c4088119101a 0x126c39f8ca08137 0x247448589310fc6)))) (q (q (q (w 0x205a08cc36d0cb6 0x794009811904d2 0x7941a4804b101a 0x4027809b0776) (w 0x1c01188110fee 0x1ad45de83448003 0x19cc3f187f70206 0x41bb88150bd2)) (q (w 0x2ef2003c7fb0026 0x8e1bb810315ee 0xcac59e80310479 0x272c24c8b511096) (w 0x80466b8a7d0dda 0x744489845506ba 0x17a432d85070616 0x1f8c35a87250fae))) (q (q (w 0x42a387f71e9a 0x204a025c013102a 0x33ec7348f2713da 0x153c2b485630aea) (w 0x141c40a833b009a 0xe02026c84f0a8e 0x335c2748c3b08ba 0x200c02580f90ada)) (q (w 0x4c7a687d7009a 0x151c283820b102a 0x389a025c0070002 0x141c02588170ad6) (w 0x12e40480070002 0x4c10d85e91e3d 0x40453e404d902a 0x40c3fd820b0a8e)))))) (q (q (q (q (q (w 0x20543fb804d01f2 0x205a026c0010a0e 0x12c000804d100e 0x12e00080271012) (w 0x2822026cdcf102d 0x12c348858510d6 0x332a025c0011012 0x111a027c6910426)) (q (w 0x15ac5e8809b8a82 0x82414a84c10d2a 0x1f8c39f8ebf0fea 0x141c2a385e9180e) (w 0x4c40a800706da 0x1fdc02583bb0002 0x38c41e28000800f 0x4026804b0ff6))) (q (q (w 0x5546e0404d800e 0x33e44018eb517aa 0x24743f187250d6a 0x141c2a38043102e) (w 0xdb43fb80010026 0x6003804d0096 0x1e7178dff18d1 0x2e74021c10d0101)) (q (w 0x13ac62d813b10be 0x12e438800102a6 0x2026c8090002 0x4be40b8101909a) (w 0x4fe40a80490099 0x40a984eb18b5 0x9b439a8f62829b 0x419f8803029f)))) (q (q (q (w 0xdac0a7415586d6 0x1e346108592829f 0x5540a788030cfe 0x4009813b029a) (w 0x4bc40984ad03be 0x2054406813f0ff6 0x15140ad413b9022 0xb741e3873b0f82)) (q (w 0x77c00088130276 0x203409f87fb06d6 0x1a6a09dc811102a 0x536000815b03be) (w 0x204409f81558ff6 0x65e19f8ae8830b 0x6140d1c4311005 0x200a09dc13b0002))) (q (q (w 0x164c2a782c30bfa 0xb741e3873d0f2a 0x4c40684ad0276 0xdac0ef88150002) (w 0x4ee408813f0ff6 0x144440a814f02b5 0x200a0a7c8130002 0x4fc09d814f0a02)) (q (w 0x53e00087fb1022 0x1fec0a78eb71029 0x22c453288b6829f 0x1074275808d0bba) (w 0x61620480010a22 0x6142fe8c191005 0x204409f813b029e 0x4ee40a87fb0002))))) (q (q (q (q (w 0x4ec09fc88b0001 0xddc008804a8277 0x200c40487fb0002 0x3dcc0ad404b9026) (w 0x20443fd80010436 0x136401804d0616 0x13ac62d8a3b0a15 0x25ba0a7c00102a6)) (q (w 0x3e45ce4185911e 0x1ad44278185063e 0x205c46b87e30fae 0x54c62d833d1022) (w 0xb0c2a7814109d6 0x86c7b583770002 0x40a784310ff6 0x6ba026c809009a))) (q (q (w 0x4404804d0422 0x41c002404d8276 0x132002c30b01fe 0x1475a414f82aa) (w 0x1f8c11c87250d6a 0xdac1c6891d11be 0x1a0440b40058616 0x54c00984eb000a)) (q (w 0x143c026813b0ff6 0x4409814f1022 0x1fec6578b48800b 0x54c62d854f176e) (w 0x428582c309d6 0x40ad80051006 0x53440840059022 0x40d1804d0ff6)))) (q (q (q (w 0x4c08c4005800a 0x143fd81df101a 0x4fc0978811009a 0x22240008c97000b) (w 0x136404800102a6 0x32025c04b102d 0x144451d8bef028e 0x14025833d0282)) (q (w 0x40402688090002 0x77c07680048097 0x205c0aa88030ff6 0x131c1f5800c809b) (w 0x15fc06386fd057e 0x4ec04685df0a22 0x12c0268001000a 0x86c513404d9022))) (q (q (w 0x400982c30a9e 0x200c3fd81df06d6 0x2044025804d02aa 0x4c288880a8027) (w 0x140138001000a 0x4e42e83d6800b 0x99a013c68d07b9 0x12e002800102a6)) (q (w 0x13609b8b610019 0x142888f9b13a5 0x2d8a000c04b0002 0x122426c829908be) (w 0x317c17b8f2b1bf2 0x7c417a8012800b 0x8bc4e740139282 0xca2025c5cb059a))))))) (q (q (q (q (q (q (w 0x398460340c794f6 0x1ea43f18b2916aa 0x1ab435a864d0e3a 0xdb41858eb503a2) (w 0x29cc3f1891c81db 0x3862080c38d06da 0xabc53c41198116 0x215c3898d8a825f)) (q (w 0x4fe17c83408277 0x17fc40287d714ed 0x27bc12180bd058a 0x1fd418083d906ba) (w 0x18441c28bbf03e2 0x204c2ab81250d5e 0x2054000880f16ca 0x1e345df4141901a))) (q (q (w 0xcec31e813d0fea 0x14e43fd81411006 0x204c34985310a6a 0x20542c28b650aae) (w 0x4406880f102e 0x35ac37f41418fee 0x1574387875110ae 0xfe424089db0a3e)) (q (w 0xc2c40688130c02 0x51e000880f024a 0x1c3c2f780951809 0x14ec42b8ee710fe) (w 0xc2c32d81030a66 0x414411414d86ee 0xd7453b8ba90fae 0x196c357838507b2)))) (q (q (q (w 0x2aba0a7c5e9024a 0x25943a9879d1d82 0x20343fa8e451456 0x17a4000880f024a) (w 0x13d402b8c9882ab 0xe443eb870f0ea2 0x148435788231232 0xf9462e86ff0ab6)) (q (w 0x1fd40aa84b108a6 0x534092830b0cb6 0x16ec000880f101a 0x391452c85e9028e) (w 0x556000880d101e 0x153c2d484cd0135 0x205440786bd029e 0x3c4a0adc3010002))) (q (q (w 0x26643ed80bb016e 0x38c0cf8eca830b 0x167c0df8185079e 0x554180815b0b36) (w 0x1fec29781470b76 0x20340a08811029a 0x203c3fb8815102e 0x5fc60040e38002)) (q (w 0x43e05d8447021e 0x5541808e0d0a82 0x20440a687fb0a5e 0x2034000880f102a) (w 0x5043fb886b01c6 0x2cea071c8171012 0xfe430088c10af2 0x33cc129828a8283))))) (q (q (q (q (w 0x1e6c3dd87ed136e 0x147c2ae87ad0fae 0x12046ce85af0282 0x3cea0a3c5e90cb6) (w 0x5720a6c2470676 0x1fd4722815583aa 0x51c0a6881282b7 0x205407188030676)) (q (w 0x2034404880f102e 0x1d546b540e38002 0x29720a3c457089a 0xe8c6cb87db1ade) (w 0x19b41ae815d9c26 0x27e43a987f5106a 0x115c229844d0852 0x205c32d852f0892))) (q (q (w 0x14d47c341859006 0x68e32d85570a62 0x384c0ae80a51ef1 0x1fd46bc815d8416) (w 0x61437f851d0cb2 0x1fec0d188110416 0x200c1ae836506ea 0x6d42f4877d1d6e)) (q (w 0x38c0358a590436 0x205c40a87f7101a 0x20242978001101e 0x326c2db86a881c7) (w 0x16344ea86db0f3a 0x2dbc3f887e907fe 0x204c4f189e50b5e 0x205c29885570cb6)))) (q (q (q (w 0x6162f48001101e 0x8a43c68bbf08f5 0x205c2ab833b027a 0x53a0d7c001101e) (w 0x2efc0f887f50602 0x16ec0d788030c22 0x14e434987fb030a 0x16142ab85310a6a)) (q (w 0x205440b8001101e 0x39fc11d85c2829f 0x1bb461e87d71182 0xa0c45441858ebe) (w 0x30f43f186b506de 0x9fc7be8d6e835f 0x27bc1e982f51aca 0x35c20d9c3a30676))) (q (q (w 0xddc0d789f30552 0x180432d86ff0206 0x113441241af8bd2 0x16bc0d781bf88a6) (w 0x6be40b86010bd2 0x196c1fe855d13c9 0x1e7418a8760844b 0x14847398d5f0fd2)) (q (w 0x16bc11281af0ab6 0x196c000880f0bd2 0x46c0aa41af902e 0x8a419b805308f6) (w 0x1f8c19d82470db6 0xddc7738a771006 0x5562f4865b0206 0x153c47585410971)))))) (q (q (q (q (q (w 0x356c70f422f8416 0x33ac05781831e26 0xe145e58d97088e 0x440781251c2a) (w 0x385c289820b0cb6 0x13a421585d28463 0xcec11480791c3e 0x112411782311006)) (q (w 0x205c29786ff0a26 0x1e63fd85dd1022 0x8a663b871f1481 0x1ad441a8d4d1785) (w 0x1fc43f483930722 0x181c2ae8b191c2a 0x200c09280790876 0x44078155029a))) (q (q (w 0x6bc40988170cb6 0x20540718809029e 0x39e470f40798fee 0x200c11883e9113a) (w 0x12e43fd8513029a 0x1e428e85330ab6 0x20440d788130bba 0x1fdc000880f029e)) (q (w 0x205c07188090a5e 0xb3461e4079902a 0x147c58a81bf13fa 0x17a42d782250436) (w 0x203c40986010706 0x205c32d88150002 0x6be0c0827e829f 0x89620180591a45)))) (q (q (q (w 0x1ca422482310729 0x1fec404852f102e 0x153c41082251c12 0x1c14675872b0e96) (w 0x348415887f50d8a 0x1bd43b987bd0fd2 0x86c20e85131612 0x68c4088eb70ff6)) (q (w 0x17a43be836506ea 0x896000880f102e 0x1e746278cd50ecd 0x2c6435287e90e86) (w 0x10ec303855d138a 0x1df41b28375044a 0x1e40a785bb0bd2 0x1fdc071841d0cb6))) (q (q (w 0x44078817102a 0x38e22b81be80f3 0x75c081830f10ad 0x147c37f814f86da) (w 0x2d941fc8481028e 0xdb440986010536 0x1fdc000880d101e 0x53c4438272828f)) (q (w 0x53e39486ff03ae 0x3afc3fa85411af1 0x1fec3f18dfd0e7e 0x112422b853b166e) (w 0x147c2ab8811029e 0x1a5432d88150a5e 0x203c40b836d0776 0x9ca0dfc001101a))))) (q (q (q (q (w 0x53c25681e5110a 0x36479f414f8e52 0x35e45cc8f1301b6 0x208467387f5070a) (w 0x1cfc42788f71d7e 0x365c0f989af1bfa 0x1fec3f187d70fba 0x14ec2268b371022)) (q (w 0x112422b84530a6a 0xdb432d88150a5e 0x203c3bf8803101a 0x9942e840d98002) (w 0xfcc2ff86bd021e 0x3afc2788b190fea 0x1cfc415884f027a 0x91c53b87e30fae))) (q (q (w 0x200c1dd8695102a 0x1fec5c088170efe 0x14c429985211022 0x6fc06c814f0a3a) (w 0x2034407836d0a5e 0x1a540a387f70002 0x205440b80790776 0x39cc071818481b3)) (q (w 0x203c40986010b5e 0x213c2f4865b0002 0x36e40b8a770fae 0x91c4bb8d191021) (w 0x1fd440180db0bba 0x213c75f8bd71ace 0x1f8c3eb873f0e4a 0xdb42978b8114ee)))) (q (q (q (w 0x364000880f102e 0x1e43fb83bb0d2a 0x20d44db40d9902a 0x181c2ae8b190fd2) (w 0x1e41b6865b01b2 0x44078817102a 0x40c367827280f3 0x2e3206cc72903ae)) (q (w 0xdbc1ca40db9b2e 0x20845b58105177a 0x38e393872d1a96 0x36440a3c4ef02c1) (w 0x324033805713ba 0x1b6c000880d101e 0x15e3ee88f70fc6 0x200c2e28ee703d5))) (q (q (w 0x38c3be8057029a 0x20ac3f186b51012 0x1f843ca8cc1109e 0x25439386e7087e) (w 0x196c03c866f0fae 0x440787f7102e 0x204c40a85e9101a 0x200c76c81d080af)) (q (w 0x16c171814d0e16 0x1d9c5b88429050e 0xf8422d8253145a 0x202402b85ed094a) (w 0x1f5c42787f71026 0x1f043ee879f11ee 0x196c33787e10fbe 0x203440a8079102e))))))))) (q (q (q (q (q (q (q (w 0x19e0ae87f480af 0x315460286090451 0x38e1ba83650aba 0x213c04a87c11d9d) (w 0x17a44dd87d70fbe 0x196c40a8079101e 0xd94000880d102e 0x1c220a7c05706ea)) (q (w 0x28b41298b710ece 0x23dc3cf87c107c2 0x1f5c3ee87df109e 0x53c2f684a50cd6) (w 0x205c32d881500f2 0xdd41b287f7101a 0x3154118405780ae 0xe4410f889d0a8e))) (q (q (w 0x31dc48680f91022 0x203c0e889131c3a 0x200a0a7c65b0002 0x5543fd814f029a) (w 0x1ad439287d70fee 0x205c32d89bb0fc6 0x3e8a0a7c77d0bba 0x5761ba80e31dae)) (q (w 0x4141f387410401 0x53439987670562 0x1f040a7815d1006 0x1bec35a884f0f3e) (w 0x1f8c3eb87dd0fbe 0x203c3fb85e91376 0x107440b865b0002 0x53e409881500f2)))) (q (q (q (w 0x20442a3822f0461 0x1fec0a688031c3a 0x1fdc000880f02aa 0x5362ee8815102e) (w 0x17b433587d70892 0x1e440b865b102a 0x1a820aac8150efa 0x34fc08286530de2)) (q (w 0x112c39985b51bd2 0x5541b2814d0436 0x204c000880f0fee 0x1f8c35a88350892) (w 0x1f043ee879f0fae 0x53c2f6866b0fbe 0x196c40a880900ae 0x3c1202bc079102e))) (q (q (w 0x1b7434f8179043a 0x48c1ca824b0e56 0x20846a5834f024a 0x213c3ae8e2d17fe) (w 0x1f8c3eb86b51056 0x203c26e855b0cb6 0x352c125414d8002 0x53e2ad884f1042)) (q (w 0x1e43fb814d1e99 0x15e02b8817102a 0x2af418c82571479 0x171c40183310676) (w 0x49432a822b070a 0x2a6c5188c850236 0x39fc4ed87c11486 0x1ad441588c1109e))))) (q (q (q (q (w 0x19bc3f187d70fbe 0x156c1fc86010cb6 0x203c40684810aba 0x129459e414d8002) (w 0x196c30680e3190e 0x38e1b2855d0ab6 0xb3451b849900cd 0xa9c0d9806b0096)) (q (w 0x20442a384810a9e 0x12941af404b96ca 0x196c454824b190e 0x203c02587f680cf) (w 0x38c40180670002 0xddc1b283750ff6 0x1574435814d06ba 0x20342408b650ab6))) (q (q (w 0x20243fb8001101e 0xc2400e86648097 0x16bc6238a7516f2 0x157420e865b0bd2) (w 0x1f74427879f19f6 0x19e000880f0fae 0x1e402b804b1e9a 0x39ca025c815102e)) (q (w 0x203c02b804b114a 0x205440b80790002 0x2f144af8d788097 0x1a5406c80578ff6) (w 0x7f43eb80950776 0x1e5440687cf1022 0x1cfc75f87f50fc2 0xdb440a891d0fc6)))) (q (q (q (w 0x36640b8001101e 0x1a54123850d00ad 0x1c945eb88030776 0x1e543e7881103fa) (w 0x1cfc75f87f50fc2 0x203c1b6891d0fc6 0x203440a88170002 0x3642f684a51a82)) (q (w 0x24743ef87c1102a 0x15e406836d102e 0x1ca469d81051a55 0x2084224838916d6) (w 0x1ad402b854f1b2e 0x1f5c04a884f1056 0x1e5440687cf1022 0x205448e87e30fc2))) (q (q (w 0x205c000880f06da 0x17fc1f985d680af 0x156c26e889f09e2 0x1f5c427882b00ae) (w 0x1f8c3928bd71006 0x203c40b836d123a 0x365c1d340578002 0x25dc40881fd1406)) (q (w 0x203c5c085dd048e 0xda463340958002 0x39fc51886550692 0x180454d814119c6) (w 0x205440680571026 0x1f0446086b50776 0x1f5c4278d670fbe 0x1c945eb88030e7e)))))) (q (q (q (q (q (w 0xdb403c891d0fc6 0x203c02588170fee 0x39cc03340578002 0x200c02b80951026) (w 0x213c75f8bd70fea 0x1f8c3eb873f0e4a 0xeec1b6891d0d2a 0x203c40b80790096)) (q (w 0x12e40a87f70002 0x3f46c88eeb1e61 0x31943c08e4d087e 0x15e09284ad0b12) (w 0x4407880d102a 0x19c674881080cf 0x203c4018c77070a 0x33a2033c54f0002))) (q (q (w 0x25640880798756 0x38143c040d98a9e 0x3f406c80e38b12 0x1c8c45986d9177a) (w 0x49440680670e3a 0x19e000880f1006 0x153c03385350129 0x1b64196856e80cf)) (q (w 0x20c44158c930f82 0x21fc38787150e2e 0x255204ac125177a 0x5061fd8f61105a) (w 0x10fc6328159105d 0x13a41ef81411b22 0x12b4092809501f2 0x203440a85850a36)))) (q (q (q (w 0x203c3fb88030a5e 0x12645e341418002 0x203c4018103012a 0x1f446c8414d8002) (w 0x12743c284f7012a 0x53437f853d07ea 0x203c40181250a5e 0x50404ac8110002)) (q (w 0x1fdc025880d102a 0x50640488150efa 0x1c8c33687791689 0xe146058c770fae) (w 0x14d4408868f172e 0x19c0a0844908ae 0x49440988090096 0x440787f71006))) (q (q (w 0x4941858da880cf 0x38c4e380028283 0x10fc0a087230db2 0x49429a85890aaa) (w 0x2022001c37506ca 0x19d4407800301b2 0x200c3fb880d0096 0x38aa001c0670002)) (q (w 0x22cc36c87791c66 0x50406cc71d0e46 0x494185853501c7 0xc2c071414d86ea) (w 0xeac5cb40e3824a 0x204434780e30892 0x19c1ba8003029a 0x12c33a880f1006))))) (q (q (q (q (w 0x1fdc000880d1012 0x310c0d940039026 0x288a033c1f1074a 0x202402588150efa) (w 0xe9412787da81c7 0x1f3418b8878829b 0x2054511814d0fea 0xd7429787f70096)) (q (w 0x5561bb87fb0cd2 0x363c1fa849d0769 0x112403582c70dfe 0x2e5c15c820b07b2) (w 0x1fec0aa88110d1e 0x38c1ae83770cd2 0x20544078003074a 0x1fdc000880d1012))) (q (q (w 0x2042001c04b1026 0xc29880e3968e 0x3dba001c04b1012 0xcac3448c4b0bfe) (w 0x78c38e87bd0cbe 0xc2c71c86ad03a2 0x111a0aac4ad024a 0x27bc30f81b108ce)) (q (w 0xeac2748d530d12 0x1a220aec1f11d3a 0x61678081798c3e 0x1fec07c81bf82ba) (w 0x153c4018815026a 0x38d40aa41d78756 0x153c1d581d70d5a 0x44048815101e)))) (q (q (q (w 0x252409741559006 0x20d46088c0b1926 0x5542c7878f0f1a 0x2054408851b095a) (w 0x204c406804b0cea 0x1fdc401830b0006 0x2d12097c001101e 0x49435681d10ee6)) (q (w 0x20ac3cf8a1882ab 0x17a433987d70fba 0x1e42a78155020a 0x20240258815025e) (w 0x200c0928003101a 0x4be000880f0fee 0x228430f803f1449 0x14c230827f0d12))) (q (q (w 0x58410a83010492 0x494185831d171e 0x3b9201fc1f10756 0x3d40d083471732) (w 0x26c40e68e8b16ce 0x3c0430f8d0d017e 0x1fd401f80f902ba 0x1c8c45986d91772)) (q (w 0x5041d581f10e3a 0x202433a88110a36 0x200c092804b101a 0xd74000880f0fee) (w 0x153c1bb87fb06ea 0x2024025854f00f2 0x1e643928140807f 0x15cc02541d786ea))))))) (q (q (q (q (q (q (w 0x75c147881100f2 0x12c33a8815007e 0xc409880d1012 0x440787f71006) (w 0x27bc6c2403f825e 0x1e61d2833b0492 0x1e4035814712a1 0x2e0c6d687fb0fea)) (q (w 0x1ab436987530f1e 0x1e6000880f095a 0x3e408181bf0ff5 0x2054408851b00f2) (w 0xe943fb8001101a 0x1f1a03cc54f0096 0x204c03c812f8d1e 0x19a03cc54f0096))) (q (q (w 0x532033c3a5030a 0x25720a3c3a5030a 0x78c16f807d0cce 0x12b403381470fea) (w 0x203402588151022 0x1fec1ae854f0fee 0x153c03c812f06ee 0x288a033c04b1026)) (q (w 0x1bec47b87c1047e 0x1e643c787910f26 0x203c40884ad0b1e 0x20340258675102a) (w 0x2d1c19187f70002 0xfc025881300ce 0x15a001c0031012 0x15542a8853518f2)))) (q (q (q (w 0x36ec3bc8ed4807f 0x1d4a02bc12503a2 0x10fc21385ed1d1a 0x31402b8d9102b2) (w 0x44078ea107f2 0x3bca033c80d095a 0x1c7439188350ef2 0xdd40a08c8700f3)) (q (w 0x155401f806706ca 0x219411b81250aa2 0x2034000880f07f2 0x2c3c0cf827c807f) (w 0x3d40a883d913ba 0x22b40e682e90ea2 0x17fc609862313b6 0xeac5e38b9f179a))) (q (q (w 0x20541fc85bb10d6 0x1fdc4018e4f024a 0x44078003101a 0x202402588110d1e) (w 0xfc2a7852f00cf 0x12c33a80031006 0x394203ec7f7102a 0xfe403380570a8e)) (q (w 0x153c4068001101e 0xc401803f1022 0x1fdc40a804b0cea 0x151c033405780fa) (w 0x204402b83770ff6 0x12c33a854f007e 0x200c00188150fee 0x109c0ac8dba807f))))) (q (q (q (q (w 0x4941fc84ad1d5e 0x35ac291809480af 0xd742f486730cda 0x15c408868f07b2) (w 0xe143fd8301040e 0x1d5c63b885713ba 0x1de439286b5106a 0x29c43bd87730eee)) (q (w 0x20240258675007e 0x393c092830b07f2 0x1fdc4018001101e 0xfe40688150006) (w 0x15e29c81d90189 0x3914035867b1c85 0x276a033c1f1101a 0x19c21387511c36))) (q (q (w 0x203425683f90a5e 0x121a033c54f102a 0x39a422080bf1d16 0x3a740f883a51c86) (w 0xcec51f81b280fb 0x14bc03389e90236 0x1d5c47d86db0f26 0x39144ee81e30eb2)) (q (w 0xfe40f8807d0fea 0x153c40a880d095a 0x19e000880f1022 0x3a7a02bc37700ad) (w 0x14bc6bf8d85014a 0xa3c03e833b1732 0x1d5c3c687f512a2 0x3abc3bb882b03c6)))) (q (q (q (w 0xe9440683f914e2 0x26bc40a880f1022 0x1fd40f186e2812b 0x345258bf2818b) (w 0x35fc0498e69014a 0x25403e811b0b02 0x146c02589af1d3a 0xfe440880c5040e)) (q (w 0x1fdc000880d101e 0x146c02b87fb00ce 0x20543fb80011022 0x4bc40440578096) (w 0x2024025800300ae 0xc02b8573007e 0xe404804b007e 0x31f46ae803d0655))) (q (q (w 0xc2c29a85870e52 0xcac3a68c76807f 0x19cc3be87e30e4a 0x15e2f481250616) (w 0x199434485ff1425 0x255c45e87c1003a 0xdd40a0871d0e42 0x49433a803f00ae)) (q (w 0x15542a8854f0bd2 0x18ac4298cf2803b 0x31dc1578c3f072e 0x1cb43d88d5d0656) (w 0x161c39387030e52 0x17a4092830b0a6a 0x373201fc5550aa2 0x36b411587f508f6)))))) (q (q (q (q (q (w 0x85439287950656 0x24343f187e10bba 0x49418586730efa 0x17a4000880f1006) (w 0xdd403c814080af 0x7401f8ef500ae 0x494409841d0cea 0x203c1d585e91006)) (q (w 0x1c6a00ec8090002 0xde63e8037007a 0x3c0422380730fb5 0x1e546d687f5080e) (w 0xd741ba81410e46 0x200c74e88150cea 0x205201fc001101e 0x3574195401d803a))) (q (q (w 0x31f401b803d0b1a 0x14d4298830b0e52 0x19e157891a806f 0x1ad441a8c931816) (w 0x1e63e287bd0f76 0x10742f48471006d 0x19d44018079024a 0x31da01bc001101e)) (q (w 0x1c9435a883500ce 0x24ec27b877b0ee6 0x200c0928675006e 0x15a01bc001101e) (w 0xfc2f486730e26 0x4ec3fd801d006e 0x204c40488150bd2 0x19c200ec8030616)))) (q (q (q (w 0x3e43fd8b9706ee 0xdcc2898baf0b46 0x440780030fee 0xde404804b0d1e) (w 0x14c03285dd0871 0x84c3fd87f50046 0x144c1f481d30416 0x440781250a7e)) (q (w 0x15946ca84b90d1e 0x200c00e8811006e 0xc404804b0fee 0x22c681401d9026) (w 0x271c46681fb0602 0x275436d86e50fea 0x247c3f184990966 0x40c1bb81d91b16))) (q (q (w 0x2892011c001101e 0x1fec3fa84071c1e 0x1df41ae8eb70f9a 0x1fdc2f48a230436) (w 0x204c00188090096 0x2c8a01bc815003a 0x84c07c87f50bd2 0x1fdc29f83731446)) (q (w 0x744098003102a 0x12c01b88110d1e 0x364427f401d9012 0x15542c48587087e) (w 0x3a8429a8531024a 0x2ea41b28cb2806f 0x13cc2c6864f0c56 0x36ec36c877902be))))) (q (q (q (q (w 0x14c42f4812500f2 0xde7c480370a6a 0x275421f86031049 0xdc07e8d911516) (w 0x17a429885351d42 0x21ac29f40378b5e 0xdc01fc8110d1e 0x10744048675102a)) (q (w 0xc000880f003a 0x299a01bc7f70096 0x1aec3a0806d1e6e 0x36f422340578f02) (w 0x1fd418080570892 0x1e540b08dad00a6 0x10744048dbb0db2 0x440781250616))) (q (q (w 0x78c1718a2880af 0x8dc53c891f0cbe 0x35741958c770282 0x3b6435389d50e16) (w 0x15c08280fd1b22 0x16bc2f4830b0aa2 0x3e2475081251cda 0x20240f88001101e)) (q (w 0x1ae202bc1350ff6 0x32745df871d0b82 0x1de43ca814102c2 0x4946dd81550db2) (w 0x2d6c41c40678bd2 0x20ea036c4b303c6 0x13742d9407d96b6 0x21544ea8a9f0cba)))) (q (q (w 0x3b643a4870b00da 0x1e403381051b22 0x107433a8e9d00ae 0x39b42d785e90616) (w 0x1fec7c48ea1024a 0x15e000880f026a 0x3e472683770ff5 0x14fc1b981d30416)) (q (w 0x205402b88110d1e 0x4407801d1012 0xdc3fb804b0006 0x17043328a74806f) (w 0x17a40af86d30f3a 0xaf 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,215),(1,131954818351168),(2,1563325061467900434483579108408516118848276995049920708648),(3,38387564173814434376310825),(5,1013423726082072711),(8,572013781551865897),(9,9445602263833815261224),(10,3579091728799551922193),(11,11843079928893306781701),(14,131951596716096),(15,7674638256168252850309),(16,7379382258549992243241),(17,4077242209345289249732451448889369),(19,77077913200367633534492712),(20,66497856797758229383905413),(22,9445818456959444689053),(25,16106659881),(26,11843201538727830822919),(27,131951596404791),(29,34155733477827676838633497),(31,1148528418850865216),(32,534847527736942039470343110802),(33,84122639867944),(35,57430138351365318950174864),(36,10469908521),(37,17047617688),(38,55616380669045303128768657),(39,72846082535910472508899473),(40,7305658333200229924999),(43,18777434751503896755900252014977925140),(54,2292179709581043927965028640276497),(56,8892344059559316529192),(57,923348435066822791),(58,84121834545192),(59,7969898764533436194951),(62,32644576221334235716517910),(64,84122438541352),(66,110510113595432),(67,84122371432488),(70,110511187370024),(71,7379346223155702169641),(72,7379382251952721133609),(77,123708884222109),(86,66498520984134821384265876),(87,8080543185334462185604),(88,515044717463179285298995593348),(90,1216014784571498502),(92,71938096854073946101915783),(93,68010120926458884320796712),(96,42540184497828096108800296699320205469),(98,7379346201162784751641),(99,6287858957366981611589452087746582),(102,11806281034482084618249),(103,1783485376896278532),(108,6308062146667096170450965288394774),(109,8302025743848535851153),(112,596757224602989684084859527208),(113,17114341472),(117,1365185175439756402694),(118,34155954847763760608108564),(119,15827698258648691277843),(120,1022608598670229526448183894038),(121,7010483406423381401742),(125,3468379716619109343251),(128,572007734573457449),(133,1265564827779604512),(135,68010121061577319240572968),(140,70125999545369695016329256),(142,29319845619315889687134216),(144,169328817545236),(149,21103462059576117614963155579089338392),(150,1657386790648520749),(153,1148541612991111321),(155,828746454008995975),(158,1022608294705032899583736995880),(159,72846340826350253006430248),(162,72845344697677667574685705),(165,72845824331028636885983372),(167,1022576859202196141313958002732),(173,84632186719187816987934740),(174,631419243692971964438664159380),(184,1072090229976009595422668750873),(188,1148544913472348350),(189,38091635387179729846165406332181463869619171377168),(195,8080543201829485658269),(202,15237582622516415488022),(203,1040432129505411112),(209,21103786612795120489359891019447238697),(210,66800826311576018872311944),(214,8117436682278578372753),(215,95669055627419),(218,4169356013961805635609),(219,7674638251220450508936),(224,67404551139949553256620172),(232,549489736101060628),(262,72845455346594921403482248),(273,95118829854760),(275,11074043945),(282,31131979875570177766735876),(288,100617059360808),(289,127005338427432),(290,100616522227752),(291,127005875298344),(292,1148544910317723688),(295,127006345191559),(296,67102393526067036201074820),(298,105565532897321),(304,100615851131012),(306,128105521225768),(309,8560081975006121230376),(311,463908149041373204),(312,8560118009300698333224),(315,8523265060698093707421),(318,12685009052),(327,12987016787982040137801),(328,8117414155484079988869),(331,8744801627218558124072),(335,999920074092650643),(336,15906472125),(337,1941645),(344,1657487398176940073),(345,15237452002731508555814),(346,33854018585804027585839148),(347,42207532655818064186526375102639046791),(349,55616491349509745183883285),(350,55617339778105305832038423),(356,4685977453959947149353),(362,1657386790648389673),(372,106114751782952),(373,6457081081462711713832),(374,8892371076208741384232),(375,515041393765730079357768138888),(376,8892321541560777023636),(377,42207877481547381159018757182532493448),(378,106114751766568),(379,97318390079528),(380,132503030833192),(384,106114751537192),(385,132504104607784),(386,132503030603816),(392,7464206539726112154260466481709100),(403,1148531717184946326),(409,72846303856306410151280680),(413,106115288719400),(415,101717107744808),(417,84930839294103880663769108),(419,101717040627753),(420,105565532651561),(421,945824576877196547209141133366),(424,8892344075503443386521),(425,15975429841075898376218),(426,1085494517682479270),(428,72846082598943822647009416),(432,6490650874821122007319212233850909),(433,292766415063351318),(439,20670013460),(440,549474891687338016),(441,9408920465210988494996),(444,140203907670241),(447,12886450332),(460,4648863265240792809516),(461,77380661164109204261380241),(463,648580475258478633),(468,140203907358895),(470,62266579616683673146015888),(471,1153061707239055532),(472,77077913344508114606178461),(476,8117490733720444018833),(486,72846340961469238487752861),(493,77380144655278989154451496),(504,8117540284860613075076),(507,3320765255824190160942),(515,1148544912465666193),(517,534850852578089381280299008148),(518,9408924972109150609448),(523,574474001590606467129653715023),(527,225195925964988424),(528,68628048227209346605855202657771569196),(530,1477220814649761797),(538,72845824349043035194138760),(539,72845750562080487002808360),(542,1576329145255452749),(543,224306412503116),(545,42540184500305789797429873532409643141),(551,14021110830164813267021),(556,12986944728737325260817),(561,8458002516413998335508900412243996),(562,628946386297930151885222052014),(565,1720444883154165807),(573,110510112833552),(575,72845898122517876999069831),(577,72845344517507293060857896),(578,62568921720526574835605640),(580,7637744768020833730696),(581,169327810912276),(582,72241287652276471152017544),(585,932349587209011350),(586,140754602934455),(591,34155954870289456265691158),(597,3579082723800595562513),(602,33853243727977340482420752),(603,122407871739043814562168848),(604,123709689569481),(605,132505782591689),(610,2398355982997856165910),(624,1148550411231920273),(634,1711537191379157037),(636,15237433991083321770006),(641,8523265060698026385558),(646,15975704617828107919385),(658,2555860939761960315924824438521864),(659,129661795582611912733114394),(661,5152286703870634715870868393869454),(667,12987016787980898795549),(671,1153061707440529568),(678,72846045768535756489457800),(725,77380144799408472559460512),(735,1022576859423557065249462099972),(736,229255422312453),(740,11364063645848260018196),(743,1071984270166646824),(745,1044962120432017448),(746,9408924972660920205478),(749,132506789404712),(750,128108608430120),(751,132506789158952),(752,229254684188692),(753,128108541313065),(754,14021065786471555457094),(757,540383354250165637419221810291125193637892),(762,37269373460594766694689929807651667559747386654724),(765,72544293924466170686316692),(774,572024229798010927),(784,5213076978371768834200345217474693),(788,4685981937218408079380),(791,169328482033705),(792,279807698323392388059114111008),(800,5192925804921273141655915116216513),(801,9445818464106941358256),(804,77380661380308377942892584),(816,140203907358815),(817,1720444882952609847),(818,3320765255824928448516),(827,314473646016451016044577366048),(828,945896811412547764048678862926),(829,8117436673481679872040),(833,534852666298923245296348700805),(845,571992890495205405),(846,8191210140627708854419),(848,218254266122244),(849,13208332659427186671657),(851,222652312633348),(852,224851335888900),(854,229254348898324),(855,4685896380920115945494),(856,31133308234815862091358230),(857,3514653),(858,3547445),(862,1153045214430617745),(865,3481873),(866,216057927548972),(867,1012743163614333439190019227652),(868,3252501),(869,292768064330842144),(874,8117436673482015531153),(876,3514649),(877,3547417),(879,3318043),(880,2629917),(882,3547421),(884,3318049),(886,3252519),(892,3481897),(893,3547433),(896,217707194990636),(898,222105241501740),(899,224854020571180),(902,123615026459538941398024208),(904,194069976809492),(911,3137847),(914,3547447),(916,222657145061452),(919,8892344072205176938656),(920,2341909112827699605143623500257158086568273095956996931609),(927,3547457),(928,3252549),(935,1148550411634352318),(939,3481929),(941,1878043380710350865),(943,217709342736460),(945,15237433991081509568534),(946,3318111),(948,1878122005388558377),(951,100615582834820),(952,436899197472735254),(954,1823978191459598342),(956,3514711),(958,7583793193),(959,4685896380920317272089),(960,1783478785128718412),(964,1148519072331563158),(965,508946894429593617),(970,3514721),(971,534819416632472198100268875801),(974,3416421),(976,3481957),(979,495452587550965801),(981,1153027620096893081),(985,8376949636931804880066891426742276),(986,119998505593084561550655492),(992,3481969),(996,65287455004382687891259409),(998,34156139337704901708029969),(1002,2398346973050896154656),(1004,140202632265839),(1005,990895282651799686),(1010,1148550411231764633),(1011,61964864639088881522802824),(1017,88520953921552),(1020,68010268698597898839072796),(1022,534848433287459985336807456808),(1023,72846340790326953545629736),(1024,93702598165064096694992915),(1036,12618036868861838114889),(1037,255044967753989769519654141960),(1038,2892057),(1039,9445818464106941120684),(1040,210015244501054),(1042,4169459615997574643780),(1043,28412966809682178847457288),(1044,140200014716968),(1045,3383639),(1048,3383607),(1050,3416445),(1051,3121505),(1052,4501491996077509541968),(1054,549492487162011680),(1055,131401304367238),(1056,9445881507353825190033),(1057,3468379716618840866835),(1058,13023973324872827199510),(1059,689126068594417713),(1060,1540282755446104086),(1063,3383679),(1065,3121521),(1067,169328146358297),(1068,1387154319324979225),(1069,8302007711854148894856),(1070,12953575596),(1071,7969862735735947444360),(1072,1612358492499861574),(1073,14563876936),(1076,2892061),(1077,10805313600),(1078,3121473),(1079,7674552683927042113669),(1080,101715093749800),(1081,436899197473046560),(1082,3137889),(1087,3210012724991398977556),(1088,140200082071702),(1089,2892097),(1094,1148550411231789246),(1097,2250750497514676436996),(1098,4685909895567490138137),(1099,140200081801270),(1100,7010469897823791005838),(1101,1153061708514443439),(1102,123708817088660),(1104,9408839379524223475862),(1105,4685981961959567392816),(1107,508960639130607664),(1108,3320765255823988736044),(1109,9408924951217289167001),(1113,3416373),(1118,229255422902308),(1119,1013396238090027144),(1120,3383655),(1121,3800358080443899633705),(1122,9445881507353825247385),(1125,115465033918152339079282710),(1126,85837312131222542831747084),(1128,8188084269),(1130,549489736100904980),(1131,208915732897821),(1134,7969898747490334834833),(1136,77380144830927622167339181),(1137,4685887361626233339936),(1138,4381456084685895995358423942504484),(1139,65289410679057909577621637),(1141,8302034746649273958557),(1142,176479804293180),(1143,549492484208885789),(1144,33854018585810625662386222),(1145,3137879),(1146,169328817618985),(1147,3449161),(1148,29319919527915765965029384),(1150,29319919473868721944264712),(1151,38387896201690914952200230),(1152,59377990385700),(1153,106115355779217),(1154,4501491996077509443661),(1155,572008835897106487),(1156,436900847009005628),(1157,4501442453731889610784),(1158,169328817659940),(1160,38387453493357689707135012),(1161,1860056473280110639),(1163,3121495),(1164,28412966863738020437475350),(1166,208915732856892),(1167,3984933619668022165536),(1168,77380144655275139320225945),(1169,29319919527907518889558048),(1170,9445602257235134111805),(1171,549492485215731741),(1172,292768063995281440),(1173,2398355985747843219476),(1177,1148550411701723343),(1178,29319919527919614054105110),(1179,4501491978483175751712),(1180,549498532529569824),(1181,3468379737511575207961),(1184,1153027619828400285),(1185,12987016787982039916561),(1186,10330613552982870114321),(1187,99135717629532080812924953),(1188,25502122043),(1189,8892402627796626964589),(1191,12101573072442572193800),(1195,229255758446660),(1196,508957339790188576),(1199,14899962013),(1201,40047415327049424365521431046616457236),(1203,279803768539683866970218111001),(1204,67404108418090684514402440),(1205,1013423728363749521),(1209,1585320401456832537),(1210,31133049903827740552118294),(1211,1022608598670481767612419940439),(1212,140203706245310),(1213,2629913),(1214,19647258394216945212899348),(1215,7748194942241286616875219410231340),(1216,1844859072549541281800),(1217,8377105639140408215795171444056137),(1218,1396172513025007638),(1219,4169450585153920466961),(1220,15237402456538739040278),(1222,19647258394216945212899336),(1223,10330505466592283009046),(1225,140203706269879),(1226,1261025489527570437),(1228,990895282853224595),(1229,62870636653085369849487502),(1230,229254348898345),(1231,235301662851092),(1233,29319919505397767626555414),(1234,84930433299070833855250452),(1235,24181209932196912868540424),(1236,72845455256526777952116878),(1238,86321730322579),(1239,12282208403),(1240,140203706269883),(1241,29319845655362830996938769),(1242,66498004403236016451911820),(1244,986391683225854100),(1246,208915397484589),(1247,12986944728738600427593),(1248,11806353092076122742801),(1249,140200082071705),(1252,33854018585804027250196524),(1256,1441187618107924505),(1258,1837530776884428881),(1260,15237519568273341603919),(1261,15237506057473788264470),(1263,1148531716178313370),(1264,8892267488468502978696),(1267,66497856833787026402869393),(1269,71282143441296294335518267652475895826),(1271,106115557081245),(1274,38387490413869084560539692),(1275,15237474527328594370598),(1277,4685981949314176983088),(1279,29319845686869884097708052),(1282,9445746394416664543327),(1283,9445818439364976771232),(1285,1585329197751574560),(1286,34155475169369098644045873),(1287,77076548127799228436258961),(1288,990910675546087557),(1291,77380144655277889710121120),(1295,983009019209883096316450643986),(1296,104466222637213),(1299,3579091739246187544608),(1303,1040432681274491015),(1305,8191178622027387027601),(1306,7674750854955835474065),(1308,7708226807412503527143353683935276),(1312,210015244632126),(1314,72846082459334432886194312),(1315,70126220906301878401376392),(1316,936832844864520327),(1318,1153061707238981804),(1322,9445818456959444811921),(1323,4685909895569302077472),(1328,93393320008878940565725225),(1332,6491064357976327382776301045825542),(1333,11437373169107428777991),(1335,9408924951217557602464),(1336,12618536826695666352150),(1337,1950094376940527657),(1342,66498889973067737440952468),(1343,77077876473537963310186519),(1344,465560782542908202461412303364081827782681),(1345,11807303351596491186201),(1346,9445881489759759892637),(1347,549489735429890089),(1353,7708107958821392034380084798783520),(1354,1148550409084174481),(1355,9408924951217557602461),(1356,1022627332297918447693611843624),(1358,15938558893469087686688),(1360,195720318345284),(1362,9408924972110560370878),(1364,124834577955048838641868832),(1366,1441221704109482016),(1367,229255422705724),(1368,12101501009351378804744),(1369,1333088032240345093),(1370,9408879932265995960510),(1372,14508622630536774728974344),(1373,596752991185689033010936619048),(1375,140203907596481),(1377,8892262985418631422092),(1380,1148550411634352305),(1381,1148550411634417830),(1383,1445725307562344510),(1387,38387896201692564689485856),(1388,89467521238471766490513416),(1389,19647332235236435579551764),(1393,9445818439365111021713),(1394,1612349146651091017),(1395,9408924972109419585729),(1397,4685909894469454888992),(1398,2941239),(1402,29319919527907518755242016),(1405,202317723467824),(1406,1585320400316006417),(1407,1585320401457127453),(1408,132504104681649),(1410,29319919473846178935898120),(1412,229262670831657),(1413,11843381705806361255968),(1415,6493974569610130808872),(1417,279807698323495982946513895446),(1419,38387896273767753061204000),(1420,210015244632158),(1421,657605269384118312),(1422,1153061708514181295),(1423,8892267488468502978700),(1424,67102135204090511493201960),(1426,195719647043657),(1427,7424248318089935559899494610419758),(1428,11437445232199360462895),(1429,51509674140275880401838574466934915076),(1430,51509674068472335329081600336944316420),(1431,119860794867909),(1432,122113314269277611589050385),(1433,63140621939875980844760169882960887812),(1434,1148550411634417862),(1435,208915397443649),(1436,12986944728737324933137),(1439,7969822190145161576595),(1442,1540298698834763798),(1443,17114603713),(1445,7121294479103190245517),(1446,1000289706295338351192487231508),(1448,10537312390),(1449,972878684850626695),(1451,2213771432177103437832),(1452,7969822190145161560199),(1454,29319919527919613383016470),(1455,1860038328989663254),(1458,4685981958111478079561),(1459,7121298999747664085137),(1460,1842020078028251140),(1462,33249260510085932839911446),(1465,1855527031841275912),(1466,77380144848956865694474416),(1467,66497967581805463070761108),(1468,195720318345252),(1469,4169401052158310711328),(1470,869295895434543239),(1471,8191340761509577040022),(1472,7583834153),(1473,1585320400517308441),(1474,3210062261837581459476),(1475,17114325164),(1476,9445881505701604622486),(1480,132506654990537),(1481,8301967182757513920662),(1484,80274080735272),(1485,9408924968811622957209),(1487,1153061708313141438),(1488,140203907473601),(1489,238048294354964),(1490,4685981962510329921594),(1493,9408924968812025708745),(1494,19647332235249081641074710),(1495,9445746397715736567965),(1496,72846082666534654589804701),(1497,71334740861516989099909253),(1500,10330613570575056158737),(1501,15975272216738207817766),(1502,169328817659924),(1504,7121289990348714901657),(1506,9445746397715199426717),(1507,1148541614803255489),(1510,1153061706366836926),(1511,9445818456959444590745),(1513,11437553318590417354774),(1515,11437553330685716389913),(1516,60451604151969932248580121),(1517,486442091438907409),(1518,1860038328989663302),(1521,72845344589573134576918664),(1522,6490650874821122007319212233965600),(1523,11806353092076257116189),(1528,72846340934460285912645768),(1529,140200014823574),(1530,8302007711856162185364),(1533,108208269519228105101426758),(1534,175926223028256),(1537,1837528577726980174),(1538,38386715538020300621275180),(1539,208914457788481),(1540,77077913376017366998450333),(1542,62266801009150399167463567),(1543,208915397312557),(1544,229254348816429),(1545,131957436235919),(1546,195720653889577),(1547,549492487161913373),(1549,72846082459332233862955144),(1550,10330613552982870097937),(1551,8892235973168259457064),(1553,572017630178107414),(1554,1720444884026662999),(1555,1950088878576943126),(1558,12986944727637813633041),(1559,1261048029784514577),(1560,9445746396616225054880),(1563,4649011904371877331020),(1564,12618036865013211799574),(1566,940871306263837854014535991342),(1568,8301904129062719357064),(1570,636374026791797746632246788232),(1572,77380144799411770893017245),(1574,72845344517513890667569192),(1575,229255422484500),(1577,4685765761687045406742),(1579,22065294500891888728612884),(1580,871539107576350048805588402208),(1583,86321931657350),(1584,123323420545420914286247968),(1585,2854841152344492026797793007770124924033958044),(1586,3579060206902842753046),(1589,31133160660864922755940356),(1590,122113313990051685577596960),(1591,8744747577974843482260),(1592,1148548761762848940),(1593,120959769190533),(1594,2213793956223225372677),(1595,1396163717401862169),(1597,162730942472200),(1599,8892312538758225657872),(1600,7969862735186661417107),(1601,2576143351783574328584661903982636),(1605,8301904129062719234088),(1606,6789122481387425939592),(1607,8892344074404938391697),(1609,15237433991081509568537),(1610,8191286718313780134033),(1612,30829748429675369062522886),(1613,1878068121400172563),(1614,1540282755446136851),(1617,124826276812127629019258942),(1618,8117414157133615939717),(1619,169328817659945),(1620,80274080784516),(1622,140754602959031),(1625,34156250045217882449068076),(1626,3578961111766444351517),(1627,15237474523479968129046),(1628,140212620182001502745039476975381722169369),(1629,8892344059559316529305),(1630,4685968447312595968073),(1631,12987079838376689066064),(1632,106390158108042179981795401),(1633,7969822190145430036630),(1634,140203907670209),(1638,1873533182335492113),(1639,636367678234040732257176682636),(1640,20670013476),(1641,14093884496543895789647),(1644,8302034753246343667857),(1645,12618144960200965808201),(1646,886396201584064471990509314052),(1647,19647184611749197334495236),(1648,572010485298470929),(1654,17531453724441157293981700),(1655,123708212748441),(1656,15054128493344745775136),(1657,25502253115),(1658,274853519207739438184538759212),(1659,67102393472019991643693188),(1664,14905478154053231190060),(1666,1819524072808636460),(1668,12101501001654193168401),(1669,124825391327875845084078121),(1670,9408771827179080302737),(1671,1787976884513071108),(1673,7969862735736215904406),(1675,63477573697281782968402262057034547272),(1677,1148550411634614455),(1678,208915397091373),(1679,732949363068065805943653335046),(1682,208914457567291),(1683,486442092177580064),(1684,1387144422109716500),(1685,169329153122324),(1686,1148524020133732502),(1687,7674624745369370665000),(1688,869295895434592406),(1689,6003845798770920023015486570676228),(1690,194071386357820),(1691,123324527485173324740878398),(1692,122113314206227216806109216),(1694,65289115526649130328965268),(1697,1819489987813892140),(1698,77076548127784934516637841),(1699,72846082666534654589804572),(1700,10330320810210796642311),(1701,210015244501039),(1703,229254348898340),(1704,77077876473537962840424601),(1705,140203236507823),(1707,12819292332),(1708,169329153163309),(1713,7969898769482849132679),(1714,67102135280663800793243798),(1715,14094753694018206924847),(1717,1477231810236194886),(1718,140200014823447),(1719,12282159236),(1721,10268893316),(1722,132506654728232),(1723,123709890871453),(1724,123709689569425),(1727,17114587340),(1728,79171347030041),(1729,824245053606207629),(1731,1540284404982276118),(1732,9408839372927153684625),(1733,208914457829405),(1736,224851805773830),(1737,24181209932196912868524040),(1738,140202833862860),(1739,15101321420),(1740,10330505474288394600455),(1743,79169199546393),(1744,4907239290459258421317),(1745,436893148682518557),(1746,391832960938221587),(1749,123323420617480157860167770),(1751,1085491219885859020),(1753,9445818456959042035872),(1754,56830744057007139340762399377944027161),(1755,1873554075674026022),(1756,986376289861664908),(1758,7637857366808617689224),(1759,67102983966009075858382998),(1761,100616858026134),(1762,59380540563497),(1763,14020912674527840231453),(1764,99136086609449551411879953),(1765,10330469431197724491796),(1768,110511187443849),(1769,2213771436025595461640),(1770,132506789404744),(1771,38386863053418398358962196),(1772,60147527905544420282515464),(1774,101167352086678),(1775,34714589253376492905519439830797327216700601606150),(1776,7969822202790015082632),(1777,10330568516987066195975),(1778,695749505787359428458263609364),(1779,1000275199001013014157976666134),(1781,71334740861516989099909265),(1782,279803768797938281253037219872),(1783,4169401061503622676497),(1785,4685765761687045406740),(1786,689131017068421252),(1787,229255422681108),(1788,7674624743720103247912),(1790,9445746396615688159389),(1795,11363487116369298882566),(1797,72846082373759442292351016),(1798,1013430876934627473),(1799,1040442027123286151),(1800,436900847008841760),(1802,4686022485557973016598),(1803,123708548292741),(1806,1022608598670229528097451335705),(1808,1950094375799488532),(1809,4888617843115070924561174007783559),(1812,3468379739159299039239),(1814,1540300897656692758),(1815,1396185707164590121),(1816,85772108046369),(1817,11364455384790216130565),(1819,169328146358277),(1820,2213857004418515517460),(1821,1873559571755409425),(1822,2213834486420378664980),(1823,436896996301971481),(1824,28412966764646182573752340),(1825,77077212179048040204738692),(1826,109960826658825),(1828,292753768934744072),(1830,3210003715041821663252),(1831,3800421132487614603289),(1834,292756517713813512),(1836,1837521980321570889),(1837,27203708975713964821717033),(1838,122113313990048935858929693),(1839,132503634845841),(1841,8560226109437798195345),(1842,8892303533760947888168),(1843,77380144799411771899355281),(1844,981903479848280197),(1846,463901000940593174),(1847,990902432094724249),(1850,1365185175439622160390),(1851,66800272769640569601327237),(1853,1148550411634352311),(1854,12618036868861837647879),(1856,767611684168060962188527058950),(1858,572010485298495517),(1859,549492487161618457),(1860,238048294395945),(1861,8191223660772439761038),(1864,508960089106292765),(1867,72845824132859806914510888),(1868,66498594793620317259530376),(1869,8523265061247782141992),(1870,17114554525),(1872,463918594066161671),(1874,216068732338252),(1875,72237118192657723724185622),(1876,11806208974137992618001),(1877,31133049917344035582976022),(1878,1441214007528112169),(1879,279805582297442755326731616278),(1880,31132533327436932286980103),(1882,169329153204244),(1883,7583637533),(1884,1153045214363582624),(1885,9445746397715736666272),(1892,292768064330792982),(1896,3320765255824928448533),(1897,8302034751047790207121),(1900,216055712751622),(1902,28110846071286055890681885),(1903,14508622630536774728990728),(1904,9408879932265995960383),(1905,1585320400316342304),(1907,549498531858325529),(1908,26296350433624802558418952),(1909,1787969185918369801),(1911,31133049917338539434254358),(1912,14905261980171404451857),(1916,208913585365052),(1917,62129319673892),(1919,477902286077393001364684152972),(1920,14832746653),(1922,169327206834201),(1923,16624574865259053319356424),(1924,29233155003406809704853298819714185436689856610308),(1926,8117288054694178087052),(1930,1153054008711512221),(1931,4685909891718998056985),(1933,57430876266165912873386128),(1934,1148550411634589889),(1936,12987079838376689000521),(1937,4888645092304779248445423617441966),(1941,77077212075463599038013581),(1942,1013431975909335197),(1943,508967236401659964),(1945,1333197993806274568),(1946,8892312514568165326888),(1947,1459208065542299657),(1948,8707854109071897665669),(1950,38085332574790091650023473),(1952,1441187617638162449),(1953,10268876934),(1954,8892375597402568597640),(1955,15101305038),(1956,8191210155471317213326),(1957,702645109116035094),(1961,7563885732483294199948),(1962,10367642179909597126688),(1963,140754602909886),(1966,1441214007527841809),(1967,4685909891719199383577),(1968,12617996332615961337863),(1971,77077544251975361669415054),(1972,12986944724889437282336),(1974,1148541613997891741),(1978,534848132125961283850170695825),(1979,100615851270293),(1981,123708816695429),(1983,1387168612640727060),(1984,68010194785501020272361612),(1986,4169401060404647960601),(1988,7584145453),(1990,38387564232380473804513360),(1991,229262670397481),(1992,572016530666422304),(1994,225195925965029384),(1995,571992890495205398),(1996,4685765761687045275668),(1997,972890232944042137),(2005,436884902143827988),(2006,140754602909879),(2008,2250750497514676592658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2297815 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32cc3ef865f1879 0x2a8441287a10c0a 0x2652033c5af0bd2 0x199479b85c10da6) (w 0x17a47c480671da2 0x16242c387810e82 0x2054407841d0aaa 0xc00e85350a62)) (q (w 0x15a03cc0010fee 0x35bc440408b893e 0xc42049c33b0cf6 0x1df462783650f7a) (w 0x78c2c687f50126 0x14c42f4852f0116 0x3e2429c87fb0a6a 0x33ca04ac001101e))) (q (q (w 0x2db43b98cb3106a 0x41407e8c6b09ee 0x14c42d785e9012a 0x44078f890a6a) (w 0x46c19d8880812b 0x1bd43de82b081eb 0x2764454879d025f 0x30543be879b06ca)) (q (w 0x20247c4809501ea 0x14c4000880f083a 0x200c40a80790a6a 0x12c001801d006e) (w 0x1e8c55040798fee 0x22c07e8ed113d6 0xfa045c49f0bd2 0x12c001880900f2)))) (q (q (q (w 0x19c6d08e42807f 0x15c0f1858b0fea 0x3e242aa85510a9e 0x15e40a8001101e) (w 0x12f403f809d1d31 0x27fc0f187f51c86 0x15c22484a9088e 0x1fec0f8854f083a)) (q (w 0x20542a885e90046 0x1fd202bc001101e 0x162c0068de30cf6 0x19c01886d30966) (w 0x1e0476886a112ae 0x203c7c485550aa2 0x3f408288150002 0x1e3c18b88bc80f3))) (q (q (w 0x12a42f48a0b123e 0x1fc04e82ee812b 0x1fe72184bd1a1a 0x111c04a81e30fea) (w 0x107402b80790892 0x26bc0f8854f074a 0x17a401187fb1d3a 0x440788150aa2)) (q (w 0x7c41d2807e80af 0x254768806680f3 0x1fd425981e313fe 0x107402b8f0100f2) (w 0x8c3fd85550a9e 0x203c7c485510bd2 0x29fa02bc8150002 0x7c402b854f0b76))))) (q (q (q (q (w 0xe942a880230ff6 0x200c2f4803f1012 0xc025801d006e 0x2054000880f0fee) (w 0x1c1c6c38daa80af 0xd944158795025e 0x1df43cd87a30f3a 0x1212033cf89182a)) (q (w 0xc0473b8f011ade 0x1fec033847b0126 0x1f43fa81d303b2 0x203c2f483a500da) (w 0x8a033c8150002 0x8e1bb81d91c22 0x1f6c6868073088d 0x1df43e6835d0fea))) (q (q (w 0x17a41d280f50436 0x3a7440481f10236 0x1b41938f0080db 0x46c01187fb03e2) (w 0x17a440483a500ce 0x200c01f8057102a 0x1fdc025801d006e 0x7fc29f401d8006)) (q (w 0xc00e88110d1e 0x2632001c04b1012 0x3194506875f1dd6 0x7609281e516f6) (w 0x354c45482811499 0x37aa011c54f0aaa 0x111c2fd84c907d2 0x37bc3fa840703de)))) (q (q (q (w 0x203c29785350046 0xeec34c8001102a 0xde74e836d0b0a 0x2d7448f84a90045) (w 0x7440685e9006e 0x38e41c580f901fa 0x3b247a583630ee2 0x12c40a869906da)) (q (w 0xc0f285850776 0x203c3fb8803024a 0x1b1c678401d8002 0x1e643d7810501fa) (w 0xdb40b88e390ef6 0x200c092801d1026 0x794000880f102a 0x125200ec7f70006))) (q (q (w 0x364472040238a9e 0xde7148c65087e 0xec12380231ada 0x2dec000880f0a62) (w 0x3e140f2836d102a 0x740258815101a 0xc2c283bb0d32 0x132479c403b8fee)) (q (w 0x7bc223800d0bf6 0x3a744d784071c1e 0x37bc3fa8e0f16a2 0x14bc29c87fb0046) (w 0xeec34c801d0096 0x2054001836d0b0a 0x28d201fc8130076 0xf1c3fd82c7135e)))))) (q (q (q (q (q (w 0x1f8c3fa873f0a1a 0x247c33984990966 0x2e042f48247007e 0x2054409836d0076) (w 0x743fb800303ca 0x36441a1815e8077 0x31944d3843f00b6 0xfe1fc81e510e6)) (q (w 0x10fc7758d911035 0x79443985550f02 0x19545d1405787f2 0x23f465c879902ae) (w 0x48c08f80570b2a 0x259c1b68b7b007e 0x203c40684ad07f2 0x205419181e50002))) (q (q (w 0x2d7429a808a807f 0x17a4693836d0046 0x8e0f28001101e 0x37dc4ec85351da1) (w 0x1e3c3c6891f155e 0x8c5b48cf113aa 0x3bec34c8d270442 0xfc20e836d0bd2)) (q (w 0x203c2c283bb102a 0x7401d81e50002 0x76001804b0fee 0x20d4231882b0bc9) (w 0x269c36986d1093a 0x1a9c77583fb02c6 0x240410f8d430e02 0x3f408283630bd2)))) (q (q (q (w 0xe2c185836d1c7a 0x440781251d92 0xd469c40239006 0xd63c387651db2) (w 0x38f401a843d0045 0x200c1b6830b024a 0x3a02011c001101e 0x1cd44c6883100d6)) (q (w 0x1c043778d3905b2 0x8c71486a10d4e 0x3b2408280fd0716 0x49418583631c7a) (w 0xdb4000880f1006 0x17e4272846c806b 0x6d408782f71f02 0x44078447014a))) (q (q (w 0xee6bc8547102a 0x1f6c1be82931335 0x2fc4d884970822 0x35e4769803b0c3e) (w 0x205401a81e10fea 0x6442b988130cea 0x3a74408854703e6 0x3db201ac8030776)) (q (w 0xd4406803f8972 0x20440258f4b1d3a 0x200c3fb8125003a 0xd6000880f0006) (w 0x1a9c3bd873f1a71 0x8c08280fd14e2 0xdb4092830b1c7a 0x200c000880f1d42))))) (q (q (q (q (w 0x245c61c4023901a 0x35aa033c4dd1df2 0x3b640768df70ea6 0x157c61b87870bda) (w 0x3a841b6812500ce 0x3e2451c406787f2 0x20d43e08c77077a 0x1dec3b987770e4a)) (q (w 0xec237806714e2 0x7843fa8d790b4a 0x2054092880d0046 0xeec0f985470322) (w 0x2044000880f1006 0x19d47a58e9d007e 0x1fdc01a8573024a 0x440780031006))) (q (q (w 0x8e00e88110096 0x2b6c4be830d1e79 0xb1c05d40359c7a 0x11f44d386311c8a) (w 0x203440a83f5093a 0xb8405d87f48077 0x30da01fc815058e 0x24e4326865d114e)) (q (w 0x2e042f4803b007e 0x40c3fd89af1d3a 0x19d440a880f006a 0xdb419188110002) (w 0x3ce4223403b901a 0x31c4519861f1ade 0x2e0405d82f70bf2 0x26bc74e87f51af2)))) (q (q (q (w 0x1fdc71881e10a8e 0x15cc0118003102a 0x19e00e88110096 0xf1c3278b5f0e69) (w 0x2e042f4803f1272 0x40c3fd89af1d3a 0x203c03380350076 0x1fdc0258675102a)) (q (w 0xc8c00e88110002 0x204c001836d0046 0x2e041238338806b 0x205401a811b076e) (w 0x204c00180230096 0x3d1c1f480da806b 0x11ec52384d30232 0x17a44c385dd0fea))) (q (q (w 0xdcc28980f91702 0x12c40a8813006a 0x7440880030fee 0x27469789b4806b) (w 0x3a747218d79022e 0xee0fe85730a8e 0x37dc08d87a917f5 0xec3fd81031d56)) (q (w 0x2f642d78b810bd2 0xeec3fb880d07f2 0x4407800306da 0x12c0118815006a) (w 0x3d1a011c01d1022 0x134c0fe85a5034a 0x17a44c387f508f6 0xdcc28980f91702))))))) (q (q (q (q (q (q (w 0x20543fb85730046 0x7440880030096 0x1b4432b8cb68007 0x16f464d8b2c803b) (w 0xcac33184f51c66 0x2c6441a865b0616 0x3a5c752872a8047 0xdbc029806b072a)) (q (w 0x2e40d7403582c2 0x7c6b7800d0926 0xee26180bf1352 0x111c6b78b4b1b71) (w 0xcec626867b07a6 0x3c0427483df128e 0x26bc01a80f90076 0xe1418380231006))) (q (q (w 0x208466987f50bfe 0x113c59c846b1632 0x1d5c3c687ef03e2 0x1c9436d86b5106a) (w 0x1ddc41587790ff6 0x29c4743877b0ee6 0xc2c285570a36 0x204c32d87f71012)) (q (w 0x8e4068001101e 0x14bc26b86bd18c5 0x7442f38e45070a 0xddc7738f9510fe) (w 0x205c32d87fb0206 0x393c181830b0d22 0x203c409880d0fee 0x2ef201ac0030002)))) (q (q (q (w 0x1b444598989124a 0x37f201fc1610da6 0x2cb2025c441097e 0xe442d7872511a2) (w 0x153c5388e150ef6 0x183418580031762 0x3f408280010cb6 0x132c04d40678fee)) (q (w 0x391401f806700db 0x1fdc727830307f2 0x12c000880f101a 0x1e600186910a8e) (w 0x37f40338145007d 0xd42a3807909ae 0xfe43fb8e4f0606 0x2034000880f1026))) (q (q (w 0xd60018691102e 0x39140ad801d1f29 0x40c000880d101e 0x3e5400e816080cf) (w 0xc1c027833b00d6 0xc407810300ce 0x763fb8001101a 0x336c21384a713e9)) (q (w 0x276c3ab836f0916 0x1b4436b88b31056 0x1ac1fc81610da6 0x207c2d78ea680f3) (w 0xfe46a3854f0bc6 0x204c3fd85470d22 0xdec036807d901a 0x1e407c82f107b2))))) (q (q (q (q (w 0x4406880f0fea 0x151c02588130fee 0x1b600186910ff6 0x135c571837b00f9) (w 0x1fec038806d060e 0xd440183a3003a 0x8c408886b0d22 0x203c40988090006)) (q (w 0x399a00ec8170002 0x8e72281451b2e 0x7644088f4709c1 0x40c1bb80671c9a) (w 0x1fdc0008003101e 0x209c6268d80806b 0x2e7c2a780f91022 0x51430e889b007e))) (q (q (w 0x3a7454b844713de 0xc0c01a87fb03e2 0x203c1fc87f71c9e 0x2e84346880d0002) (w 0x1a1201ac3ab0006 0x14e434689350a9e 0x440783f903b2 0x1fdc00183ab101a)) (q (w 0x3d1c2658bc680cf 0x11fc6c0406d9742 0x39a42a7800d104e 0x26bc7808abf028a) (w 0x204428d80670ff6 0x200c7d6844700da 0x743468ba1006a 0xc407881307f2)))) (q (q (q (w 0x1fdc000880d1012 0x2ee440e8b38803b 0x246426e80d8806b 0x366427a8c990656) (w 0x1b44387878d089e 0x2e142ed80f10fae 0x155c32d830b0b76 0x19e78b83910726)) (q (w 0x2c6411585db082d 0x1fbc49d8a6b0cf2 0x1de401883fb0e4a 0x1ed435087b90ef6) (w 0x1c3c27a87010e0e 0x41407e87b30fae 0x3c5c1c9839100ce 0x16ec313865b0aae))) (q (q (w 0xd1c2ed40678616 0x2b2478a8a851812 0x1fec03388170d1a 0x203400188031c7e) (w 0x19e000880f0fee 0x1cc2036c5db0ba5 0xdbc22788cb08d6 0x20ac42781950f32)) (q (w 0x1b4436d88b3106a 0x1b403581610da6 0x16ec31383f307ea 0xcca036c5570cb6) (w 0x584029806b0676 0x1b427b877b0db6 0xc01a87f5060e 0x155c3fb880d1012)))))) (q (q (q (q (q (w 0x1b6000880f102e 0x91c1998b7d1635 0x38b2038c3070676 0x1ec421f867911e6) (w 0xfd41fd8ed91b22 0x303c4a489c880f3 0xf7c211858d0936 0x17fc01d8f0109d2)) (q (w 0x1de43f7846b1632 0x1ac4c7807909ee 0x1d443c6844f00e2 0xc1c3d987d70da2) (w 0x1b43fa80f9020a 0x1fec0f889af006a 0x205c32d85571d0e 0x1fdc40680030c4e))) (q (q (w 0x161428d880f0b76 0x7403383a30002 0xc0338e7b1012 0x192a01ac01d1012) (w 0x3b9c72285e709ae 0x1fdc18580031f2a 0xdbc27a8c9880cf 0x1b4445988351226)) (q (w 0x3c1c0b083fb0da6 0x1fec2a38023007e 0x1a44406880f00ce 0x1fdc401830b0002) (w 0x176c00183030cb6 0x1fea011c0030b76 0x1ac1a38f951e2a 0x200c185880d0006)))) (q (q (q (w 0xc0c221403f8fee 0x2bc22340678bb6 0x151c0258c491cce 0xa8c0d8406d8d22) (w 0x365c26583cd0c96 0x3c542a3806700da 0x1fdc07c81030ff6 0xc2ed83030d22)) (q (w 0x1924011881680cf 0xc348803f00ce 0x1fdc10d8f048047 0xeb201fc6d31166) (w 0x2c04178804b1eee 0x40608547060e 0xfc0b040678d22 0x1ac03387fb0206))) (q (q (w 0x1a4401183a307b6 0x7401a881110d6 0x1fdc40688090006 0x7c44f783d2803b) (w 0x76457582bc8047 0x8c3fd83770a72 0xc0c19d83310482 0x200c1d1811b0006)) (q (w 0x20243fb801d024a 0x2a0201ac001101e 0x22cc41587570f02 0x1b4c36886d70d42) (w 0x364c0b282190946 0xfe41bb81d91ba6 0x14ac519403f80d6 0xec4f7837b017a))))) (q (q (q (q (w 0x3142ff830715c6 0xe8c40b8557197a 0x203440783f90b0a 0x78c6c9406d83e2) (w 0x3423f87f5095e 0x3d5c7808e69088e 0x1fec4d7806d1742 0x146c1d18003007e)) (q (w 0x440783f90b0a 0xfe40687f700d6 0xbc41ec85e31811 0x26bc0368ba11e02) (w 0x3e408187fb03e2 0xe8c00187f7007e 0x3201fc8130002 0x3c04734844708fe))) (q (q (w 0x2f40c3827e80db 0x1b40c181ad038e 0x26bc01d806d9e02 0x17fc3fd830703f6) (w 0x155c65e8e87018a 0xfc34688170cb6 0xc40983f9006a 0x47c091811b101a)) (q (w 0x7409288030746 0x146c404880f0fee 0x374a01ac0010b0a 0xddc0ec803f8436) (w 0x1fdc406806b0206 0xe8c28183d880e3 0x124c1d6407983e2 0xe8c1838b010302)))) (q (q (q (w 0x185c01d407d83e2 0x26bc0f883a300da 0x155c00a403b80fa 0x1fdc000880f102e) (w 0x1e401d87f50d1a 0x3a6c03887fb00fa 0xc2c2851b006a 0x200c1d1811b101a)) (q (w 0x203c3fb801d024a 0x337200ac8090002 0x195410c82171182 0x30bc20f8dd30da2) (w 0xddc081806b03aa 0x190c2708624806b 0xc1c57185e304fa 0x25ac7a38a551b2e))) (q (q (w 0x1fdc3fd80350fea 0x204c1fc80030d22 0xd64068001101e 0xee3488c491b7d) (w 0x20ac46088611b69 0x16d43d2879b0d6a 0x16bc10d86410bce 0x205c22484cb0bc6)) (q (w 0xec2a785731b2e 0xfe401a85470096 0x4406880f1026 0xd600186910fee) (w 0x14bc0ea89a5185d 0x124c2d487f502ee 0xc25f857112d6 0xfa01dc7f70206)))))))) (q (q (q (q (q (q (q (w 0x1fdc08187f503aa 0xfd425b403f86ee 0xf9421286ef0852 0x1be43ab8d331a3e) (w 0x112410d8f050e2a 0xfc0648a551b2e 0x1fec1bb803b1e8e 0x1ac01a85bb00ce)) (q (w 0x2044435869107b6 0x20340018627002a 0xe8c08f81230236 0x1fdc00e81251006) (w 0x564048001101e 0x44078e3f1005 0x38cc27a8b2c803b 0x1b4438787251936))) (q (q (w 0x6543f887e90fae 0x196c78b8391184a 0xa9c40f88170bfe 0xf644f7837b1812) (w 0x200c092830b0006 0x16bc000880f0fee 0x1dc441e83f6806b 0x11bc63f81e31c9a)) (q (w 0x200c0928003088a 0xee000880f0fee 0x20f41ba8f551151 0x494726815f0ee2) (w 0xe441c985570cb6 0x1b5451a403f9e2e 0xfc0f187f509aa 0x196c181803b1e02)))) (q (q (q (w 0x3c5c1c883930aae 0x203c001868d102e 0x12e40187f70002 0x1a9c39187791cf9) (w 0x1c3c27a8705165a 0x41407e85bf0fae 0xe4c2ab865b0616 0x3c8a033cf170722)) (q (w 0x13540db89e10546 0x12c0f187f508f6 0xe44033803b007e 0x196c78b85570726) (w 0x4407868d102e 0x177c40987f71006 0x12e00181f10606 0xe141d58f17102d))) (q (q (w 0x1fec0f8804b006a 0x200c000880f003a 0x542ef88130fee 0x39b400188090606) (w 0x203c3fb8803024a 0x16aa00ec8130002 0xd634884d10a26 0x74408886b0006)) (q (w 0x3c5a00ec0151012 0x29bc1ec8817070a 0x12e0f88f15079a 0x2664033c4d51469) (w 0xd740f18f010fea 0x1fec5de803f0076 0x155c32d80031c7e 0x203c78b83910726))))) (q (q (q (q (w 0xee40187f70002 0x27ba01fc1e31a91 0x11ec26a89b913c2 0x1a9c01f87f518fe) (w 0x1c1401d80f901fa 0x1b443878e3309ea 0xe4c1c88e1d0fae 0x1a3440b865b1e2e)) (q (w 0x49418583030096 0x7c4001841d1baa 0x1fdc4018e3f0ff6 0xf4a01dc001101e) (w 0x23d43fa835d060e 0xe14368870f128a 0x1a3440b8f171c3a 0x7c401d83471e2a))) (q (q (w 0x4941858e3f0ff6 0x10746ea87f71006 0xee000880f0006 0xd6408886b0069) (w 0x2024001801d0076 0x2143ff401d802a 0x6e4526403b8482 0x3d5c22388e10f12)) (q (w 0x14e457588171742 0xf6c1ea835d04fa 0x177c1d18001101e 0x1fec404833b0606) (w 0x205c2ab8e848097 0x1fec0ec804b0d1a 0x7400a88090006 0x12e000880f0fee)))) (q (q (q (w 0x26bc011803b0019 0xc0c2ef83a30096 0x20240018c1f0676 0x233201dc01d002a) (w 0x1945bc8a1f019e 0x31d43d086d90d66 0xddc38a87171ba6 0x7646d281031e0a)) (q (w 0x1fdc000880f0436 0x191a025c03b1026 0x17fc2f387f509aa 0x1b646128b79183a) (w 0x1c5438b884f0f42 0x1fdc00183210e1e 0x1b610d8001101e 0x24445b4860b087d))) (q (q (w 0x20f47088c6b104e 0x196c10d81e300ca 0x19c3fa40718aae 0x41407e807100cf) (w 0x1fdc1ec835d00da 0x440781f10006 0x1f408d8ede80db 0xc1c3fa81e300ca)) (q (w 0x2c7440b4079858e 0x1e41ec806d13de 0x7c410d87f70746 0x22a2036c003135e) (w 0x3d541b282cb029e 0x30746e98ab90da2 0xd2a03cc06503c6 0x1bec427814f153a)))))) (q (q (q (q (q (w 0xd9411a825b0de6 0x20f403c810500e2 0x86c0f180651b4a 0x16bc32d88d10aae) (w 0x13541838a3480e3 0x1a3440b80710fea 0x12c3fd89af00da 0x5440480030fee)) (q (w 0x203c409801d0646 0x35ba01dc03b0002 0xcec74d8333010a 0x3292025c3a30606) (w 0x6046b78b911e02 0xf341ec8b0100fa 0x10746ea83a31e2a 0x53c68b406d83e2))) (q (q (w 0xdd432b882b109e 0x374c4c086d106ca 0x20f4032821b183a 0x1c62ab865b03c6) (w 0x185c30c80ad04fd 0x12ec0c082a30c8a 0x37544dc81ab0362 0xf3c13b4079883a)) (q (w 0xd941ba82b480ff 0x2bac52b8b1708de 0x3e403c852f1e02 0xc8c31381e300e2) (w 0x1fc02581f10b76 0x155c74387fb00da 0x1fdc73d88170cb6 0x5420e8001101e)))) (q (q (q (w 0xc404801d0076 0x3a1c3fd89af00ce 0x39ec40b865b0aae 0xc404801d002a) (w 0x440787f70076 0x78c0328dd880cf 0x1f43fa85cd0236 0x1b403383070c76)) (q (w 0x196c2ab8e870ff6 0x10746ea8e7b102e 0x12c000880f0fee 0x202400a801d0076) (w 0xc00a80350006 0x11ac47840159012 0x1b447aa884f032a 0x25cc7718780803b))) (q (q (w 0x17840b2878f1dd6 0x40c755811f0686 0x794000880d101e 0x265201ac7f7002a) (w 0x2da46c880610686 0x38a429a843f006e 0x196c2ab8aeb0cee 0x17d201dc36d03ca)) (q (w 0x41407e8d9118ca 0x258c0928ec91d62 0x3a741b680030616 0xfe4439803b102e) (w 0x4407880d03ca 0xd43fd87f7002a 0x3cd4722404b9026 0x189c292406780a6))))) (q (q (q (q (w 0x19c406880f03ca 0x5400088171d3a 0xc40880350ff6 0x186c4c9406d8fee) (w 0x15c2248071888e 0x2034001880f0a9e 0x1fdc00a8e9d0002 0x3cd202bc0350ff6)) (q (w 0x15c062807d9732 0x26bc0368123023e 0x205c74e804b1006 0xd43fd88730076) (w 0x5440881e50006 0x203c40983f90fee 0x2a4a01ac80d0002 0x2e0c28685510fc6))) (q (q (w 0x1e3c12389731ed2 0x14e42f088030e6e 0x79440681031c7e 0x4407836d0fee) (w 0xa0462c403b802a 0x25dc08d878d1b86 0x384429a8247006e 0x22541c783891006)) (q (w 0x20347af855715d6 0xc2ed87f703ca 0x54000880f06da 0x1ca429a810a8097) (w 0x4947648d4302c6 0x794000880f1006 0x173c02bc0150fee 0x35d44d8827f0502)))) (q (q (q (w 0x176c2a785510aaa 0xc30a8001101e 0x2d7429a803680db 0x20344078803024a) (w 0x541b681e51c22 0x1b42e787f70002 0x205c30a8e9d00ce 0x1fdc00185db0096)) (q (w 0x204401a803b0ff6 0x40c29c811c806b 0xb4c4c6403783ca 0x7944018057024a) (w 0x154400a836d0fee 0xee000880f0aaa 0x146c1b681e50f2d 0x20444068035101e))) (q (q (w 0xd63fb80150002 0x22cc415885909e1 0x40c0b286d30da2 0x440787fb1c62) (w 0x3b72025c7f7002a 0x157448e8d671506 0x213c41a836d0ab6 0xdbc36c873d0da2)) (q (w 0x15e36988b30206 0x204c34385ff15c9 0x205c1bc868b076e 0xc36888c100ae) (w 0x200c2a78035101a 0x203c3fd81031c9a 0xdb43fb80011c62 0x1acc0cd4067802a))))))) (q (q (q (q (q (q (w 0x15743af853b133e 0x223203fc36d0ab6 0x1a2c1d783b7014e 0x39c04b807f102e) (w 0x7f426b83051dd6 0x5943fa811f00a6 0xc0338c2f02be 0x200c2a78035101a)) (q (w 0x203c3fd81031c9a 0xdb43fb80011c62 0x3a741d84067802a 0x4947cb88170a8e) (w 0x4001880f1006 0x21600a80350fee 0xf1c60182890e0d 0x24e1d98b928117))) (q (q (w 0x34144718c03126d 0x111c0498d650502 0x1a9c21f844912be 0x3f408d812316d2) (w 0x1fdc0b28163132a 0x21401a81f306da 0x156c00a865b0a9e 0x24e000880f0aba)) (q (w 0x19b45568d670115 0x20d4427873d123a 0x24c36986d10db2 0x4407865b0aba) (w 0x2232045c01506da 0xb634583b7005a 0x37e44f08d6f1ac9 0x14c7228e0b09ae)))) (q (q (q (w 0x21401688170116 0x7cc2a780030fee 0x5ea049c03500ce 0x22cc41a80fd09ea) (w 0x308c38e887f055a 0x4945eb838d18a6 0x25632d836d0616 0xc4d7895f00f9)) (q (w 0xa346b3870680fb 0x213c39e836f1806 0x1b6445986ad1bee 0x5845ab86d30da2) (w 0x34bc590409b86da 0x1f440140af9466 0x189c407855b012a 0x19c0c8854f0002))) (q (q (w 0x1fdc04981e10fea 0x2f1204ac003002a 0x2e626b81f30d16 0x1fd405c8095102d) (w 0xc3fb809303c2 0x19c2a78035002a 0x40c02b816480cf 0x5440787fb1c62)) (q (w 0x2034033806b0002 0x393c16440938fee 0x26d46c18a32812b 0x3ce404840bb8776) (w 0x10d405f80b7088e 0x2ec17f899b18de 0x153c07c854712be 0x7843fa84d703e6))))) (q (q (q (q (w 0xd403580930116 0x203403380951006 0x1fdc0018627002a 0x111a05dc001101e) (w 0x6a401281831766 0x35dc010809118de 0x266c05180bf148a 0x28cc711802185fe)) (q (w 0x200c05d809b0236 0x7843fa84d7012a 0x157404981f30116 0x40018627101e) (w 0x2034035854f006a 0xeec03383490fee 0x39543fd4025802a 0x2034033806b002a))) (q (q (w 0x367c04240678fee 0x19c016c02d0172 0xc3fb8025102e 0x962a78035002a) (w 0x370c40b828112fd 0x12c1238d1b07ea 0x215c40c86511026 0x22cc415884f10b2)) (q (w 0x200c08d86d30da2 0x40c7268e4102ca 0x189c40787fb1c62 0x1fdc000880d0006) (w 0x9400a836d006a 0x1b4c4598e068097 0x2d2033c36d02ca 0x2c6406880d508ea)))) (q (q (q (w 0x1cd439d884f0d86 0xe3c3828b3105ae 0x21632d8ad70712 0x1fd403e8c4d1b2d) (w 0xa044da8097010a 0x1a9c36085470e0a 0x3e408280fd1db2 0x2b5c1c7838900ce)) (q (w 0x20341dd80031c52 0xd402581f306da 0x943bf88030cb6 0x440780150fee) (w 0x35bc5cc8e0a80fb 0x7cc05740858286 0x2f8c4d78b988117 0xc14042808b1b2e))) (q (q (w 0x1f40f087f509ae 0xc407877f1006 0x9400a87f70002 0x1f601a804b03e6) (w 0x205c016c5730059 0x5400187f700fa 0x337a025c04b006a 0x2b5c62b82190712)) (q (w 0x40c72480fb1c52 0x1fdc40687fb1c62 0x203c025802506da 0x1f600a865b0002) (w 0x3f435383711a09 0x2b5c1c78067020a 0x22e32d836d1c52 0xdb436988b30241)))))) (q (q (q (q (q (w 0x135c0f980208123 0x7cc7118ddd0043 0x24604881608127 0x24407c85470351) (w 0x27458f827f0302 0x46c0a48d6f0042 0x7843fa84d70126 0x200c03e81f30116)) (q (w 0x2034001880f0efe 0x9401a87f70002 0x541dd804b0692 0x393465688028043) (w 0x203c3fd8e310206 0x541b687f70002 0xc01088170d16 0xb43fb404b806a))) (q (q (w 0x205c01a80150006 0x3472010c04b0042 0x1a9c6828e210fc6 0x38c408180fb15ae) (w 0x16c012836d0ff6 0x1fdc406802100c2 0x5432d8001101e 0x12e2b38a32805b)) (q (w 0xb479a8df9010a 0x4407877f1006 0x1ac0298025002a 0x8472284d7101a) (w 0xb600180350fee 0x13841db8d0d1e8d 0x3904401811b03fa 0x1fec71881031c9a)))) (q (q (q (w 0x541b68001101e 0x1fdc0108e45004a 0xd4001802d102e 0x2f8c6ca8bc4804b) (w 0x205c34580250412 0x1ac26b8305005a 0xd401080531c8a 0x8600187f7101a)) (q (w 0x1a8421f809900fd 0x15742ad805d16d2 0x48c081805702ca 0x2fc7a34025823e) (w 0x1fd40fe80db0162 0x2fc47a283ed004a 0x14c2688dcb0a26 0x155c408805702ca))) (q (q (w 0x1fec08180030042 0x203c3fb80151c62 0x91c6e140258002 0x23542298664805b) (w 0x204c02f821b04de 0x59401285d90bbe 0x156c2ae865b00ae 0x10740018001101e)) (q (w 0x541b58e310042 0x963fb87fb0206 0x2e0c06684510969 0x1acc3ca8737119a) (w 0x14e401b899f0d5a 0x40c1b585510aaa 0x39542ef8932806b 0x540018bab1e8e))))) (q (q (q (q (w 0x1a1201bc7f70042 0xa7414b826b065e 0xebc2ef82f916ea 0x144c42040578d16) (w 0x14c02b80650fea 0x203c7268803006e 0x541b580210002 0xc34587f70206)) (q (w 0x205c01a8811006f 0x203c3fd8e31004a 0x5400186270002 0x153c010841d0fee) (w 0xd61b68de4804b 0x155c40884d11e59 0x84012854f101e 0xd202bc0010006))) (q (q (w 0x2bf201ac10b0a6a 0x1a843c085350e22 0x228472f405b80ba 0x16c3fa81ef146a) (w 0x57c08d8123023e 0x200c4d7803502ca 0x7941b6854f1c9a 0x3a7425d85550aa2)) (q (w 0x15c40b87f7002a 0x84000880f004a 0x1edc593405b8006 0xf1c3948c6b059e) (w 0x42c460873d0a6a 0x7941b686d10db2 0x14d425540618b5e 0x58c5b4806b887e)))) (q (q (q (w 0x31fc036881300c2 0x15440f2836d0c4e 0x15c40b8e9d0aaa 0x40128015101e) (w 0x3f408280030042 0xf1a036c7f700b6 0x1cf429a8cd11cb6 0x1b4c36c810b1166)) (q (w 0x46c440407d86da 0x86c01d807d02c6 0x7941dd806d0692 0x15c40b85550aa2) (w 0x1fdc0008015101e 0x1546c8806a8077 0x1cdc29a8d4e80ab 0xb1c6c883c7087e))) (q (q (w 0x31fc21a80590436 0xec02980550fea 0x155474e84bb00b6 0x1fdc40781e50aa2) (w 0xc010802506da 0x15c40b80150002 0x1662a38baa8077 0x15c40b803b1022)) (q (w 0x84001854f004a 0x14e43888afe804b 0x40c00a836b004a 0x252a01dc7f70ff6) (w 0x2cdc2ff82c70bbe 0x1f8c58c89d114d2 0x1ad442786d90e6e 0x381c38787171166))))))))) (q (q (q (q (q (q (q (w 0x205c32d8dd7071e 0x8401d881109a2 0x390408f81230006 0xdac0128e310206) (w 0x440780150ff6 0x15cc01b40578fee 0x5471887fb00ae 0x38b201bc03b1022)) (q (w 0xc1451a403b9056 0x3474641405789aa 0x1e543f18b191552 0x1c3c38b86b5109e) (w 0xe3c1c4883d1c0e 0x189c40b88950cb6 0x79472081231c22 0x4407836d004a))) (q (q (w 0x16e00187f7002a 0x2c140b284a10069 0xd61b681e51c22 0x1e646958ddf078d) (w 0x1b6c45988350e7a 0x7941b686d30db2 0x1cd46358bdc80d7 0x194432b8f09107a)) (q (w 0x47c708831b06de 0x794720812300d6 0x3342ca406b86da 0x1c5c45987950e6e) (w 0x189c035881280db 0xd40368d2b00ba 0xdc02d8e9d18fe 0xdb4000880f03ca)))) (q (q (q (w 0xc01087f7004a 0x91c5f94035802a 0x46c7268803006a 0x940f28e4100b6) (w 0x4407801506da 0xd2444040358fee 0x200c08d805b006a 0x203c0f28e4d1c82)) (q (w 0x943fb83bb0002 0x3dfa01ac01506da 0xb5c39b8f911166 0x1a8435387011662) (w 0x12a02dc36d00ba 0x1fd42688c7f1bf2 0x1c041408ddc8097 0x12c1a4805f0d42))) (q (q (w 0x48c033805300b6 0xeec72088430236 0x440780030042 0x200c01a8811006e) (w 0x375c1c4838f1f32 0x54012836d0fee 0x214025405b902e 0x982025c7f508f6)) (q (w 0x7cc711805d9c2e 0x200c02583490fea 0x440788170efe 0x943fb805b03c2) (w 0x8401b80351022 0x12e00a83bb0006 0x200c025814900b9 0xd440880370efe))))) (q (q (q (q (w 0x94000880f0042 0x12e00a87f7102e 0x8400184d11ed9 0x12c01a8811006e) (w 0x36446c38c60806b 0x3d541ff882b0f32 0x58c41386d10db6 0x1a9c39a8b308097)) (q (w 0x74123803f12ee 0x3d7c40181e51026 0x268c2508054803b 0x189c00e8c6b0096) (w 0xdb470880fd020a 0x203c40b865b107a 0x9400a81e50002 0xc2ef87f7006a))) (q (q (w 0x2c2c598401d8042 0x48c5b486a7087e 0x41402b87f5003a 0x196c41e8e1101fa) (w 0xc010802503ca 0x200c01b836d135e 0x203c00a88171ebe 0x763fb80350002)) (q (w 0x22a43538f551bc5 0xe2400e83711a0a 0x2254708883d071e 0x540f2836d0cb6) (w 0xd407e8105004a 0x440788170fee 0x7cc6cb88ea803b 0x7440884d1113a)))) (q (q (q (w 0x3e401b80210006 0x2cd4409401d806a 0x12844d183f307fa 0x324c1238802807f) (w 0xfcc01e88130baa 0x209c6c886d100c2 0xfc02a843f02c6 0x4143138b5d0a6a)) (q (w 0x94708867501fa 0xdb4000880f03ca 0x8463f85df002a 0x743fb80351d3a) (w 0x3201ec003006e 0x10340168247027e 0x35fc038402d8bbe 0x165454c878c807f))) (q (q (w 0x112421f8c6b0942 0x1bac0168813007e 0x2da44018ed9135e 0xf408d81250246) (w 0x384407e810518fe 0x440781e5004a 0x541b680030042 0xdc3fb80351d3a)) (q (w 0x25ec4a2402d803a 0xb1c21a403d9d52 0xc2c77487d500a6 0x37746c189b4807f) (w 0x200c4d78a3505fe 0x12ec07c81ef007e 0xd2400e80371d3a 0x86c513852f0776)))))) (q (q (q (q (q (w 0xc0108035005a 0xdb4000880f004a 0x963fb801503ca 0xf4774811b112d) (w 0x86c01287f500ca 0x741dd802d0692 0x794000880f06da 0x23d200ac0150fee)) (q (w 0x96459882b1092 0x204444e8d9500b1 0xd407c801d002a 0xe0018021006e) (w 0x217c0ba81151ae5 0x8cc4ba401583ee 0x20dc147401d8616 0x27ba010c53911ae))) (q (q (w 0x4e4a0801305d2 0x155c34980210ff6 0x440786750043 0xb640a880d0b0a) (w 0x1a242ff85e91625 0x2034256881307f2 0x4407854f102a 0x1ee4140870c806b)) (q (w 0xab44d8861304fe 0x1f043158afb0bfe 0x362c3fa87df0492 0x205425685e917b6) (w 0x440785550a9e 0x3d9a01bc8170b76 0x9fa01ec2e90486 0x60401e802305ea)))) (q (q (q (w 0x1a2201ec3ab0376 0x21c09881cf107e 0xfe001808100ea 0x35cc01e89ef1949) (w 0x354c01b816b0ff6 0xfc00a84e309ce 0x7dc2a7880d006a 0x21c401688170756)) (q (w 0x35ca01ac8090006 0x2bec06587f50cf6 0x14e43fd811302d6 0x109c2c780530a5e) (w 0x20ac3ab87c10f1a 0xfe453881d30eee 0x12b400188131d5e 0x44078815101a))) (q (q (w 0x20ac5a2866e806f 0xa3c3c7878d106a 0x2ac4ef84468097 0x35cc65281a913de) (w 0x20201ec1f7007a 0x15e0b58055935a 0x44c0fb8e9d007a 0x14bc29c87fb0006)) (q (w 0x203440a80370096 0xb440b8001101e 0xc4388809006a 0xc28b8014805b) (w 0x20240168035811a 0x23c2016c00310e2 0x38b46a58479137e 0x6543ca8a7109ee))))) (q (q (q (q (w 0x1f5c3f0882b109e 0x155c406853911ae 0xde000880f102e 0x208466985f31809) (w 0x1de441a87ef0cda 0x203c2ab8a710ee6 0xa201ec65b0002 0x176c176827113de)) (q (w 0x14c429a803d1026 0x200c6b988170a5e 0x1fec089816b0272 0x189c18188ab006e) (w 0x1eca014c00303ee 0x19bc3eb882b14e2 0x5ac6b9800f0052 0x203c2ab81f7101a))) (q (q (w 0x44c40b865b0002 0xc0c45580370ff6 0x26b2014c0030c4e 0x44c01480810262) (w 0xc0c45580370ff6 0x9a014c6270006 0x218c00a40278606 0xa2025c08d007b)) (q (w 0xc438802d006a 0x214c16a40299012 0x30c006402d937a 0x9fc0d880ad0152) (w 0x22840e78d5313de 0x7dc14f815d02d2 0x3c0402cc1130756 0x1763be881480b7)))) (q (q (q (w 0x200a02fc3c913cd 0x35441fc8061803a 0xc000880f1026 0x19e02e802880cb) (w 0x1fea035c1391919 0x155c67088631a26 0xc000880f102e 0x155c78e881680db)) (q (w 0x1c3c47a40718a9e 0x272429a8a8680eb 0x361c27b847911e2 0xe4403a882b032a) (w 0xc2c32d86af0726 0x1f4662881680fb 0x3bbc40980710c4e 0xc19e88030616))) (q (q (w 0x1fe000880f101a 0x204c1fc89c300c1 0x203c2ab8071102e 0x1f2030c0030002) (w 0x4e440180858d62 0xdc3fd811302d6 0x203c4068003102e 0x7745ae408b8002)) (q (w 0xc1c3fd87f50a72 0x24634688ab1e2a 0xc0fb86270116 0x4407807f00c2) (w 0xc1c1cd408b901a 0x24c68487f48127 0x743bb88030eae 0x203400183f914e2))))))) (q (q (q (q (q (q (w 0x2dca00ec001101e 0x204c049c3f913ee 0x12bc5808023049a 0x8ac02387f50302) (w 0xe8c4d78331009a 0x44c04288030272 0xc40b80370ff6 0x18404580530c4e)) (q (w 0x2034000880f00fe 0x745648812806f 0x18401b868d1156 0x7603f880d0006) (w 0x261438e88b3194d 0x204c001833d1006 0x200c16387a6806f 0xc01b89c31156))) (q (q (w 0x1a1c2ff80711026 0x205c346854f0756 0x11e000880f0aae 0xeac5738d7f1549) (w 0x16ec03e881700c3 0x203c19e80371006 0x7431380030002 0x35cc0364037808e)) (q (w 0xf404480830fea 0xdc048841d0006 0x740018001101e 0x2cfc006401d808e) (w 0x546b180831ae6 0x74033403783ee 0x5aa00ec8090052 0x2040b540299e86)))) (q (q (q (w 0x16140108816807b 0x86000880f102a 0x14e43fd811300ad 0x217a023c00303ee) (w 0x153c01f816b09ce 0xeac0fb801d0236 0xc438880d0042 0x34d42c7403f9012)) (q (w 0x203440a84ad007e 0x46c0018871008e 0x1fd201fc01d1012 0x163c257831b0576) (w 0x1f8c3f086b50f2a 0x205c2ab865b0cde 0xc2c01f83031156 0x7dc000880f101a))) (q (q (w 0x46c0018871008e 0x8201fc809003a 0xa202bc0031a5a 0x33843fa8029810e) (w 0x8c40b87fb0aae 0x90402b83031156 0x200c1d18331048a 0x46c40481f7007e)) (q (w 0x20340018871003a 0xa01fc001101e 0xc438803f006a 0xf445c440359012) (w 0x17401a403f85f6 0xfe46858b7280af 0x19e202ec4af00d2 0x329c3db870f109e))))) (q (q (q (q (w 0x2172033c3f50e52 0x17cc210405f80be 0x1d5c3f186630cda 0x1c5435a884f1226) (w 0x200c0338ca70e1e 0x203c2ab8627101a 0x19e40b865b0002 0x155c1858d0b00e9)) (q (w 0x14c429a806680db 0x200c406881700da 0x44078003067a 0x19bc74487e280eb) (w 0x205c32d807500fb 0x1d6001833d1006 0x7dc53783a913dd 0x14e43fd811305e2))) (q (q (w 0x230c409407f8a5e 0x4407807109de 0x19743548e5880e3 0x17243378ab30b1e) (w 0x29843eb86f30f1a 0x204c1fc82331a16 0xeac03f80710e9e 0x200c094812700ea)) (q (w 0x203c4068003067a 0x7401a80570002 0xf3403c40719012 0x5b4008842f1026) (w 0x1fec737811305e2 0x200c297853910c6 0x107400181f7067a 0xcf4401865b00fa)))) (q (q (q (w 0x3a7422340118006 0x14e443187fb1f36 0x29846534075883a 0x13b415986a280f3) (w 0x1e438787a90be6 0x329c4ce8dc50b5e 0x1d403088130466 0x46c00888171742)) (q (w 0x4407833d1006 0x202403880570006 0x19a008c035003a 0x14d4298806d0646) (w 0x4407880d102e 0x18640b865b00fa 0x204c0e5854f00b9 0x2c0456487f506ae))) (q (q (w 0x22ac1d58a07060e 0xc0fb80610d1a 0x4407880d0236 0x204c257809280c3) (w 0x134115824d0fea 0x26bc17883310046 0x44c0b580530746 0x14bc29c87fb0406)) (q (w 0x18440188170aae 0x4440680571012 0xc00e811b006a 0x1b12011c001101e) (w 0x149c3d88281069e 0x23c43078d3109ba 0x128c198822b13ee 0x352c65f8f21070a)))))) (q (q (q (q (w 0x213c3ca88211632 0x8c33787d70fc2 0x46c40b85570cb6 0x189c000880f101a) (w 0x4402b80611006 0x34b4404801d006a 0xc02b80611006 0xd400e811b1012)) (q (w 0x218c01b401d8022 0x44404841d0006 0x19a40d14011803a 0x1e3401d8ba4803b) (w 0x228c00e8cc11072 0xe141ec82c713f6 0xd941ba86af0d26 0x155c008835d0cb6))) (q (q (w 0x161419e880303ee 0x2024000880f102e 0x21c44068815095a 0xc9469b40238006) (w 0x23e412d894f07c6 0x1c1410d86a700c6 0x1f04331812d0e0e 0x1e4c37d884f11ee)) (q (w 0x33043cc878d0f22 0x49c00384ad0aae 0x181c7c640078252 0xd941ba8669003a) (w 0x20542568023000e 0x203c40b880d0022 0xcf440188710002 0x94200ec0031012)))) (q (q (q (w 0x111c05580239ae6 0x30142378583015a 0xd60d88817070a 0xfd424d801b0845) (w 0x22a40318219063a 0x8b444986b511ee 0x23fc09387f10fd6 0x14d401a86af1042)) (q (w 0xc2c2ab852f0a62 0x26e41ba83650cb6 0xc1bb87fb0226 0x205c2c2880d06ba) (w 0x19e200dc001101e 0x1e4442788f71562 0x1a42578cbf0f1a 0x2c5a01ac5570d62))) (q (q (w 0xd40f48c651392 0x1c1c38287b90dd2 0x203435886af0726 0xd640b865b0aae) (w 0x17465f88750cf1 0x9fa01bc557095e 0x17c051806f056e 0x3c00680370fea)) (w 0x1c1c38287b90d4e 0x200c08981f70b0a 0x205c407880d067a 0x77)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,215),(1,152),(2,1563325061467900434483579108408516118848276995049920708648),(3,21103786585558928246383018059850129431),(5,1013423726082072711),(8,6510084156),(9,1153027619828244520),(10,972883634733392008),(11,11843079928893306781701),(13,628933992151348914989786652713),(14,9372026963318599852096),(15,7674638256168252850309),(16,76775644851980222841036840),(17,67102393526067036201099396),(18,126045754128816173308256278),(19,9408924951215477039144),(20,55616491349509745184653352),(22,549501282315247657),(25,16106659881),(26,190083634951049674956997250871226856267733132636258326),(27,4081209255046498677424228012365464788976082961),(29,31583364870697314910911469946417111515076500347131029321790927534533946847842427612577798),(30,55616491349509745386078248),(31,631416522539809027818217717905),(32,534847527736942039470343110802),(33,84122639867944),(35,7121271957253205499944),(36,10469908521),(37,7416460413524660256808),(38,55616380669045303128768657),(39,72846082535910472508899473),(40,7305658333200229924999),(42,5792966772361092210728),(44,631419243692971951793743569049),(45,631419243692908901398960382105),(46,255044968012293730547548889105),(50,631421964071222978938535223318),(53,6789226065828391362696),(57,923348435066822791),(59,7969898764533436194951),(67,84122371432488),(70,110511187370024),(71,7379346223155702169641),(86,66498520984134821384265876),(99,6287858957366981611589452087746582),(109,8302025743848535851153),(112,596757224602989684084859527208),(113,17114341472),(117,1365185175439756402694),(119,15827698258648691277843),(121,7010483406423381401742),(128,572007734573457449),(149,21103462059576117614963155579089338392),(153,1148541612991111321),(155,828746454008995975),(158,1022608294705032899583736995880),(165,72845824331028636885983372),(188,1148544913472348350),(203,1040432129505411112),(219,7674638251220450508936),(224,67404551139949553256620172),(262,72845455346594921403482248),(273,95118829854760),(275,11074043945),(290,100616522227752),(295,127006345191559),(296,67102393526067036201074820),(298,105565532897321),(304,100615851131012),(306,128105521225768),(309,8560081975006121230376),(327,12987016787982040137801),(328,8117414155484079988869),(335,999920074092650643),(336,15906472125),(372,106114751782952),(373,6457081081462711713832),(376,8892321541560777023636),(377,42207877481547381159018757182532493448),(378,106114751766568),(379,97318390079528),(385,132504104607784),(386,132503030603816),(392,7464206539726112154260466481709100),(415,101717107744808),(424,8892344075503443386521),(425,15975429841075898376218),(426,1085494517682479270),(428,72846082598943822647009416),(432,6490650874821122007319212233850909),(447,12886450332),(460,4648863265240792809516),(463,648580475258478633),(471,1153061707239055532),(476,8117490733720444018833),(504,8117540284860613075076),(517,534850852578089381280299008148),(539,72845750562080487002808360),(556,12986944728737325260817),(562,628946386297930151885222052014),(565,1720444883154165807),(577,72845344517507293060857896),(580,7637744768020833730696),(582,72241287652276471152017544),(597,3579082723800595562513),(604,123709689569481),(605,132505782591689),(610,2398355982997856165910),(636,15237433991083321770006),(667,12987016787980898795549),(671,1153061707440529568),(678,72846045768535756489457800),(750,128108608430120),(751,132506789158952),(753,128108541313065),(757,540383354250165637419221810291125193637892),(784,5213076978371768834200345217474693),(788,4685981937218408079380),(791,169328482033705),(816,140203907358815),(828,945896811412547764048678862926),(833,534852666298923245296348700805),(845,571992890495205405),(846,8191210140627708854419),(848,218254266122244),(849,13208332659427186671657),(851,222652312633348),(854,229254348898324),(856,31133308234815862091358230),(858,3547445),(865,3481873),(868,3252501),(869,292768064330842144),(879,3318043),(880,2629917),(882,3547421),(886,3252519),(893,3547433),(896,217707194990636),(898,222105241501740),(899,224854020571180),(911,3137847),(914,3547447),(916,222657145061452),(919,8892344072205176938656),(927,3547457),(941,1878043380710350865),(945,15237433991081509568534),(948,1878122005388558377),(951,100615582834820),(954,1823978191459598342),(960,1783478785128718412),(965,508946894429593617),(970,3514721),(974,3416421),(981,1153027620096893081),(992,3481969),(996,65287455004382687891259409),(1002,2398346973050896154656),(1004,140202632265839),(1010,1148550411231764633),(1011,61964864639088881522802824),(1017,88520953921552),(1020,68010268698597898839072796),(1022,534848433287459985336807456808),(1024,93702598165064096694992915),(1040,210015244501054),(1044,140200014716968),(1045,3383639),(1048,3383607),(1050,3416445),(1058,13023973324872827199510),(1059,689126068594417713),(1063,3383679),(1069,8302007711854148894856),(1070,12953575596),(1073,14563876936),(1076,2892061),(1078,3121473),(1079,7674552683927042113669),(1080,101715093749800),(1089,2892097),(1100,7010469897823791005838),(1102,123708817088660),(1104,9408839379524223475862),(1105,4685981961959567392816),(1108,3320765255823988736044),(1113,3416373),(1119,1013396238090027144),(1122,9445881507353825247385),(1134,7969898747490334834833),(1138,4381456084685895995358423942504484),(1139,65289410679057909577621637),(1142,176479804293180),(1143,549492484208885789),(1152,59377990385700),(1153,106115355779217),(1154,4501491996077509443661),(1155,572008835897106487),(1156,436900847009005628),(1157,4501442453731889610784),(1158,169328817659940),(1166,208915732856892),(1167,3984933619668022165536),(1168,77380144655275139320225945),(1169,29319919527907518889558048),(1171,549492485215731741),(1172,292768063995281440),(1173,2398355985747843219476),(1185,12987016787982039916561),(1196,508957339790188576),(1204,67404108418090684514402440),(1205,1013423728363749521),(1212,140203706245310),(1217,8377105639140408215795171444056137),(1218,1396172513025007638),(1225,140203706269879),(1228,990895282853224595),(1236,72845455256526777952116878),(1238,86321730322579),(1239,12282208403),(1241,29319845655362830996938769),(1242,66498004403236016451911820),(1244,986391683225854100),(1248,11806353092076122742801),(1252,33854018585804027250196524),(1261,15237506057473788264470),(1277,4685981949314176983088),(1282,9445746394416664543327),(1285,1585329197751574560),(1287,77076548127799228436258961),(1288,990910675546087557),(1291,77380144655277889710121120),(1296,104466222637213),(1299,3579091739246187544608),(1303,1040432681274491015),(1312,210015244632126),(1316,936832844864520327),(1333,11437373169107428777991),(1335,9408924951217557602464),(1337,1950094376940527657),(1342,66498889973067737440952468),(1346,9445881489759759892637),(1354,1148550409084174481),(1370,9408879932265995960510),(1373,596752991185689033010936619048),(1377,8892262985418631422092),(1380,1148550411634352305),(1381,1148550411634417830),(1383,1445725307562344510),(1388,89467521238471766490513416),(1398,2941239),(1402,29319919527907518755242016),(1405,202317723467824),(1407,1585320401457127453),(1408,132504104681649),(1412,229262670831657),(1415,6493974569610130808872),(1423,8892267488468502978700),(1426,195719647043657),(1428,11437445232199360462895),(1429,51509674140275880401838574466934915076),(1431,119860794867909),(1433,63140621939875980844760169882960887812),(1443,17114603713),(1446,1000289706295338351192487231508),(1449,972878684850626695),(1452,7969822190145161560199),(1454,29319919527919613383016470),(1458,4685981958111478079561),(1459,7121298999747664085137),(1467,66497967581805463070761108),(1471,8191340761509577040022),(1472,7583834153),(1475,17114325164),(1485,9408924968811622957209),(1488,140203907473601),(1490,4685981962510329921594),(1494,19647332235249081641074710),(1495,9445746397715736567965),(1501,15975272216738207817766),(1504,7121289990348714901657),(1510,1153061706366836926),(1511,9445818456959444590745),(1513,11437553318590417354774),(1521,72845344589573134576918664),(1522,6490650874821122007319212233965600),(1523,11806353092076257116189),(1530,8302007711856162185364),(1534,175926223028256),(1539,208914457788481),(1542,62266801009150399167463567),(1544,229254348816429),(1545,131957436235919),(1547,549492487161913373),(1549,72846082459332233862955144),(1555,1950088878576943126),(1558,12986944727637813633041),(1560,9445746396616225054880),(1564,12618036865013211799574),(1568,8301904129062719357064),(1570,636374026791797746632246788232),(1583,86321931657350),(1586,3579060206902842753046),(1590,122113313990051685577596960),(1593,120959769190533),(1597,162730942472200),(1600,7969862735186661417107),(1605,8301904129062719234088),(1607,8892344074404938391697),(1610,8191286718313780134033),(1614,1540282755446136851),(1617,124826276812127629019258942),(1620,80274080784516),(1626,3578961111766444351517),(1629,8892344059559316529305),(1631,12987079838376689066064),(1632,106390158108042179981795401),(1633,7969822190145430036630),(1638,1873533182335492113),(1639,636367678234040732257176682636),(1644,8302034753246343667857),(1654,17531453724441157293981700),(1655,123708212748441),(1658,274853519207739438184538759212),(1659,67102393472019991643693188),(1664,14905478154053231190060),(1669,124825391327875845084078121),(1670,9408771827179080302737),(1671,1787976884513071108),(1673,7969862735736215904406),(1682,208914457567291),(1684,1387144422109716500),(1687,7674624745369370665000),(1692,122113314206227216806109216),(1694,65289115526649130328965268),(1697,1819489987813892140),(1698,77076548127784934516637841),(1703,229254348898340),(1707,12819292332),(1708,169329153163309),(1713,7969898769482849132679),(1715,14094753694018206924847),(1721,10268893316),(1723,123709890871453),(1724,123709689569425),(1727,17114587340),(1732,9408839372927153684625),(1733,208914457829405),(1739,15101321420),(1745,436893148682518557),(1751,1085491219885859020),(1753,9445818456959042035872),(1755,1873554075674026022),(1756,986376289861664908),(1758,7637857366808617689224),(1763,14020912674527840231453),(1764,99136086609449551411879953),(1768,110511187443849),(1776,7969822202790015082632),(1779,1000275199001013014157976666134),(1782,279803768797938281253037219872),(1785,4685765761687045406740),(1786,689131017068421252),(1787,229255422681108),(1798,1013430876934627473),(1800,436900847008841760),(1803,123708548292741),(1815,1396185707164590121),(1819,169328146358277),(1821,1873559571755409425),(1838,122113313990048935858929693),(1839,132503634845841),(1841,8560226109437798195345),(1842,8892303533760947888168),(1850,1365185175439622160390),(1858,572010485298495517),(1860,238048294395945),(1861,8191223660772439761038),(1864,508960089106292765),(1870,17114554525),(1878,1441214007528112169),(1882,169329153204244),(1883,7583637533),(1884,1153045214363582624),(1885,9445746397715736666272),(1892,292768064330792982),(1904,9408879932265995960383),(1905,1585320400316342304),(1911,31133049917338539434254358),(1912,14905261980171404451857),(1919,477902286077393001364684152972),(1920,14832746653),(1926,8117288054694178087052),(1933,57430876266165912873386128),(1941,77077212075463599038013581),(1943,508967236401659964),(1945,1333197993806274568),(1946,8892312514568165326888),(1952,1441187617638162449),(1953,10268876934),(1954,8892375597402568597640),(1955,15101305038),(1956,8191210155471317213326),(1961,7563885732483294199948),(1966,1441214007527841809),(1968,12617996332615961337863),(1978,534848132125961283850170695825),(1981,123708816695429),(1991,229262670397481),(1997,972890232944042137),(2005,436884902143827988),(2006,140754602909879),(2008,2250750497514676592658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2297815 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15e235871f1c5d 0x160c056885d04a1 0x6ac0c0803b08de 0x26e42c289990362) (w 0x1a9c00781f70226 0x21740e3400f8e0a 0x2b0c05180bf0342 0x11bc01b87f5060e)) (q (w 0x1c1c3dc800f1e02 0x46c093812900ae 0xdd43fd801b006a 0x189c32d837706ca) (w 0xcf440181f7003a 0x2024001815310e2 0x205c406801106ba 0x2022007c001101e))) (q (q (w 0x76406800f0042 0x32fc2978b77008d 0x1fec08989b91576 0x20843f7879506ee) (w 0xc0fb83d3070a 0x441ae88090606 0x203400e8557001e 0x76000880f102e)) (q (w 0x1c1eb83851089 0x205400d86931982 0x155c406801106ba 0x161400e81f7001e) (w 0x2024000880f102e 0x11bc01b40078006 0x1345e087f5015a 0x196c313899905e2)))) (q (q (q (w 0x86406811303ee 0xc1c56180a31781 0x3c0423780370fea 0x1c1c08d87b90042) (w 0x6c02b87fb006a 0x196c1bb836506ea 0x54c0fb80070c4e 0x441ae88090006)) (q (w 0x44078817101a 0x1eaa003c01d001e 0xd7440480030d26 0x1c40185850022) (w 0xc1c78d8b008037 0xe8c09c833107a6 0x6c1bb87fb0406 0xc00780071006))) (q (q (w 0x1e008835d1012 0xba417a8a2104fd 0x1c1ae83ab07a6 0x441bb87fb0406) (w 0x3e00188711012 0x16a00dc52f00b1 0x33da00ec3ab02f2 0x192010c29f0522)) (q (w 0xddc3fd8203003a 0xc007880d0022 0x762a78809000e 0x1bec12e8fb104bd) (w 0x1a416f8dc90eb2 0x846868f00806b 0x49c27780350fea 0xd742a7801d0236))))) (q (q (q (q (w 0x80c000880f101a 0x205400883770ff6 0xc19e8803001e 0x7640480070756) (w 0x6c6bf83b9073d 0x1c406835d0a5e 0x205400883770ff6 0x6e0018809001e)) (q (w 0x1e3439280c70ec5 0x204c00d828f0f32 0x1c33a880d0d62 0x203c40a801106ea) (w 0x200c1858001001e 0x740018809067a 0x342c3dd83108043 0xdd41b2801b1026))) (q (q (w 0x12b4000880f0022 0x200c40a880d001e 0x740018809067a 0x1a416f8c7a8037) (w 0xde78083b8806b 0xd43fa8d0d1a8a 0x6c14787990df6 0xeac00e80210236)) (q (w 0x1fec101800706ba 0x2034007801106ee 0x6e0018809102a 0x3c406839f1029) (w 0x35c62f8efe801f 0x2d9c74588a1008a 0x7610183ab07a6 0x746bf8581006d)))) (q (q (q (w 0x1fec003835d001e 0xc404801106ee 0x174409400f8036 0x29bc54a8ac90fea) (w 0x9c49088030cc2 0x1fec101800f0d1a 0x203c406800706ee 0xd7440480030002)) (q (w 0x2c243de40078022 0xb7c001851715f6 0xfc3f3400f8966 0xeac0fb8d451e56) (w 0x604481401b8112 0x188404e8a85034e 0x7400d81671ae6 0x454654401b83ee))) (q (q (w 0x23740e7801d821a 0x4e43880128043 0x2fc25e886f1ae5 0x26e43fa844711ba) (w 0x218c0898f9b001e 0xd742c286930026 0x7dc40a8007083a 0xddc3fd80031012)) (q (w 0x21c402540138022 0x20240018007083a 0x9c0078006804f 0x317c0e0400f902a) (w 0x294264807301be 0x1fd4044801b1afe 0xddc3fd8013001e 0xd74404800303ee)))))) (q (q (q (q (q (w 0x2612007c0070022 0x309a009c6a315da 0x19e41aa87f10456 0xc2c31380131026) (w 0x26b46e8401388de 0x111c009811b02da 0x145c0898f9b1372 0x202440b80030406)) (q (w 0x1fec007800706ba 0x1ee432d855706ee 0x205c01380570e0e 0xd941ba8001101e) (w 0x37446f040138022 0x200c19e85171902 0x1fec10180070026 0xc404801106ee))) (q (q (w 0x2e8478082f0800f 0xc101811314de 0x3c1bb87fb000e 0x1e404801106ba) (w 0xc2c1c6836d0255 0x155c003800302a6 0x3e000880f102e 0x37b4008c33f0279)) (q (w 0x77c1b585950f1a 0x1aa009c4ad0aae 0x250c3fa87f3010e 0x155c19f80110f1a) (w 0x20344078b651026 0x2b3c75640118ff6 0x2e94482401b8cb6 0x182400d83891152)))) (q (q (q (w 0x196c01688a31212 0x27ec16e84ad06da 0x204c009801105ba 0x1c001881516ca) (w 0x3c40188170aae 0x46000880f101a 0x21c072801d02d5 0xb1c3fa849903ea)) (q (w 0x1e341e184590b2a 0x205c2ab8ca30e6a 0xcfc4c14013901a 0x7d4014401b8272) (w 0x6c3c684590fea 0x4c1c28331048a 0xdac09c81971026 0x205c2ab800703be))) (q (q (w 0xcfc000880f101a 0x4e001800f1006 0x4e40f689af0079 0x200c00dc113067e) (w 0x4c3fd8003001e 0x116444189c08027 0x155c0ef8e84804f 0x1c000880f102e)) (q (w 0xb603d8df48053 0x52a01ac54d1e01 0x36e44da82ff17c6 0xbca01dc0030226) (w 0xd401d403d8766 0xd600383bb0b0a 0x9fc05b81811131 0x274051800d1aae))))) (q (q (q (q (w 0x26bc016803d006a 0x9c3fa87f30272 0x200c40b85570006 0x4407880d001e) (w 0x1c00980110b0a 0x1c1b680290ff6 0x44c6e8816c8023 0x4e420e8863135e)) (q (w 0xa43fd801383da 0x4400788030006 0x197c3ad88a8801f 0x242c16b82cf0f1e) (w 0x77c29c8da3185a 0x15542a8800706d6 0x20342578001101e 0x13146ac8d428023))) (q (q (w 0x1ca439b8d0f1166 0xc2c0ef83610f02 0x1362014c5550aa2 0x88c244802f07de) (w 0xbe17b8d2f013e 0x247a01dc0a10905 0x88c24c82a50bce 0x9fa01ecd2f013e)) (q (w 0x72c22380bd031a 0xfe0fa8c95039e 0x25c2cb88690331 0x6ec00f80dd0932) (w 0xd6c13f401f82ee 0x2e1c01f801f1b12 0x21c0fa803b007a 0xf0200fc3050a72)))) (q (q (q (w 0xe140bb81990dc2 0x2c3c0e781c9012e 0x29c241403b816e 0x6240c5827f088e) (w 0x32540e781cb017a 0x1e0201ec08703ea 0x41c350879d164a 0x3eac32681290e6e)) (q (w 0xe144938bad0782 0xec00680e9007a 0x2054182801f1ae6 0x7d41bf85391d22) (w 0xc2a780110fea 0x77c0c8800f0776 0x1c401830b06d6 0x46000880f101a))) (q (q (w 0x248c3cc83251775 0x4429c8aff16ba 0x1c401836b03be 0x204a008c001101e) (w 0xeec77784c51dc2 0x4407880d001e 0x1c18581df0b0a 0x343c00b8e5c8077)) (q (w 0x111c22487810e52 0x3d0c0b5802d0316 0x73c0e580b702ee 0x1c1b581df192a) (w 0x203c2aa85510a9e 0x46c00181f50002 0x197c10c8cec802f 0x249c49486cb0502))))))) (q (q (q (q (q (q (w 0x49c00b8385170e 0x14e44d987f50076 0xdac0ef800f0a9e 0x203c40688030616) (w 0xeec00882550002 0x3a243cc4017800e 0x200c008801715fe 0x368a008c00706d6)) (q (w 0x264a00bc4ad05ba 0xfc05084cf188a 0xedc09c81f5075e 0x18e44bc403b80f6) (w 0x27c0c780e71f5a 0x1ec01d827b05fe 0x4e40fa81cb0012 0x89c1524009876e))) (q (q (w 0x397c22380a70bee 0x340c4818b04fe 0x72c05e80b70012 0x1fd40fa8d0d039e) (w 0x20541bf85391366 0xedc0c883bb002e 0xdac00888290272 0x20340038003001e)) (q (w 0xaac16983988013 0x305c4918af50cbe 0x20a4004854f0a72 0x19d400180110646) (w 0x1c1b581df001e 0x1e345058be48013 0x2eb44ed838b0e6a 0x304c1fc81cf0236)))) (q (q (q (w 0x200c0f6830b1026 0x243fd8815101a 0x15542a8854f0006 0x1c1b68001101e) (w 0x3c3438ab50bfe 0xeec2c286990a9e 0xe40754011800e 0x1b2c4948ec91256)) (q (w 0x54c1b68011070a 0x200c18580090006 0xbac13f4011800e 0x73c6b9802f013a) (w 0x44c04381ed1e92 0x5c55a8c12802f 0x5e1dd86990d0e 0x161400780090ff6))) (q (q (w 0x12017c0070006 0xbdc58780dd0386 0xbc002cb870146 0x440f387f5010e) (w 0x3c1dd85850a9e 0x243fd800703da 0x1dd469c40118006 0x3d841b68eb5121a)) (q (w 0x1cfc35a882b193a 0x203c2ca87990f1a 0x203440a84ad0002 0x4600880071006) (w 0x440f380170fe9 0x1c00780090ff6 0xeec00280030b0a 0x79c3fa808703da))))) (q (q (q (q (w 0x3c00487fb0022 0x160018585000e 0x6a44da829312d1 0x7b4089854b006e) (w 0x146bf8581014a 0x440f387f5010e 0x1c00783bb0006 0x1fea002c0090ff6)) (q (w 0x1400180090036 0x1640a80071702 0xdb45fe8ef1078d 0x137c61c88008023) (w 0x243400c8d0f0212 0x20c441588b31d6a 0x1bb400887350e6e 0xdb43c087290d92))) (q (q (w 0x247a00bc5550aa2 0x661b685350be2 0x39d2017c0871e69 0x3ad44868c9d1ec2) (w 0x1e643c686b51056 0xbc3fa80170b2a 0x54c74e8abb0032 0x1fec406800f0006)) (q (w 0x203c1b680050012 0x1e0200bc0070002 0x14d410b82190bd6 0xc2c16d89b30faa) (w 0x662aa855106da 0x3ad448680eb1bcd 0x20c44598a6b0c5e 0xc2c63687350e6e)))) (q (q (q (w 0xe14011403786da 0x2fc539886f1352 0x3b8c22387990986 0x643fa87290892) (w 0x20342a785510aaa 0x5c01b8e9d03da 0x200c00787fb000a 0xc0a980070012)) (q (w 0x13200cc001101e 0x3c0408d80a51e1a 0x7b42378c65088e 0x3ac35640238226) (w 0x2d74513878f0252 0x8c39485351dc6 0x640138e110fea 0xc0a98e9d006e))) (q (q (w 0x5c12a836d101a 0x3c40780090ff6 0x1c1dd88030002 0xc74e802e802f) (w 0x1400487fb001e 0x1c00b81e70fea 0x397c5618f008033 0x3cac02688a1053e)) (q (w 0x27401a40238226 0x1fd40e9800300f6 0x1fec002800703ce 0x2947a9402f8012) (w 0x34011817f1afe 0x44c09b802f1ae6 0x243fd800f0006 0x79c3fa81d3000a)))))) (q (q (q (q (q (w 0xeec00c8255002e 0x1fec00d8017800e 0x34a00cc0030012 0x1cec0e786c30166) (w 0xb6c01389c10a9e 0xd200dc069095e 0x1fd4507802d014a 0xedc09c89af0036)) (q (w 0xdb4406800303da 0x243fd8005002e 0x660038019001e 0x294524802f04c1) (w 0x3c1db8a0f099e 0x1400487fb002e 0x1c00c81e70fea 0x14dc01440058006))) (q (q (w 0x1f5439e82210f2a 0x261b5830b078e 0xa439481071699 0x15542a8836b0616) (w 0x2cac2ee8812802f 0x85407f801984d6 0x243418d8e370456 0x1c9435a8bbb17ce)) (q (w 0x5c29b87990e7e 0x203c00482c705b2 0x234401830b0002 0x1c1b58003000a) (w 0xb1c10a80188013 0x356471b822b193a 0x20ac5f383c7121a 0x1cfc39286b51776)))) (q (q (q (w 0x440787990f1a 0xc002808d0616 0x2457f800706d6 0x2640a80071006) (w 0xe143438bcd0919 0x46c6b98ec907da 0x102c34c8d7f088e 0x44c7cd81ed1d3a)) (q (w 0x161404680090ff6 0x200c003800f0776 0x2e0400180050a2e 0x249a004c815000e) (w 0x1ca44548d430cbe 0x350c68784c4802f 0x1cdc4598c111c6e 0x12ac3c087290022))) (q (q (w 0x154429c836b0616 0x3d0c7ba40118aaa 0x7c0fa80e11ae6 0x203c1dd80110fea) (w 0x1c1b580011006 0x145c7328d7f011a 0x1400485df0006 0x3fc0be4011801e)) (q (w 0x1ad4372831b0332 0x26436f8d8b0fc6 0xc2c00b8d430be2 0x5e1c5853906d6) (w 0x6660882d71999 0x5e29c830b002e 0x6dc731802b1ae5 0x7d418284d50042))))) (q (q (q (q (w 0x2ca4409401b8fea 0x1a9c4188acb0e0a 0x8ac10f82210cbe 0x249c09381290e6a) (w 0x13145f386cb1252 0x200c1858001101e 0x2400387fb06d6 0x13e200fc00f000a)) (q (w 0x8843eb83f31a1e 0x12ec477866f086e 0x203c28e865d09ba 0x145c401830b0002) (w 0x1c1b580050006 0x3fc59540218a72 0x1ad435688131c6e 0x1e643c78ab50e4a))) (q (q (w 0x8400b84a10b26 0x3c1dd85850e02 0xdac1858001101e 0xe2c1c285390012) (w 0x640038803070e 0x14e400388030616 0x4400f83850036 0x39942ef8d7f06fe)) (q (w 0x3c00383bb011a 0x2400180050a2e 0x3d0c0ba40118ff6 0x2240fa801796a6) (w 0x95465a82db0fea 0x1c1dd87fb0022 0xc28b88030616 0x177c21c4011800a)))) (q (q (q (w 0x20c47383ed04aa 0x3a7420584bb1ae6 0xeec008811303da 0x1428b800f000e) (w 0x1a0a004c0090006 0x102c2238d7307da 0x1fec0898f9b1d3a 0x74c0f381df0fea)) (q (w 0xeec00185170012 0x26002800f000e 0xdb41e3886d1665 0x3c41480088023) (w 0x1c5c0800f8006 0x740724019902a 0x6e09c81f502da 0x1fd4163808909aa))) (q (q (w 0x353c39b8f41078e 0x1fec0ef836b0a72 0x86c00380030a2e 0x2400c8005001e) (w 0x2400280030026 0x1ff47a1816e800b 0x322c28a82111ae6 0xc40488711022)) (q (w 0x14540014007800a 0x2812004c0051022 0x64c3fa89071af2 0x3ae434d862903b6) (w 0xe343fd81f9102a 0xc00288110a2a 0x3e40b83bb0d2a 0x4200cc803000e)))))))) (q (q (q (q (q (q (q (w 0xe144958959020e 0x11bc5e681db05c2 0x35e4223852f0fea 0x3ae475d85a7118a) (w 0x7e41b588150616 0x440785150ae6 0x4600180051022 0x18d43538d251a01)) (q (w 0x1ad43de80ef0fc6 0x3ad46fb80310e2e 0x3cba00fc0f91e86 0x3dd41ef81bd0fb2) (w 0x14b40bb801f09d2 0xeec2d284991af2 0x87c28a857303f2 0xc2c2f489010442))) (q (q (w 0xe1c5958cf4803f 0x3ad41df862d01fe 0x1c9435a87c1058e 0x1f8c3ef80e50e7e) (w 0x1674603846f017e 0x21c00f852f1e8e 0x24043fa821f0442 0x205418585e90f16)) (q (w 0x203400181f906d6 0x1c3fd8011101e 0x204400c88030002 0x37dc39b4011800a) (w 0x1fd42058f5d01f2 0x7e46398cd91ae6 0x20442f485190776 0x7e40a8003000a)))) (q (q (q (w 0xfb46de82650871 0x5d47ae8d730fea 0x1f8c7a1873f0816 0x3d1c2ce8c070016) (w 0x14fc2f4801f0a5e 0x23428c8573102a 0xeec3fd81f90022 0x1400c8811000e)) (q (w 0x30c459740118006 0x22fa00cceb90b5a 0x1a5400c401f9ae6 0x81400383bb0043) (w 0x4467785470a2a 0x8e00180051022 0x35e41b687c90fe9 0x205474e85730b4a))) (q (q (w 0x151c28a880d040a 0xc08980051022 0x8e00880070046 0x20440018e17003d) (w 0x44011808d000a 0x747ba40118006 0x145418280871836 0x3ae46d7401d83f2)) (q (w 0x14543458b9b1b66 0x3d1c2d2401f83f2 0x306c00e81c5017e 0x1fd426b8305010e) (w 0x7c40b869b03b6 0x1c1dd880303f2 0x1440885150022 0x36bc2d240078006))))) (q (q (q (q (w 0x3dec0158d971b72 0x33bc2a382050a2a 0x15445f401d8226 0x14408801d1ae6) (w 0x1c3fd80030226 0x10c6f040078022 0x145419f81f917ea 0xc0028811000e)) (q (w 0x2054008ceb7000f 0x641e78a7c803b 0x14542a38cef0226 0x30c0e440238422) (w 0x8c3fd4027833a 0x144088003003a 0x145468980488047 0x144088003000e))) (q (q (w 0x330a011c8150046 0x95400782050a2a 0x204400180231012 0x3e4018007000a) (w 0x3c0038b4704a9 0x38a011c0051022 0x38ec3fa4029800a 0x43475a802d1166)) (q (w 0x7e442d816f01f2 0x144088515102a 0x8c01488090006 0x330a007c803001e) (w 0x8c00787fb040a 0x1440880030a2a 0xac6678014801f 0x151c6778baf1422)))) (q (q (q (w 0x4546cb80110ff6 0xc10885151ef6 0xc6b980051022 0x2022007c00f102a) (w 0x3e003800f0066 0x1a443978d97179d 0x204428a82110023 0xa00ac003000a)) (q (w 0x8e002881103f2 0x3e47a188471be5 0xdac011817302de 0x1fec00a880904aa) (w 0x204428a8803000e 0x16b2014c003000a 0x5bc12a869107e2 0x22fc2a381131422))) (q (q (w 0x14540038029040a 0xa600180051022 0x1c7445988351b8d 0x1fec00a880917a6) (w 0x1a4400c402b8616 0x33bc2a382050a2a 0x2f4c7c7871c8033 0xac00c880906da)) (q (w 0xc2c00380290236 0x204428a800f1006 0x204200cc003000a 0x205c0018005003e) (w 0x317a007c00f0032 0x2e040034019804e 0x2d64508800c804f 0x145419e8c811882)))))) (q (q (q (q (q (w 0x360898547040a 0x151c10285150041 0x2044007800d19de 0x743fd8003000a) (w 0x20240138814801b 0x2044001800d0266 0x42006c00f000a 0x2044011800d0012)) (q (w 0x1cda008c003000a 0x864048f411f1e 0x1fec00483770022 0x13a008c7f5000e) (w 0x36da013c33d060e 0xb4028822b0ed2 0x4407810d1e86 0xa6001880d000e))) (q (q (w 0x119407b81891cbd 0x119c2f1802d163e 0x105401484e902da 0x1c0008e0d01b6) (w 0xddc00884d70012 0x20444098023001a 0x8e3fd8003000a 0x213c24b85ff1481)) (q (w 0x2fc3eb841b070a 0x2474005857112d6 0x4e4011852f1e8e 0x1fec40b800106ee) (w 0x3c006801109ae 0x2e00180051022 0x28443b78a2f011d 0x1c108833d1bc2)))) (q (q (q (w 0x144088003001e 0x1bcc08d80248023 0xb1c79988e50dea 0x1244150821b0c8e) (w 0x1cbc7a3854f0b32 0x1c000880f179e 0xcf40068691142e 0x20440018211001e)) (q (w 0xddc0048011000a 0x203400387f500d2 0x2400387f50042 0x14c56c400186ee) (w 0xe141278f4302da 0x3e3c37a87e90cfa 0x196c2d2854f0436 0x3426b83770272))) (q (q (w 0x240038817001e 0x1fec0058001041e 0x2600180051022 0x5dc6b383531391) (w 0x1cfc4278a410502 0x1f5c1c28d570392 0x15c44b580bf0fc6 0x14bc7a3891d08de)) (q (w 0x9c40481390012 0xddc32d8001041e 0xc40b800b0b76 0x189c00780051022) (w 0x1bd2000c7fb001a 0xa004cc7b0ed2 0x144088001003e 0xdb40044001801a))))) (q (q (q (q (w 0x203403485150a8e 0x32ec404800705b6 0x14408800d0002 0x22fa004c003001e) (w 0x3c09c89af005a 0x1440880030002 0x1fea000c0090fea 0x3cc0204009803a)) (q (w 0xcf41d18d3d181a 0x3e4694400b8272 0xf1c39b889d1166 0xf2c5bf400d83b6) (w 0x44462f8d731ac6 0x5d41e781aa801f 0x12e46e88183001e 0x14642d385a5053e))) (q (q (w 0x35cc00c400f840a 0x151c00740118222 0xc00288110002 0x317c6b9840a801f) (w 0x3c12a807711ce 0x8140008519000e 0x3e00180051022 0xc00085191f35)) (q (w 0x3c6cb80051022 0x2400980051022 0x1a6a004c0030002 0x54404400f83b6) (w 0x243fd87f5001e 0x23b47a0400f902e 0xd442d288090a5e 0x32009c4d10a32)))) (q (q (q (w 0x15c4005880905b6 0x3c40180131b2e 0x1c0fc83770cb6 0x204400180010a32) (w 0x243fa8817000a 0xe1434e400b8ff6 0x1cfc0b683bf1ba2 0x4440187e30272)) (q (w 0xb6c1b68101123a 0x1fe4404852f1aee 0x134428c800706a2 0x1440882050322) (w 0x365a006c0030002 0x205c28c800d1f36 0x14408800b0fea 0x2e00180090002))) (q (q (w 0x323c10684691b2d 0x224269851906a2 0x3412a8016801b 0x40448519000e) (w 0x2044005820f0012 0x3d1a003c003000a 0x1c004813906b2 0x204400580010112)) (q (w 0x6a006c003000a 0x16b406d8f450c7e 0x134c28c8007001a 0x83c00480010112) (w 0xc00288110016 0xc00080090fca 0x51022 0x0))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h64 h79 h106 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u26 := (R (R (R Z4047 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have good : Claims4 f s2297815 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4050,(R u1 Z5 1),(R u1 Z5 1)⟩,Z814,(R Z1787 u33 33),Z2811⟩,⟨Z181,Z1076,Z1983,(R (R Z3258 u123 123) u125 125)⟩,⟨Z470,Z1225,(R (R Z2220 u105 105) u123 123),Z3521⟩,⟨(R u79 Z647 79),(R (R Z1551 u90 90) u126 126),(R u79 Z2428 79),Z3742⟩⟩,⟨⟨(R u65 Z63 65),(R u50 (R u26 Z903 26) 50),(R (R Z1839 u44 44) u52 52),Z2850⟩,⟨Z286,(R u85 Z1111 85),Z2020,Z3321⟩,⟨Z520,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u37 Z2281 37),Z3577⟩,⟨Z706,Z1584,Z2480,Z3780⟩⟩,⟨⟨(R u65 Z117 65),Z967,(R u101 Z1889 101),Z2906⟩,⟨(R u79 Z343 79),(R u85 Z1170 85),Z2046,Z3384⟩,⟨Z548,Z1437,Z2359,Z3620⟩,⟨(R u79 Z765 79),(R (R Z1629 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3829⟩⟩,⟨⟨Z156,Z1020,(R u101 Z1934 101),(R u57 Z3117 57)⟩,⟨Z402,Z1202,(R u57 Z2083 57),Z3452⟩,⟨(R (R Z589 u28 28) u44 44),Z1503,(R Z2408 u15 15),Z3666⟩,⟨Z794,(R u50 Z1724 50),(R (R Z2695 u114 114) u124 124),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4076 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z818,Z1799,Z2815⟩,⟨Z185,(R u21 Z1080 21),(R u101 Z1988 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z481 u42 42),Z1231,(R u106 Z2251 106),Z3545⟩,⟨(R u79 Z656 79),Z1557,Z2439,Z3755⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z934 u81 81) u90 90) u114 114),(R (R Z1844 u44 44) u52 52),Z2863⟩,⟨Z290,(R u21 Z1130 21),Z2025,Z3327⟩,⟨Z532,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),Z3596⟩,⟨Z719,Z1588,Z2485,Z3786⟩⟩,⟨⟨(R u65 Z127 65),Z972,Z1905,Z2910⟩,⟨Z353,Z1187,Z2050,Z3415⟩,⟨(R u79 Z555 79),(R (R Z1446 u90 90) u124 124),Z2370,Z3641⟩,⟨(R u79 Z772 79),Z1633,Z2626,Z3835⟩⟩,⟨⟨Z160,Z1037,(R u101 Z1940 101),(R u62 Z3178 62)⟩,⟨Z406,Z1213,(R u106 (R Z2165 u105 105) 106),Z3473⟩,⟨Z601,(R u26 Z1511 26),Z2413,Z3677⟩,⟨(R Z798 u15 15),(R u106 Z1749 106),(R u62 (R u50 Z2764 50) 62),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4138 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z822,Z1810,(R Z2830 u53 53)⟩,⟨Z191,(R u21 Z1086 21),(R u101 Z1998 101),Z3310⟩,⟨Z496,(R u57 Z1248 57),Z2258,Z3564⟩,⟨Z671,Z1566,(R (R Z2458 u44 44) u64 64),Z3760⟩⟩,⟨⟨Z88,Z944,Z1865,(R Z2883 u64 64)⟩,⟨(R Z298 u69 69),(R u21 Z1142 21),Z2030,Z3335⟩,⟨(R u79 Z539 79),(R Z1388 u89 89),(R u62 Z2332 62),Z3612⟩,⟨Z723,(R u79 Z1595 79),(R u50 Z2560 50),Z3820⟩⟩,⟨⟨Z139,(R Z985 u81 81),(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨Z374,Z1191,Z2054,Z3432⟩,⟨Z562,(R u21 Z1462 21),Z2383,Z3652⟩,⟨(R u79 Z776 79),Z1650,(R Z2643 u113 113),Z3861⟩⟩,⟨⟨Z173,Z1041,(R u37 Z1959 37),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u65 Z434 65),Z1217,(R (R Z2191 u44 44) u59 59),Z3506⟩,⟨Z615,(R u62 Z1515 62),(R u79 Z2417 79),Z3716⟩,⟨(R u79 Z806 79),(R (R Z1761 u97 97) u114 114),(R u62 (R u50 Z2770 50) 62),Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u26 Z897 26),(R Z1814 u97 97),Z2839⟩,⟨Z262,(R u85 Z1107 85),Z2011,(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z506 u90 90),(R (R (R u26 Z1310 26) u28 28) u58 58),Z2267,Z3570⟩,⟨Z695,(R Z1579 u15 15),Z2463,Z3764⟩⟩,⟨⟨(R u1 Z102 1),Z956,Z1870,Z2893⟩,⟨Z332,(R u85 Z1159 85),Z2042,Z3351⟩,⟨(R u79 Z544 79),(R (R Z1393 u89 89) u123 123),(R u62 Z2345 62),Z3616⟩,⟨(R u79 Z757 79),(R u79 Z1599 79),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3825⟩⟩,⟨⟨Z149,(R (R Z1011 u28 28) u52 52),(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z383,Z1197,Z2058,Z3437⟩,⟨Z576,(R u85 Z1487 85),Z2390,Z3660⟩,⟨Z790,Z1656,Z2679,Z3874⟩⟩,⟨⟨Z177,(R u85 Z1060 85),(R u37 Z1970 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z459,Z1221,(R Z2196 u59 59),Z3512⟩,⟨(R (R Z639 u5 5) u15 15),Z1529,(R u79 Z2424 79),Z3722⟩,⟨(R u79 Z810 79),Z1773,(R (R (R Z2801 u114 114) u117 117) u126 126),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4062 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,Z815,(R Z1788 u33 33),Z2812⟩,⟨Z182,(R u21 Z1077 21),(R u101 Z1985 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u26 Z471 26),Z1226,(R Z2221 u123 123),Z3522⟩,⟨(R u79 Z648 79),(R (R Z1552 u90 90) u126 126),Z2429,Z3746⟩⟩,⟨⟨(R u65 Z64 65),Z921,(R Z1840 u44 44),(R Z2855 u117 117)⟩,⟨Z287,(R u85 Z1112 85),Z2022,Z3322⟩,⟨Z521,Z1341,(R u37 Z2284 37),Z3578⟩,⟨Z707,(R u79 Z1585 79),Z2482,Z3782⟩⟩,⟨⟨(R u65 Z118 65),Z969,(R u101 Z1891 101),Z2907⟩,⟨(R u79 Z344 79),(R u85 Z1171 85),Z2047,Z3395⟩,⟨(R u79 Z550 79),(R (R Z1442 u90 90) u124 124),(R u106 Z2362 106),Z3632⟩,⟨(R u79 Z767 79),(R Z1630 u64 64),(R (R Z2616 u52 52) u59 59),Z3830⟩⟩,⟨⟨Z157,Z1024,(R u101 Z1935 101),(R u57 Z3118 57)⟩,⟨Z403,Z1203,(R u122 (R u106 Z2155 106) 122),Z3456⟩,⟨(R (R Z590 u28 28) u44 44),(R u62 Z1504 62),Z2409,Z3668⟩,⟨Z795,Z1725,(R (R Z2697 u114 114) u124 124),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,Z1800,Z2823⟩,⟨Z186,(R u21 Z1081 21),(R u101 Z1995 101),Z3298⟩,⟨Z486,(R u57 (R u26 Z1239 26) 57),(R u106 Z2253 106),Z3546⟩,⟨(R u79 Z657 79),Z1558,Z2444,Z3756⟩⟩,⟨⟨(R u65 Z68 65),Z936,Z1848,(R (R Z2880 u52 52) u64 64)⟩,⟨Z291,(R u21 Z1131 21),Z2026,Z3328⟩,⟨(R Z533 u15 15),(R (R Z1365 u28 28) u59 59),(R u101 Z2317 101),Z3608⟩,⟨Z720,(R u79 Z1589 79),Z2486,Z3787⟩⟩,⟨⟨(R u65 Z128 65),Z979,(R u37 Z1906 37),Z2911⟩,⟨Z370,Z1188,Z2051,Z3424⟩,⟨(R u79 Z556 79),(R u21 Z1449 21),(R u106 Z2373 106),Z3644⟩,⟨(R u79 Z773 79),Z1639,Z2639,Z3839⟩⟩,⟨⟨Z161,Z1038,(R u101 Z1941 101),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨(R u1 Z408 1),Z1214,Z2170,Z3500⟩,⟨Z612,(R u26 Z1512 26),Z2414,Z3680⟩,⟨(R Z801 u15 15),Z1751,(R u50 Z2765 50),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4151 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z823,Z1811,(R Z2832 u53 53)⟩,⟨Z192,(R u85 Z1104 85),(R u101 Z1999 101),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u106 Z498 106),(R u57 Z1251 57),(R u106 Z2260 106),Z3566⟩,⟨Z684,Z1571,(R Z2459 u64 64),Z3761⟩⟩,⟨⟨(R u1 Z90 1),Z945,Z1866,(R (R Z2884 u52 52) u64 64)⟩,⟨Z300,(R u21 Z1143 21),Z2031,Z3337⟩,⟨Z541,(R (R Z1389 u89 89) u123 123),(R u62 Z2339 62),Z3613⟩,⟨(R u79 Z751 79),(R u79 Z1596 79),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3821⟩⟩,⟨⟨Z141,(R Z988 u81 81),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨Z378,Z1193,Z2055,Z3433⟩,⟨Z565,Z1470,Z2385,Z3653⟩,⟨Z777,Z1653,(R (R Z2644 u113 113) u123 123),Z3866⟩⟩,⟨⟨Z174,(R u21 Z1044 21),(R u37 Z1960 37),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u65 Z437 65),Z1218,(R (R Z2193 u44 44) u59 59),Z3508⟩,⟨Z616,(R u62 Z1516 62),(R u79 Z2418 79),Z3718⟩,⟨(R u79 Z807 79),Z1765,(R u62 (R u50 Z2771 50) 62),Z3896⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u50 (R u26 Z898 26) 50),(R Z1815 u97 97),Z2840⟩,⟨(R Z270 u5 5),(R u85 Z1108 85),Z2016,Z3317⟩,⟨Z512,(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z2274 u124 124),Z3572⟩,⟨Z697,Z1580,Z2467,Z3775⟩⟩,⟨⟨(R u1 Z103 1),(R Z957 u17 17),(R u37 Z1873 37),Z2894⟩,⟨Z333,(R u85 Z1166 85),Z2043,Z3353⟩,⟨(R u79 Z545 79),Z1425,(R u62 Z2349 62),Z3617⟩,⟨(R u79 Z761 79),Z1606,Z2594,Z3826⟩⟩,⟨⟨Z150,(R (R Z1013 u28 28) u52 52),Z1931,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z389,Z1199,Z2060,Z3439⟩,⟨(R Z586 u28 28),(R (R Z1496 u89 89) u125 125),Z2394,Z3661⟩,⟨Z791,Z1657,Z2680,Z3875⟩⟩,⟨⟨Z178,(R u85 Z1062 85),(R u37 Z1971 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z460,Z1222,(R (R Z2217 u105 105) u123 123),Z3515⟩,⟨(R (R Z640 u5 5) u15 15),Z1540,Z2425,Z3724⟩,⟨(R u79 Z811 79),Z1774,(R (R Z2802 u114 114) u117 117),(R (R Z3958 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4064,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z816,Z1796,Z2813⟩,⟨Z183,(R u21 Z1078 21),(R u101 Z1986 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u26 Z473 26),Z1227,(R (R Z2222 u105 105) u123 123),Z3524⟩,⟨Z651,Z1553,Z2435,Z3749⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z931 u81 81) u90 90) u114 114),(R (R Z1842 u44 44) u52 52),(R Z2858 u117 117)⟩,⟨Z288,Z1128,Z2023,Z3323⟩,⟨Z522,Z1358,(R u37 Z2287 37),Z3579⟩,⟨Z715,Z1586,Z2483,Z3783⟩⟩,⟨⟨(R u65 Z125 65),Z970,(R u101 Z1895 101),Z2908⟩,⟨(R u79 Z346 79),Z1180,Z2048,Z3408⟩,⟨(R u79 Z551 79),(R (R Z1443 u90 90) u124 124),(R u106 Z2366 106),Z3635⟩,⟨(R u79 Z768 79),(R (R Z1631 u28 28) u64 64),(R (R Z2618 u52 52) u59 59),Z3832⟩⟩,⟨⟨Z158,Z1033,(R u101 Z1937 101),(R u57 Z3124 57)⟩,⟨Z404,Z1205,(R u106 Z2158 106),Z3458⟩,⟨(R (R Z591 u28 28) u44 44),(R u62 (R u26 Z1507 26) 62),Z2411,Z3670⟩,⟨Z796,(R u50 Z1728 50),(R (R Z2699 u114 114) u124 124),Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4111 u60 60) u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z820,Z1801,Z2824⟩,⟨Z187,(R u21 Z1083 21),(R u101 Z1996 101),Z3299⟩,⟨(R u106 Z489 106),(R u57 (R u26 Z1242 26) 57),Z2254,Z3551⟩,⟨(R u79 Z660 79),Z1560,Z2450,Z3758⟩⟩,⟨⟨(R u65 Z69 65),Z941,Z1857,(R (R Z2881 u52 52) u64 64)⟩,⟨Z293,(R u21 Z1133 21),Z2028,Z3331⟩,⟨(R Z534 u15 15),(R (R Z1366 u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3610⟩,⟨Z721,(R u79 Z1591 79),Z2487,Z3789⟩⟩,⟨⟨(R u65 Z129 65),Z980,(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨Z371,Z1189,Z2052,Z3427⟩,⟨(R u79 Z557 79),(R u21 Z1452 21),(R Z2379 u126 126),Z3645⟩,⟨(R u79 Z774 79),Z1643,(R (R Z2641 u113 113) u123 123),Z3841⟩⟩,⟨⟨Z164,Z1039,Z1957,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R u1 Z417 1),Z1215,Z2185,Z3501⟩,⟨Z613,(R u62 (R u26 Z1513 26) 62),(R u79 Z2415 79),Z3689⟩,⟨(R u79 Z804 79),(R u106 Z1753 106),(R u62 Z2767 62),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4162 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,(R Z1812 u97 97),Z2837⟩,⟨Z193,(R u85 Z1105 85),(R u101 Z2000 101),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u106 Z500 106),(R u26 Z1293 26),(R u106 Z2262 106),Z3568⟩,⟨Z692,(R Z1574 u15 15),(R (R Z2460 u44 44) u64 64),Z3762⟩⟩,⟨⟨(R u1 Z91 1),Z946,Z1868,(R (R Z2885 u52 52) u64 64)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1144 21),Z2034,Z3339⟩,⟨Z542,(R (R Z1390 u89 89) u123 123),(R u62 Z2343 62),Z3614⟩,⟨(R u79 Z754 79),Z1597,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3823⟩⟩,⟨⟨Z146,Z989,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨Z379,Z1195,Z2056,Z3434⟩,⟨Z566,(R u85 Z1475 85),Z2387,Z3654⟩,⟨Z788,Z1654,(R Z2645 u123 123),Z3868⟩⟩,⟨⟨Z175,(R u21 Z1050 21),(R u37 Z1961 37),Z3211⟩,⟨(R u65 Z443 65),Z1219,(R (R Z2194 u44 44) u59 59),Z3509⟩,⟨Z617,(R u62 (R u26 Z1518 26) 62),Z2420,Z3719⟩,⟨(R u79 Z808 79),Z1770,(R u62 Z2773 62),(R (R Z3915 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u26 Z900 26),Z1818,Z2841⟩,⟨Z284,(R u85 Z1109 85),Z2017,Z3318⟩,⟨Z515,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2276,Z3574⟩,⟨Z704,(R u79 Z1582 79),Z2475,Z3776⟩⟩,⟨⟨(R u1 Z104 1),(R Z959 u17 17),(R u37 Z1875 37),Z2896⟩,⟨(R u79 Z334 79),(R u85 Z1167 85),Z2044,Z3375⟩,⟨Z546,Z1426,(R Z2351 u42 42),Z3618⟩,⟨(R u79 Z762 79),Z1614,Z2607,Z3827⟩⟩,⟨⟨Z152,(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z400,Z1200,(R u57 Z2076 57),Z3443⟩,⟨(R Z587 u44 44),Z1500,Z2399,Z3663⟩,⟨Z792,Z1658,Z2683,Z3876⟩⟩,⟨⟨Z179,(R u85 Z1066 85),(R u37 Z1972 37),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u26 Z462 26),Z1223,(R Z2218 u105 105),Z3517⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1548 u90 90) u126 126),(R u79 Z2426 79),Z3733⟩,⟨(R u79 Z812 79),Z1782,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z817,Z1797,Z2814⟩,⟨Z184,(R u21 Z1079 21),(R u101 Z1987 101),(R Z3261 u125 125)⟩,⟨(R u26 Z476 26),Z1228,(R u106 Z2250 106),Z3525⟩,⟨Z654,Z1554,Z2437,Z3752⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z933 u81 81) u90 90) u114 114),(R (R Z1843 u44 44) u52 52),Z2859⟩,⟨Z289,Z1129,Z2024,Z3325⟩,⟨Z528,(R (R Z1363 u28 28) u59 59),Z2299,Z3591⟩,⟨Z718,(R u79 Z1587 79),Z2484,Z3784⟩⟩,⟨⟨(R u65 Z126 65),Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2909⟩,⟨(R Z349 u69 69),Z1182,Z2049,Z3412⟩,⟨Z554,(R (R Z1444 u90 90) u124 124),(R u106 Z2368 106),Z3639⟩,⟨(R u79 Z771 79),(R (R Z1632 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3833⟩⟩,⟨⟨Z159,Z1036,(R u101 Z1938 101),(R u62 Z3167 62)⟩,⟨Z405,Z1206,(R u122 (R u106 Z2159 106) 122),Z3472⟩,⟨Z594,(R u62 Z1510 62),(R u79 Z2412 79),Z3672⟩,⟨Z797,(R (R Z1734 u33 33) u42 42),Z2753,Z3881⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4130 u60 60) u124 124),Z35,Z35⟩,Z821,Z1808,(R Z2829 u53 53)⟩,⟨Z190,(R u21 Z1085 21),(R u101 Z1997 101),Z3300⟩,⟨(R u106 Z492 106),(R u57 (R u26 Z1245 26) 57),Z2256,Z3563⟩,⟨(R Z669 u69 69),Z1562,(R (R Z2456 u44 44) u64 64),Z3759⟩⟩,⟨⟨Z87,Z943,Z1860,(R Z2882 u52 52)⟩,⟨(R Z296 u69 69),(R u21 Z1140 21),Z2029,Z3333⟩,⟨(R Z538 u15 15),Z1372,Z2329,Z3611⟩,⟨Z722,Z1592,(R u57 (R u50 Z2490 50) 57),Z3792⟩⟩,⟨⟨(R u65 Z130 65),Z982,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨Z372,Z1190,Z2053,Z3430⟩,⟨Z558,(R u21 Z1461 21),Z2382,Z3649⟩,⟨(R u79 Z775 79),Z1645,(R (R Z2642 u113 113) u123 123),Z3854⟩⟩,⟨⟨Z172,Z1040,Z1958,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z429,Z1216,Z2188,Z3505⟩,⟨Z614,Z1514,Z2416,Z3694⟩,⟨(R u79 Z805 79),(R u106 Z1756 106),(R u62 Z2768 62),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4166 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z894 26),(R Z1813 u97 97),Z2838⟩,⟨Z247,(R u85 Z1106 85),Z2009,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u106 Z503 106),(R u26 Z1305 26),(R u106 Z2264 106),Z3569⟩,⟨Z694,(R Z1577 u15 15),(R (R Z2461 u44 44) u64 64),Z3763⟩⟩,⟨⟨(R u1 Z92 1),Z954,Z1869,Z2890⟩,⟨(R u79 Z331 79),(R u85 Z1156 85),Z2035,Z3341⟩,⟨(R u79 Z543 79),(R (R Z1391 u89 89) u123 123),Z2344,Z3615⟩,⟨(R u79 Z755 79),(R u79 Z1598 79),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3824⟩⟩,⟨⟨Z148,Z990,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨Z382,Z1196,Z2057,Z3436⟩,⟨Z567,(R u85 Z1481 85),Z2388,Z3656⟩,⟨Z789,Z1655,(R (R Z2646 u113 113) u123 123),Z3873⟩⟩,⟨⟨Z176,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),Z3231⟩,⟨(R (R Z455 u89 89) u105 105),Z1220,(R (R Z2195 u44 44) u59 59),Z3510⟩,⟨Z618,(R u62 (R u26 Z1519 26) 62),(R u79 Z2421 79),Z3721⟩,⟨(R u79 Z809 79),Z1771,Z2795,(R (R Z3937 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u50 (R u26 Z901 26) 50),Z1822,Z2849⟩,⟨Z285,(R u85 Z1110 85),Z2019,Z3319⟩,⟨Z516,(R (R u26 Z1313 26) u58 58),(R u37 Z2278 37),Z3575⟩,⟨Z705,Z1583,Z2478,Z3778⟩⟩,⟨⟨(R u65 Z116 65),(R Z962 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2903⟩,⟨(R u79 Z335 79),(R u85 Z1169 85),Z2045,Z3378⟩,⟨Z547,Z1428,(R u106 Z2356 106),Z3619⟩,⟨(R u79 Z764 79),(R (R Z1628 u28 28) u64 64),Z2613,Z3828⟩⟩,⟨⟨Z155,(R (R Z1015 u28 28) u52 52),(R u101 Z1933 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z401,Z1201,(R u57 Z2080 57),Z3447⟩,⟨(R (R Z588 u28 28) u44 44),(R u26 Z1501 26),(R Z2406 u15 15),Z3665⟩,⟨Z793,Z1712,Z2692,Z3877⟩⟩,⟨⟨Z180,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u26 Z465 26),Z1224,(R (R Z2219 u105 105) u123 123),Z3519⟩,⟨(R u79 Z645 79),(R (R Z1549 u90 90) u126 126),(R u79 Z2427 79),Z3739⟩,⟨(R u79 Z813 79),Z1785,Z2806,(R (R Z4031 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
