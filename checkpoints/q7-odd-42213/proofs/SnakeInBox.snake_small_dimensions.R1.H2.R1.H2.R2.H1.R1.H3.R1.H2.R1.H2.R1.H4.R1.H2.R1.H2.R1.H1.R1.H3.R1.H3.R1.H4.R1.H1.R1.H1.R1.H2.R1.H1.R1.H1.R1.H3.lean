import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 138551351017536) (lf 125906229436549) (lf 125906229436549)) (lf 35738356260913) (lf 108203214782563847118798886)) (node (node (lf 92368641532038) (lf 3457381) (lf 92368641532038) (lf 92368641532038)) (node (lf 7315234829) (lf 16107044971) (lf 7315234829) (lf 7315234829)) (lf 1679437) (lf 68726792429613)) (node (node (lf 5838921751) (lf 86871887822876) (lf 5838921751) (lf 5838921751)) (lf 12550856883) (lf 14832787653) (lf 8121131109)) (node (node (lf 105014032031895) (lf 16107044899) (lf 105014032031895) (lf 105014032031895)) (lf 1548349) (lf 9298167940976811278492) (lf 17114800369))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 16107044931) (lf 127005338443943) (lf 127005338443943)) (lf 680003) (lf 66527500755045)) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (lf 3154436111) (lf 14832738445) (lf 69826572574799)) (node (node (lf 2214780937) (lf 131951865233436) (lf 2214780937) (lf 2214780937)) (lf 103915996881045) (lf 118211594469526) (lf 1693419988264583272)) (node (node (lf 35736342749201) (lf 125355600674856) (lf 35736342749201) (lf 35736342749201)) (lf 95507501207548606221221916) (lf 123710025162959) (lf 1144052859925168320))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331913224) (lf 16912449608) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56629748359175) (lf 66528037642281)) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 14966972615) (lf 62129856946281)) (node (node (lf 120407194820755) (lf 126454441230366) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 106113677893777) (lf 126455917625396) (lf 106113677893777) (lf 106113677893777)) (lf 1564735) (lf 53332690051153) (lf 3293453))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 1433773) (lf 136354475212896) (lf 1433773) (lf 1433773)) (lf 5436416009) (lf 1925227)) (node (node (lf 1946329093) (lf 10939924496) (lf 1946329093) (lf 1946329093)) (lf 106114751766697) (lf 123709085573265) (lf 974899)) (node (node (lf 8117288054694580748428) (lf 1597475) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 864792845495992488) (lf 12839492374438441861148) (lf 14093884496544902529118)) (node (node (lf 29139809902597) (lf 15772074038) (lf 29139809902597) (lf 29139809902597)) (lf 96111964126363120197550110) (lf 59930430971941) (lf 3490079)))) (node (node (node (node (lf 548871) (lf 3227955) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (lf 1441187619047702560) (lf 128108608643271)) (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906250925) (lf 16912449643) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 132507057627309)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 14765670596) (lf 7852564533)) (node (node (lf 8191075032088930599054) (lf 16912449571) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570860085) (lf 69825498701903) (lf 17114603713))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (lf 1728707) (lf 62129454243913)) (node (node (lf 113811198713999) (lf 3424627) (lf 113811198713999) (lf 113811198713999)) (lf 7449468943) (lf 5436465223) (lf 110620845065368920025317422)) (node (node (lf 270345) (lf 10603487262) (lf 270345) (lf 270345)) (lf 846776247694688404) (lf 794711) (lf 8523849851)) (node (node (lf 6509830173) (lf 131952670539816) (lf 6509830173) (lf 6509830173)) (lf 103916399665309) (lf 123710025097375) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 126458199326806) (lf 128104984289447) (lf 128104984289447)) (lf 127008023109831) (lf 136904835916005)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 14966972559) (lf 13577312605488242360368)) (node (node (lf 981886983952621714) (lf 136350046027806) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552431766) (lf 16846151899) (lf 14020088513050675347516)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (lf 35738356211759) (lf 15101321437) (lf 3293463))) (node (node (node (lf 1122313) (lf 3293533) (lf 1122313) (lf 1122313)) (node (lf 1532079) (lf 15301697636) (lf 1532079) (lf 1532079)) (lf 745539) (lf 1007723)) (node (node (lf 10537312403) (lf 9664225296) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497287824) (lf 132505178579089) (lf 811091)) (node (node (lf 1302559) (lf 1335368) (lf 1302559) (lf 1302559)) (lf 4094124083) (lf 123709890977949) (lf 14093884494345342271550)) (node (node (lf 55528894275589) (lf 139650191573046) (lf 55528894275589) (lf 55528894275589)) (lf 106115691372703) (lf 107598678058756990325784612) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 15301640259) (lf 56628540153895) (lf 56628540153895)) (lf 12953575601) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 3309933) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906349229) (lf 136355548954736) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 118208171532423) (lf 13087506460) (lf 118208171532423) (lf 118208171532423)) (lf 11363716799950764785684) (lf 14765555860) (lf 8121147447)) (node (node (lf 8191210140077751713934) (lf 98967321215016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 68723839311925) (lf 69825364418639) (lf 16980517089))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 14362001480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 11953832472922519257092) (lf 57731273269289)) (node (node (lf 927837190414786694) (lf 3408249) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 7449731143) (lf 132507192058031)) (node (node (lf 32437673631771) (lf 100066161770526) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579116744491030) (lf 8120967241) (lf 8523833403)) (node (node (lf 6509830161) (lf 100067638165556) (lf 6509830161) (lf 6509830161)) (lf 106115557073053) (lf 140202699612319) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 136353804124246) (lf 128104447385737) (lf 128104447385737)) (lf 963883583311200390) (lf 136904835915945)) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 62128917192783) (lf 16175145137)) (node (node (lf 51131384569883) (lf 11275624488) (lf 51131384569883) (lf 51131384569883)) (lf 136901614297269) (lf 9224371956933029675162) (lf 16980599021)) (node (node (lf 811043) (lf 12214362166) (lf 811043) (lf 811043)) (lf 69823350956079) (lf 15101304993) (lf 3473689))) (node (node (node (lf 4899020805) (lf 3342687) (lf 4899020805) (lf 4899020805)) (node (lf 1053944579064430754) (lf 138553766936676) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1794253) (lf 2056427)) (node (node (lf 12147990677) (lf 123154966773776) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 1728595) (lf 2056419)) (node (node (lf 52231030431771) (lf 15033720928) (lf 52231030431771) (lf 52231030431771)) (lf 12685107355) (lf 15101305037) (lf 17114587327)) (node (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 1062977070778040516) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 876611) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7121298999747529801888) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 3375473) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 1957999)) (node (node (lf 963857191810515078) (lf 125354795368476) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716973740181) (lf 103367511432038389123694614) (lf 7986798679)) (node (node (lf 53328528793629) (lf 13087604776) (lf 53328528793629) (lf 53328528793629)) (lf 33538661785629) (lf 105785658228184424664121374) (lf 16712081601))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 876616) (lf 22542605918217) (lf 22542605918217)) (lf 1026932878448541828) (lf 66527500738633)) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 14027448519) (lf 140203773255855)) (node (node (lf 87421711769747) (lf 10603790366) (lf 87421711769747) (lf 87421711769747)) (lf 11437512784544503480342) (lf 1549304248956272712) (lf 16980598971)) (node (node (lf 106113677910173) (lf 12080185396) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 140202699514015) (lf 3457285))) (node (node (node (lf 11208302727) (lf 3227987) (lf 11208302727) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436416071) (lf 136905372803241)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 62127843385361) (lf 958563)) (node (node (lf 88521223348365) (lf 12215148598) (lf 88521223348365) (lf 88521223348365)) (lf 106115288703145) (lf 68725987057741) (lf 16980484317)) (node (node (lf 1859747) (lf 123157516910646) (lf 1859747) (lf 1859747)) (lf 69823216705567) (lf 106993846205060452603936802) (lf 3293467))) (node (node (node (lf 4899282953) (lf 3342691) (lf 4899282953) (lf 4899282953)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 1925327) (lf 62129722662957)) (node (node (lf 3691175955) (lf 131951059927056) (lf 3691175955) (lf 3691175955)) (lf 92484965266054652776169490) (lf 1794259) (lf 1859763)) (node (node (lf 86441664369572614550765582) (lf 15436374118) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16845889723) (lf 139103322218653) (lf 1148555359906676926)) (node (node (lf 125905424130181) (lf 12885778496) (lf 125905424130181) (lf 125905424130181)) (lf 140200551768223) (lf 1062977070777794724) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 139650862661696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260897) (lf 108203214755541699262988326)) (node (node (lf 92368641532036) (lf 3539301) (lf 92368641532036) (lf 92368641532036)) (node (lf 11879686309) (lf 16108052592) (lf 11879686309) (lf 11879686309)) (lf 5436448837) (lf 110016382146554406048989228)) (node (node (lf 47832446984211) (lf 10469269532) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 14832787605) (lf 8121131061)) (node (node (lf 122606218076311) (lf 16107462768) (lf 122606218076311) (lf 122606218076311)) (lf 35738222026805) (lf 1826911) (lf 17114800353))) (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (node (lf 100616656707719) (lf 16107724912) (lf 100616656707719) (lf 100616656707719)) (lf 811075) (lf 57731273498697)) (node (node (lf 113809185431687) (lf 3539313) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 15906480269) (lf 69826572574767)) (node (node (lf 270359) (lf 136349911810076) (lf 270359) (lf 270359)) (lf 846777897163571364) (lf 122060220711062) (lf 16712016057)) (node (node (lf 53330676293663) (lf 126455112319016) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 140202833862871) (lf 1144050660901912768))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 17046683720) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 62129453998121)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 16040714439) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 10604077086) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530086) (lf 14832853203) (lf 2072701)) (node (node (lf 123705863938193) (lf 12080472116) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244535) (lf 6510338129) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3227993) (lf 11208417415) (lf 11208417415)) (node (lf 1532077) (lf 138553498501216) (lf 1532077) (lf 1532077)) (lf 99135754491495030974873608) (lf 893035)) (node (node (lf 3557007381) (lf 92368640737296) (lf 3557007381) (lf 3557007381)) (lf 97318390276241) (lf 132505178595473) (lf 1007715)) (node (node (lf 8117414157133615939732) (lf 1335363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120780468) (lf 12839492374438441746460) (lf 14093884496544902529086)) (node (node (lf 55528894308389) (lf 131953610063926) (lf 55528894308389) (lf 55528894308389)) (lf 96114251522628260181950494) (lf 59930162274341) (lf 3522847)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 14362894422) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047604256) (lf 131407277777095)) (node (node (lf 112709673787525) (lf 3457383) (lf 112709673787525) (lf 112709673787525)) (node (lf 12684992677) (lf 16913358972) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (lf 29140480991253) (lf 14765670548) (lf 8523817079)) (node (node (lf 8191210140627843104918) (lf 16912769148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 69825498701855) (lf 16980582641))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427527) (lf 16913031292) (lf 127005338427527) (lf 127005338427527)) (lf 1859779) (lf 62129454243881)) (node (node (lf 96217938911367) (lf 3539315) (lf 96217938911367) (lf 96217938911367)) (lf 91277957943850287122137102) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 1261025489326342152) (lf 10940039198) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 846777897163456660) (lf 8120885321) (lf 8389615707)) (node (node (lf 35736342732817) (lf 136350717116456) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021045) (lf 140202833862815) (lf 3252619))) (node (node (node (lf 1105927) (lf 3539273) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 14362173526) (lf 101716168335497) (lf 101716168335497)) (lf 118211393151111) (lf 128108608659625)) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 16040714383) (lf 13577312604388730732592)) (node (node (lf 1286173) (lf 138549069316126) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 14967070875) (lf 14020088513050675216444)) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (lf 35738356211743) (lf 15101321425) (lf 3375385))) (node (node (node (lf 2751537159) (lf 3211615) (lf 2751537159) (lf 2751537159)) (node (lf 1925295) (lf 15772450916) (lf 1925295) (lf 1925295)) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 12147925139) (lf 13087408144) (lf 12147925139) (lf 12147925139)) (lf 8855301943827363070096) (lf 132506252353681) (lf 811059)) (node (node (lf 52229017165847) (lf 14362001443) (lf 52229017165847) (lf 52229017165847)) (lf 4228341787) (lf 16980353243) (lf 17114816751)) (node (node (lf 88253503491431971867082756) (lf 12885450816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117047) (lf 107598678076773038304034852) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 56627600613383) (lf 15302418532) (lf 56627600613383) (lf 56627600613383)) (lf 12953575585) (lf 1071984270166999238)) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 138554572243056) (lf 15906218125) (lf 15906218125)) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 118209782210711) (lf 10469572636) (lf 118209782210711) (lf 118209782210711)) (lf 11363716796102272647188) (lf 1761367) (lf 8523800679)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 35738221912093) (lf 69825364418591) (lf 16980517057))) (node (node (node (lf 78582687194285503361908741) (lf 3522881) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 8486285992611741450374) (lf 15033172040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369609413) (lf 66528037642341)) (node (node (lf 927837191354310790) (lf 3424633) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 5302181903) (lf 140203773452495)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 11437512784544503578662) (lf 794697) (lf 8255135803)) (node (node (lf 6510092321) (lf 105565196386356) (lf 6510092321) (lf 6510092321)) (lf 139101174472877) (lf 140202699579599) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 128105521225897) (lf 138552827412566) (lf 128105521225897) (lf 128105521225897)) (lf 1035941177349128326) (lf 136905372803301)) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736280084) (lf 12080021539) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719529) (lf 1810525) (lf 16980599005)) (node (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (lf 69823350956063) (lf 1013431976714698912) (lf 3490073))) (node (node (node (lf 2751602697) (lf 3473761) (lf 2751602697) (lf 2751602697)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (lf 1925325) (lf 1941613)) (node (node (lf 12147925125) (lf 125353990062096) (lf 12147925125) (lf 12147925125)) (lf 3557187603) (lf 6107586579) (lf 2056403)) (node (node (lf 86440483642843358226989070) (lf 15301640227) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 16845873339) (lf 16980386013) (lf 140204578824415)) (node (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (lf 105015642808479) (lf 1062977070778040484) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1925187) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1597507) (lf 1071983720075411622)) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 4228259887) (lf 139654889193596) (lf 4228259887) (lf 4228259887)) (lf 15906480325) (lf 69826572574823)) (node (node (lf 963870385950048390) (lf 126454307012636) (lf 963870385950048390) (lf 963870385950048390)) (lf 99517816152213) (lf 122609976533143) (lf 7986798647)) (node (node (lf 2214846481) (lf 11274879016) (lf 2214846481) (lf 2214846481)) (lf 68723570810925) (lf 123710025195735) (lf 16711950529))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 1925192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1630279) (lf 66527500738601)) (node (node (lf 7674638247921714299016) (lf 3187075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 14966989007) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 117658348077086) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730988573316399126) (lf 1794139) (lf 17114816731)) (node (node (lf 123705863954589) (lf 117659824472116) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401697948) (lf 9371954918371161194702) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 15033262176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899528713) (lf 1080992019110461608)) (node (node (lf 1946329107) (lf 85771570872336) (lf 1946329107) (lf 1946329107)) (lf 106114751783081) (lf 62128917192721) (lf 958515)) (node (node (lf 121508719763613) (lf 12885426211) (lf 121508719763613) (lf 121508719763613)) (lf 136902151184565) (lf 68725987057693) (lf 16980353213)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 15504023779) (lf 3490077))) (node (node (node (lf 92918464454791) (lf 3375461) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 1794243) (lf 68727060930637)) (node (node (lf 3691241495) (lf 136349106503696) (lf 3691241495) (lf 3691241495)) (lf 12282405043) (lf 1728659) (lf 1728691)) (node (node (lf 105014166282391) (lf 1925155) (lf 105014166282391) (lf 105014166282391)) (lf 12550824091) (lf 16980353229) (lf 17114833145)) (node (node (lf 99517413499013) (lf 15772155968) (lf 99517413499013) (lf 99517413499013)) (lf 9371810785588751548590) (lf 1892455) (lf 3195179))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 589891) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238779502624) (lf 108203214782563847118569510)) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12685025453) (lf 16643981419) (lf 12685025453) (lf 12685025453)) (lf 6241787981) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 14161584277) (lf 8389566565)) (node (node (lf 105014031999119) (lf 16643981347) (lf 105014031999119) (lf 105014031999119)) (lf 35738222026781) (lf 69825498701915) (lf 17114800321))) (node (node (node (lf 1409359877) (lf 3211583) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 16643981379) (lf 127005875314855) (lf 127005875314855)) (lf 1614019) (lf 57731273498665)) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 188425) (lf 138548935098396) (lf 188425) (lf 188425)) (lf 846777897163571348) (lf 999917328870719638) (lf 16712007864)) (node (node (lf 2214830097) (lf 11275165736) (lf 2214830097) (lf 2214830097)) (lf 106115557187741) (lf 123710025162911) (lf 1135043461647171776))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 123159664394326) (lf 128104447402149) (lf 128104447402149)) (lf 56630687883271) (lf 66527500509225)) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 13893165199) (lf 13577312605488510992464)) (node (node (lf 981886983952629915) (lf 15771877406) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552530070) (lf 16846135515) (lf 68726792364093)) (node (node (lf 123708011454621) (lf 15772057652) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 6510321697) (lf 3293455))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 1925293) (lf 139653010145376) (lf 1925293) (lf 1925293)) (lf 745549) (lf 909419)) (node (node (lf 3556941829) (lf 100065222246416) (lf 3556941829) (lf 3556941829)) (lf 132503030800529) (lf 132506252353741) (lf 1007699)) (node (node (lf 8117414157133615939724) (lf 1597603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1116998273120780456) (lf 15101305051) (lf 14093884496544902398014)) (node (node (lf 55528088969221) (lf 136351656640566) (lf 55528088969221) (lf 55528088969221)) (lf 106115691405495) (lf 107598678076773038304280644) (lf 3178789)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 15033172035) (lf 56628003282983) (lf 56628003282983)) (lf 1441187618913386528) (lf 128108608413863)) (node (node (lf 95118293082253) (lf 3539303) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 17046683755) (lf 11611185293) (lf 11611185293)) (lf 7315628109) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 14094467220) (lf 8121147495)) (node (node (lf 8191210140627843104910) (lf 17046683683) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221977645) (lf 69825364451415) (lf 16980582625))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298439) (lf 17046683715) (lf 127005875298439) (lf 127005875298439)) (lf 1613893) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (lf 11879702695) (lf 7449747535) (lf 140203907735783)) (node (node (lf 1269787) (lf 92369580261406) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 712777) (lf 8389615675)) (node (node (lf 53330676293661) (lf 138549740404776) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 140202699612375) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 15772336214) (lf 101716705222821) (lf 101716705222821)) (lf 127007486173319) (lf 136905372803303)) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 8781650092566125265038) (lf 16175194349)) (node (node (lf 33537051025429) (lf 139648580960286) (lf 33537051025429) (lf 33537051025429)) (lf 106115288719541) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 319523) (lf 139650057355316) (lf 319523) (lf 319523)) (lf 69823350956087) (lf 15101321377) (lf 3408153))) (node (node (node (lf 4899020807) (lf 3244383) (lf 4899020807) (lf 4899020807)) (node (lf 1532067) (lf 131956697071716) (lf 1532067) (lf 1532067)) (lf 1695949) (lf 1958123)) (node (node (lf 99516339626117) (lf 9664266256) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 1080987069898670284) (lf 679987)) (node (node (lf 34636696870935) (lf 14362632278) (lf 34636696870935) (lf 34636696870935)) (lf 8254873627) (lf 14832853149) (lf 17114816735)) (node (node (lf 88255274378863047984037892) (lf 13087801408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309471) (lf 128108474179749) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 15435874371) (lf 56628540203047) (lf 56628540203047)) (lf 12953559217) (lf 1071984270166999206)) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 139654083887216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (lf 11363716799950764670996) (lf 6376054855) (lf 8523800663)) (node (node (lf 2214846493) (lf 105564391079976) (lf 2214846493) (lf 2214846493)) (lf 68723839311917) (lf 69825364353055) (lf 16980385985))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 15301640264) (lf 1384489) (lf 1384489)) (lf 13758931077) (lf 62129454227529)) (node (node (lf 114910844559501) (lf 3449251) (lf 114910844559501) (lf 114910844559501)) (lf 12819226791) (lf 7449862223) (lf 140203773452463)) (node (node (lf 10404369013426366930962) (lf 10603749406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512784544503578646) (lf 991329) (lf 17114833147)) (node (node (lf 53330676293649) (lf 12080144436) (lf 53330676293649) (lf 53330676293649)) (lf 103915996946589) (lf 122609976598687) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 139652339056726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 62128917192777) (lf 974965)) (node (node (lf 85837127663781805736230924) (lf 12080930868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136902151184567) (lf 68725987057755) (lf 16980598973)) (node (node (lf 1368227) (lf 12214403126) (lf 1368227) (lf 1368227)) (lf 34638576148511) (lf 1859683) (lf 3522841))) (node (node (node (lf 4899086345) (lf 3490145) (lf 4899086345) (lf 4899086345)) (node (lf 3288703013) (lf 15435915366) (lf 3288703013) (lf 3288703013)) (lf 1695939) (lf 68727060930661)) (node (node (lf 810733704834072708) (lf 126453501706256) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959873587) (lf 12470404365078690807826) (lf 2056371)) (node (node (lf 86441664369572614550798358) (lf 15302156388) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325107) (lf 15101304989) (lf 140204578824383)) (node (node (lf 99517145063557) (lf 125357211287616) (lf 99517145063557) (lf 99517145063557)) (lf 140200551833775) (lf 1044961022799544484) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1597547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 565315) (lf 1908841)) (node (node (lf 9961593105863934074886) (lf 3441009) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449485359) (lf 13758931085) (lf 62129856897103)) (node (node (lf 2214780949) (lf 10469859356) (lf 2214780949) (lf 2214780949)) (lf 103916265447589) (lf 122060220809414) (lf 7986667575)) (node (node (lf 4362346527) (lf 117659019165736) (lf 4362346527) (lf 4362346527)) (lf 68723570810909) (lf 140202833862875) (lf 16175079617))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (node (lf 10920940888539839889416) (lf 16107044936) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 56630151028807) (lf 57731139051561)) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 16040730831) (lf 9372026984762365821102)) (node (node (lf 120407194837147) (lf 123155906297886) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957927) (lf 6376104027) (lf 17114816699)) (node (node (lf 123705863954577) (lf 123157382692916) (lf 123705863954577) (lf 123705863954577)) (lf 9298023808194401632412) (lf 9371954918371161129118) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 15772418144) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5436416069) (lf 1117024664621465768)) (node (node (lf 3556941843) (lf 86871082516496) (lf 3556941843) (lf 3556941843)) (lf 97318524493969) (lf 101553310987325458780586000) (lf 1007735)) (node (node (lf 121506572181645) (lf 12886237248) (lf 121506572181645) (lf 121506572181645)) (lf 136901614280873) (lf 68725718491165) (lf 1139548160517701820)) (node (node (lf 29140078370853) (lf 126456051843126) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 8634112179769926238370) (lf 3522845))) (node (node (node (lf 92918464454789) (lf 3391845) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234853) (lf 138553901154406) (lf 7315234853) (lf 7315234853)) (lf 1925339) (lf 68727060930605)) (node (node (lf 5838725143) (lf 138548129792016) (lf 5838725143) (lf 5838725143)) (lf 12550840499) (lf 14698602707) (lf 137454121795762)) (node (node (lf 122606352326799) (lf 1335403) (lf 122606352326799) (lf 122606352326799)) (lf 16845856923) (lf 14832738461) (lf 17114833121)) (node (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751483038) (lf 61029942616103) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 1597512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187619047702576) (lf 131407277777123)) (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686285) (lf 16644923512) (lf 11879686285) (lf 11879686285)) (lf 7315529805) (lf 132507057823917)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 6863008549520194945170) (lf 14832672917) (lf 8389566517)) (node (node (lf 7010483411371519295630) (lf 16644333688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723839311931) (lf 69825498701911) (lf 17114734817))) (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 16644595832) (lf 127004935774343) (lf 127004935774343)) (lf 1630403) (lf 66528037642343)) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 1695823) (lf 69826438291503)) (node (node (lf 270357) (lf 139648446742556) (lf 270357) (lf 270357)) (lf 828761849185206420) (lf 6510272585) (lf 2056315)) (node (node (lf 4362346525) (lf 15771959336) (lf 4362346525) (lf 4362346525)) (lf 139101174472891) (lf 140202833862863) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222823) (lf 125358687682646) (lf 101716705222823) (lf 101716705222823)) (lf 98530627489893313900199942) (lf 132506789404901)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 62125695688745) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 981886983818403986) (lf 131951999451166) (lf 981886983818403986) (lf 981886983818403986)) (lf 828762948696850582) (lf 14832853147) (lf 14020088513050675347548)) (node (node (lf 1008911880453079196) (lf 131953475846196) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823350956091) (lf 12986944728738600452128) (lf 3358995))) (node (node (node (lf 13356032135) (lf 3277149) (lf 13356032135) (lf 13356032135)) (node (lf 1433763) (lf 126459138850916) (lf 1433763) (lf 1433763)) (lf 647235) (lf 876643)) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320616) (lf 123709085556881) (lf 1007667)) (node (node (lf 8117414157133615890572) (lf 589859) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4228358203) (lf 139103322218715) (lf 14093884496544365527102)) (node (node (lf 55528894341157) (lf 138550679928886) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 107598678076773038304280612) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 30239321546759) (lf 15033983072) (lf 30239321546759) (lf 30239321546759)) (lf 12953575613) (lf 127008828350631)) (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218149) (lf 17047576702) (lf 15906218149) (lf 15906218149)) (lf 7315496973) (lf 130307497500845)) (node (node (lf 100615985488007) (lf 10469531676) (lf 100615985488007) (lf 100615985488007)) (lf 11363716799950764785700) (lf 120960373522580) (lf 8121147479)) (node (node (lf 8191210140627843072142) (lf 17046986878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977629) (lf 69825364451359) (lf 16980582593))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 17047249022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530236715013) (lf 66527500754985)) (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (lf 12819243183) (lf 6375989319) (lf 132507192058063)) (node (node (lf 17044376608787) (lf 98966650126366) (lf 17044376608787) (lf 17044376608787)) (lf 34638307680295) (lf 991319) (lf 8523833435)) (node (node (lf 4362346513) (lf 139649252048936) (lf 4362346513) (lf 4362346513)) (lf 106115557138589) (lf 122610245099679) (lf 3318163))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 131955757547606) (lf 101716168319113) (lf 101716168319113)) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 1712209) (lf 16175194321)) (node (node (lf 51129237069845) (lf 11274616867) (lf 51129237069845) (lf 51129237069845)) (lf 101717107974313) (lf 16846119067) (lf 14020088509751603462204)) (node (node (lf 417827) (lf 105565330604086) (lf 417827) (lf 417827)) (lf 35738356146207) (lf 15101305041) (lf 3424537))) (node (node (node (lf 2751537157) (lf 3318163) (lf 2751537157) (lf 2751537157)) (node (lf 1925307) (lf 136354743648356) (lf 1925307) (lf 1925307)) (lf 1679555) (lf 1925347)) (node (node (lf 10537312389) (lf 117657408552976) (lf 10537312389) (lf 10537312389)) (lf 3691421747) (lf 1080978823360118928) (lf 111830139851395718072385586)) (node (node (lf 52228882915351) (lf 15033172003) (lf 52228882915351) (lf 52228882915351)) (lf 12819341499) (lf 139103053766813) (lf 17114718431)) (node (node (lf 88255274414894044026257412) (lf 12885491776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866551) (lf 130307497435301) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 15436636262) (lf 56628540137479) (lf 56628540137479)) (lf 12953559201) (lf 1044962122311188646)) (node (node (lf 918828891648401540) (lf 3342703) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 14027432077) (lf 9298226494919463764140)) (node (node (lf 819742003734659206) (lf 123155772080156) (lf 819742003734659206) (lf 819742003734659206)) (lf 101716973740197) (lf 52232641470535) (lf 8523800631)) (node (node (lf 35736342749213) (lf 11274838056) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 16712081633))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 15435874376) (lf 26940786663461) (lf 26940786663461)) (lf 15369543813) (lf 62129454227497)) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 7449731087) (lf 131407143362735)) (node (node (lf 10404369013426501148690) (lf 13087522846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512780695877238806) (lf 991305) (lf 16980599003)) (node (node (lf 88521357631633) (lf 13087703092) (lf 88521357631633) (lf 88521357631633)) (lf 139100905971885) (lf 140202699579551) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 125359358771296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 53331750363153) (lf 1007733)) (node (node (lf 121508719730843) (lf 12214255651) (lf 121508719730843) (lf 121508719730843)) (lf 136901614297257) (lf 68725718605853) (lf 139105067180253)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (lf 69823216705591) (lf 6913040483) (lf 3277083))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094042157) (lf 15772467302) (lf 4094042157) (lf 4094042157)) (lf 1794255) (lf 62129722662989)) (node (node (lf 1237015) (lf 15771762704) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 1761491) (lf 1859795)) (node (node (lf 86441664369572614550798350) (lf 15435874339) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819325083) (lf 123709890863261) (lf 140204578693311)) (node (node (lf 125906229469349) (lf 126456722931776) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 1062975421309026468) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 1925315) (lf 100617059377319) (lf 100617059377319)) (lf 581699) (lf 62129454243941)) (node (node (lf 87420906365063) (lf 3457393) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 15906611405) (lf 62129856897071)) (node (node (lf 188437) (lf 15771861020) (lf 188437) (lf 188437)) (lf 101716973625493) (lf 122060220809366) (lf 2039929)) (node (node (lf 6509830175) (lf 123156577386536) (lf 6509830175) (lf 6509830175)) (lf 68723570745373) (lf 123710025195679) (lf 1144052860462170304))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929608) (lf 16643981384) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 56630687899719) (lf 66528037642313)) (node (node (lf 7674638256168252850312) (lf 3375485) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 14027448463) (lf 1974385)) (node (node (lf 102814874558611) (lf 125354929586206) (lf 102814874558611) (lf 102814874558611)) (lf 101717107859607) (lf 8255135771) (lf 16846119099)) (node (node (lf 123708011454623) (lf 125356405981236) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 1843297) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380318609442) (lf 131956428636256) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 4899512329) (lf 1117024664621449384)) (node (node (lf 29139004465171) (lf 9663963152) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849681) (lf 132506252353743) (lf 974931)) (node (node (lf 6936696433977169445004) (lf 548899) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184553) (lf 12839366271999406604316) (lf 2089087)) (node (node (lf 55528357437477) (lf 12214689846) (lf 55528357437477) (lf 55528357437477)) (lf 69823216607263) (lf 1876069) (lf 3359007))) (node (node (node (lf 92368171745412) (lf 3424613) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365933) (lf 139653412798566) (lf 7315365933) (lf 7315365933)) (lf 1053962173398220994) (lf 68726792429645)) (node (node (lf 3691175943) (lf 139647641436176) (lf 3691175943) (lf 3691175943)) (lf 12148170899) (lf 14430134419) (lf 8389599349)) (node (node (lf 87421577519247) (lf 1925283) (lf 87421577519247) (lf 87421577519247)) (lf 9224227824150620029082) (lf 16980353181) (lf 17114833089)) (node (node (lf 125905692565637) (lf 136352327729216) (lf 125905692565637) (lf 125905692565637)) (lf 1581121) (lf 108203214782563847118798918) (lf 3260715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a760cb83cb0811 0xe3c3ae857f1245 0xed41954a9f8702 0xd12550c0ed03f6) (w 0x7d41954aa385f6 0x1ca43b24aa581da 0x2aa638b83dd154f 0x2aae145828d02bd)) (q (w 0x226c43ec8c310f9 0x25e24e8096955b 0xcda557c5b30a39 0x205a558c6030dd6) (w 0x162c5544ab3919e 0x2ade46188c0956b 0x1d8a55cc6f90c29 0x28c05d4abb8d36))) (q (q (w 0x52255ec47f0132 0x2afe0b0816706e2 0x1d94560c6e70669 0x1eec469881f1587) (w 0x2b1642d885f0f6e 0x2b1e2d4859f08fd 0x142c02280e90041 0xbbc19a4ac98a12)) (q (w 0x2332566c1051597 0x2b4645f8acf919e 0x2b4e09c80e702bd 0x1d1c56acab71135) (w 0x38c1884ad78d8a 0x1e3c3c689f295b3 0x298c3cd8a0095b7 0x175c2ff4adb95b6)))) (q (q (q (w 0x233446788ae95bb 0x25240df89fe95bf 0x230c4154ae194c2 0x1e143bd8a0095c7) (w 0x2a6c3c78a0295cb 0x22f44274ae595ca 0x1efc45286ee95cf 0x2ba645a880e914b)) (q (w 0x2a5c54c877f13fd 0x2acc4054aeb95ca 0x2bbe1fb834495db 0x21d2578c7bf1015) (w 0x2b8c406487590ee 0x14fc1b6813695e7 0xdb62d2851e826f 0x20a229fc3cd0ec9))) (q (q (w 0x233c45f4af5919e 0x2be6559882895ef 0xa9615282a10665 0xc4a57dc8170665) (w 0x1b6c1864afd85de 0x233c44c430d862a 0x1f2257fc885062b 0x1eec3ed47af8f5e)) (q (w 0x200443788528f77 0xd1a3e4c25f08d6 0xbfc19247db8446 0x82581c0eb1603) (w 0x7c41954b0581d6 0x97c3d98802960f 0x203446188b09007 0x2c2e27b850a9613))))) (q (q (q (q (w 0x142a586c6eb0bd1 0x15f423f4b0f8afe 0xa0c1384b118ada 0x2c56461880c9627) (w 0x289e4c38a270041 0x9c258bc3b90649 0x2bd446643ef87de 0x103258cc40b15eb)) (q (w 0x1bec2904b1b95e6 0x2c7e45a88b2963b 0x2c8e3908b21905a 0x233c4424b258816) (w 0x1d92594c87b164f 0x1bec1a34b2b8e5e 0x2cbe5948602965b 0x97a598c7370aa1))) (q (q (w 0xc5446648019002 0x2aea599c763062b 0x8259ac71315ea 0x256249bc92b126e) (w 0x2cde0ea81d7068e 0x28c258bc2fb162d 0x9a41834b398892 0x7541af835b045e)) (q (w 0x1c5c1e683389677 0x1de43df8a43102e 0x38c18883751016 0xbb44ea89b9060e) (w 0x2cf657c840886eb 0x290c38b83cd066e 0xd7411782b50ef2 0x2cec4f7839706ea)))) (q (q (q (w 0x8421b8a350e0a 0x1bf40d482ed01a2 0x15ac2a289131482 0x143424c847f0ada) (w 0x28ec10481d50a16 0xdd619f89d501ee 0x1d2c59fc77b1481 0xcdc1e686dd1486)) (q (w 0x1edc40b88c50662 0xc44405880f0f7e 0x1d023dbc2ef071e 0x8bc37e82690a8a) (w 0xd7c3c2878f1676 0x28d438487b713de 0x14244dc85f50aa6 0x11407980431226))) (q (q (w 0x364063802101de 0x3dc19f89d506ea 0x28ec10481d50a3e 0x23121bac72509ee) (w 0x1d2c18887b795d2 0x1c1c071855b073a 0x2b265888ac895d3 0x27bc49c83cb0665)) (q (w 0x1efc3c285b7102e 0x1b74394880b1486 0xe741778ae90622 0x2cee45a88c49623) (w 0xc345a0c7b70e95 0x1bf40f187271687 0x27541ab833d1336 0x1c14104839d1622)))))) (q (q (q (q (q (w 0x2c160798b049623 0x28d406c8b111372 0x126452085f10a1a 0x150423f857b093e) (w 0x2b2448987250aa6 0x2d160ea8a3b09ee 0xc32588c55b1621 0x2c6e0f182d31636)) (q (w 0x91c121829504e1 0xe3c58d899b0442 0x1ce43aa89ef147a 0x2c44520878f0f16) (w 0x10cc24d849d146a 0x26e437e854908fe 0x11401080eb0196 0x2d14285850901b2))) (q (q (w 0xdd456489130352 0x28ec22884f70e4a 0x183403381d5084e 0x1d2a1bac60f0c22) (w 0x2ce41ba47558ab6 0x13dc28f43758a66 0x15243b687409623 0x22fa5a2c26b04d2)) (q (w 0x17143a54b479566 0x233c41488bf0812 0xf3438b8333102e 0x2d1c19945c58e52) (w 0x1ca41e687170e96 0x2d261e68332968f 0xcca5a5c8290811 0x2cf638b83cd167a)))) (q (q (q (w 0x1024571cae31181 0x203446187f0969b 0x1fcc45a882c969f 0x14643de886096a3) (w 0x1cfc37e48619042 0x2d563de88ca96a7 0x2d041874b578e96 0x2d66383839d0ab6)) (q (w 0x821bac52906e9 0x142c28f8045018e 0x13dc2a285490a12 0x11ac573889296b7) (w 0x8ea5aec6a91127 0x13dc5644b5f83b6 0x19c0ea842708a2 0x216e45a885a9593))) (q (q (w 0x1d22424c8b51091 0x206a5aac82116aa 0xccc40dc8d3116a 0x22b43d44b618eca) (w 0x1a525b1c00d0ffa 0x2d962f885f5051e 0x1fca5b3c3b704e1 0x2dae44e8b69916a)) (q (w 0x2d9a5b6c5530a1d 0x10dc5b24b678756 0x2dc6177830e96df 0x179a5b9c8c10e91) (w 0xbec1934b758dc6 0x4f42b7855096ef 0x2de61e6840a8adf 0x2e25bdc2ef0665))))) (q (q (q (q (w 0x1c5c5bd4b7d811e 0x2e060f185e896ff 0x63c0c4837707f5 0xfee3d987b086ef) (w 0x9c23d8c2ff01ad 0xc9c19283ed0516 0x217a3d9c2fb1546 0x39c580485f90ee)) (q (w 0x2e0e18082709603 0x2dfa58bc0ed162d 0x1cdc37e4b7f879a 0x2e1e394874a970b) (w 0x1d2a5c4c8bf0e95 0x2bcc2044b8b969a 0x2b325c7c311171b 0xb4c2054acd8e3a))) (q (q (w 0xab4123822e9723 0x2e5639e82709727 0x10345cbcae30e91 0x1d225ccc3910e0e) (w 0x1ed45b94b9b8cfa 0x2e76361874896e7 0x2e623eac7bd0fa9 0x325cfc2d30cea)) (q (w 0x2bea3d4c7ab0f52 0x4ec0c547ab8f7e 0x28d433a8a3c8f7f 0x6cc1e68b9095f7) (w 0x266c4f789d5147a 0x2d4e27e8b529723 0x244a5d0c48b0e8d 0xd125d1c90700f2)))) (q (q (q (w 0x2e960ea82291706 0x27125d3c2fb0645 0x1ef43fb4ba985f6 0x20863de88208fef) (w 0x8841384bab8666 0x1ef63de8814975b 0x2dda5b1cb6304bd 0x1ff412f4baf86a2)) (q (w 0x2ec637583328ffb 0x2ece4cd822513a9 0x29b25dac6e30bc9 0x21442354bb78c7a) (w 0xe8e1d1827090a3 0x2ee61da83a904e1 0x227a5ddcae30e9d 0x21ce439889f9142))) (q (q (w 0x1cec2d8813d0aa1 0x2efe43e87f0977b 0x1fa5e0c0430649 0xa2c1924bc38072) (w 0x2f1e38b8b48978b 0x23b206ac0d5060d 0x2e9a5e4c4d509b6 0x1d44714bcb86a2)) (q (w 0xd445514bcd80f2 0x1a3634685f2979f 0x2f4638b80fb0671 0x2f4e0d981a91219) (w 0x2d245eac6e70ec9 0x2f461ee8bd09693 0x1fd25ebc82b0819 0x19c45ca47f59142))))))) (q (q (q (q (q (q (w 0x2f6609e847e972b 0x2e4a3e7c8b50f9d 0x1b841984b9383aa 0xd544eb43318672) (w 0xbbc19b433993e2 0x2f762a9850a97b7 0x15ac23f4bdf81b2 0x13dc286850b0932)) (q (w 0x1c925f0c42708a2 0x2f963068be386ba 0x825f3c4370be9 0x1bec27d8329008e) (w 0x2fa6582850b0a22 0x2e2a5abcb571065 0x1ca459e83cd0db6 0x2fb61fb877897d7))) (q (q (w 0x2fbe0f1863d0479 0x58a5f8c42708a1 0x23405e4bf38272 0x2fde373874a97eb) (w 0x20344608bf98622 0xf045c747b58f6a 0x1cec37e877905da 0x10dc28848c189f2)) (q (w 0xc4406c850e97f7 0x2ffe03c8bee97fb 0x300627d83030df9 0x2fe2601c3f10ef1) (w 0x232638388c91026 0x2fc05b849709d9 0x2fe627e847e892f 0x205c602c8cf0fdd)))) (q (q (q (w 0x301e1e58b7a902f 0x1d1a604cb8d061d 0xdec37e4c0b8cea 0xe6c3a44c0d86fa) (w 0x2b9c4354c0f8cfa 0x1cf46014ae788d6 0x2c615b80b09807 0x2432608c2d10819)) (q (w 0xeb41d14c13873a 0x305614583bc8747 0xeee1dd8263077d 0xefe3b083150d8d) (w 0x305e2058af90661 0x63c0c584c517b1 0x174a5ecc427158e 0x139c2288c198b4a))) (q (q (w 0xcfc5ec846d0aee 0x249c47f872506c2 0x6740d381af129a 0x101c20683c10326) (w 0x8fc3f988b5105a 0x109c52180790c86 0xe441848a8f00ce 0x280c54d89af05a6)) (q (w 0x1e5c3068209152a 0xdd4532878d0f36 0x19d42f98a729837 0x14b452a4c1d8ce6) (w 0x249c5648449183f 0x1c1c547831101c6 0x2a6c3cd8a030722 0xbbc1ba8a650f1a))))) (q (q (q (q (w 0x290c60d822513d2 0x11245fc851e9843 0x4044a68a55158e 0x1b7419b8c0701ee) (w 0x22d440c88c50e92 0x3084406880f1186 0x8243928243183a 0x2a3c307860d084e)) (q (w 0xe443838797152a 0x1e3454d879b1406 0x27a4177837514ca 0x2c42563cc1b044a) (w 0x3dc4a68bf98b4a 0x1d2436e8337180e 0x230c45a8819118a 0x20344078451183a))) (q (q (w 0x1c94610846d0486 0x8944f482ef158e 0x19c21382091836 0x1e5c54a860f0c1a) (w 0x1e6c50183910e0e 0xdd4532878d1536 0x2b1e216851088a3 0xe5c493857517d1)) (q (w 0x15d44934be98702 0x306e25c85d2980f 0x249c56485750982 0x2fa42068193034e) (w 0x8fc3f988b5105a 0x82452180790c86 0x2a3c033842703aa 0x26bc169878d1536)))) (q (q (q (w 0x2734306872506ba 0x280c3cb8a9508a2 0x11461ba8a650f36 0x29145f4c52d1465) (w 0x11443c18449183b 0x2b2448b4c2186ea 0x308e1ba8a5d01c6 0x1032612c4f70a19)) (q (w 0x20b4613c397034e 0x1fcc56488b5122e 0x28cc03c8643047e 0x30841698a5d0412) (w 0x1dec531878114be 0x1e0c1ba878513e6 0x1e0c60e47f388a2 0x30a61ba84511843))) (q (q (w 0x1e0c3f98be5133d 0xa525f2c37508a2 0x1c9c04887490ce6 0x300c3bc847f04e2) (w 0xb5c2db88f11182 0x1024206893d0782 0x245c1dd81a7153a 0x1c945c982431592)) (q (w 0x230c45a882b118a 0x308c188880d101e 0x26f4383839105de 0x19c21381d517ca) (w 0x297c308860f0c1a 0x1dec5318a5d0f02 0x2764110878513e6 0x11243f9899f044a)))))) (q (q (q (q (q (w 0xdd422887831852 0x1146467887a8777 0x183e2c983d30ec9 0xc4c3f9c6eb0bcd) (w 0x22d440a887f101b 0x203e46588c5106a 0x190c40ac079047d 0x2b2659986c69183)) (q (w 0x2fa599c0af0319 0x1a6c3b04be5814a 0x4c409987c89847 0x114622888cc9853) (w 0x1d84615c3150d91 0x30be45a88d2985b 0x30c6130826307f9 0x30ce32485db0c2d))) (q (q (w 0x30d6008800f0231 0x9c261bc08d02cd 0x2cec43f4c398d6a 0xef261ec7491877) (w 0x168428e4c3f86de 0xbec5e08bca9883 0x13f42cd851c9783 0x311627f85209887)) (q (w 0x13dc2904c47821a 0x312e0868a269893 0x23b2626c7291531 0x9c2627c07900e6) (w 0x22121d2c3a50762 0x19d4300874915ee 0xc8a1d8c7050bae 0x2bde13182fd040a)))) (q (q (q (w 0x31460328067068d 0x1f22629c4c30d79 0x2c1262ac6a50d4e 0x176c30a4b05884e) (w 0x1b1c45a889c98af 0xad4119489d9112 0x316637d8b2d068a 0x19d444ec89d0c01)) (q (w 0x1ca434d83b098b7 0x175c34d8c5a98bb 0x317e2c98aa898b7 0x217419d86ed0a31) (w 0x2ab4363433b903a 0x318637185fe90bb 0xf7408285930675 0x21fe45a887e8677))) (q (q (w 0x2222466caf11199 0x1ca46164af1985e 0x222e450888a985b 0x22120b8c17102a5) (w 0x19d43a44885980a 0x14843068346980b 0x22064508880985f 0x3052631c6490e49)) (q (w 0x3056193832506de 0x22ca632c2290685 0x2cee3a588b39676 0xcaa09dc13b06fd) (w 0x28da1bfc0370072 0x2c4a633c6450c5e 0x16c30b4b13855e 0x1d1c56a86ca98d3))))) (q (q (q (q (w 0x2f9620a8be498d7 0x32636c6f90645 0x1ca463543fb87f6 0x31be2d1852298d7) (w 0x63a638c22d068d 0xdbc1fe4c73814a 0xfbe1fa83ee98eb 0xc9a63bc2690779)) (q (w 0xae41a14c798402 0x2a8c15a834698f7 0x175c3004c7d85f6 0x2a8c63e8c7498ff) (w 0x2f165e2832698eb 0x1462640c5a30a3d 0xd2242fc8d710be 0x1b1a46bc2090782))) (q (q (w 0x1a643bc4c838d36 0xb4c16888f8990b 0x20ce41a8832990f 0x1b2a644c3c10685) (w 0xfbc5514c8b89b2 0x323e01f8166991b 0x324621f85d70c05 0x31d2649c28305cd)) (q (w 0xbec1928c7d0f66 0x324638c8c90992b 0x2da1f5c3eb1545 0x1bf264bc05900be) (w 0x14b451f4c99819a 0x28f416a88ec9937 0x327e0318342993b 0x142a444c8b51111)))) (q (q (q (w 0xe9c1384ca18ae6 0x176c30943a78766 0x239c16a89fc8767 0x1f8e41a87e29947) (w 0x183a652c7290ec5 0xe5c485460f8e52 0xe5c48d4ca793ce 0xe5c4894ca994fa)) (q (w 0xf4c58c4cab9482 0x190451e4b198c1e 0x164c5534cad8c8a 0xfc1468204995f) (w 0x25e0208096807f 0xfa058c05f0161 0x754118403f83a6 0xc1e0eb83068463))) (q (q (w 0x1aea3a0c6710e81 0x109c22946bb8cda 0x177621585dc88a7 0x8ba21cc4250871) (w 0x754119422f83aa 0x1af633686bc8467 0x1a52349c66b0d25 0x19ac34846958cd6)) (q (w 0x1a5e33586968d23 0x80a102c1d30409 0x74c103420383a6 0x3561bd80d4840f) (w 0x2c4a1bdc34d07d5 0x19b462943eb83a6 0x1a0e33186829627 0x87210cc1cd0431)))))))) (q (q (q (q (q (q (q (w 0x73410d421d839a 0xbe60e782f88437 0x111a27ac42109e9 0x72c0f54447883e) (w 0x10c620e843083d7 0x1aa2355c6650d55 0x199c2ec46a98cca 0x7b60e581ec8bb3)) (q (w 0x2bf20f7c1cb03dd 0xd445e04afd8e06 0x314e3118c909783 0x14fa648c7131575) (w 0x1c54307453f8e2e 0xcee38b833a8c1f 0x2b12657c715195d 0x1c244074ac58e2e))) (q (q (w 0x2f660dd8bd8901f 0x316a57bc26d15ed 0x187c62e4c5b8c3e 0x2d8638b8b6098bb) (w 0x2c625adc47b16b5 0x199462a4b198e2a 0x1ece63e87b298ab 0x2af21d8c61f0761)) (q (w 0x1eb40064abd8036 0x363d3800c8f5b 0x312019c7b90065 0x1fe412f40c58f8e) (w 0x1ee63fd825e8f4f 0xaaa12fc7ff04bd 0x202417c42ab900a 0x1f1e426846a85f3)))) (q (q (q (w 0x11aa3fcc84f08d5 0x215423547fb90a6 0x13d642c84f488d7 0x1bba2ecc8790bb1) (w 0x22a437747ff914e 0x1bbe45586ee900b 0x3123efc8cf0fbd 0x230c3ff40c5919e)) (q (w 0xce45080328fff 0x2012155c8a10555 0x21dc3e94805916a 0x1f8643b87e08fa7) (w 0x1e9a3eec8350fb9 0x22ec3e347a79176 0x3645e800c8f8f 0x1fe23dcc8bd0f71))) (q (q (w 0x22b43f347f9917a 0x1fb645687ec8fcf 0x2102404c8ad1071 0x22b44314835915a) (w 0xbe645682f89073 0x97a27ac8ad09e9 0x21bc3e0425f912a 0x1f1643787c48f83)) (q (w 0x20ea3ecc86f0fb1 0x21bc421483b90de 0x210e43788689083 0x1fea3d6c86f0f59) (w 0x287c01047fb90de 0x11d623a8020909b 0x82214c4290041 0x25840104425884a))))) (q (q (q (q (w 0x214e50e8020909f 0x8220dc41b0041 0x10ac0104427884e 0x11be23780208857) (w 0x8223dc47b0041 0x284c01048559332 0x218e503802090b3 0x82434c9ed0041)) (q (w 0x28bc010486f9456 0x21e6511802090ef 0x8244aca0b0041 0x285c01048a193a6) (w 0x22a65078020914f 0x82455c9b70041 0x244401048ad91d6 0x7e00f847e8043))) (q (q (w 0x11fa45ac96508fd 0x6c23f4015802a 0x11fe4bf88b48037 0x1772426c97f1099) (w 0x75c06a45dd83b2 0x213e0e4884e81ab 0x106a429c97d10a5 0x764215441b92c6)) (q (w 0x17660e885d88857 0x216242ac95110a9 0x25a4431485992ea 0x21a64ae8868916b) (w 0x21da437c98b10dd 0x260c43c4877931e 0x22564b6889490f3 0x229a450c9591141)))) (q (q (q (w 0x25c445448a792f2 0x22ae4aa88aa9153 0x82456c8e11159 0x2e941a44021920a) (w 0x22f63898c5a9177 0x2af2461c71318b9 0x78c40648cf801e 0x2386591840c901b)) (q (w 0xc3a475c1e30bd5 0x2c92488c1e3161a 0xe44492495d87a6 0x18ec51a4961871e) (w 0xbc45b149658c8a 0xc440f0897585e6 0xe4102497f861a 0x24424ccc327178a))) (q (q (w 0x24463848b1510fa 0x5400d801f144d 0x21f42f349b7950e 0x2e7c20686e31056) (w 0x18dc38481e30cea 0x21fc3f9830e93a7 0x1d2446588c50f7a 0x1c1c0f186370cea)) (q (w 0x27b63828c048fe7 0x6a503c2250c2d 0x1d1a505c59d0b4e 0x2adc0ba89ed02a2) (w 0x317c46c88d10fc6 0x19d4394859307ba 0x2f141de8324941f 0xc42509c6f50e7a)))))) (q (q (q (q (q (w 0x285e17787211612 0x28760fb82ff064d 0x102250fc3ef0689 0xf4c511c7211642) (w 0xb5c33a8c8a9457 0x271c34d89c0945f 0xf4c1e589e8957b 0x2c860fa83269613)) (q (w 0x2c8e319863f1469 0x2c964ed863913a9 0x2e7e1c883971211 0x2e9637f870114e1) (w 0x301649c83cb13a9 0x316179812f0189 0x1852507c705141d 0x2dac3654c5b844a))) (q (q (w 0xb5403984db0482 0x204444085e698bb 0x18dc3f9830f0dc6 0x322e33a81e30e12) (w 0x6cc169839113a5 0x1fcc3738c8a93a7 0x322e2998a3e8fe7 0xbf4658c0430645)) (q (w 0x20dc2184af795ee 0x179c2f287c703ca 0x1cac2ac84d509a2 0x27b43a786cb0dc6) (w 0x20bc43e8ab7113e 0x1c1431b840d1056 0x59a41bc2d30cea 0x1d1a659c32b007e)))) (q (q (q (w 0x21f455b85e70dc6 0x6cc41b4cb58e0a 0x8341098b62906f 0xbf457b8324996f) (w 0x32e607c87a895ef 0x175c34d82110c01 0x32f60ef88009977 0x11aa595c5851655)) (q (w 0x1482268c4d109a6 0x84463f4cbf8de6 0x4ee17e813a9983 0x2b0e1ee80fb1585) (w 0x1b1a661c2d30819 0x8ea662c6630cca 0x15ba663c1cd0396 0x15be39b85af09fa))) (q (q (w 0xbfc27f810b01ad 0xcd206bc0e70272 0x332e07c8cc985ee 0x29ba666c3e90689) (w 0x2e9a667c6410c6e 0x27c2124cd1869a 0x335624e809899a7 0x180a66bc0470871)) (q (w 0x162c3b44cd98422 0x3cc20d4cdb87ba 0x1c5c65d4cdd81d6 0x337e078850a9977) (w 0x3cc2854ce18afe 0x16d42d789b699c7 0x36e06d87ac99cb 0x21a2673c5351915))))) (q (q (q (q (w 0x33a600a801b003e 0x21da675c6e70665 0x33b654780150036 0x175c677c69b0bfd) (w 0x27c04680b699e3 0x33d61a6834499e7 0x72c0e885e712e5 0x32e607f8cb899ef)) (q (w 0xcd25b6c0d916d9 0x1f8c0ba4cf981f6 0x19d42f24cfb91b2 0x108c5088a2919fb) (w 0x1d245444cff883a 0x27b2680c6630cd2 0x208c1d04d038e52 0x208e06c850a8743))) (q (q (w 0x143c24e80410871 0x337a682c0f102ce 0x1cb43a54d0789ee 0x289a685c38b1a13) (w 0x312a686c10b0222 0xa743b14c4b822a 0xbec1b24d0f8536 0x1482688c32b0652)) (q (w 0x1e9c4034d138226 0xfec41e42d985b2 0x44c58848078862 0x345e33385e69a2b) (w 0x346608a810d10dd 0x346e0e681cb0479 0x31fa028c0510c05 0x22da68ec29d0532)))) (q (q (q (w 0x13c0284d1f9102 0x3486241843080a3 0x8f2691c5d70bc9 0x13dc2874d2580f2) (w 0x345e3318d169a4f 0x34a634082770e91 0x1d22695c3c70811 0xbec67a4d2d976a)) (q (w 0x34be023842499eb 0x34c61c383c50811 0x2162699c02d0479 0x34d600a801f0036) (w 0x34de0f2806f0481 0x21ba69cc70d18fd 0x3c42874d3b81e6 0x74c6974d3d89ee))) (q (q (w 0x34fe089834a9a5f 0x33a26a0c5830a45 0x10ec6a04ce993f6 0x350e39387789a83) (w 0x351633186670bc9 0x16026a3c7310ec5 0x13326a4c50d0932 0x29c27186af0892)) (q (w 0x22443414d4b8b6a 0x225c35448918ff6 0x34ae1c38d2a9a9b 0x353e16282cb1001) (w 0x354635882290c29 0x7c00a801b1129 0x209c1f14d53949a 0x102c5a8823e87c7))))))) (q (q (q (q (q (q (w 0x355610583c9104f 0x147a6abc6f10ef1 0x20cc2044d599896 0x1da436e87669ab7) (w 0x1da62058af50ecf 0x1d9a6a7c7ad1a9d 0x33942914d5d95e2 0x1b9c29f4ce59a1a)) (q (w 0x357e5598acf066a 0x1c6c6604d619052 0x3596442823e9ac7 0x8f26b3cacf0ec9) (w 0x30ec2f24d698422 0x19fc24187471ad7 0x12c430144838e0a 0x1c6c2eb86251982))) (q (q (w 0x10ec2914cc18422 0x35be40d8ab49adb 0xdcc5e04d7197a2 0x4345ad84270e82) (w 0x147c28e86fd022a 0xbec27b878b0f02 0xdcc57b4d738bba 0x1bf42a48d758e82)) (q (w 0x1e2c3c0864d0bba 0x10e26bbc4f70e4a 0x35e6285850d0932 0x2e26bdc01101d6) (w 0x29c2718581036e 0x2d345c34d7d88ee 0x290c6bfc3cd169b 0x542b68cab0f02)))) (q (q (q (w 0x16fc3a187051afa 0x29026bec5531476 0x1046be8d818f16 0x3cc285850d0932) (w 0x1946bd8117116a 0x28d427b851f0a3a 0x332c6a74d7d93aa 0x20cc4108d2b0816)) (q (w 0xf3438b8aa711b2 0x35dc3268d729a9f 0x35ce17d83510e4a 0x353c6bbc7811485) (w 0x36045028a3912ce 0x1e44ea806b00de 0x28ec6b98d7d0b06 0x1e462789ef12d2))) (q (q (w 0x3606673823500d2 0xd445d38bc10409 0x147403281169b07 0x13dc6bd8d858a3e) (w 0x1dde3bb86fc9b0f 0x2f3c63a8c311b05 0x362600a843898eb 0x142c194849919ad)) (q (w 0x143424c8d8899af 0x20844464d8b8a16 0xe5c5c54d8d8666 0x2e5c2044b8b8ab6) (w 0x35561628d549b1f 0x16162c4858510a1 0x2ce63578b390c31 0x33b23d5c7ab0fdd))))) (q (q (q (q (w 0x1d8a676ca8f003e 0x16dc5214d918e2e 0x2b3c5a44d93980a 0x2c2a5a4c7171566) (w 0x24e26cac0d90aa6 0x2e2a6cbca430b6e 0x290448987050e52 0x362c3c580f11b33)) (q (w 0x28ec49c85af0b6a 0x16dc49a4d9b89ee 0x16d46744d9d945a 0x35943014d9f8b5e) (w 0x18942eb871b0422 0x2f842b68d989b43 0x35dc22483cd1b16 0x23b41688da1146e))) (q (q (w 0x1434585803b1afa 0x44421d88b501e6 0x28d428f851d1b0e 0x35cc4ea84f71af6) (w 0x35f611a8a3b12d2 0x366640f87d30255 0x35dc1e68d9b1469 0x25a46b989d51afa)) (q (w 0x244a6cdc2351476 0x4ac6708175029a 0x1f2c52087e10812 0x2d246b8881f1052) (w 0x53607d83cd17a2 0x353c28480230871 0x16f452084710a82 0x28dc3268b390f16)))) (q (q (q (w 0x5341048211041e 0x35dc3af8d9b02d2 0x35cc4ea8d7d0b06 0x25a451d8a0509ee) (w 0x14cc4f789671472 0x339c11a85bf1b02 0x2ede3218bb6829b 0x2ebc6a7cd2f0a19)) (q (w 0x30bc08a88b501e6 0x13dc3928d7b0cb6 0x2eba6b9c35105f6 0x130c3bc4d7781e6) (w 0x335c2b686f51b16 0x290441b83811956 0x28ec51c8a350ef6 0x13dc286851d140a))) (q (q (w 0x12e42764cd79616 0x6140bd80b89afb 0x8e436d8b0c830b 0x2acc43e8331066a) (w 0xf345c888291056 0x61466b8a430e2e 0x10b421a80411afa 0x44421380f30a1a)) (q (w 0x16fc28f8d870a3a 0x28f431b89ef12d2 0x275427b8d7b146a 0x313c03482351ae6) (w 0x12dc33c86c4830b 0xfec235880109a2 0x4c409784810f5a 0xcc400d82a10266)))))) (q (q (q (q (q (w 0x2e8c45a817902ea 0x3cc3ef8ab3113e 0x362c414882f01e2 0x365c2d685b30816) (w 0x259c51a8a431b26 0x35ec5028a3b1472 0x4c62c189d509ee 0x1c5c1e68d611721)) (q (w 0x4940c285830262 0x27bc169806f00d6 0x275451a8a3d0c6e 0x49629982351ae6) (w 0x15b45208cab106d 0x2c2c2248d8b17c2 0x109c6d080f3146e 0x361c28e81110876))) (q (q (w 0x25a451c8a350a3e 0x35ec1698a051476 0x4aa098c9d509ee 0x20b406c81338f9e) (w 0x16cc20580fb1b16 0x290c6c98d970b5a 0x6164ea84f71476 0x9043d687311979)) (q (w 0x2da4665853f1a6e 0x20b41078ab3159e 0xf345c888271052 0x4c42c181850e2e) (w 0x18dc4ea81251aaa 0x28e45028d7305a6 0x28d44f78a3d12ce 0x339c11a814d0a66)))) (q (q (q (w 0x4c637a8326824b 0x53667387990249 0x1e140c2c5331485 0x12de67381250473) (w 0x23b464e84db18d5 0x13b420b84150182 0x10401d85530656 0x14345858d2f086a)) (q (w 0x22d457d870501e6 0x16fc51a8a3d1482 0x187427b8d7b0f1e 0x14cc268c35b0e4a) (w 0x147432d844f0892 0xd6c11a84f70e4a 0x12dc0a68ce7024a 0x20de37d8324896f))) (q (q (w 0x156c58580f11225 0x113c2904b0d8aa6 0x13445d1c1111723 0x2b3c55a89390b6a) (w 0x1c145868747117e 0x29044ea872915f6 0x13dc3c78a351ae6 0x8d41ad87250cb6)) (q (w 0x53425b82390a66 0x2e2092cce7024a 0x21c01d80a70972 0x367c21c8ce90a3a) (w 0x143458584990ada 0x24cc47384f701e2 0x67c0d9819317a6 0x3cc010414d8362))))) (q (q (q (q (w 0x30446d44b781e2 0xebc20a80410076 0x126419584391afa 0x12dc2868b0b1a5e) (w 0x35ec3cc835b089e 0x444480441589ee 0xcaa268c0f1096e 0x16040238ab5875e)) (q (w 0x2c2c24c85410872 0x147429084d10a1a 0x1c946bd865b082a 0x1e3c3cc835b09ee) (w 0x339c11a85bf029a 0x6c40cf81a90326 0x16f428e4125824a 0x67e38d8cd8829b))) (q (q (w 0x6c6194803f02bd 0xcd216fc2df0179 0x2c3641484159566 0x171a5f0c7171abd) (w 0x1032439c6cb10e6 0x2eee1ca867d1776 0x12da635cae30819 0xf345f044b781d6)) (q (w 0x184c15c822e97c3 0x19bc2ee4cbd8c2e 0x3556414840a99af 0x305a6afc3cd17c2) (w 0x3ac2864d618422 0x360610888269ae7 0xc925afcb6916bd 0x2cd42054cb19962)))) (q (q (q (w 0x15143a04b358e52 0x31fc11b86c69b0f 0x10a26c9c89f0bce 0x1ca43b04d9b89fe) (w 0x368e04781669b3f 0x36960788bb90649 0x4946d3c5331461 0x36a61e98768824b)) (q (w 0x1bec1944dab8b16 0x3ec49d4dad807e 0x36c625e86bc9b5f 0x36ce3fe87ed0435) (w 0x36d607d83cb0669 0x111a6dbc49b0871 0x1b9c20a4db980a6 0xf2c54e8b8b1052))) (q (q (w 0xf2c0bc441581f6 0x8541994dbb81f6 0xcda6dec71b0792 0x1ff43d68cb9042e) (w 0x12a42ff4dbf9002 0xd405e4dc1895a 0xf2c1984035817e 0x1c6c6df4dc381f6)) (q (w 0xeee1dd86149b7f 0x1d226e2c75f0c26 0x130c2294dc78722 0x54213460b8c16) (w 0x14342b88565018e 0x2b5a6e4c0650a12 0x23426e5c69b0e52 0x1ca41df4dcd8ffe))))))))) (q (q (q (q (q (q (q (q (w 0x27b21dfc7130d36 0x283a6e7c8d1156e 0x57404c4a0f820a 0x2fc143803d0942) (w 0x1ca4564415d8172 0x227c36442878cea 0x374633a8d2c9593 0x31a26e9c05b08a5)) (q (w 0xe446e84c6980b2 0x35ac3a74dd18e12 0x35ae38483910cea 0x148428f84c108a5) (w 0x17fa6ebc4ff1bab 0x1d9a21ec69d087a 0x17b41024dd98d36 0x30ec3a74ddb808e))) (q (q (w 0xc9c5e282049bbb 0x1a1c0fe85f29bbf 0x378e31f89a89bc3 0x379630983750c29) (w 0x17c26f3c5db0be5 0x2da6f4c6490bb6 0x31ea6f5c0a5055a 0x3ac42a4c7b857a)) (q (w 0x8b46194ded81e6 0xbec64f8bce9bdf 0x37c60318232993f 0x37ce32485db1bc9) (w 0x33f2611c7131845 0x1b1267ec5d70e0a 0x1a6c6118315862a 0x37de27b85089beb)))) (q (q (q (w 0x1d8a6fcc2ad0465 0x3b463c4dfb95e2 0x37fe08a8c489bfb 0x45429185a518e9) (w 0x179a63ac2fb18a2 0x353a700c5d70c3e 0xcca6a7c10d09ee 0x4d2701c1cd039e)) (q (w 0x22ba702c8010fb2 0x176c37e4e079566 0x382e1e68a2c9c13 0x142a706c3910fe5) (w 0x34ba707c509008a 0x3846195832505fe 0x27aa66eccdd0a15 0x382e3cd87831c16))) (q (q (w 0x1462709c52d1409 0x106a562c593158a 0x1534707850b0192 0x2e743b1454d8a8e) (w 0x20ac46888bf080e 0xbbc1c887ff114a 0xf3439484230842 0x183c2c9885e973b)) (q (w 0x1c74210841f020a 0x385629b8a0490bf 0x179270bc0ef0a15 0x1c0431987211a3e) (w 0x2d2a68fc423083a 0x28b439483cd114a 0x10842e981930f0e 0x2d2e1c882ef0846))))) (q (q (q (q (w 0xbbc1c888a51711 0x306a5c4c4230842 0x25455f4c1b8b42 0x108420f8ac49c33) (w 0x5420d4ac5820a 0x387626f8e1b803e 0x51a70fc4bf031d 0x1c82710c371075e)) (q (w 0x1ca43ff8e239162 0x108c20f8cd89c4b 0x38762728e1c99b3 0x106a713c57f0eb9) (w 0x2812714c0c901de 0x38b65068e2b8a66 0x10745c04e2f8f1a 0x38bc5124b818846))) (q (q (w 0x1ef44414e2f9c2a 0x147c26085209c63 0x38d61ad83249c67 0x2c2a67cc2ef19f1) (w 0x12642864e378afe 0x35242854e398a16 0x38ee2248aae9a93 0x336271ec5b30a3d)) (q (w 0x102271fc71b0c62 0xb442054e41961a 0x391634c85fe9c87 0x14fa70eca1b1c39) (w 0x38745a54e478e52 0x2e745c48a210aa6 0x2d2e39487170e0e 0x21825c4c6291409)))) (q (q (q (w 0xf2c0828acd0e3a 0x16ac2d189351412 0x4162c18421083e 0x21863948dcd1c8d) (w 0x160c0828a2d0e2e 0x1c1c17784230842 0x2b3657885fe820b 0x108c20f869b1922)) (q (w 0x28443828cfe9b9b 0x373450a8c631c93 0x308a725ca290e52 0x108c20f869b159a) (w 0x1c1c3ff4e4d8e52 0x27ac1ad89b505de 0x221c44588d51c8e 0x1ca438b84230842))) (q (q (w 0x39462968a089c9f 0x14b45048e291615 0x102441988829c53 0x69c1e683971c96) (w 0x27aa729ca290e2e 0x243c7298e558f36 0x15d44874e299c52 0x38a43cd89eb1ca6)) (q (w 0x154c2e94e29940a 0x1b2c3a38193099e 0x20cc44d88c70816 0x33fc441887d1102) (w 0x28a450887050cea 0x106c1008be69ca7 0x67448789350272 0x20cc203840b072e)))))) (q (q (q (q (q (w 0x144c08d441b879a 0x4e4435818f0b2e 0x67448787b9126a 0xe5c1ca83870326) (w 0x257c23384070816 0x38bc51484691432 0x281272bce2d0b7e 0x395c4168b691182)) (q (w 0x82411782b7056a 0x1d8c34c86a30c2a 0x176c20d88d90a7e 0x265c16987231ca6) (w 0x37344da8a1506ba 0x1e6c4f583cd1696 0x38b43cb8a211c52 0x1c5c51487290a9a))) (q (q (w 0x274470a8a251c5e 0x146608085189c53 0x67449a85a51412 0x216c4cb82d30816) (w 0x2364469835d1066 0xf340828e47136a 0x108420f879b13d6 0x395e2c18a290e2e)) (q (w 0x391c468887d1c95 0x392e38b8a29079a 0x38a42c18e571caa 0x385451287971442) (w 0x38a671789d11c5a 0x106a72cc61d0e49 0x18dc50a8a110bb6 0xd744cb82d30c56)))) (q (q (q (w 0x41472389b511b2 0x395472c85830c3a 0x108420f85188837 0x396e1ee8cf88a33) (w 0x106e20d87971441 0x281272ec5710a21 0x1e5c4cb8a210c86 0x28947168e2906ba)) (q (w 0x38a430e87251c2a 0x395272fce15144a 0x106c72f89b51696 0x28942a689d11c52) (w 0x38b47178a291c2a 0x15362ba8b0a8837 0x28b25a5ce131411 0x2894716841b0f06))) (q (q (w 0x8446b2441b9c2a 0x288450a82d319b2 0x359630e86530c92 0x147a714c4f70a39) (w 0x2852717c51d00ca 0x37342c18e530c92 0x28841e68e4b05a6 0x1e6c391879713d6)) (q (w 0x18743c18a2d0e52 0x392e71689d11452 0x30342a585b70291 0x28b400b84f71c5e) (w 0x33fc43d8b2719e2 0x28542ee8a210e0a 0x195c32886591422 0x286c20f8e4b132e))))) (q (q (q (q (w 0x33fe514861d0836 0x5242d285331419 0x152c00b85dd181a 0x106c27b8a051c5e) (w 0x2f4449a45dd9436 0x1dfc5068a2d0b4a 0x359441089eb0a66 0x33641088079111a)) (q (w 0x28542ee8657132e 0x2814717861d13a2 0x177620d8cff09ee 0x389c284849b0d25) (w 0x98c1b8837d0afe 0x14840c181490286 0x1774227864d0c92 0x5c27b8e2f0a96))) (q (q (w 0x148a0a1ccff0836 0x38ba1bec1110896 0x18ac6e645dd89ee 0x33663f0881e8d27) (w 0x67467fc3cb02ea 0x28126b2c0fb1b86 0x35946ce8e4f1c7e 0x35962c182110e4a)) (q (w 0x33fe07d8cff1b69 0x6cc67f88611b39 0xbbc3838105141a 0x4162c184230842) (w 0x265c0828be31369 0x4162ee812d1aca 0x2884516862b1c99 0xd7c4cb87990f0a)))) (q (q (q (w 0x160c08289eb0e4a 0x35742ff41058bba 0x27ac516869b079a 0x1e2c3c7877b1442) (w 0x2882430c423083e 0x160c430878b1712 0xf346e6486193a2 0x4144308a289713)) (q (w 0x50c20d89d10bba 0x8ac26386bc820b 0x1492430c6170c26 0x131c2de4cff8222) (w 0x18c2a586190ede 0x113c2908e2f0222 0x395c516454b8dee 0x38bc510878d0f06))) (q (q (w 0x1bdc2a587970e4a 0x148c3cb88608a97 0x113c30b806318de 0x185c0318c4898df) (w 0x41450a844f0a96 0x41620d89d10286 0x28320a1c0630a41 0x1c5c5168e2b0f06)) (q (w 0x4165a589d1020a 0x80a20dcaad0d89 0x1c1c5ce454b8d1e 0x18dc72b8e52955b) (w 0xf3451487291422 0x18a45c44b4b85a6 0x28a451089eb0e52 0x1e343cb879b145a))))))) (q (q (q (q (q (q (w 0x20845e34b898f06 0x1c1c1884b9d911a 0xe3c1884d6585de 0x389e3798e2e9b3b) (w 0x33660ba8cd90669 0xf3464886d70e41 0x69c2044e2b8e22 0xc42726c3971c97)) (q (w 0x15d42854e4f85de 0x41470a8a249cab 0x395e0ce8408820b 0x6c70e4e5f8796) (w 0x398627d850a9c3b 0x387270dc01b1c35 0x386a70ec4df1436 0xa4c34a4e1b9436))) (q (q (w 0x39962d485d29cc7 0x386a598c59b1661 0x101a733c59b0b42 0x1cec2a84e69879a) (w 0x167c70d4e6b8b3a 0x10847124e6d8b52 0x1c5c55644218846 0x28a451089eb155b)) (q (w 0x1e343cb879b145a 0x38545128e258f06 0xa847024e6f93a2 0x36ec0ba8397072a) (w 0x67472f8d311b86 0x28242d2893501f6 0x20843f1885b0a32 0x391c46c88d31066)))) (q (q (q (w 0x28a44f58717079a 0x1e0c3c6879b145a 0x2c50c895f0b06 0x23c0b242a188d2) (w 0x243c47485770386 0x102c1c0839705ae 0x1e3451481051cbe 0x28b41e687971442)) (q (w 0x27ac0ce89d10f06 0x146670a8a250f36 0x257c16782d31b65 0x14e242dc0091432) (w 0x2d340a7812b00f2 0x2740b98135072e 0x20e43e187d70436 0x1ff43dc825f0fda))) (q (q (w 0x2450c895f08ce 0x53e0ce84690016 0x9020b9c3951735 0x1d1c33a86c103de) (w 0x86c039812b1b2a 0x1ff40a787e70fda 0xbd4151885b02e6 0x370c64887630db6)) (q (w 0x2adc5b487cf1b6a 0x20b43ef8ab3159e 0x282428c88291056 0x257c07d819d10be) (w 0x16fc00480051432 0xf3438b87971442 0x28b43c68a290e52 0x28943cd89eb0f06))))) (q (q (q (q (w 0x174a002c9d11c2a 0x3372004c5770376 0x53e2a985dd09ee 0xcc40a781011411) (w 0x192430a820917d6 0x285434c8a110bb6 0x2adc648876313da 0x20a44158acf1566)) (q (w 0x243c1cb81a70812 0x1ca400289350012 0x28844f58717079a 0x1e5c3cd8a2d1452) (w 0x26d415087830f1a 0x274470a8a251cde 0xbbc1e68334800b 0x217c7368934829f))) (q (q (w 0x1a52150ce671412 0x2f8c4cb44678522 0x28846e686930c3a 0x394a234ca290e52) (w 0x1924328899705a6 0x258c5ad45198c3a 0x31bc65e84491c36 0xd744cb8b4b0bb6)) (q (w 0x288439485190e4a 0x1c5c1e68469142a 0x28243cb8e25136a 0x1e6c4f582a11c26) (w 0x1e0c516878d1452 0x27440028e15144a 0x1a4e2b285508a73 0x112470d84fd0a72)))) (q (q (q (w 0x384c5048c6f197a 0xd744cb8b4b0bb6 0x11a450a85190e4a 0x1c5c39483cd0542) (w 0x28a451089eb136a 0x1e5c3cd8e25145a 0x274400287830f1a 0x1670a8a25020a)) (q (w 0x282427e8b5b0aa1 0x159408289630a5a 0x146627e8e2e8543 0xa8650282a11ca2) (w 0x38fc104861b1429 0x21143fb8b27047e 0xb5403b84631096 0x288450288e90c86))) (q (q (w 0x387427084bd0972 0x107420f82a11c36 0xa8600284cf13a2 0x82450a8c331c91) (w 0x21f4593823f1c7e 0x212c42388450fee 0x190c16a807708c6 0x12e45108a0511d2)) (q (w 0x107c70d8e1d09c2 0x1de3a184cf083a 0xa8437886f70d25 0x28940028077020a) (w 0x28a203bc9d11c2a 0x385451280770f1a 0x24d41ee8ac480ef 0x1c742ce859f145a)))))) (q (q (q (q (q (w 0x399c25d8a091c36 0x1de00289d100ee 0x41670a87971449 0x2854150c6510e49) (w 0x26d438b846906ba 0x1e347128a2d1c16 0x28944e881050f06 0x1de03b89971c2a)) (q (w 0x37a450886351ca5 0x1ca416b8b89142a 0x28a44f58e0b0e2e 0x1e343cd85cb145a) (w 0x281451088e90f06 0x1244272849509ce 0x28944e8800500ee 0x1c245c040059c2a))) (q (q (w 0x416294812480ef 0xc3a20ec2d30d91 0x1c146ee44698722 0x1471645398cea) (w 0x16761b08724800b 0x1472349c1ad0811 0x3dc19b47c388a6 0x211627e851e9073)) (q (w 0x3202423c7590b01 0x15c4284484b89ee 0x217e2b9850890b7 0x16f2474c4710b79) (w 0x107c677490f8ee2 0x1fb410e441f8846 0x257e1fb834a926b 0x4ea4b1c3910811)))) (q (q (q (w 0x113c6cd413b87e2 0x5824cbc5230a3e 0x1af24e8c577011e 0x14f423549eb8566) (w 0xf6c3e44a15891a 0x11c1014a1987ae 0x180c1518218958b 0x3c41934b4b8bfe)) (q (w 0x10f25adc2fb06a2 0x1b5419a443d8c52 0x3ac3d84b818db6 0x13f45984b8989f6) (w 0x18fc53c45678ace 0xc641834b318c5a 0x25d41884b9b8196 0x1ca41ce875492eb))) (q (q (w 0xafc26586ba8eab 0x72c0e784688d77 0x3206293896688d3 0x1c1c1c88b8d08d1) (w 0x1c1c2344b8d92a6 0x33761cb890288d3 0x25ac677c52d12cd 0x25bc29989669b37)) (q (w 0x32626e6c78d1b67 0x9c44278cd706f2 0x7240f88223044a 0x25da64cc2fb12f6) (w 0x3cc4274ddd8d36 0x213a705c0c71c0b 0x24a4481810f01da 0x384e063819d034e))))) (q (q (q (q (w 0x25bc30787831319 0x10244148529159e 0x3c448183971c26 0x43c4948dcd1312) (w 0x25ac1a88c9f0782 0x38160638e05022a 0x353e6cd81151a9d 0x2eba442c8850c01)) (q (w 0x366e7028d4f9a9e 0x353e0318e0b1a9d 0x14a4702c79b12dd 0x31c427811512d6) (w 0xf9c1d18bc1064a 0x25ec0e48d4f0686 0x366c4ad835105f6 0x14b46ff896a9a9f))) (q (q (w 0x3cc4278c5112ce 0xe8c5dc8c1501d6 0x31f46e6897b0392 0x353c5e7835105f6) (w 0x3c466e84089b37 0x1e468d87f5105e 0x325a66ec61d12ce 0x9c41f5884f051a)) (q (w 0x240c46f83ed01ce 0x6740d381af1252 0x237e4bd81c90326 0x9161228cdd129d) (w 0x2ea64cc1f71931 0x1c920acc0bf02b2 0x26241e088df048a 0x2f0419183471b9a)))) (q (q (q (w 0x31f417d8d9b064a 0x9166a78bcf06a2 0x25dc2ad822d096d 0x2b3c4638c230e8e) (w 0x162c67b887b1102 0x26044b786750c6e 0x32644a787990f36 0x24a41928bc1068e)) (q (w 0xdec4c6872907d2 0x9c40fe89730e0a 0x2f3c122895b07ca 0x25ec6a78c7d0392) (w 0xd4417d8d9b0646 0x180a0e4cdcd1312 0x7440e68719087e 0x331c5df8cf6848b))) (q (q (w 0x25cc16987050cea 0x18743288649129e 0x25ee1a8872491bf 0x19d467b8c3b0e8d) (w 0x7346924bbf92e6 0x3cc5904c998396 0x1f6e08a87da9643 0x288a66ec53712cd)) (q (w 0x2612692c397032e 0xbec590498599ba 0x65c2044b21869e 0x315e1148c5699bb) (w 0x259a0e4c1c91309 0xc9a122c61d048a 0x1e344c24d4f8df6 0x382e299896e9b37)))))))) (q (q (q (q (q (q (q (w 0x36ca640cc8112dd 0x35743004d9b9b36 0x384e1ae82a09abb 0x7244ab871b12ee) (w 0x23045b586c89c2b 0x1a644b3864309aa 0x1c740e681251be6 0x1e0c4b7871b12ee)) (q (w 0x253c3c0898105a6 0x26343c2895b1c2a 0x2dae0e489570e2e 0x237e32688df1301) (w 0x20744b387f51181 0x26044c682d3178e 0x73c0e687970f06 0xd744a781c912ae))) (q (q (w 0x38566d9835b12b6 0xf3470dc81b0ec5 0x73c0e68729178e 0x366c4c481c912ae) (w 0x1b2426a89669c3b 0xb4c66387f71146 0x106a712c7811302 0x19d44b385e709aa)) (q (w 0x7440e589730e0a 0x1c9220dcd9b1312 0x385420d8e2d8cae 0x38fe3c089808837) (w 0x106e712894f0836 0x106c712ce151cb1 0x392670a87248837 0x24a43a485b71a85)))) (q (q (q (w 0x1b2c1e083cb0802 0x208444d88c71c06 0x179c441887d1102 0x25cc26a87050cea) (w 0x7440e5865712ce 0x366c4c481c912ae 0x106c34c8e2516d6 0x1bcc28f4d439c92)) (q (w 0x3dc49485b70ef2 0x380c19b83c10796 0xb4c66387ef1566 0x106c34c8d43129e) (w 0x7244ab81cf039a 0x25bc71f8e2516d6 0x4944a7441b8f06 0x1c943d086590ca6))) (q (q (w 0x16fc6cd8e150a26 0x2602494c41b07fe 0x1c943cb88df1bba 0x263470e892912de) (w 0x2dac6cd89890836 0x1e144ad441b9c2a 0x1c145df49298836 0x221468d4bbf92e6)) (q (w 0x253c4bb80790d36 0x7440e686570c92 0x3c448148858c3a 0x26242a9855b1616) (w 0x160c6114cc79b36 0x331c4428bbe9a37 0x24a44c6872916d6 0x1c9430e8d9b1312))))) (q (q (q (q (w 0x256c70a87991302 0x256c70289670836 0x9144bb441b8836 0x1e0c5e3898c848b) (w 0x7244ab81cf039a 0x912442c79b12b6 0x2074445872511be 0x26243cd895b110a)) (q (w 0x91620d896b1b36 0x260416988c112cd 0x256c1ae894f0f2e 0xcdc40e87f506b6) (w 0x91420d896b0202 0x7340e4895716d6 0x161c3b041c9839e 0x72464042458e52))) (q (q (w 0x7264c2841b12d6 0x185420dc4c317e1 0x33dc33a8980910b 0x187432b865912e6) (w 0x237e0e489530e0e 0x24a60e4846912a5 0x1fd464c4b6b962a 0x19043904bbf92ce)) (q (w 0x331e3568dc49903 0x143a67bc3570e49 0x3645634d438de6 0x2c5436b8312958f) (w 0x2f1c1e6881916c2 0x254c0e581cf039a 0x19346634b618392 0x2e360e48b8c998f)))) (q (q (q (w 0x259c4bb86311931 0x3a44278dff089e 0x2e1c2a98b0b1c1e 0x2d644ab88cb1206) (w 0x1ca42e287bd0fe2 0x1c1c1c8846916d6 0x1e044c4896f131a 0x73c0e6878b0f2e)) (q (w 0x33bc4b584f70396 0x2e32234c1c912a6 0x26341e689890366 0x1e044ab878b12de) (w 0x253c32c8cf70f2e 0x364286446988d2 0x256a5acc42d0b8b 0x36ca234c4690f32))) (q (q (w 0x1e347054b8d8f36 0x24a46e689889933 0x259a494cb8d12b6 0x2efc4084b8d8c86) (w 0x11a44c08b8d1252 0x259c3c18e0a9253 0x2dac64c8988971b 0x2e344c68b7f1032)) (q (w 0xd7c4ab895b12ce 0x73430e872519ee 0x24a44a781c912a6 0x213c2c185dc977f) (w 0x383c06c80e916c2 0xe3c481857f1616 0x1e344b781b3167a 0x2dfc40c8b6b1312)))))) (q (q (q (q (q (w 0x7244a981cf039a 0x256c67b895709ee 0x33bc4b5872506be 0x26320e7c929129e) (w 0x382a0e7c1cf171a 0x17a44c4842d10be 0x1804443887d11be 0x2e344c6869b0e26)) (q (w 0x25cc4b389770e12 0x2efc0e786570ca2 0x72c0e68929129e 0x26040e4895303a2) (w 0x33bc4b584f708d2 0x72e27b8ca08393 0x308a0e4c1c91309 0x108c2ec41cd95e2))) (q (q (w 0x7462518e62839f 0x34e2211c351193d 0x13dc71e44698c42 0x17660e189d08947) (w 0x285220fc713083d 0x37c062484f8cc6 0x37e38b8cda818b 0x33c246fc62b1975)) (q (w 0x1c2447549038c3e 0x24a631a8a2e91d7 0x34a239ac7351425 0x6746dd494f8e0a) (w 0x255e00b8dd692a7 0x1d52268c0c709a1 0x1c4450b47558e0e 0x259e1e68b4892b7)))) (q (q (q (w 0x120a4b5c1ad1715 0x68c6d54483890a 0x1086385842092df 0x28aa4b9c6271c55) (w 0x1c2440649778e16 0x2576385895c901b 0x2eea4c0c7051a59 0x1e6c63a4985859e)) (q (w 0x20400780829313 0xba413082ea8103 0xba63128d628107 0x35ea175c7131205) (w 0x1c54122490389f6 0x256e381895a848b 0x2622210c6ff0841 0x31c622498986a2))) (q (q (w 0x27463898d5c931b 0x175c0f187090bd1 0x72407080da9427 0x30c0288b6281b7) (w 0xc4c187829b06ce 0x1ef45bd83370476 0x1c6c17788210fee 0xc3a070c1c90422)) (q (w 0x1ef4070823b04ee 0x38610882ef0fee 0x347415387ab0475 0xba4108871b0c4a) (w 0x14406187ac8f57 0xc4c2f48337005e 0x1fbc58a887d1566 0x1417787090fe2))))) (q (q (q (q (w 0x78c38d85d7065a 0xbe0e482110c4a 0x1ef407080250625 0x386196800505de) (w 0xa422b848b0861 0x38444185e90bce 0x200441d802f047a 0x84431286030e12)) (q (w 0xbbc3d585d70e36 0x724174866503c6 0x1ccc27986ee805f 0x2144404843089e7) (w 0x13cc40347338916 0x122c13c802f0e66 0x220c2f485e708ae 0xcb4002870901c2))) (q (q (w 0x8ec17486651982 0x1894301823d009a 0x7242eb871b0422 0x3860f48312809b) (w 0x1ae109806b0479 0x1c241898e310bd1 0x13ce32b825688af 0xcce1b383690665)) (q (w 0xa6c1b4cbb10c01 0x17b421c4733853a 0x10fc2ff47ab808e 0x34d2404c5d7100f) (w 0x21ac2cc4a1594d6 0x2c1428545998ff2 0x7be13a81ee90d7 0x2c8c53686391479)))) (q (q (q (w 0x28ae3b586fc942f 0x27b2517c6b50ef1 0x19b461c4b4996ea 0x135c51e4b618c36) (w 0x15e43ae44d789b6 0x203643e880c89b7 0x101a599c3f91665 0xf3438b82ef161a)) (q (w 0x3ac50e8902961b 0x2b7e56f8720943b 0x442d2810b132d 0x30ac3b34b63803a) (w 0x122c33c87c896d7 0x122e0e485e90bce 0x2dd6397858d0ec1 0x1f220c4c1bd0311))) (q (q (w 0x2e2e0e4858d0b22 0x2e364658833080d 0x2ec627384e10029 0x30a25ddc6f70a1d) (w 0x72462a4bbf8392 0x25fe0e4897e9853 0x32615c1c9196d 0x7241fd400d8392)) (q (w 0x1ea60e487a887f7 0x20023d6c1c90f59 0x72440148018392 0x1ff60e487fc9007) (w 0x1ee23d3c1c90f4d 0x72412f47b98392 0x1f260e487c884bf 0x32e216cc1c905b1))))))) (q (q (q (q (q (q (w 0x7246df4c398392 0x28660e48a18988b 0x395a0e4c1c912e9 0x14cc4cd497587a6) (w 0x31d629b899a98ab 0x33da5eac6e117a9 0x1a9453c4c998cae 0x68c5c74c9f8d42)) (q (w 0x162c3b286d717aa 0x13dc5284cb787a6 0x2a5c4918529161e 0x162c55380e30a6a) (w 0x32e665b80d907a6 0x28c265dc5410b79 0x326448c4cc19616 0x15fc6604cdb9216))) (q (q (w 0x77462a8a4119b6 0xaa43eb825f03ce 0x33e40ba8179026a 0x38c2948533023e) (w 0x68c2c583d301ba 0x1f7c55980d90cca 0x1d9c0d184091052 0x1d943988b2b154e)) (q (w 0x32e465b83d30b16 0x1b5c5ea81a31812 0x4d61e9858b0eca 0x5da0bcc4410c05) (w 0x194467b409d813a 0x154c5a689e682ef 0x38c485850b161e 0x1bdc67b8b8f01b2)))) (q (q (q (w 0x28da154c6511bca 0x339c15486038a66 0x4d436a87130e2e 0x162c5ea87670d32) (w 0x2672154c3d30346 0x28d2398ca4703c6 0x31540f187d78a66 0xaa460486031be6)) (q (w 0x4d436a871319ce 0xf4c3b38bd50d32 0x236209ac1a30b16 0xf4c09a82a99ab6) (w 0x1eb43f441358346 0x1fb410c47e983da 0x16443b342198ffa 0x32de26a86c89657))) (q (q (w 0x7c00a801b1151 0x1bac3004cb994ba 0xf6c70d8b7a9983 0x147a66dc2150d4e) (w 0xc4a677c4ff021a 0xe412b4cf183c6 0x7545d6425b84b6 0x1f1c432855e975b)) (q (w 0x265c22985229a53 0xc4401687e89a5b 0x12ac36247e9861e 0x2b3c35087611a6b) (w 0x34e645b889f115e 0x185a6adc34f174d 0x1aa26aec227089e 0x87c5c146a9853a))))) (q (q (q (q (w 0x2e0e1ab8349068a 0x2a726b1c3ef0ef1 0xf2c19a8d7b95f2 0x36ae079850e9b37) (w 0x1d8c11d8b6911a5 0x1c5c34d862b0422 0x49465c4db38e52 0x1c7408083349b77)) (q (w 0x8bc30d4dbf85de 0x375e2988a3a9b9b 0x2a1a6eec5371475 0x16c5f84dd79bae) (w 0x381606c8afc9c07 0x184a705c1e30481 0x19b470ac61500ce 0x37745434e1b8cde))) (q (q (w 0x33fe2278cfe9c3b 0x3896543852b1475 0xcc2715c21116f5 0x2aea71ec21101f6) (w 0x14d465c4abb8e52 0xa1e34d82869c7f 0x1d8c553858f1851 0x39464608a3a9c93)) (q (w 0x11e423985311971 0x2cec3904e5388fa 0x13dc3e14b3b8e52 0x35b43024e578bba) (w 0x398e33e87c89adb 0x32e4733c5271475 0x39b623e847908e6 0xba737c211047d)))) (q (q (q (w 0x38ac18783d704fe 0x2acc58a871305de 0x21f42f387ef164e 0x18942eb81e30fe2) (w 0xd0c6f883449ce3 0x39ce738823a9be3 0x19bc33884f70df9 0x14cc51d4e7585f6)) (q (w 0x2a1c3cd8cb91cef 0x11f423c84731bba 0x78c5d4834288e7 0x11f611f82410412) (w 0x17c25d4c7290e8d 0x994562c5f3158a 0x17da73cc66f0cd6 0x91c3924e7b886e))) (q (q (w 0x19b43288615048f 0x297273ece1d0cde 0xb9c3268de50f2e 0x19b41328e1d1cfa) (w 0x39f6239866f04d6 0x161c0d981011abd 0x357e0ce895c8b0f 0x316a73fc3911515)) (q (w 0x247a62dc66f0cda 0xe441c78a8b09b6 0x13dc42f44db938a 0x3a0e27b8e0e9d03) (w 0x6742054e858ae6 0x2cb428f4e8787a6 0x2a0c17288f69d13 0x23dc17287a29d17)))))) (q (q (q (q (q (w 0x11cc4fd8a5d036a 0x1f220dac75f0e3e 0x121c13f8dc11b7a 0x351c37386e30e5e) (w 0x1a6c6488c830d92 0xb0c50d86610c4e 0x2acc73e8a770e1a 0x27ec1e68acf164e)) (q (w 0x16dc3bc47a388e6 0xbec1a14e8d951e 0xf3474689449d1f 0x19b433883c10796) (w 0x341e2ba8d069d1b 0x2e3c559811f0669 0x29342068e8d1052 0x6cc17787070722))) (q (q (w 0xd744f089c50a52 0x11cc4fd82c306ae 0x2a2c3c18a5d0e4a 0x3a466ee8a870ef6) (w 0x1c6c749ccf713c1 0x2a1c73e8a771d22 0x44c1a44e919bba 0x2bce57984069d2b)) (q (w 0x2a1a143c61f050d 0x2b225f1cddd17c6 0x102c3b4882f0b86 0xb0c3c68a5d0366) (w 0x27ec73e8a770d36 0xa1c30f8a8b08e6 0x39f453b87130586 0x37745438e91151e)))) (q (q (q (w 0x1e2c73f83108b87 0x1c4c1778335023e 0x11cc4fd8e7d14ee 0x20ac5598b151d26) (w 0x23dc0d7840b1052 0xb0c2e18a8305ca 0x2a1c7488a8f13f6 0x271438484731bba)) (q (w 0xf3474945c397c6 0x17cc126872491ef 0x2a3c47b85c314d6 0x19ac6ee8a871d22) (w 0x170e23989fb0cde 0x161c564c4f71499 0xc5c37e879714ba 0x19c42f98e790e4a))) (q (q (w 0xb9c161866f0cd6 0x11cc4fd826b04ca 0x29742c3812497c7 0xb9c16183610f2e) (w 0x27ec196826b04ca 0x39ca2c3c9a708e6 0x189410881e30e12 0x1c945f185869ce7)) (q (w 0xbc41798c2a8b0f 0xc3c69b823b17c7 0x20b43408b1516d2 0x78c2068b991056) (w 0x1ca41c887070c4a 0x29745458a6b0366 0x19843cb878b1cf2 0x29dc4fd82c31436))))) (q (q (q (q (w 0x99417389a71cfa 0xd444e2826b08e6 0x170c392858713c2 0x1e1c72945879c3a) (w 0x170c1738587151e 0x28ec239826b04ca 0x394c3c08a869ca7 0x170c1738587151e)) (q (w 0x161e239826b04ca 0x29322e1c7010e41 0x1ff2729ce8d0a52 0x38720f5c1eb0fce) (w 0x39fe73b8a5d0f06 0xb9a748c52d1475 0x11cc13582650da2 0x6cc2054e938b0e))) (q (q (w 0x297465b88a31066 0xb0c1438a8b0f1a 0x195c53587130c3a 0x1a6c23989fb1476) (w 0x161c74986591506 0x39f453b8e7f151e 0x251474a89e09d2f 0x3a561e083d3079a)) (q (w 0x2a3c23989fb1d2e 0x161c74982531cfe 0x19d43c68a8a9d2f 0x226465b86c714ba) (w 0x18741618807164e 0x29ac2eb8a3b0e26 0x1964541869b0cae 0x39fc54785871d26)))) (w 0x65bce7d14ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,8302034746649542385821),(6,1769950938648330244),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(23,886396201694690895436865437737),(25,128450877253388956818538501),(26,7674638256168252850309),(31,125355601207437),(38,59488956659663841706005026728650768388),(40,108203214755541699262603271),(53,10920940922624901677063),(59,13134550210372281212969),(64,11275468937),(65,1080969475564830864),(75,108313439240333),(78,389327891109150983242244042177918917541894),(88,113260906021007),(98,124824616379946375282081811),(106,100067639189659),(107,968373436358566035),(109,1823994134915096582),(111,14093884489946423025695),(112,93091568209844249846513669),(130,125356473065513),(146,1026920227353051177),(152,1130504673687797908),(153,1896033036785582088),(154,4685909879624235917343),(155,1270082716897075218),(157,77078245219249011094184093),(161,968389381894496391),(166,628941247846620404402334777502),(167,93696437024588977114882070),(172,62870636581021727692275848),(174,66800826099900788803485832),(184,5760439563852157033776580529463316),(185,114852565098911132782436397),(187,136904701305001),(188,886400735277397600362601693191),(194,17046683745),(196,68010268423848631332905102),(207,108202698242201285109932073),(216,4624854909797813294788254985568404),(218,71032656840934537194053665),(228,419247152002633912475140212974032112369668),(229,139103322169492),(230,13245334269153927553118),(231,224307217989731),(232,138554573168781),(245,262460819671553603842240454660),(246,10773348923201055662084),(247,10773348927599706152964),(257,810742502202318980),(258,1026915284316102788),(259,1026919682631049348),(268,262460819745340580137078677510),(269,10847144907794660253702),(270,10847144912193109417990),(279,819750800968704134),(280,1035927981531660455),(281,1035923583082487942),(284,136902150701153),(290,14093884498193632993367),(291,1121523862443729063),(301,8560118009301034123397),(303,1806001728584532012),(323,314474553264290111771061502000),(336,136904701313193),(338,11437512780695877312527),(340,1724914395572043808),(341,128452426897000134244352014),(364,277330607695589446404865884176),(367,72845455265533976401526924),(372,13208364209366676987945),(373,13208440776058035019846),(380,14646976032994075500562),(387,837769598330101906),(390,1387141674136010772),(394,14130714927699797540944),(408,1396149973036613654),(409,11437512783995016241190),(412,9187442420738211446838),(413,128150822743997068924469279),(436,7261870196599025378302320429162534),(438,1013428127752511638),(442,1121523314164293729),(443,5152281742740121736583994464714894),(445,1148524020133961878),(446,999917328669073543),(447,846777897163235461),(464,117268165960611931365933084),(465,8633945525140149616802),(466,8633945525139679756445),(467,9335106449725394895010),(472,2535603293493525574025291447631910),(473,1071984270167023814),(477,75264413966151874183225470),(479,314474553079800153585719427120),(497,120897230824728158263427102),(501,1053947328648847525),(503,9408893424920318804130),(509,1842008532686258180),(522,20771581045703949374912865425217019933),(525,131406002446470),(526,111225344864159681416273961),(527,13208440776058102145091),(528,4686036011203080773682),(529,1121500773102297223),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(536,1459208065542299652),(540,125358017388676),(542,108203214796074095909396553),(547,12027664488512367419398),(552,3137893),(553,126457663250566),(555,257522057164172478927826354196),(563,1135039063399170237),(564,13208413752811003355174),(565,15053020595190753755202),(567,923326993851793540),(569,1925313),(570,932334193106534532),(573,986377388634980484),(574,49186202680771577708114027105629839368),(575,119860593524899),(577,37783433336941040001228877),(581,32519705027659348935003224510071125509804759826468),(587,594278926303732231058777817224),(593,140202162643094),(603,99515802632220),(616,7932915186250788618268),(619,131947905556497),(621,619041354937030528496690536509),(633,75264081708555524902273188),(634,1787978535861379090),(652,122060489285767),(668,13171538280711226884156),(671,14093884496543291547703),(677,71637304344289428509073540),(678,123709487816852),(691,1139534415481462938),(695,1139531116677685405),(706,119688342092277903713206338),(707,15772483761),(716,2555846082366163931527589801771038),(718,9187523489386238214312),(737,1693419988264484965),(738,14094467093),(748,8301958157414907936913),(750,14899929223),(769,15435874401),(773,131407277514886),(775,14093884498192089227295),(833,13429734148748914294828),(838,9335097462319832473764),(840,1135039063399366828),(841,11806353092076257116189),(842,1135039063399170220),(843,1135037413527748780),(852,13503521126143398363185),(853,13503584176538181550126),(861,131957436235919),(862,1144046262788145326),(887,130568490055422470280331314),(920,8412679160296561352741),(921,7261870196598804012843447135625254),(922,77078282130749907755303060),(928,1144052860663316666),(938,14020097521897922011165),(947,1720444884026638398),(948,38387453479834795660148768),(955,9408857413717297979570),(977,8377546361207976546757778445148215),(979,1751958533056086060),(980,1787965337157812228),(981,128106796458149),(982,1823994134176776196),(983,3318039),(984,7748447747163028619411),(985,579411555725583813176189960340),(986,126035128903311657187844116),(987,3121461),(988,1769972931565568044),(989,3514653),(990,3547445),(991,67102393593621030745907350),(992,3318029),(993,8486502191235264528518),(994,3318031),(995,14352044320389790793794),(996,262470492037476332793191841836),(999,3449113),(1001,3514649),(1002,3547417),(1003,15301640289),(1004,3318043),(1005,7932928714643804070023),(1006,3547421),(1007,3383583),(1008,3514655),(1009,3547423),(1011,3252517),(1012,419247151880939454853230208444748456411142),(1014,3252519),(1017,4612194980714644938793),(1018,3481897),(1019,3547433),(1020,14499618272979467206722),(1021,14942340130748496445506),(1022,1783483730447679532),(1023,126035018231867610875183154),(1024,1819512527466643500),(1025,1842030525603495980),(1026,127243944051482240049889330),(1027,886400735498763035597200875593),(1028,886400735498763035597402202185),(1030,1032535084037082625523725967380),(1031,115154169283443240294711316),(1034,10920940906132697063462),(1035,2548009),(1037,3137847),(1040,3547447),(1041,14765670421),(1043,257511175503540295367743766536),(1049,3547457),(1050,3252551),(1051,950362887817699476),(1052,11437661434118532382758),(1053,3318085),(1056,3318087),(1057,3318109),(1058,122060489285782),(1059,8744765618765524730012),(1060,3449161),(1061,140202833797270),(1062,129202415255684),(1063,15053034108739421585474),(1064,14610298737421724516418),(1065,80273342496875),(1066,756685010740740136),(1068,1026900988382969956),(1069,123709152665796),(1070,13171484235866900856880),(1071,139103322128580),(1072,628946084066479763374172848263),(1073,729663412976517192),(1076,864771401797632064),(1077,8117513257767505510534),(1079,1134987379439861884),(1081,2292179711696774801765023678332960),(1082,3514721),(1083,1143994578694602878),(1084,1080944183911415920),(1086,3416421),(1087,3449189),(1088,3481957),(1090,70126220951341722831732870),(1092,3449191),(1093,3481959),(1096,2271899778577775274351287710793772),(1097,13540387581146570522690),(1098,963850593599782998),(1102,2393604140929220610521119093817382),(1103,3481969),(1104,819735405523927094),(1106,124826092412252981700476978),(1107,1035908187637710950),(1108,1008886589873487968),(1109,810728206269186100),(1110,657604719426961424),(1113,3121529),(1114,80273342496840),(1117,70730683699002957085638806),(1118,38388006967746293204910118),(1120,10920981438529343397926),(1121,38388006967746293205008422),(1124,15790975927630359339028),(1126,3137845),(1127,38884340957047103400135936313234882695),(1131,828762946816958503),(1135,108203546837467422882455593),(1136,299617157098853693286259228704),(1140,9371954918370355814558),(1141,107598382910851808959569961),(1147,75264303285653340420579391),(1153,15302303891),(1159,8265145767599376162974),(1160,126034354072493372836585513),(1172,111225787599526599590420497),(1178,14647174191377277050886),(1179,711649014467035166),(1191,14020088513049668231213),(1193,10551960984264655495182),(1195,126458266828947),(1197,4464580473187998277652),(1198,314473344264642967556124311583),(1199,9408663734191356371094),(1200,1134992872366907445),(1201,11806479192865823432736),(1202,125352446599209),(1203,15237582613718174720038),(1205,37783433390982034291671069),(1207,4685968444011913281567),(1209,945899833727092297571810943031),(1210,1441221704109490207),(1211,314473344264642967556929617951),(1213,136904768413877),(1215,419247152002633912475140212974033521770502),(1216,940942028867007175288410374204),(1218,37783212016539602115731488),(1220,5152348602384162128301071193669767),(1222,118210788761747),(1227,8523395679379461947524),(1228,68915560935102388437680265),(1243,1117012568181407864),(1256,314470019275912684102266372134),(1257,37783101282034713109110825),(1269,1144046262788145329),(1270,14020088513050473963580),(1283,8560329705973257527465),(1285,9408893443614701092999),(1287,2576175538829464527169595507990557),(1289,107598235332395619655786537),(1290,1026940575633997924),(1291,131956697145449),(1292,2576128490155799620174094440783916),(1294,101167217844371),(1295,631420148985217471730276384918),(1297,299617157098853693286393544736),(1299,1116972980930379896),(1301,1148549311787319474),(1303,9408965504507206680751),(1358,11806208974138932191261),(1359,626473226892776309469433274421),(1360,828761848849604741),(1361,855785096552554646),(1362,6936804533563372576901),(1363,14093884498194169839678),(1364,14093884498192558907423),(1365,6383316631413488566420),(1366,38388006967726499579748405),(1367,1148536116574019782),(1368,7261870196598804012851693875413014),(1369,3383607),(1370,7121271974300132548756),(1371,3416445),(1372,1071984270166614182),(1373,115457101809206640602046526),(1374,8855473082259450224692),(1375,544759509646406076895413289100),(1376,11437535333329435811862),(1377,115463853326544816277217311),(1378,71335183677961894102401192),(1379,14764515349),(1380,15772311638),(1381,11437512784544503603222),(1382,115759001155155279460712518),(1383,3383679),(1384,3137917),(1385,56826191963905616159858828),(1386,3121521),(1387,2535603292889062664220725840937040),(1388,11363716799950764785693),(1389,136897519943744),(1390,108203214782563847118823494),(1391,1724945185656176744),(1392,9150310206077084893214),(1393,3121473),(1394,136897654390848),(1395,12950091770787864870978),(1396,4612235510911798231069),(1397,69277555032128),(1398,2548021),(1399,9408668240540568117398),(1400,3137895),(1401,1391648023146627120),(1402,3137857),(1403,8412562077158187901096),(1404,2629943),(1405,1080989263283986504),(1406,11363739315200122454036),(1407,3023207),(1408,846777897163399315),(1409,103366442524819),(1410,896315842521899142),(1411,6936804533563641110676),(1412,1144014365272825887),(1413,14765711508),(1414,38385793119740276307787798),(1415,139102315061396),(1416,14899929238),(1417,1144046262788087982),(1418,3416373),(1419,9334881264245931221125),(1420,38388006850631808615448607),(1421,279804976653788186213557207060),(1422,118210789007510),(1423,3449209),(1424,100617462030469),(1425,125352446664809),(1426,1026920778719633462),(1427,3383655),(1428,2941285),(1429,14093884489945752133694),(1430,950360688727212182),(1431,107900983300638041969311782),(1432,1080990362527146057),(1433,77077212287142677800280218),(1434,314474553079777614144353992736),(1435,101166009729078),(1436,72846340961476933524832328),(1437,314474553374993101358482817084),(1438,38385793119740276106379296),(1439,140204443664456),(1440,11400650854583918886972),(1441,309521886338902304169849552916),(1442,138555311251631),(1443,2576175539735826751410799137669158),(1444,63145550647122476797166260155119534116),(1445,59488916131983744046680402108340305926),(1446,314474553190408538990710325280),(1447,2531625),(1448,2629929),(1449,1017933926738911410),(1450,11474437830878757224508),(1451,11843372712352948125756),(1452,14093426709),(1453,1121496924677243037),(1454,2271904730338006202848682145497134),(1455,15532901661179784798246),(1456,631419243840446821342454792354),(1457,1040455223410417811),(1458,623994323983129723818510745796),(1459,9335106447525834768546),(1460,3449129),(1461,314470926191642825358326612016),(1462,115461875015701),(1463,623994323983129723818510745733),(1464,11363716799950899028004),(1465,15385147574505182167100),(1466,14093884494345342246999),(1467,828762948898160788),(1468,11806488200064608370720),(1469,11437512784544503603238),(1470,62871706505693199774892168),(1471,11437553318590417379366),(1472,1396180210076278806),(1473,616564868735153834017265303702),(1474,1139534965237235890),(1475,14020097521899197399100),(1476,99516138307731),(1477,2576128491667288936085707345477676),(1478,1715907196317302832),(1479,287221736446443471758726266900),(1480,1040449725516660871),(1481,833265998501306502),(1482,1148555905367113890),(1483,11843372712352948256828),(1484,37783433354935644281241632),(1485,837771247731761301),(1486,13245334237813953413158),(1487,810733703222796349),(1488,114852565098911131373248581),(1489,1040449725516734599),(1490,138553766912117),(1491,846777897297813668),(1492,14020097521899197530204),(1493,15975411826677053276198),(1494,8634116660276118233255),(1495,1121496924677243028),(1496,8634089656273022886021),(1497,1040423327975784488),(1498,107598936367221066481573956),(1499,1080989261941514281),(1500,8633927506343123763357),(1501,124809335308436),(1502,9408830389920510238877),(1503,2150128559605231334346751075393563),(1504,1121499673590669445),(1505,92370050818182),(1506,828761849185280148),(1507,11437553318590417354790),(1508,79172421296209),(1509,1121499673590669476),(1510,92368641007625),(1511,1121500773102297238),(1512,1396185707164516383),(1513,105563586043937),(1514,1720444882952634419),(1515,1873533183140954144),(1516,579423947990079194407487381654),(1517,11437512780696078565398),(1518,14094073949),(1519,14093623317),(1520,15237582613718174720022),(1521,2150190453584401461496005454520324),(1522,515041393987172077984317317256),(1523,1044961022799282309),(1524,15033172055),(1525,314474552304843223513463832608),(1526,9408965508355497320607),(1527,89464237222577360865640456),(1528,117661570228358),(1529,66497856775239681491239059),(1530,62870636653085369849487502),(1531,14020088509750529458227),(1532,123709487833238),(1533,125908846542981),(1534,762637562868388334203147034674),(1535,10920927395334150496294),(1536,137454121574547),(1537,1148548761762881695),(1538,819741998432395327),(1539,1144038015242321948),(1540,287221736446443471758726299680),(1541,114852565098911132782731356),(1542,124258908332187),(1543,114852565098911132782338093),(1544,11806208974137992675345),(1545,7084252354570109820981),(1546,623979815286658158755778363540),(1547,19647332212727234408218646),(1548,8302025743298779676831),(1549,8302025743298712887456),(1550,15034138720),(1551,139652339056713),(1552,140204444401760),(1553,14093884496544566927454),(1554,14430011540),(1555,1441220604597764125),(1556,314470321470415540720478142508),(1557,2150190453584585897409895756611588),(1558,2576175540341064627155384631164976),(1559,576949881706115761722038304918),(1560,1144019871287582878),(1561,1121523316177813670),(1562,117658348609669),(1563,66497856833787026402869393),(1564,1787965339640979460),(1565,3121509),(1566,13171538285660035973180),(1567,9298023809294114586780),(1568,1013428127752904902),(1569,123709756727494),(1570,421967749342159459622661963987299036446724),(1571,118210789040275),(1572,14430027926),(1573,9150553435095270719608),(1574,1144050653183565944),(1575,9664012297),(1576,896317493198864519),(1577,13208332683068834390054),(1578,11275083816),(1579,8781695141208258961583),(1580,569516195697485668369336287366),(1581,1058473471284535465),(1582,34156139369260885760835601),(1583,14093884498192089145375),(1584,108203399286036679835312198),(1585,136904701681848),(1586,8523251547150365376687),(1587,126451958226985),(1588,1044962122310688903),(1589,1715907196182986784),(1590,1022420481855627428),(1591,75264192600716641195188359),(1592,8523224525002509566087),(1593,67102393539577835217404049),(1594,11275280424),(1595,9298023808193663434908),(1596,8449437547608159715461),(1597,1076461478293684399),(1598,828762948898250902),(1599,108203214782563847118823462),(1600,13872496543863466237993),(1601,111225861386506744800010288),(1602,1148555358832672879),(1603,1080943079768596521),(1604,828762948696850495),(1605,16643981409),(1606,631420148985217473379543826582),(1607,66497856797758229383905413),(1608,14093884496544566927422),(1609,8855301943827497287845),(1610,5152311453301138413230828601655444),(1611,6494006103054195196039),(1612,136904567087273),(1613,16643981399),(1614,1080943080238358569),(1615,1080990362929848399),(1616,139103322128532),(1617,8855301925678172479529),(1618,14093884498194169970750),(1619,9297978754048064987190),(1620,9298194926832661831741),(1621,1134992872836702269),(1622,131949516365865),(1623,14093884498192089202719),(1624,846777897163571333),(1625,4624934140076169162931527503552660),(1626,126035128867289459990429732),(1627,136904969691223),(1628,1008926177124515936),(1629,9371954918371362455710),(1630,70126220951332925597876358),(1631,138003139313814),(1632,108203214782563847118413862),(1633,11806425149670160670752),(1634,1657386792460812336),(1635,1148554810352263394),(1636,11437512784544503349267),(1637,1396180759832092691),(1638,7121271975400583717014),(1639,1117018059497611305),(1640,869298094457921700),(1641,59545574077252983581696132),(1642,887303695062114436),(1643,15436906723),(1644,2393557084698662332589892580884502),(1645,38387896309799845997486127),(1646,11806208975238779363357),(1647,120960373399709),(1648,139102315258013),(1649,120960373399685),(1650,74961333834901890245099640),(1651,2031713),(1652,981897982156210240),(1653,11437535333329435811878),(1654,1144034165945630846),(1655,122060220588179),(1656,93091568209844249846685716),(1657,435807185773826451725500874887),(1658,869299193969549462),(1659,136904768413865),(1660,11437512784544503603231),(1661,115758115495227372037423126),(1662,107599010140684363347304516),(1663,8523395679382683246727),(1664,1711506404651393084),(1665,14020097521898996146236),(1666,68916889231285583149793437),(1667,123709488013469),(1668,14020088509750529458235),(1669,14020088509750529450013),(1670,9150553421901131186296),(1671,14093884496544902029359),(1672,74960485212607560323203220),(1673,968389381894627487),(1674,122060220588191),(1675,13134604256868827963428),(1676,9298127387684947132540),(1677,14094316844858177626215),(1678,108203214755541699464142895),(1679,4464643552723396763715),(1680,1459210814321369092),(1681,107598678076773038438522948),(1682,2535600817613557656686692804059165),(1683,120960709066900),(1684,262472305979671133941301526556),(1685,11806488233050628382752),(1686,67103316016394208050987140),(1687,108312969494662),(1688,11806479192865621934111),(1689,89464347758918367367462917),(1690,111225344864161882050388047),(1691,10920940921525859852293),(1692,933445177517486532621052477519),(1693,9297974246605583335548),(1694,990910128676315293),(1695,7932955736241568268447),(1696,118207567093831),(1697,138003474841748),(1698,13134604256868827963460),(1699,14093884494345342009403),(1700,9298167939327006572692),(1701,8892371093253319286929),(1702,15053047628335000698926),(1703,950360688592978068),(1704,8892375605650314944687),(1705,981902380337037398),(1706,1855518784765689888),(1707,1148548762098712766),(1708,74961592138865116760277112),(1709,846777347407683748),(1710,8560329705974398263431),(1711,38387859407305049750503455),(1712,255035295425001063863829135382),(1713,631424986680973997978596769954),(1714,11363757332347545362452),(1715,15237582629114894598206),(1716,89464348038150891455676424),(1717,2535581006341135292622127065735221),(1718,7261652348470038079608838326902822),(1719,11474446839726003904543),(1720,4686035998005652668447),(1721,115461875736723),(1722,628949711544901366863113920680),(1723,1121496924677243013),(1724,125358419640452),(1725,11474167580812160262173),(1726,1080987069898653895),(1727,314474553190408538990576066592),(1728,2109625634075198725154377962881032),(1729,75264044833085625088704680),(1730,8191322758107861598354),(1731,1144052860663341242),(1732,8634103167071704154309),(1733,8634103167071972606100),(1734,13245293703768039637030),(1735,309521886338974364513270726688),(1736,14093884496544365264951),(1737,38825129559574344707721234465485113576522139844649),(1738,14429167637),(1739,1004420922859913246),(1740,1400637077774827528),(1741,292173496529775496914805170198),(1742,93091568047714663261249556),(1743,14093884498194169970782),(1744,31133566412661804285370376),(1745,66498484090639526938181777),(1746,70728949664524332602507421),(1747,14362091606),(1748,38387453479834794720493599),(1749,990907379897245829),(1750,68916557090809215412502669),(1751,963857187447693335),(1752,1144046262788169902),(1753,2576175538829538201555900735758372),(1754,11437512786193771020319),(1755,130307430326404),(1756,12027664488512367419431),(1757,564568365803740094410720460841),(1758,11437445232199360462895),(1759,1396163717401862197),(1760,108203214755541699263078479),(1761,1396151622304055327),(1762,9408961004756541432034),(1763,114852565098911132446892085),(1764,579423948211471653439678988439),(1765,2576175539736601708340871393149008),(1766,589329282504743889796995547270),(1767,14130768977492731273276),(1768,7708197100478707247403394881036341),(1769,126457663250569),(1770,1035946125889290374),(1771,16644923489),(1772,14093884491596093440062),(1773,1049447026616762533),(1774,1925241),(1775,68915560935102388437680260),(1776,8892375604550803300525),(1777,8855193826645483528232),(1778,9187550532977523703905),(1779,1062977070912282788),(1780,1121526065091354820),(1781,52896666541324006669254792),(1782,815243901531111464),(1783,9187519006128649724039),(1784,69520245219352135872135336),(1785,1121527164602982497),(1786,314473646385435442613838397520),(1787,14765711556),(1788,1035925232349929606),(1789,13245334269154263154750),(1790,8449437547608159789189),(1791,118210789040263),(1792,107598678099293235598630948),(1793,117661570228361),(1794,11363865452273706901540),(1795,3088695),(1796,1126026915805282482),(1797,89464348029142593159110664),(1798,4612194980714980483113),(1799,14765670533),(1800,7268863942938726662278),(1801,136904701288617),(1802,1071984270166999175),(1803,120960373203077),(1804,4462669916623847844076646281920645),(1805,129208187412615),(1806,2031851),(1807,67103094659984316997820566),(1808,8043649714781443809426),(1809,1873563973359403112),(1810,16644923479),(1811,138003609215111),(1812,14899929286),(1813,93696104915640006664953897),(1814,136904567095465),(1815,122060220809351),(1816,2924853),(1817,118211594543254),(1818,9187347846801680384148),(1819,139102650605716),(1820,14094540948),(1821,1148544913002610895),(1822,11437445230550092947487),(1823,1008926177124515961),(1824,292173496603584993957834391574),(1825,11806208975237504303121),(1826,108207678930658481849253958),(1827,14093884498192558989367),(1828,4259615217133407037068699517697311712884391967),(1829,1441187619047702557),(1830,1441220604597878813),(1831,11363716799950899027988),(1832,10921530899674115153958),(1833,1058399243108606007),(1834,123709152272532),(1835,126458737123534),(1836,16711614569),(1837,11437553347727475515423),(1838,123708817047700),(1839,1441187618913443871),(1840,14765162643),(1841,20771479616327491572077834781940203566),(1842,8302025739450421870751),(1843,15771377751),(1844,11806488200064943972400),(1845,9408852908469007302810),(1846,15772418135),(1847,89464348038150891925479432),(1848,735374771010397199157640470569),(1849,38387195256937462955900969),(1850,129207046168757),(1851,1925217),(1852,1058473471150293160),(1853,1062975421308764293),(1854,15772475569),(1855,2089195),(1856,139103322169540),(1857,14765711493),(1858,139103322169477),(1859,1441221704109391903),(1860,8191322743814277611670),(1861,1058443230553440272),(1862,1058464114294644791),(1863,855785096552554662),(1864,1925207),(1865,15772033192),(1866,71032324831064758545817663),(1867,1121525514261373094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a660898b2d0a49 0x32de65b8e971499 0x2c442d28a5d1bae 0x39bc094840a9baf) (w 0x207455987f51052 0x2a2a094c2110662 0x14d437f8a5d1d0a 0x6bc7454e978e42)) (q (w 0x227c734840b0f46 0x22e445788b71066 0x213409489a71d2e 0x375c07b810b0222) (w 0x1c4c2c3861d0586 0x2a3c1e68e7d14ee 0x27ec65b8a871cfe 0x1b44541412988e6))) (q (q (w 0x20cc44f8e690f46 0xb0c45c88af116e 0x2a1c73f8a8f0b0e 0x1b4623989fb196e) (w 0x8445418655134d 0x2acc5678bc712e6 0x247c0cb840b1052 0x271453584f719c2)) (q (w 0x1bfc38187011516 0xb0c36887210db6 0x29dc38985870c3a 0x39fc54783cd1cfa) (w 0x11cc4fd8cb7150e 0x1b4409489448da3 0x1b4603c82408253 0x6d23d1c19d1289)))) (q (q (q (w 0x19ac33882fb09b6 0x11cc4fd8cb7150e 0x6d61c08e7f151e 0xd1c1a1811307f9) (w 0x3a542058407036a 0x22e44198e9304a6 0x161c161826f04d6 0x39fc547847313f6)) (q (w 0x27120dac12913c2 0x1c82129c7031cea 0x1c4c2c3861d036a 0x39fc5478e7d14ee) (w 0x2a1c09489e104a6 0x32dc7124129996e 0x37fa094c129149a 0x6d6119823100ce))) (q (q (w 0x225a0a1c0670285 0x19c22942319006 0xff634f87c884a7 0x2a1c0948249048d) (w 0x1fdc40a42479bba 0x6d45268c53111a 0x18743298a3b14d6 0x82453b82c30b0e)) (q (w 0x11cc13282e7134e 0x39f4094826b048e 0x17ca094cddd150e 0x8ba123c66f0cd6) (w 0xba124c6151c36 0xbe0f18e011652 0x19bc135866d0491 0xe6c1c4802e8493))))) (q (q (q (q (w 0x29ac38386750fe6 0x269c1248a771cf2 0x27841ad835f138a 0x20b45b48e50805f) (w 0x136e16981b30816 0xba2c3c7290e91 0x2a2c3cc8a8306aa 0x2972017c7250f1e)) (q (w 0x247e3c688979cee 0xc4419a80c30fd1 0x27b410b82ef1c56 0x1c1c1c88b7f02e6) (w 0x23643de88210e52 0xf3455d88d1156e 0x27841048b7e8187 0x19bc3368c5b0c2a))) (q (q (w 0xd7408289a692e7 0x1e0c52e8a878e4a 0x36f46224b298bbe 0x7a40f380dd1566) (w 0x30245c7872d1052 0x29347468d8f0812 0xd5c4f082ef0a52 0x27141c889d3134e)) (q (w 0x198438286751652 0x1c9448f8a8b1436 0x19bc3368dc514ee 0x29740d987811506) (w 0x198601789fb0f06 0x269c1088e5309b5 0x27ec1a8835d13c2 0x371453b8725005e)))) (q (q (q (w 0x1e0c52e866f0cda 0x302226dc7811506 0xd5c4f082ef1ca6 0x271473c87070722) (w 0x29ac12381db09b6 0x1e0c52e81b30cc2 0x247c545802f13f6 0x2f746bf44db8e4a)) (q (w 0x198613789e11736 0x253c33f85551851 0x17fc2f385c7081a 0x220443a882b1196) (w 0x2c543de83c7164e 0x302440588111026 0x78c2c1843b061e 0x269c58885210c4a))) (q (q (w 0xbb433083570226 0x399c52684f70dfa 0x27141c88135128a 0x177c38285d7150e) (w 0x1ca43928a1b0ce2 0x1c4c4fd81b31516 0x2a3c3378de514ee 0x16fc3d086d3099e)) (q (w 0x4a401784db123e 0x2b22094c66b0cda 0x19c418b86fd0a52 0x29ac123866f0e4a) (w 0xbbc60445c78252 0xe441ab89e111ee 0x171c4e28e790e0e 0x4a4535824703b6)))))) (q (q (q (q (q (w 0x2a2c01789fb0366 0x136c5478725123e 0x29dc16982868253 0x9244d38717079a) (w 0x27ec1a8835d13c2 0x1c9448f8a8b005e 0x1e5c54184db151e 0x29da2e3c12914ba)) (q (w 0x25cc330c7170186 0x232c1ab882113c2 0xe443f989ed134e 0x27ec50d85c7138a) (w 0x2a3c3948725005e 0x2a0c48f8a8b09b6 0x171e0948a5d0f2e 0xf3453b82d31b65))) (q (q (w 0xd744f08249134e 0x2a2c01789fb06a2 0x136c5478725123e 0x4a452e87971506) (w 0x171c535824703b6 0x278430a86608493 0x271473c83570486 0x171c53582470492)) (q (w 0x4a452e87971506 0x2a2c39284db151e 0x19b401789fb123e 0x364a017ca1b0cde) (w 0x23144638b2710fe 0x3242094c5d7117e 0x23544f686c70802 0x2c9c4458ab71132)))) (q (q (q (w 0x1ca434d8675110e 0x9263c18896848f 0x227c2f284550d89 0x2aec46888d510fa) (w 0x31fc52682091d2a 0x19d412382eb1012 0x1a6c48f8a8b0e0a 0x175c1248a8f0e26)) (q (w 0x29dc5358a3b1506 0x269c32886570cb2 0x11cc4fd802f0c3a 0xe446c189c48803) (w 0x11cc4fd82650702 0x39b226dc401046a 0x30222e3ca830f2e 0x6d437e8e9505da))) (q (q (w 0x27141c881e309ee 0x9ac33881b3024a 0x8d423989fb0cde 0x1e04547864d0802) (w 0x2a2c382879714ba 0x2a0c3298a6b0f16 0x171e2e38a4d005e 0x198633c86770f91)) (q (w 0x1fdc20383c108f9 0x136c4f688cb1066 0x171c169802f0c3a 0x29ac200847313f6) (w 0x102c091833488fb 0x236417688331042 0x13dc38b8e470dfa 0x11f452689e11d1a))))) (q (q (q (q (w 0x19c451d80790a5a 0x11cc4fd82d30cde 0x2a2c39485c70802 0x2a3c73b8a5d0f1a) (w 0xef470844db8492 0x338c07985750a1a 0x1bf4068884d060e 0x11f427b8b110bba)) (q (w 0x19c41328a3b00f2 0x1004239866f04de 0x160c1248a8f0e52 0x2a2c26d8e91149a) (w 0x99673b8a5d0f1a 0x3a542d287a31669 0x1e340da8e571516 0x29dc51d852d149a))) (q (q (w 0x11e413582650c92 0x27ec2e382d3005e 0x8d473b8a5d08e6 0x1c8c1248a8f0802) (w 0x1c24187402f805e 0xf346c041b583c6 0x9965a882408493 0x27b2061c7130185)) (q (w 0x2bd4203426b971a 0x114a137c7131576 0xf046df440180c2 0x11e606e8c4488e7) (w 0x387223ecc390ff9 0xbc4187402f805e 0x1624352876089b7 0x19ae2ba8c188b8f)))) (q (q (q (w 0x902336c7a7111d 0x351a337c1df0596 0x83c3d44671878e 0xb4c203420f8ffa) (w 0x1cac29e87468cef 0x202610883308f47 0x204e39683890e91 0x1f22426c34f1545)) (q (w 0x1ca4611487584ee 0x1c2c56f8aa6911f 0xb3c20348978dfe 0x6cc4b148f7872a) (w 0x25163dc87ea923f 0x19ec3a384850d89 0x22dc44f88b1156e 0x25164a2821a8e8f))) (q (q (w 0x258e1e883c71001 0x1a6c4b9cc611921 0x27160778bfa934f 0x308c4e9c6e30c01) (w 0x8dc18749e18d36 0x20843de840716f6 0x12ac36449fb9066 0xadc11944ab896a)) (q (w 0x257c1fb818f00be 0x257c4804a1b8376 0x286a51dc90b124e 0x1a043a44a1b8b56) (w 0x90414c821c949b 0x1cc120421d847a 0x1d74393876094bb 0x29de396874894d7))))))) (q (q (q (q (q (q (w 0x2a0e0dc81c51279 0xc32543c2d3047d 0x2932545c38d03ce 0x8dc63f4a4d872a) (w 0x2a3e1c38a76846f 0x185a564c2d31989 0x7541384b29845a 0xd141a383e507ce)) (q (w 0x946994b51805e 0x7741c6830c971b 0x2fee351876697bb 0xb1e16682c70ff9) (w 0x1ff226dc38909b5 0x8ca629c3c5079e 0x7541a14c5b80be 0xe641864cb783ae))) (q (q (w 0xbcc1fd439983ba 0x34ce1088604998b 0x9c2081c1031991 0xbc4674271805e) (w 0x2dbe0178b6e919f 0x1eca45dc02f1175 0xbc5dc47b3805e 0x2d960178b649773)) (q (w 0xe921d1c02f0745 0xbc5ec43a5805e 0xfae01783ea97b3 0xe9a1f7c02f07dd) (w 0xbc5b343a7805e 0x32560178c9496cf 0x287a646c02f1919 0xbc00a4a1f805e)))) (q (q (q (w 0x6e017801a802b 0x282a00fc02f003d 0xbc6c54a0b805e 0x36260178d889993) (w 0x37226c5c02f1b49 0xbc5d84d93805e 0x2e0e0178b829763 0x2eb26b1c02f1ac5)) (q (w 0x54455402f805e 0x36961e48800975b 0x16621d0c7a70741 0xf5650c87c907aa) (w 0x166600a801f1141 0x229a50cc01f10dd 0x36ce00a801f0036 0x2a0c48b81bf1201))) (q (q (w 0x36fe1d789269507 0x2eb600f801b1759 0x19540f986870be5 0x5400f88549b93) (w 0x37762eb85e69baf 0x1d3a70dc3f904e1 0x1b9c1874e1d8722 0x5400d8a189c4b)) (q (w 0x1fa413a84069433 0xe3440047e9861e 0xe5c4834e518706 0x399e712874a9ca7) (w 0xc9a46dc1af11b5 0x28ba736c1d703a6 0x19d42f54a2f87f2 0xfbc5dc8b068bd7))))) (q (q (q (q (w 0xfb41384b0787ea 0x6c0104e7587e6 0x375a73bc015003e 0x6c2cc4dd78036) (w 0x39e61f282708b33 0x22aa10dc29f0435 0xf9c73c4e7d818e 0x42408788a89cf3)) (q (w 0x3a2e35187629cff 0x1aa63b186a9080d 0x1efe73a87bf04e1 0x29d2746c6a30d8d) (w 0x199410482250c02 0x221430b4e918cce 0x3a4e5898614910b 0x325274ac1090041))) (q (q (w 0x2d4617d8bc516a2 0x3a5e1928b671829 0x57a35dc6bb0319 0x7cc3464e9b8126) (w 0x2b5656a89ec8d1b 0x4ea74ec6b10c29 0x33ca09dc271172a 0x1a6c6304b9580f6)) (q (w 0x33ce157818e98c3 0x1a525dacbb51815 0x228a74fc5f30936 0x1a6430a4ea19066) (w 0x3a960d788ec9d47 0xcd2753cd0f1d19 0x9d43634ea99032 0xbf40f882709d57)))) (q (q (q (w 0x3ab65dc83250656 0x18025cac2e31729 0x398a757c69f042a 0x15dc00f4e638cf6) (w 0xa8c3b14eb18ad2 0x1b2c25686c69d67 0x1ae635c8778895b 0x5d275ac2fd04e1)) (q (w 0xbc74e4eb7825a 0xb24746402f84e2 0x3ae621f82ea9d1b 0x1fa275dc6b317e1) (w 0x2e0a3f4c8330f7a 0x37ec63f4b839cea 0x3afe0ed8e009d7b 0x2362628cc51084d))) (q (q (w 0x19b434147e98fd2 0x1a0e1f9834a8cdb 0x7b2760caf11bb1 0x3b0e1888313071a) (w 0xb7617182dd04e1 0x37626d2c3c31b49 0x3a741384ec587a6 0x39d41a586f90602)) (q (w 0xf4416782189d8f 0x2c9c0264ec9878e 0x131c26583769d97 0x1fdc7654ecd8d6e) (w 0x78c2f3888310f6 0x32f2765c2ef0bae 0x1fb4163441b8836 0x25fa10ec21d0482)))))) (q (q (q (q (q (w 0x4e455542c78732 0x201e38c88068733 0x2aae1768c8917a9 0x2a42644c6a30f91) (w 0x185a767ca6f0c6a 0x32b44cd406380c6 0x241c32089209da3 0x2c9c56789e09da7)) (q (w 0x3a4e74986169dab 0x7c00a801b1169 0x1ab43578cec9daf 0x37763128ddc8d5b) (w 0x102476ccaf517a9 0x245a76dc3cd167a 0xf1c6144edd834e 0x386a3b0c7650ec2))) (q (q (w 0x191c6f343f187e2 0x217642e8e009853 0x30405c82b105cd 0x386e3d68e509bcf) (w 0x1a0a76fc1c3017d 0xb2472846838452 0xf3c49a8c529ca3 0x1a741fe49358796)) (q (w 0x1a760ee830e87fb 0x2e3a770c1a71635 0x2bcc1884ed99db2 0x3352579c2ef079a) (w 0x18945094cd58082 0x2cce2dc8b329427 0x367a5bac71516e9 0x1bfc5d44ee38e16)))) (q (q (q (w 0x40e38e81029753 0x19aa38ec6411591 0x1c5c0a7466b8376 0x2b263818e4e829f) (w 0x382640c6ff1901 0x189c64140e18e12 0x393e3178e6e9907 0x91a143c713050d)) (q (w 0x1c4c55d42478c3e 0x38ae38d8e2a9577 0x303a699c71b1a65 0x1c4c2e34c0f8e0e) (w 0x17ae38285ea8b8f 0x371a09dcbb90275 0x1c1c70e4dc78e0e 0x302e3828c0a9c3b))) (q (q (w 0x3ab2737c71b1d5d 0x39b43d94ead9cda 0x336e38b8cda8f67 0x3b32583c34f160d) (w 0x198c7314eaf8d66 0x198633186609cc7 0xff2766c7131da9 0x39b464a43fd8cca)) (q (w 0x1cce10a8732992b 0x3a5a4f0c71313c1 0x18947654e979cda 0x217630f885c9d97) (w 0x4a2026c1e30099 0x1c4c3b041298c56 0x122e68b848a8ec3 0x15fc19286fb0a15))))) (q (q (q (q (w 0x2e5268bc3b901e2 0x1c247384b95836e 0x1cce38d87329ce3 0x2eaa765c7091d95) (w 0x37644e888d90dd6 0x18c453c49d18d36 0x1fd40264bab8c86 0x9fc3634ed5964e)) (q (w 0x39d463987be84ff 0x8c611886aa98e7 0xc4a355c13d0315 0x3b642044ee583c2) (w 0x16e41fc86b89db3 0x19243598dc48d73 0x1a8c3b44ee78bb6 0x33ce67983769dd3))) (q (q (w 0x3b42775c821029d 0xd126f1ccad1bc6 0x43c43b4ed18df2 0x18e43108a369ddb) (w 0x28d43168a669ddf 0x7c49b4eef9dde 0x3bce07b814e9de3 0x3bd651e8627146d)) (q (w 0x3ba64b18ee91001 0x72277bc383071a 0x1c24545830d03d2 0x3bde7288ef69df3) (w 0x28ca406cb151019 0x1e3452b4efb8f1a 0x14a42968efa9dfb 0x3bfe27085d29df7)))) (q (q (q (w 0x375a77dcefb1935 0x2c3a780c56b0af6 0x27ba587c0e909f6 0x14b44ea4f038a5a) (w 0x3c1e02185109e0b 0xd1a784c43717ce 0x102a785c1d703aa 0x59a728c4091ca2)) (q (w 0x2e2786c08701de 0x5fe09e817f1762 0x16a4787c0a7031d 0x3bee2978efa9e23) (w 0x9c21f1c25f07c5 0x7e45f34f13855e 0x109c5034f158bb6 0x6ec0bf4a078856))) (q (q (w 0xe4c400417f810e 0x124421c4f17870a 0x3c6e1e98ed89e33 0x2fca78ec2f10621) (w 0x23643b24bf381d2 0x14bc64d4f1f9042 0x33c63848cf09e43 0x26e2791c52917d1)) (q (w 0x13ec2844f258a5a 0x3ca629789229e4f 0x11fc00d801f0849 0x2052795c4370866) (w 0x18dc51a4f2d8412 0x36d2797cbb7147a 0xec05c4db585de 0x3cce21c8f318082)))))))) (q (q (q (q (q (q (q (w 0x3cd61ed820b16f5 0x238e16982d711c5 0x3cde4718c871351 0x2e279cc5931265) (w 0x2b1c1864f3b813e 0x200c6a64f3d9222 0x9045a7830c9a9b 0x3cfe181834a969f)) (q (w 0xd0a015c02b03d9 0x1d451f4f418df6 0x13e437e4f4391f6 0x10a407a850e9e8b) (w 0x11fc00f80150036 0x33c27a3c68b1e56 0x220c3fb87bd171a 0x18940f18ecb1bba))) (q (q (w 0x3b2e10882ef0e12 0x25e60ec8cc712f1 0xc327a4c42d11d5 0x16a40c84f4b9c62) (w 0x10bc2f44191815e 0x32e2217c63d03ca 0x2b222f4c56b0af6 0x113430d4f4d81c6)) (q (w 0x3bd27a7c6b70456 0x31c07a4b319662 0x3d46296899a9deb 0x9027a9c52d146d) (w 0x10a27aacc87189e 0x18ac51b4f5788fe 0x27da5d5cbab147a 0x3d664fe89ef0c52)))) (q (q (q (w 0x3d6e12a887d1d7d 0x102a7aec0ad0999 0xd2a7afc3d1058a 0xf041e689d91cfe) (w 0x3d8e14282e69ec3 0x36927b2c2111d99 0x36962068409059e 0x36b66828dad02cd)) (q (w 0x1b1a38ec71d1501 0x145c2ff4c85990a 0x42477645178dd2 0x3d9e01885e49ddb) (w 0x33c27b4c7ad1e2d 0x4040a74f6b81b2 0x36e06d8f169edb 0xd2a5dec4f91779))) (q (q (w 0xe3c66e4f17821e 0x3dbe20f8a2099bb 0x29727b8c6f91979 0x8b478b42d585aa) (w 0x8941a78e8e94bb 0x17be2f783289d1f 0x28ca73dc2011cf5 0xf1c3e44f178a52)) (q (w 0x26bc1e689929ee7 0x24464888bd69eeb 0x31e25ebc3911b1d 0x14dc51c4f7781e6) (w 0x3de43c18a849ef3 0x296c2998a389ef7 0x3dee5468f7b1efb 0x1c827bfc2530691))))) (q (q (q (q (w 0x3de454248b39166 0xf042c187669f03 0x2a12744c3491d12 0x12e47144f838a6e) (w 0x28e43c68f829f0b 0xece35783b29f07 0x76c1c08bcb1385 0x2adc12087491b8e)) (q (w 0x1b1c451889b0fee 0x198c4d2807905a6 0x214a7c3c6650cd2 0xd5c17d87db1642) (w 0x250c21d8e989f13 0x2c9c4ba85ff1d22 0xe4446588bf1066 0xd5c7c489c31b8e))) (q (q (w 0x199433486631f0e 0x18a46778a890cce 0xe045e089c28ccf 0x234455b87491b8e) (w 0x250c42983d30ec6 0x11242918113022a 0x19a4331866714ea 0x2a1451c8cef0cca)) (q (w 0x2a02333ca891ef2 0x1e6c4fc86670f2e 0x38a2333cf79150a 0x199c3898a750892) (w 0x2c1463c88528ccf 0x38a42ee82fb06a2 0x1c1c38289c314d2 0x3de45428cef0cce)))) (q (q (q (w 0x3dec4be8f831512 0x3622333c9df1496 0x383c21a84370aca 0x38a42ee8d9310a6) (w 0x25f64be84f71622 0xe045e083911385 0x292c677897c9d23 0x2f5a333c66713be)) (q (w 0x214a4bec19d07a6 0x247417d8b010fb6 0xe041cb8e911386 0x2adc1ab89751b8e) (w 0x236446889a51066 0xf4c3b4876705a6 0x1e6c54089f9033a 0x199433486630f2e))) (q (q (w 0x250c7c08f831512 0x3dec33385830b4a 0x3332333c9df1496 0x199c7be485386aa) (w 0xbd473187488ccf 0x83e105820e9287 0x298c4d2c7971525 0x1d8c3618dc697af)) (q (w 0x202c3de8acf1196 0x1c1c177831115e6 0x3bfa579c7170e52 0x387c2e94ccd8b52) (w 0x3246694e1f8b52 0x62c0c7850b09de 0x3cac2cf84f90ba6 0x32621b84331c3e)))))) (q (q (q (q (q (w 0x18040ed85d50be5 0x8ee3fa888b0476 0x114a042c48f0109 0x123e28f85210b6a) (w 0x175633a86370d8d 0x3941078c39066d 0x3af2669c2ef01ba 0x3a4638b83db042a)) (q (w 0x18543098067045d 0x396e38b8e5a9d33 0x27c275ec38f12ed 0x76437e4f798a5e) (w 0x67446e4f7b83ae 0x66c4734f7d835e 0xd2a0cdcf7d1266 0x14dc5184f8180ce))) (q (q (w 0x32827c3ca511f07 0x3e2627b8e8501ea 0x335a7c5c87d1a45 0x182628e86fd0c12) (w 0x114a7c6c3df1d15 0x3a027c7c4b90036 0x7c23f8f91884a 0x11fe2738bb10036)) (q (w 0x45a7c9c5a5022d 0x1b5c3a74f95801e 0x15b45de474d8e9a 0x45408684248e9f) (w 0x3d361ce8f4c977b 0x2d342048af91701 0xe1c5c54af9879a 0x19243094f97872a)))) (q (q (q (w 0x8dc2f34f998bb6 0x2344469887d1112 0x175c447869b077e 0x160211bc6750e0a) (w 0x3e6e288850d0a86 0x3b5c7cecf2b10b5 0x1a761cd869c9f3f 0xef27d0c6fb1c71)) (q (w 0x14721b8c15706e2 0x10a428e4fa38df6 0x1ca41354fa5884e 0x34f40104fa7879a) (w 0x22d269ec5530ab6 0x14c445a4fa98c8a 0x359e6b388288a63 0x4d27d5c4090dae))) (q (q (w 0x19242fa4fad871e 0x3ec61c881349f5f 0x3ece396872b1cc5 0x4627dac2d304dd) (w 0x6bc6084fb7818e 0x3ee6092899c9823 0x227ddc391080d 0x2b7c3b14fbd89ce)) (q (w 0x3efe37f87290e16 0x7640ea80191109 0x3f062468d28910b 0x38a2573cae70b2d) (w 0xb4c7d34fc38b46 0x14442a9874c9f8b 0x3f262ba81669f8f 0x3f2e0ec81d30be5))))) (q (q (q (q (w 0x178e21685e31f8d 0x2e3a7e3c6a515cd 0x11043024fcd8796 0x114a220c71b042e) (w 0x1e6c4b84fcf8972 0x3f4e31282369fa3 0x640eb84b7064d 0x34fc4954fd583a6)) (q (w 0x741e683d31142 0x75400c801303ae 0x12dc1944d3f8782 0x3dec23b87409faf) (w 0x3f6627b826d1cae 0x25ba7edc3d71a8d 0x14cc4b4496f8d36 0x18046dc85fe9fbb))) (q (q (w 0x202c76a88109b73 0x3f747e84ed585de 0x3f7e2ba85109fa3 0x9b47ec859b0e81) (w 0x2c4a136c4f71ef6 0x30cc30a8f7b8f06 0x3dec30b4fd98c92 0x7640ea86bf0c2a)) (q (w 0x3dee7ee897104ce 0x75c1c083971fad 0x4c00e886903a6 0x34fc394826b0032) (w 0x38344aa8783131e 0x21a41698fdd12e2 0x64009801d1fa2 0x75c3c6898a83af)))) (q (q (q (w 0x21647bd865110aa 0x99c7ee89711fb2 0x7435f81d503b2 0x22d20ebc0190026) (w 0x740eb896d0a5a 0x1b1a0ebc0190026 0x187c34d872915aa 0x14b44b641d98cea)) (q (w 0x3f743c1897084cf 0x9ac136826684d7 0x75c7ee8971116a 0x1e3400c8013003a) (w 0x22d20ebcfdd12e2 0x75c133ca270a6e 0x75e00c801d0026 0x9ae16b81af0819))) (q (q (w 0x31ca136c5a51a29 0x75c7c8496d8226 0x189c34d8fbe95ab 0x34560eb8fa498e7) (w 0x34542d2819d126d 0x34fc0d98cb89a7f 0x75c237847508f6 0x75c2138fc29a7f)) (q (w 0x14c62988cb89ef7 0x3e4617783911c81 0x3b5a7e1c5b71f49 0x3dec7e8ccb90a66) (w 0x75c23d846f08ea 0x16fc2de8fa49ef7 0x3dec0eb847508f6 0x22d47978f2c9faf))))))) (q (q (q (q (q (q (w 0x1a645b48f990c36 0x2cd43b4882d114e 0x10ac35f82d30816 0x281a796c1d7084e) (w 0x11542f24fdd8ca2 0xbac2eb8df51fc3 0x22d442c86750e0a 0x1c94394861d0cae)) (q (w 0x2344469887d1112 0xd5c7ee88a71d8a 0x1e344378f2d10aa 0x3f5c65c851d0b06) (w 0x109c23d893707a6 0x75c214846f08ea 0x344c7bd88771a7e 0x34fe0eb8429084e))) (q (q (w 0x32e2796c5831f49 0x45c299851d0b4a 0x11ec69f8ed70a42 0x10a42378475084e) (w 0x3e4c65c4d3f83ae 0x3dee29a851d0a42 0x3e4e437885f1971 0x218a69fcd3f04cd)) (q (w 0x217c437486383ae 0x14d437f8f929faf 0x16947144f938e42 0x11ec23a84271972) (w 0xf7449b81d708de 0x3f8e32482669fbb 0x185c30982b90d79 0x3f962d2851c8573)))) (q (q (q (w 0x1fc42868b151ed5 0x215445a807917de 0x289a7b5c8a105de 0x3dac4554f7b9ef6) (w 0x24dc7f28cb9024a 0x884450885507ba 0x11bc212847b0452 0x3f8c42c85130852)) (q (w 0x109c23a875f0572 0x82435f842b03ae 0x8bc3288f7a9ed7 0xae4237847b0852) (w 0x75c21384750ebe 0x3dee7b586bf0856 0x1d7c15c8fe30cbd 0x10ac0eb842708ea))) (q (q (w 0x3f9e7bd82250d7e 0x171621484250b89 0x1bf457b878f0e81 0x2bde1aa82fb0746) (w 0x19d47f4c78f10dd 0x22ac5f787f1101a 0x22d403c85c515ee 0x3dec11288551fce)) (q (w 0x33a421482091ed6 0x1874237847b1a7e 0x1d7c15c8fe310b2 0x10ac0eb842708ea) (w 0x1e6c0a645c58d7e 0x10a41aa83490226 0x11bc23d8d3f19d2 0x1d7c21385c50782))))) (q (q (q (q (w 0x16f20a6c1d708ea 0x160c0898ee31fae 0x22bc567851d0a42 0x534513870b0e42) (w 0x187423d8429084a 0x1c242e2861b0d32 0x1d7c15c8fe310b2 0x10ac0eb842708ea)) (q (w 0x14cc65c414d8d7e 0xf7449b8fe5116a 0x11bc23d814d1142 0x75c23a84270852) (w 0x21543cd8dba829b 0x289a2e2c5130ca2 0x53445585c50a6a 0x109c3af82b91fc6))) (q (q (w 0x34fc67486bf0856 0x75c23d847508de 0x3a3c7ee88a090b3 0x21641e0814d1156) (w 0x53445585c50cbe 0x10ac35f82b91fc6 0x11d469f8ce9084e 0x1d7c0eb846f08f6)) (q (w 0x2b3c2c18ee2829b 0x217c457886f0a3a 0x1e6c51386271f26 0x33a42148427084a) (w 0x11bc23d84751a7e 0x229c389869b03ae 0x11bc23a8531029a 0x36e20a6c1d708f6)))) (q (q (q (w 0x18ac7b24531906a 0x33a43cd8fd08b8b 0x5344db88599a7e 0x75c237847b08ea) (w 0x3e9468985bc829b 0x33a43cd8429084e 0x11ec23784751a7e 0x148257bc75f03ae)) (q (w 0x109c28e85a5022e 0x2fbe57b81d70852 0x22aa689caa71fd1 0x36ee1ad833505de) (w 0x195c453880910a9 0x1c946058a1518c6 0x1ca456588ab1a7a 0x2adc6dd878f10de))) (q (q (w 0x344c46c88d11042 0x109c212852101ee 0x53469f8ce90852 0x32e457b88a10e2e) (w 0x11ec237847517de 0x20260eb8f2d03ae 0x18743198b651429 0x34542c188970d7e)) (q (w 0x11d4212847b0856 0x21bc0a681d708de 0x38fc56a8809144e 0x11d42378809144e) (w 0x21620a6c1d708f6 0x75c237847b08ea 0x21dc2d18e3e9013 0x11ec2378475029a)))))) (q (q (q (q (q (w 0x14744048a2703ae 0x5360eb8429084e 0x1422404c08d02bd 0x79c71248598aea) (w 0x21be3848c0f0736 0x218a453c2fb0df9 0x11d40a68d530a5a 0x11d60eb847b08de)) (q (w 0x1f22403c69b100d 0x155c1c5839f1d4e 0x168471748638aba 0x2b562cd8e2e942b) (w 0x7a57bc19d1631 0x176c22486fd0a9e 0x2e2427d8c0c97df 0x344e39d8f4499d3))) (q (q (w 0x200c731839f0e91 0x34e443189ec9a2b 0x2adc33a87291752 0x227c4578acf1162) (w 0x2adc3a64863916e 0x2b8c6614d3d9056 0x69c6ddc74d1a7f 0x1eac2864e25872e)) (q (w 0x38fe19587ab9c72 0x2c5455b8bf70369 0x2c5455b8e66836b 0x13842738cec97ef) (w 0x3a9e27b8c1e9ccf 0x1f22796ca431af2 0x29927a2c5570aba 0x2a6c3c68f658a66)))) (q (q (q (w 0x27a43ed8c1e9ed7 0xe2c1cf8f448fb7 0x1bf439387491816 0x10f42968a5509ee) (w 0x231c3ed871b1cde 0x179c43d8881164e 0x290c7b587050cea 0x2a343928659152a)) (q (w 0x29fc2eb81db145a 0x249c43b8e590542 0x3cb407880eb0636 0x7d41ae82a119ae) (w 0x2e0a1c5c1f714e6 0x27321cfc98f1dda 0x9921c5ca990716 0x280c3218cc305a6))) (q (q (w 0x29943cb879b152a 0x1e41c081db030a 0x9964d78a991486 0x69c6ed8fdf124d) (w 0x1f6e3cd8a030e4a 0x6cc0d48dbf1405 0x6a43ed8a648353 0xc741458a9904ca)) (q (w 0x11241d941a98642 0xa2e2968a4284cb 0x3992190c6fb1c7d 0xfc09e8f2b1cce) (w 0x3c4288816702c6 0x249c4a688ff0aea 0x64c0d3819d035e 0x1f6c3cd8a028fb7))))) (q (q (q (q (w 0xe5c4178cc28fb7 0x3c412089270fea 0x13dc5218e3f00f2 0x2a54169828b14aa) (w 0x26bc3c68a9b0f2e 0x1eaa6dfc61d1406 0x36fc18f8a431d4e 0x36fe3cd87db03b6)) (q (w 0xa3404b8e670ba5 0x36b4064813d0306 0x15d40b181670a22 0xe5c4a689270376) (w 0x102c66183c11612 0x190c12087f5105e 0x2a6c3cb8a9505a6 0x1c941a8831f0f1a))) (q (q (w 0x280c6df8a4300f2 0x61453287db0f36 0x27341c589af0352 0x25e54c81db131e) (w 0x20bc18681271985 0x9043f887f5162a 0x2a6c16986430722 0x1e5c3c68a03152a)) (q (w 0x26bc0ed80790f36 0x8445ed41839486 0xe2e0c28a648353 0x3c1a0c1ca990306) (w 0x12fc05b47db808e 0x1a142f844bf8182 0x21126dfc6531b5b 0xe446044e598b5e)))) (q (q (q (w 0xb4c7dd4e658e0e 0x2c241778e649d4f 0x1e6c1c54e6593d2 0xe62783ca031ddb) (w 0xe665ca887701d2 0x307a5cacf071531 0x299452185751832 0x6342398a549e0f)) (q (w 0x3a443b809f15aa 0x399c27c813d0a16 0x202c5598f070b96 0xe441cf89e916e2) (w 0x1f6c54d83990e0e 0x249c47f85750f1a 0x6cc0d381af14ca 0x29521ccc1db0326))) (q (q (w 0x31c43b852d15aa 0x13e4284850b0192 0x1e5c4c785cf1cce 0x3c9a064ca65037a) (w 0x26466a88770942 0x2fc0608f07013e 0x6f41038a430192 0x5042a840c994ca)) (q (w 0x399c393887709f2 0x27b404f85cf0b96 0xa3453980b70182 0x23fc0de80c903e6) (w 0xf0441588cb04d6 0x2dc46048b150f7a 0x93c12689e905de 0xe6418481db06ae))))))))) (q (q (q (q (q (q (q (q (w 0xe443838797152a 0x326532878d1536 0x231c18786e713d9 0x380444188810f7a) (w 0x29ca0a0c7070cea 0xa8453f81411c5a 0x232c70e42078722 0x29cc2a987bd0cea)) (q (w 0x27a40fc87db16e2 0xe4410383570192 0x1e3454a8a9b0e0e 0x6140ed8a650f2e) (w 0x2a6404b8183172a 0x11c021850c8193 0x1e341c5404389ee 0x1e82127ca99049b))) (q (q (w 0xe6677685bf0d7e 0x2a5432c8cf71cc9 0x25340ce81db0732 0xe6654d8eed1406) (w 0xd5c3cb82071529 0xe64532819d1cca 0x93c54d8eed1406 0x25340c18a9903b6)) (q (w 0x3caa04bc0970192 0x265c29085410982 0x131c28e40c989ee 0x131c29141838c26) (w 0x1e46b442078986 0x18e0318cbc849f 0x25c1ccc5371485 0x15f42b68014812f)))) (q (q (q (w 0x11ce2248c40873f 0x1f6c2b885650029 0x2e560238c248943 0x5f605d817d0181) (w 0x57a604c5d708ad 0xc32620c0c7019e 0x52266ac0e3073a 0x13ec6b941498a8e)) (q (w 0x191632286d08a8f 0x10325abc6e716ad 0x30220d5c3970356 0x166c4224c0983c6) (w 0x35ce2ed8fae9ad3 0x142a732c5af1e55 0x8445974e678ada 0x2cbe31285d71426))) (q (q (w 0x3bb627d80eb0a15 0x3c1e13b82750619 0xeee2ed83bb1f31 0xbbc0d380e3171d) (w 0xe5c38383cd1e4f 0x1dec3c18a629e5b 0x6860d08e429e8b 0x142c7078ef51ad1)) (q (w 0x1602721c4fd0aca 0x211a7b5c46d08ee 0x3a42e48541093e 0x13dc61285091bd2) (w 0x38242a48f2a908f 0x13dc06380cb1c66 0x2eb428d81829ef7 0x3dec28585410192))))) (q (q (q (q (w 0x357445588470866 0x3c542ed895509ee 0x146c29689ba8a37 0x18a44df89911382) (w 0x26e430e86350c86 0x211e2198e5c8a37 0x2eb2455c3cd04dd 0x2b4455d4e5d8aca)) (q (w 0x18ac6608bc69ef7 0x3e4e34d87130422 0x38627d7c6291371 0xba270cc4710aee) (w 0x6826fdc7131bf6 0x2d320d0c9291d42 0x2b446054fbb87a6 0x2aea7e8c7291552))) (q (q (w 0xe5c7dd4fd788a2 0x391c5cf8dce9fbb 0x91c1754dcf8e52 0x26ee79289ba9fbf) (w 0x1fe42c2872f1845 0xd2a2c2c83f106a 0x17fc104843b163a 0x14c43fe47f98c02)) (q (w 0x1c5c6758dfa8a63 0xba444688210422 0x1b1c106866085d3 0x2b3c44f8c7f1a8e) (w 0x20bc2c78595164e 0xf4c20587691052 0x2c761698713033a 0x1c4c1e6821113a1)))) (q (q (q (w 0x14cc4dc4ceb8c56 0x3c962da81169bf7 0x265c088810b1f49 0x3f9600780f49fc7) (w 0xda27f3cef51af1 0xd821b4c8211112 0x1e344e54fe98226 0x309a7f5cdfb137a)) (q (w 0x2e5e4848b9f172e 0x31640ff87230be5 0x1bdc2258e751f4a 0x147c2918bd9175a) (w 0x44c0048d6903ff 0x309c4848e87125e 0x23642678cef1066 0x30b44d889bf0ce6))) (q (q (w 0x33ac11b83bf111e 0x1afc55e8feb12aa 0xb4c4e0862b0e26 0x14ec0ff42379322) (w 0x2b9c67781130012 0x19cc33d84cf137e 0x1b242ea84ab1362 0x222444f8f930d8e)) (q (w 0x26d44aa88d311aa 0x144c7f585bf1386 0x270431586bf157a 0x24bc11b899105a6) (w 0x1314129834a8013 0x147c291818f0df6 0xf041e689b10226 0x208400441ff8376)))))) (q (q (q (q (q (w 0x3fac0ff8abb11b2 0x2e1a004c92f1382 0x1b6433d8ae70aae 0x44c3fc86c70956) (w 0xf045938ab7113e 0x20a4415882f1362 0x2e7c61388ab04de 0x26d449780091212)) (q (w 0x144c7f585bf1386 0x18ac38986bf157a 0x8dc4c882d31382 0x6741e98b348013) (w 0x27047f582d30012 0x14dc4dc40099322 0x21fc7f08adc83ff 0x175c45f88c5164e))) (q (q (w 0x9be5678c22846f 0x348a36cc44f1bfd 0xbd410747f98c3e 0x26d66fd89bc9213) (w 0x4aa5cfc9c90f36 0xf6c1d04bd981b2 0x10ec6994c2d87ae 0x23641b488d298b3)) (q (w 0x2c421b4c7170ec6 0x44c4294ceb81ee 0x3642168c2490a7 0x16162c28db89bf7) (w 0x2e4a7f0cb27159e 0x2e4e309861500ce 0x1bf27f6cf9d1759 0x31c065851f0a92)))) (q (q (q (w 0x32406886fc9fdf 0x3fbc285850d0a8a 0x39f2064c5db09ee 0x35a456a850b1c1e) (w 0x13dc2398fed0aca 0x39f600880c881a3 0x1ea27f7c8b31751 0x1de23d4c07100da)) (q (w 0xf3461646bb8d76 0x36461e68d90985b 0x11dc7f8c59b1cad 0x2c9c56789729fe7) (w 0x1c2c59d49738d36 0x10ec2ff4b3b8dfe 0x13c627886e90a3a 0x23a2374cac11b21))) (q (q (w 0x191c13248e988da 0x25b60db896c84cb 0x2b062ed864b1ab9 0xd1a2c9c5931fa1) (w 0x225a7fac303021a 0x3e2c44d4ff787ba 0x188c49486751f17 0x2bfc3624ff98e0a)) (q (w 0x24a4025809c95ff 0x227c0a6812d0f8a 0x1a8c0b28ee90fbe 0x20a441780e90d42) (w 0x1da41c08395070e 0xb4c6c78e87172e 0x26e439489c31322 0x3444df86750e0a))))) (q (q (q (q (w 0x26cc0ce83d31fd6 0x3ada04ec71f173e 0xe0446c81650fc6 0x363c7238dcf01f6) (w 0x27415083571362 0x14241e9819d093a 0x2eb4664892f1c1e 0x166c2d285c90b9a)) (q (w 0x11cc4d987290b06 0x26fc33a870509ee 0x1c7c5cf87a101a2 0x3fac4e3875f0e86) (w 0x10e4063846e813b 0x4b627b8e0f1616 0x364c09684991cb9 0x27428e85dd1622))) (q (q (w 0x13dc4aa80d108e6 0x1d0c38f8b9f0f42 0x2b7204ec75f1fd6 0x34638982470c3e) (w 0xcd43758faf0bfd 0x236446988211112 0x33dc4d883cd1b22 0x3dc06889bf0cae)) (q (w 0x147458880090876 0x271c4d9872909ee 0x1d0c38f8b9f0f42 0x1c4c55e875f1fd6) (w 0x33f2004c09d1382 0x146c4df842d10fa 0x223c7f6850911a2 0x160c2cd85a10b92)))) (q (q (q (w 0x1e8404e89c10012 0x2e7c3af84f7138e 0x267f587430e3e 0x2600487971369) (w 0x177458880c7084d 0x23a421c409d9c52 0x240ff89c881a3 0x4b600b8fe48013)) (q (w 0x5966ec88d713c1 0x349a0ffc6ff0b0d 0x274585451b886e 0x174a2c3c4f71c1e) (w 0x1e0c4de47c58386 0x26e429b85331392 0x2272004c009139a 0xf3434d83690dc6))) (q (q (w 0x2adc4c0489d8e36 0xaf435e48d790fa 0x187c7c586c6925f 0x192c34649558d36) (w 0x2bc417549918bb6 0x12343fd49b19d8a 0x1d243a5859112c6 0x232c5ba8d9f0ec6)) (q (w 0x1c5440587bd159e 0xa1478947fb8e52 0x374c290428586de 0x824751436f9c66) (w 0x12924d9c23f0d8e 0x1e9a045c4350116 0x15821e2c3cf078a 0x1ec21e7c56308ca))))))) (q (q (q (q (q (q (w 0x119617d8325067e 0x8a462b82bd0695 0x15860868bf0857b 0x185c30a834b0986) (w 0x13ec37e8379002e 0x11922b1c5db05f6 0x30341b9856301d6 0xbec2ed84fb0dfa)) (q (w 0xa44075832886e7 0x8a413881fd0be6 0xdcc00e82fb0bb6 0x17cc343892e88cb) (w 0x1bf4138831f0eea 0x33415e834b068e 0xdcc00e82fb018e 0x119430a86170986))) (q (q (w 0xa4419440cd8bb6 0xaf2148c1fd0be6 0x33414882710ac2 0x119430b86150986) (w 0x176c00b801d06e6 0x36b400d40cd85f6 0xde437e84f91e56 0x18445f880650696)) (q (w 0x35446f0827105f6 0xdce35788850bb6 0x11962fa8be70849 0x119469786cd0be1) (w 0x176c1b98617045a 0x11921b9c885019a 0x184c11684270402 0x221406685db0c2a)))) (q (q (q (w 0x158e23a88788ac3 0x17d23d8c4650402 0x1bf40fe82910a0a 0xd2c589877507de) (w 0x8b430b8065057a 0x33417d85db0f62 0x15841b98561110a 0x17c43668612857b)) (q (w 0x1ec41008d2f084e 0x3362ed80cd08ca 0x260c7e586cd0c29 0x176c06681d503ae) (w 0xdce2278b28819b 0x3362ed82bd019a 0x1d020ebc1d71305 0xde4347868b07de))) (q (q (w 0x13f45c242bd88e2 0x11962738ede86f3 0x15864cd8cc313dd 0x622347cc9b14a1) (w 0x109a0c4c13d0b3e 0x39d41a580650212 0x1dd617d820103fa 0x3e1c06686491e41)) (q (w 0x31424c1c0cd0c92 0x26d617d8ff518f2 0x39ec2a2849f0029 0x1dd40a245458a36) (w 0xaf428785f70afa 0xd2c5f7854f0866 0x109c0868b8919d2 0x13dc58286fd0a8a))))) (q (q (q (q (w 0x18344c1844f0892 0x191c0eb82fb0bb6 0xaf66238145819a 0x119a0a6c14d10f1) (w 0x39ec1948757093e 0x24ba287c51b0402 0x186c1a584c70ee6 0x149608a822d0a4a)) (q (w 0x532287c0f30a1d 0x1bf4292850f057a 0x191c17d85db09ee 0x3e0a0a2c145019a) (w 0x304447c414d8a5e 0x3e1a15ec9a913fa 0x19240a2850f9e42 0x1cf45b040cd819a))) (q (q (w 0x1d0423b86bc828b 0x26745438a4e8a4b 0xe8c0fe8cd08a8b 0x674480460d9cf2) (w 0x1acc689801a8eaf 0x1dd608a8c708ee7 0xbec5e28a1f1929 0x39c076856290f3)) (q (w 0x8fc6438ca2925f 0x138405d4983989e 0x3cac2f849b9814e 0x14242be812c937b) (w 0x35ca4dfc6fb1f42 0x176c79589bd0a96 0x15c46eb454b8c92 0x381c19849c18aca)))) (q (q (q (w 0x1c4437f83dd0e42 0x1aa424688929387 0x1c2c37f8b3b0e92 0x1ca43a5853d0e52) (w 0x22c455b88b91066 0x1c2c39088af159e 0x3efc44b84b50dfe 0xeee32483ba8d53)) (q (w 0x1de2449c4530a41 0x271e39386e31c8a 0x26da16ec2dd017d 0x75a4e4c5650ae2) (w 0x15cc2f4497992f2 0x27363258f148bd3 0x3c42042c2810109 0x1c1c40949e1837a))) (q (q (w 0xece32383b29027 0x3f6a27ec4fd15a9 0xf9c3064a1f8e2e 0x30e55680c28c1b) (w 0x11fa28bc6df0a2d 0x1c1c34e447f89c2 0x2a1e0088e188d3b 0x2cba0c1c4490305)) (q (w 0x18a44034aad8e36 0x2af625d8f84900f 0x35320a2c6f10289 0xbbc02646f18cca) (w 0x2b567368b50809b 0x2fda594c5db1fb1 0x18c41274b2f8e0e 0x2d463128c08849f)))))) (q (q (q (q (q (w 0x21e24b9c71312e5 0x1c140da48799cda 0x8de3118236836b 0x2742278c6df09e1) (w 0x1c1c4be46df8e36 0x218e319886292fb 0x30405c82b10165 0x275c73489f08167)) (q (w 0xab474c42b194aa 0x158a369c6d30c2a 0x4f409c89d1802a 0x34542af8ba896eb) (w 0x11ac39486ff1cc6 0x31da3e3c7c710ca 0x14f43a5486584c2 0x39e41a14b858e56))) (q (q (w 0x1ca46054b89869a 0x1c1c1ce8ad8972f 0x3cc6128c1c95b3 0x11341d94b9f886e) (w 0xece2ed8dbf0036 0x2ea627084e71dad 0x3b54014802508ad 0x8447388b71047a)) (q (w 0x960f185d705de 0x3b5a014c5a31c5d 0x36425d6c5650ae2 0xaa60d383cd0552) (w 0x276a5f7c0e91cc1 0x279c4f489cf1fbe 0xb7e27582de97ef 0x1e3453d8537146d)))) (q (q (q (w 0x12bc2588ee29813 0x303608a834a8963 0xa7e14f82a70c09 0x252a62bc5a50b0d) (w 0x3db472d8a530b4a 0xe4c21e8bbe98ef 0x120410a85d702ea 0x29c40cb8e5f01f6)) (q (w 0x29044a58a190dbe 0x168430e8657124a 0x1c9468385a50b36 0x20cc38b8a291512) (w 0x3fac46988890fc6 0x376446c882118ee 0x2a4c1e682a114fa 0x290236fc5830f2e))) (q (q (w 0x40419a86eb100e 0x208444486df14a6 0x29f46ec88d911a6 0x1c5c3cb82a11526) (w 0x2e236fc583079a 0xc4447e89610386 0x4ac384806900ea 0x124406c8a4114e2)) (q (w 0x14242858433093a 0x254c04d84f70ae2 0x3ec58a87d30fc2 0x286440c881f033a) (w 0x166c2d08c771296 0x1d617785830b4a 0x290204dc36d1295 0x207e52987e18a5a))))) (q (q (q (q (w 0x222c41088d50dd1 0x294a514c3cd111a 0x28a456e4a898a5a 0x147c28e80f70876) (w 0x2a6c34d87130dbe 0x13dc3cb8a930f06 0x33744b988288dbf 0x15d428e89250876)) (q (w 0x2c8470789cb0b92 0x9b44a583d309ee 0x16fc56d87831536 0x10ec5de852095bb) (w 0x160c2e489b10a12 0x252c56e8d79013a 0x13dc36f89e704da 0x2a4c3c18a9b1316))) (q (q (w 0x18742df8adb0f2e 0x195c53882a114fa 0x1b7e4d6881f0e4a 0x390256ec2ef171d) (w 0x15d44928961034e 0x262c588858701ee 0xd744e5807505de 0x1e0c54d83cd0e2e)) (q (w 0xd5c4f3835f1402 0x2de203ac9ad0dbe 0x207a36fc1af05ae 0x18f4705407580ea) (w 0x25862b88a18903f 0xb4c44e86730475 0x18ac34d82110e2e 0x227626c84628477)))) (q (q (q (w 0x259c198858319d5 0x26a4b3cab3079a 0x258204dc0f701f6 0x2f842c185870aca) (w 0x3e4c53e84730136 0x102c4148ab3164e 0x13dc6838925034e 0x262c16987e114a6)) (q (w 0x8d419683ff06c2 0x25864d283cd00ea 0x25864b087831535 0x259e40a89670fdd) (w 0x3fac1b684d11c7d 0x207c4a58381034e 0x1fbc74384070816 0x1e43c18a9b1052))) (q (q (w 0x1c9427b80751482 0x18242b28d7489a3 0x160c7f582ed0b0e 0x2acc5f0814f066a) (w 0x29f46318a7109a2 0xb4c32189670422 0x13dc4d287250136 0xf34520852d14a6)) (q (w 0x25843c18a9b0e2e 0x26e03a82351316 0x13462e685d10b0d 0xda2174c69b05d1) (w 0x258610886098d36 0x259e46088170661 0x216e795885b1431 0x26e2df809b15b5)))))))) (q (q (q (q (q (q (q (w 0x2c5467880e50099 0x207444587f51032 0x262469d8bae809b 0x9047f581db1206) (w 0x3a1c4168b69103e 0x2a6c4a589a505a6 0x14b4529878304da 0x16fc538863d15b6)) (q (w 0x1e404d89e7046a 0x26d2120c0751482 0x160c1048e29013a 0x6741e98769104e) (w 0x1e44c5826d1296 0x2b6c1698a410c86 0xd447bb80750b7e 0x33453e869b05f6))) (q (q (w 0x279c3c18a9b0482 0x26265208a890136 0x10cc2d0859b1431 0x262c2ba88590b0e) (w 0x38cc42d485989ee 0x390c071812b01ee 0x20b43e78859124a 0x2a6c4a5819d1d0e)) (q (w 0x294c3c184f704da 0x1e44c489cb0fc2 0x90456d82d31482 0x1d42df809b13ce) (w 0x309203ac5bf17ae 0x2c9c5584241886e 0x216645c88af1042 0x1aea42dc5371481)))) (q (q (q (w 0xd1a35dc73b027a 0x34f4206498985f6 0x262e16583950d02 0x34820d5c2d70355) (w 0x180241dc8011076 0x390234fc69f041a 0x14424d2c38705ea 0x31ec6f849b5886a)) (q (w 0x13dc04e8d789397 0x286601b8c249403 0xe541658c6b1499 0x244dd4a898e0a) (w 0x1a4e1e686928013 0x176c39f8dc9005d 0x1f162ba87c49377 0xe8a200c4c50801))) (q (q (w 0xe8c0044ab197ca 0x2f9625785fe977f 0x34ea244c4891741 0x2e541934ba181d6) (w 0xbec08a8d191742 0x50c5d04b9594a6 0x2e541bd834715aa 0xbec3f08a5309ee)) (q (w 0x6a1bdc9e7069a 0x37823f0c4fd142a 0x290250ac5db0c8e 0x26c5318b958a66) (w 0x26e1bd885b152e 0xdee335874f1761 0x291c5d0c52d1469 0x1f24745889098d7))))) (q (q (q (q (w 0x31de5538763096a 0x31ee3e482c91121 0xd2a64ac52f1461 0x2b045038303021a) (w 0x2e442b14a078c96 0x31866308c229937 0x22651c5711369 0xbdc48447358e6a)) (q (w 0x1ce03982d885ef 0xb6607780e90ac5 0x1ca484c42d1425 0x198c13c8f350666) (w 0x39c40268025047a 0x78c3128ecb1ce6 0x9610882ef0e26 0x136177804d1c55))) (q (q (w 0x396a039c7991479 0x297a199c9391ade 0x76c7024cd18a52 0x85439982aa99bb) (w 0xa961ed82a50d4e 0xaae72d881b1551 0x154c3a28f490a21 0x1d162d688448e67)) (q (w 0x158a1a6c34d0011 0x2482674c115021a 0x22cc0ff4d138aea 0x1a5e24f86969167) (w 0x3456381839d1165 0xc3268cc79d1479 0xe6c0ff8d2184fa 0xf641ef87c883ff)))) (q (q (q (w 0x3bb43ed84289a77 0x46456a4d3d8a16 0x14bc5224d4d89f6 0x1ee441283e09adf) (w 0x1e643c286bc87c3 0x173c2c38bf0904b 0x26e406082b90b96 0x20cc13588e5037a)) (q (w 0x24c4113824b1196 0x1ca44be8b291b8e 0x9844ac89e90f42 0x19cc6e481d113c6) (w 0xe440f985f30512 0x19242ed868d13ce 0xd7c4e7835d0012 0x14cc4ea41f398c6))) (q (q (w 0x1e0c2e5c9d90497 0x35ca0f9c1f30d1b 0x35d632485db1d3e 0x161c0b987fb13ad) (w 0x38243de8b451196 0x142c06c8b9b061a 0x2564002856509f2 0x1a640ed89e313be)) (q (w 0x192430a8b1304d2 0x1e841218c330bb6 0xd7400483910e0e 0x1ca4631835f139e) (w 0x2d1634689e913ce 0x3646e387b70619 0x16644de88470ce6 0x1e841c88729168a)))))) (q (q (q (q (q (w 0x273c1ae800913ce 0x76c34689e906be 0x90c30a8c330986 0x1a362ed864918c6) (w 0x16644de849f1e8d 0x357423a80c9161e 0x130c3468efb13ae 0x176c1218c330c2a)) (q (w 0x318c1ae89590c92 0x1bf2346c9cd13c6 0x13dc58584750196 0x1d6477d89d71aba) (w 0x1a342f98d750ea2 0x7cc32485db139a 0x9144eb40cb93c6 0x2284405844f159e))) (q (q (w 0x1bf41768305061e 0x90c4dd84f91866 0x17cc4de89cd03b6 0x379434c86cd0d5e) (w 0x279c4ec87070722 0x1e2c3cb802f13d2 0x273c0f980cb0f02 0x176c1ae835f0012)) (q (w 0xbe63189590c92 0x275a065c2031ae9 0x18c5c841f39e0a 0x151c2a54243889e) (w 0x228406485991e56 0x13dc121818312b2 0xbe2ed8649005e 0x176c017804317cd)))) (q (q (q (w 0x1d02017c1f30c92 0x382428f81f38a92 0x2ef4697830309fe 0x98c2948da706e6) (w 0x17cc56281d3008e 0x331c64c86cd0be2 0x19242ed8de5019a 0x176c1b98da683a7)) (q (w 0x127c6f442458c92 0x176c7848b6f086e 0x151e2b1830f8c92 0x37943b58c01048a) (w 0x74c3d086490bb6 0x74e29483ff0b7e 0x9162ed8c010a8d 0x158a2a3c6951589))) (q (q (w 0x1d443ac8c011e12 0x60c35e8261158a 0x33464c837309ee 0x369a2a4c5db0c92) (w 0x1a360e9854b9df6 0x3794346877b0a91 0xbc0e986490bb6 0x74e01781d30f16)) (q (w 0x34bc18184ff1c11 0x152632485db06e6 0x1aaa346c33f0a41 0x14cc4f745b18b62) (w 0x318a0e9c1d30d57 0xbc0e9884786aa 0xa3c021820283a7 0x22860668de91ae6))))) (q (q (q (q (w 0x2566450843719d1 0x3cac1bc8d690f41 0x22844238c63067a 0x11246e2861512b2) (w 0xcf62ed86490c26 0x98465f876b1625 0x176c2f98ac50a92 0x36a24ddc0cd0c92)) (q (w 0x160c5a2c93d033a 0x1d144228e5914ca 0x297c4f982d31972 0x9845894745933e) (w 0x1e343c185470572 0x81c4dd849b0e8a 0x22844ac833d0d32 0x211c06686490bb6))) (q (q (w 0x91219ec02f03a6 0x98c58985251bde 0x1e342a3852584c2 0x1d1606686490bb6) (w 0x21165228efb0f41 0x2b123a2c49b0e89 0x21143c687450a4a 0x33442386490bb6)) (q (w 0x1d163738dc68a4b 0x80a292cc210a49 0x3346f4828f061e 0x1e3452242039ae6) (w 0x1d04122428f9df6 0x11b423b854704c6 0x192406685db17e2 0x18543098dc5045a)))) (q (q (q (w 0x176c14782030a4a 0x98c3a042038c92 0x1d453142459c12 0x74c19e82028a4b) (w 0x1edc6e34203805e 0x1cfc2a18e08867b 0x2ef40f989968a87 0x17c42f980470a92)) (q (w 0x331c32482630d0e 0x2d4c65c41f38bb6 0x2b1413886850602 0x3544066826503e6) (w 0x25c43c585db0c92 0x80c3cb8c1d0f2e 0xbc64c81d3005e 0x19441af8724805f))) (q (q (w 0x5dc29989d883a7 0x275a0f9c17713aa 0x5dc4ea852d09ee 0x36472a890a8407) (w 0x16622a3c31115b2 0x15c42b289d708e6 0x179421685090a5a 0x1ef443f85470dd6)) (q (w 0xe446e388cb118a 0x27a44f387290cea 0x2438487830f1a 0x275431a82a106ba) (w 0x74c4e781f30406 0xbc0bb89db13c6 0x14cc3cd89d883e7 0x27a43948d8e8407))))))) (q (q (q (q (q (w 0x329c2d18b09033a 0x315c68385871262 0x19d43a1852d13ae 0x242a150c9db0e0a) (w 0xa842a985751c4a 0xa864ed86751326 0x32d440680d90e65 0xa822a3c1e310fa)) (q (w 0x383400489d503ae 0x264c4f1879b139e 0x172c3c689e703e6 0xc42150c02f13b6) (w 0x1c1c37686e5067a 0x1d14188433d8722 0x168c4ba89ae8a93 0x16661368587125a))) (q (q (w 0x1664328cf511339 0xe440eb88cb1066 0x2672343c5751c1a 0x1e0c4d746ed8a5a) (w 0xe443438d030e67 0x14b452346879c1a 0x291a3a0c26d0e7f 0x4ac07b80fd1722)) (q (w 0x674661882d0f9e 0x11d406c8741127e 0x15d45f78e0f0a16 0x3f61c88a3500f2) (w 0x28d407e84f70e7d 0x27d207ec6871342 0x1cfe07e86878f36 0x12c10e807913dd)))) (q (q (q (w 0xb544738f0d08ea 0xe041c485470fe2 0x18dc33a85fb0fe6 0x2fbc4fc873f03c6) (w 0x7cc15080fd0aea 0x2b1c475421d805e 0xb543f8887d101a 0x15d410e81c311ce)) (q (w 0x78c31b867501fa 0xbc0f982a10e7e 0x1e6c4ca421d8f36 0x7cc01780fd043a) (w 0x1f6c6ef40fd8542 0xd445ad857501e2 0x3f4004821d85f6 0x3f60f982a1005e))) (q (q (w 0x82446587f71305 0x4646818c931372 0x3c02184a11e82 0x305401f838110ca) (w 0x377c3d5899915aa 0xbec3a18baf064a 0xd4439289031e5e 0x27c239fc79b0f06)) (q (w 0x11d463881150a5a 0x27bc501873f01e6 0x240c3c1879b13ea 0xbec07e81f3005e) (w 0x360a3a0c2a106a2 0x31c40878c31187e 0x1d1617d83510846 0x25c021873f18d5))))) (q (q (w 0x1d1423a80f3175e 0xffc3a189030f06 0x3f40f9802f0e82 0x238c613473f8542) (w 0x3d8c6a688331372 0xfc02184a110ca 0xc943d589991196 0x21541cb8749175e)) (q (w 0x1d144ca87291bda 0x1c943c1879b135e 0x241c33a87051206 0xd4417d873f1342) (w 0x1d0c0f982a1005e 0x4a181fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,1474612),(6,1769950938648330244),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,2576153255606599785452628997480489),(20,1148541614467727495),(21,10773348923201055662093),(23,136904701681718),(25,128450877253388956818538501),(26,7674638256168252850309),(31,125355601207437),(33,14429757573),(38,3800484176835083935785),(40,108203214755541699262603271),(49,70126220951332925597876375),(53,10920940922624901677063),(57,136902150586440),(58,138555177050236),(59,13134550210372281212969),(64,11275468937),(65,1080969475564830864),(66,1207024624592855044),(69,8707854109071897665669),(75,17047003262),(77,138551418593404),(78,999917325649092740),(88,113260906021007),(89,515045321926098099812703469702),(97,38388006967746290789048373),(98,124824616379946375282081811),(100,69823915677937120580886660),(101,5111783786803857670274693641601156),(102,127008962437301),(104,76775202269755489448607876),(106,100067639189659),(107,968373436358566035),(109,262463238002875734110222065670),(111,14093884489946423025695),(112,11363649242107861958661),(126,616566683636705412940269756470),(129,1396163717401862163),(130,125356473065513),(146,1026920227353051177),(148,7727890247903576009709022910128169),(150,98966516703367),(152,1130504673687797908),(153,1896033036785582088),(154,4685909879624235917343),(155,1270082716897075218),(157,77075699505508196780597405),(160,37783101291044111051563044),(161,118211594215559),(162,77078282306397989200248994),(164,995397782834733202),(166,1753209),(167,11437553318590417379350),(172,62870636581021727692275848),(174,66800826099900788803485832),(178,63477898356985088577031112086896042078),(184,5760439563852157033776580529463316),(185,114852565098911132782436397),(187,136904701305001),(188,886400735277397600362601693191),(190,67405289081771194986889352),(191,557121078272726585324201902213),(193,8560329705974398599375),(194,17046683745),(196,68010157743385838343037070),(200,68009715161149553970987158),(205,105563720646689),(207,108202698242201285109932073),(208,2535581005433407761607745259954193),(212,93696104915636158239940630),(213,11806479219254303629329),(216,4624854909797813294788254985568404),(218,126035128835757662777286697),(228,419247152002633912475140212974032112369668),(229,139103322169492),(230,13245334269153927553118),(231,224307217989731),(232,138554573168781),(233,136904701386921),(235,1966243),(236,38388006967746293205008432),(245,262460819671553603842240454660),(246,10773348923201055662084),(247,10773348927599706152964),(249,1121528264114118710),(255,940927521831035346569444827156),(257,1121502422301745206),(258,1026915284316102788),(259,131406069620886),(263,2150098843603716459575852614696964),(268,262460819745340580137078677510),(269,10847144917140509089798),(270,75264044999718811301380253),(279,819750800968704134),(280,311994441502579288907440308268),(281,1035923583082487942),(283,7727890247903465320234632484626505),(284,136902150701153),(285,8620598554945877501520764572459049),(288,125908510998661),(289,574474002033395903085571014791),(290,628949710807036107516104032429),(291,108505778346419773397311553),(292,2576123542324171682469133957726216),(293,12214607926),(294,139654957310078),(295,10920936402533539455012),(297,126457663250599),(301,8560118009301034123397),(303,1806001728584532012),(306,1085494519158989007),(307,136349240836228),(309,1441214007528095761),(310,123709488029855),(311,15237582629114559127646),(312,102266259734690),(319,111225344864159680141066285),(322,105016045478050),(323,38388006967746293205024816),(325,17046683735),(327,139104932773984),(328,70126147164347284642439316),(335,108203214755541697383882799),(336,1121528264114225206),(338,70622499146272975151635090492348579887),(340,38387896273750158593155101),(341,4686035996356385349663),(344,792358399828260159625506553904),(348,76775645027646455489872070),(350,96722920871109211657732156),(355,419247152002633912475140212972383449022470),(362,10920981455571303825425),(364,131951932645510),(366,515039277629059442638784151688),(367,72846082454832482526281868),(372,38387564200851425773150249),(373,13208440776058035019846),(379,262463237633895815541051154436),(380,14646976032994075500562),(387,837769598330101906),(390,1387141674136010772),(391,9298280541413728624773),(394,14130714927699797540944),(400,8597029516245814632596),(408,1396149973036613654),(409,47757255910775859194552373),(412,9187442420738211446838),(413,128150822743997068924469279),(414,4612172452821238980628),(422,106115288719412),(436,314473646274736963220564008998),(438,1013428127752511638),(439,1035946125889290377),(440,9298154414233064145051),(441,8560329705974398378119),(442,1121523314164293729),(443,5152281742740121736583994464714894),(444,1139534965237276850),(445,77077323003627120782090373),(446,999917328669073543),(447,846777897163235461),(453,17047486590),(460,17046683769),(463,121509860581509),(464,262462633392378466706752110620),(465,869298644079460514),(466,869298643609600157),(467,1139516821281816738),(472,2535603293493525574025291447631910),(473,75264524642111616764641415),(477,1121527164602982526),(479,314474553079800153585719427120),(482,14352044306644888551455),(487,1567320846489067548),(490,144295676237479092629783422816950273032236),(496,262462633466165444101101944862),(497,311992928758686608703401328670),(501,105015844151461),(503,1148522920622260386),(504,1148522919883980959),(509,1842008532686258180),(510,279808000370424893023302664236),(512,15436669071),(522,20771581045703949374912865425217019933),(525,591805464999363113123472277638),(526,111225344864159681416273961),(527,13208440776058102145091),(528,4686036011203080773682),(529,1121500773102297223),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,107598678045244540498288645),(536,1459208065542299652),(540,125358017388676),(542,108203214796074095909396553),(544,108202919607636518232317959),(547,12027664488512367419398),(552,3137893),(553,126457663250566),(555,257522057164172478927826354196),(562,68009641311112967805321352),(563,1135039063399170237),(564,13208413752811003355174),(565,15053020595190753755202),(567,923326993851793540),(569,1040455223410835663),(570,80273342496881),(572,3456759802610970293228846919682433648594952196),(573,986377388634980484),(574,262463237744594295481530769412),(575,9335065931074389024913),(577,37783433336941040001228877),(580,14020088513050675093573),(581,3969690555134157295794631275832246199942234148),(583,8486470663285670854790),(587,594278926303732231058777817224),(592,616566683636705426134409289782),(593,140202162643094),(597,13577312602189103489072),(598,13577312604388730724400),(600,14093884498194371043399),(603,99515802632220),(607,7637744768020833730696),(616,123709487857825),(619,131947905556497),(621,11363757363134139375652),(632,108207052178212438181470291),(633,75264081708555524902273188),(634,1787978535861379090),(638,123709756727431),(647,2031830),(651,108202919607636519708975187),(652,122060489285767),(653,1031445275376517253),(658,138555176222816),(664,32702415028987521927355516848328005818250493804588),(668,13171538280711226884156),(671,14093884496543291547703),(673,8523427207879213932722),(674,6004187518583481351833409825325064),(675,1032479775680835256239520129065),(676,7708078258235046549356053585633300),(677,16980295777),(678,123709487816852),(688,96721149875561503081857056),(689,131951194325124),(691,1139534415481462938),(695,1139531116677685405),(706,19185017531999678667649133965369652763422021286116640177061954),(707,122060556394658),(713,314474553079768621790184005663),(716,53173683918316060342634302596406804520),(718,9187523489386238214312),(728,77077101530108795473338518),(737,1693419988264484965),(738,124826276857168573564903465),(739,14093884496543895789647),(741,15033876534),(746,111225787599531549271654441),(748,8301958157414907936913),(750,14899929223),(753,114853413662641073013882917),(756,139103053660256),(757,107599010140684363212816420),(759,71637304308265030409142420),(769,15435874401),(772,314473646385417427662821318694),(773,131407277514886),(774,8449478085502700003490),(775,14093884498192089227295),(802,10921017467326362361892),(808,14362673192),(816,279807395833728110513388732462),(819,7181353014),(821,1013428127618293917),(822,277331515939669825596911108140),(823,89464348029149190027550728),(824,14093884494345342033979),(827,11806425149670295044137),(833,8523220018653901873302),(835,1121521666641133632),(838,7933045816480922788007),(839,16644751480),(840,1135039063399366828),(841,96718751479049958212427805),(842,1135039063399170220),(843,1135037413527888044),(846,11363757328498919055401),(847,886400735609443500039457857577),(852,172884214037719771400932070998304895778876),(853,12885696576),(854,8892407130847169839230),(860,1148555357825917087),(861,5172608729671458909241187981582493),(862,1144046262788145326),(872,10920940906132697063460),(873,4888650045273936100151234779332776),(876,127008022913159),(879,11806488226453558583313),(884,7748648029807043737515856499236886),(886,117659019059240),(887,130568490055422470280331314),(888,33854018585804027250196524),(910,13577884568688433569833),(920,8412679160296561352741),(921,1121520013548699688),(922,77078282130749906077515828),(930,345768760524432692252056944339360612057223),(931,933444573054567718107344601165),(934,1711436585126035516),(935,140202430685341),(938,14020097521897922011165),(939,711654507393851420),(944,63473212966837899587181743815665393708),(947,1720444884026638398),(948,38387453479834795660148768),(953,77077839584555615481380999),(954,8523364137141049639047),(955,9408857413717297979570),(977,14020088509751603486811),(979,1751958533056086060),(980,1787969188669833225),(981,128107198849172),(982,1823994134176776196),(983,3318039),(984,594281345004146879235148103814),(985,6789226077373397647508),(986,126035128903311657187844116),(987,3121461),(988,1769972931565568044),(989,3514653),(990,3547445),(991,4503148070659668846165739286274198),(992,3318029),(993,8486502191235264528518),(994,1013431975908974737),(995,34712080154090341327987238397894703216697601900590),(996,262470492037476332793191841836),(999,3449113),(1001,3514649),(1002,3547417),(1003,15301640289),(1004,3318043),(1005,14765301893),(1006,3547421),(1007,3383583),(1008,1013428127752880263),(1009,3547423),(1011,3252517),(1012,4270750613153554394347372147727047945900670982),(1014,3252519),(1017,4612194980714644938793),(1018,3481897),(1019,3547433),(1020,107598678099293235598630980),(1021,420610109544301462175157514935315024281644),(1022,1783483730447679532),(1023,126035018231867610875183154),(1024,1819512527466643500),(1025,1842030525603495980),(1026,127243944051482240049889330),(1027,108203546837467422681391177),(1028,56825896815999337094086801),(1031,115154169283443240294711316),(1033,1711436585125765173),(1034,10920940906132697063462),(1035,2548009),(1037,3137847),(1039,89464237222577361335427080),(1040,3547447),(1041,14765670421),(1042,1121527712680779950),(1043,257511175503540295367743766536),(1049,3547457),(1050,3252551),(1051,950362887817699476),(1052,11437661434118532382758),(1053,262467771732989741396790706180),(1056,3318087),(1057,3318109),(1060,3449161),(1061,140202833797270),(1062,855784546662424726),(1063,15053034108739421585474),(1064,14610298737421724516418),(1065,9187446928742395822239),(1066,756685010740740136),(1068,933442456770242035414397665302),(1069,16912449657),(1070,287236245327382478658266857508),(1071,139103322128580),(1072,628946084066479763374172848263),(1073,62642445476905408454064726708182335517),(1074,1135012671898640540),(1076,864771401797632064),(1077,8117513257767505510534),(1079,114859316620751259287593005),(1081,2292179711696774801765023678332960),(1082,2150158270771006118243477641109550),(1083,1143994578694602878),(1084,7084378487253365866644),(1086,3416421),(1087,3449189),(1088,3481957),(1090,127558852722851),(1092,3449191),(1093,3481959),(1095,14093884498193834369118),(1096,2271899778577775274351287710793772),(1097,8486470663288824971398),(1098,963850593599782998),(1099,4686036011203080994878),(1102,812122821762865142199866236936),(1103,3481969),(1106,124826092412252981700476978),(1107,1126024165750923445),(1108,1008886589873487968),(1109,314474553079777614144219832368),(1110,657604719426961424),(1113,314474553374993101358751350844),(1114,80273342496840),(1117,8523251547150365327510),(1118,38388006967746293204910118),(1120,10920981438529343397926),(1121,38388006967746293205008422),(1124,15790975927630359339028),(1126,3137845),(1127,4422080338314117699579800034803847),(1131,126035128867289459990233148),(1133,702640711069343772),(1135,108203546837467422882455593),(1136,299617157098853693286259228704),(1137,756683909819277361),(1140,1144037465621373086),(1147,11806479219254303899693),(1153,15302303891),(1156,13134969046239419998249),(1159,8265145767599376162974),(1160,2109620683221846651329439890481184),(1167,11806479210458210877493),(1172,111225787599526599590420497),(1175,1080963426908545158),(1178,262474118335261271873208705030),(1179,711649014467035166),(1185,4237311749177358841159161402085757467436146734),(1186,262474118076930293647676858374),(1191,14020088513049668231213),(1193,10551960984264655495182),(1194,314471832996706020120186093616),(1195,126458266828947),(1197,4464580473187998277652),(1198,314473344264642967556124311583),(1199,9408663734191356371094),(1200,314473646385417427662821318697),(1201,14905541226988472623148),(1202,125352446599209),(1203,279796514062347898620161081366),(1205,37783433390982034291671069),(1206,549710363957796167558068674705),(1207,38387564200849226951163935),(1209,124826276857169123924820030),(1210,1441221704109490207),(1211,314473344264642967556929617951),(1212,140204443983974),(1213,136904768413877),(1214,38388007008281436214435871),(1215,419247152002633912475140212974033521770502),(1216,940942028867007175288410374204),(1217,89469365953408239785025574),(1218,37783212016539602115731488),(1220,828762948898177174),(1221,37782658519626953905217568),(1222,118210788761747),(1224,1139537714687090857),(1227,8523395679379461947524),(1228,68915560935102388437680265),(1234,309520675531379685483857838102),(1235,7748766872050815147554488925601854),(1240,314470925933374897526839713823),(1241,500944830249556484759200505876703185543176),(1242,120960037585029),(1243,1117012568181407864),(1246,8707908163813708087502),(1247,923345687831535751),(1248,1013431426019033128),(1249,314474553374930017424165298198),(1250,125908846616709),(1251,7261734054629726861080875672330310),(1252,1117016417478754424),(1253,72241804080033096134967464),(1254,127008962322565),(1256,8855419053362740609158),(1257,108203399286036679835312166),(1264,8301967182756440096913),(1269,1144046262788145329),(1270,14020088513050473963580),(1277,71946858883413538964472055771764768809),(1280,1026942775260889220),(1283,4685803659968301963383698298781828),(1285,1148541615004549255),(1287,2576175538829464527169595507990557),(1289,13134545706772720951337),(1290,1085494519158710445),(1291,131956697145449),(1292,118210654445701),(1293,5172583969358076896419974768468118),(1294,101167217844371),(1295,1720444884026351671),(1297,299617157098853693286393544736),(1299,1116972980930379896),(1300,108505778314892924187762710),(1301,1148549311787319474),(1303,9408965504507206557855),(1309,440756830163169145189180882972),(1318,114852565098911131977130029),(1326,8523251546600273862791),(1333,7748506937589557275769059312255070),(1339,14020088509751603200059),(1345,869283245211238428),(1347,68009641239055924328562821),(1348,37783433323410446352719904),(1349,11363649248705133256724),(1351,14020088509751603241019),(1358,11806208974138932191261),(1359,626473226892776309469433274421),(1360,828761848849604741),(1361,855785096552554646),(1362,6936804533563372576901),(1363,14093884498194169839678),(1364,14093884498192558907423),(1365,115459204999266211096936499),(1366,31133566412668951580811305),(1367,1148536116574019782),(1368,4219219099543135032784161927733384),(1369,3383607),(1370,7121271974300132548756),(1371,3416445),(1372,1071984270166614182),(1373,14093884498193834369086),(1374,14430118095),(1375,544759509646406076895413289100),(1376,1040457422433755271),(1377,115463853326544816277217311),(1380,11363739317949035880468),(1381,11437512784544503603222),(1382,115759001155155279460712518),(1383,3383679),(1384,3137917),(1385,56826191963905616159858828),(1386,9371774752393350267028),(1387,2535603292889062664220725840937040),(1388,1387177408264028189),(1389,136897519943744),(1390,287221736446443472858439221268),(1391,1724945185656176744),(1392,9150310206077084893214),(1393,3121473),(1394,136897654390848),(1395,2150173131189928875084353894891550),(1396,4612235510911798231069),(1397,69277555032128),(1398,2548021),(1399,9408668240540568117398),(1400,3137895),(1401,2576175538828136249009048058765332),(1402,3137857),(1403,4686035992508765700127),(1404,314474552304843223513463783446),(1405,1080989263283986504),(1406,11363739315200122454036),(1407,13245271212161739063376),(1408,846777897163399315),(1409,103366442524819),(1410,896315842521899142),(1411,631407152995754114171500994708),(1413,14765711508),(1414,38385793119740276307787798),(1415,16979828883),(1416,14899929238),(1417,1144046262788087982),(1418,3416373),(1419,9334881264245931221125),(1420,38388006850631808615448607),(1421,279804976653788186213557207060),(1422,21103786617748996635683662992473661471),(1423,3449209),(1424,100617462030469),(1425,125352446664809),(1426,1026920778719633462),(1427,3383655),(1428,75264487748623469815120038),(1429,14093884489945752133694),(1430,950360688727212182),(1431,15385147558008749203492),(1432,131956831363177),(1433,9408771818932743168154),(1434,314474553079777614144353992736),(1435,101166009729078),(1436,72846340961476933524832328),(1437,4686036011203080978492),(1438,38385793119740276106379296),(1439,140204443664456),(1440,11400650854583918886972),(1441,309521886338902304169849552916),(1442,554644894855693584471312310320),(1443,2576175539735826751410799137669158),(1444,63145550647122476797166260155119534116),(1445,59488916131983744046680402108340305926),(1446,314474553190408538990710325280),(1447,257509664014224383754369138696),(1448,31133566403653505653219348),(1449,1017933926738911410),(1450,11474437830878757224508),(1451,11843372709052802367539),(1452,14093426709),(1453,1121496924677243037),(1454,2271904730338006202848682145497134),(1455,15532901661179784798246),(1456,631419243840446821342454792354),(1457,1040455223410417811),(1458,76171182117838041390874820),(1459,1139514621721690274),(1460,3449129),(1461,314470926191642825358326612016),(1462,115461875015701),(1464,11363716799950899028004),(1465,15385147574505182167100),(1466,72543150154257864512987270),(1467,828762948898160788),(1468,11806488200064608370720),(1469,11437512784544503603238),(1470,62871706505693199774892168),(1471,11437553318590417379366),(1472,1396180210076278806),(1473,75262384554053699334561942),(1474,14020088509750731038780),(1475,14020097521899197399100),(1476,58337423119986236008480930),(1477,2576128491667288936085707345477676),(1478,10920940888539839766533),(1479,287221736446443471758726266900),(1480,1040449725516660871),(1481,71939646596776408280121521),(1482,16912449633),(1483,14020097521898996146268),(1484,37783433354935644281241632),(1486,13245334237813953413158),(1487,1031447472117948512),(1488,15301640279),(1489,1040449725516734599),(1490,138553766912117),(1491,846777897297813668),(1492,1013429776952729672),(1493,131956831232041),(1494,123709890871368),(1495,1121496924677243028),(1496,1013429776952729733),(1497,1040423327975784488),(1498,63145550647122476797166260155119796292),(1499,1080989261941514281),(1500,851279847053607069),(1501,124809335308436),(1502,7932987261437885997188),(1503,869298643609600052),(1504,1121499673590669445),(1505,92370050818182),(1506,828761849185280148),(1507,11437553318590417354790),(1508,79172421296209),(1509,1121499673590669476),(1510,92368641007625),(1511,1121500773102297238),(1512,1396185707164516383),(1513,105563586043937),(1514,1720444882952634419),(1515,1135044003617439840),(1516,1261089811427672072),(1517,11437512780696078565398),(1518,11363487112520941248532),(1519,14093623317),(1520,15237582613718174720022),(1521,2150190453584401461496005454520324),(1522,886400735498763035597200941135),(1523,1044961022799282309),(1524,15033172055),(1525,314474552304843223513463832608),(1526,9408965508355497320607),(1527,14765236371),(1528,117661570228358),(1529,8117414157133750182035),(1530,62870636653085369849487502),(1531,5152356030023180206816579912515638),(1532,123709487833238),(1533,14093884491595489198127),(1534,762637562868388334203147034674),(1535,10920927395334150496294),(1536,137454121574547),(1537,1148548761762881695),(1538,819741998432395327),(1539,1144038015242321948),(1540,139103657795686),(1541,14020088513050473963612),(1542,7932955736241568268423),(1543,14020088513050473570349),(1544,1441187618913329169),(1545,7084252354570109820981),(1547,19647332212727234408218646),(1548,8302025743298779676831),(1549,8302025743298712887456),(1550,15034138720),(1551,139652339056713),(1553,14093884496544566927454),(1554,14430011540),(1555,1441220604597764125),(1556,1085497268072390820),(1557,2150190453584585897409895756611588),(1558,314468808837270880602240155676),(1559,576949881706115761722038304918),(1561,1121523316177813670),(1562,117658348609669),(1563,66497856833787026402869393),(1564,1787965339640979460),(1565,3121509),(1566,13171538285660035973180),(1568,6936696433976968110220),(1569,123709756727494),(1570,421967749342159459622661963987299036446724),(1571,118210789040275),(1572,14430027926),(1573,9150553435095270719608),(1574,1144050653183565944),(1575,9664012297),(1576,60150848751903525773131908),(1577,14610298723676822274079),(1578,11275083816),(1579,1013430876867149983),(1580,108206203155103788065808425),(1581,1035923583082487951),(1582,34156139369260885760835601),(1583,14093884498192089145375),(1584,7748766872050815147554488925798470),(1585,136904701681848),(1586,8523251547150365376687),(1587,126451958226985),(1588,1044962122310688903),(1589,15302574180),(1590,1022420481855627428),(1591,75264192600716641195188359),(1592,8523224525002509566087),(1593,4686036011203685048382),(1594,11275280424),(1595,285857938298936282707408083334315654616395251412582444),(1596,8449437547608159715461),(1597,148380726276937133354443399985792811409452),(1598,828762948898250902),(1599,108203214782563847118823462),(1600,13872514559911377379369),(1601,111225861422538290866479152),(1602,7464558159129905195981896342634544),(1603,1080943079768596521),(1604,21103786620225480697445307646606786604),(1605,16643981409),(1606,77075810226509984157679766),(1607,66497856797758229383905413),(1608,14093884496544566927422),(1610,14362288200),(1611,6494006103054195196039),(1612,136904567087273),(1613,72544072541029182968316036),(1614,1080943080238358569),(1615,1080990362929848399),(1616,139103322128532),(1617,123708816654469),(1618,14093884498194169970750),(1619,9297978754048064987190),(1620,9298194926832661831741),(1621,1134992872836702269),(1622,131949516365865),(1623,14093884498192089202719),(1624,846777897163571333),(1625,4624934140076169162931527503552660),(1626,126035128867289459990429732),(1627,104465954168995),(1628,1008926177124515936),(1629,9371954918371362455710),(1630,70126220951332925597876358),(1632,108203214782563847118413862),(1633,11806425149670160670752),(1634,15089733919010300411908),(1636,1026940575902449812),(1637,1396180759832092691),(1638,8302025738897511932049),(1639,1117018059497611305),(1640,131956428636247),(1641,540419908648873741938555603450339256508437),(1642,1387177408263913501),(1643,15436906723),(1644,2393557084698662332589892580884502),(1645,4686022490505305563183),(1646,11363937525265336819765),(1647,120960373399709),(1648,139102315258013),(1649,120960373399685),(1650,74961333834901890245099640),(1651,2031713),(1652,1080982120351064196),(1653,14899929111),(1654,1144034165945630846),(1655,122060220588179),(1656,11363649242107862130708),(1657,5152281742740121750094793346826382),(1658,869299193969549462),(1659,136904768413865),(1660,11437512784544503603231),(1661,115758115495227372037423126),(1662,107599010140684363347304516),(1663,8523395679382683246727),(1664,1711506404651393084),(1665,14020097521898996146236),(1666,68916889231285583149793437),(1667,123709488013469),(1668,14020088509750529458235),(1669,14020088509750529450013),(1670,9150553421901131186296),(1671,14093884496544902029359),(1672,74960485212607560323203220),(1673,1080987620459020316),(1674,314474553374993096960435986461),(1675,139100570427549),(1676,123708011053128),(1677,14094316844858177626215),(1678,108203214755541699464142895),(1679,4464643552723396763715),(1680,11363685274753373151252),(1681,107598678076773038438522948),(1682,2535600817613557656686692804059165),(1683,120960709066900),(1684,262472305979671133941301526556),(1685,11806488233050628382752),(1686,67103316016394208050987140),(1687,108312969494662),(1688,11806479192865621934111),(1689,108202919607636518030991401),(1690,111225344864161882050388047),(1691,10920940921525859852293),(1692,933445177517486532621052477519),(1693,2576128490155799620174094440693791),(1694,8117382634685338910854),(1695,14056927926662725967904),(1696,118207567093831),(1697,138003474841748),(1698,13134604256868827963460),(1699,14093884494345342009403),(1700,9298167939327006572692),(1701,8892371093253319286929),(1703,950360688592978068),(1705,981902380337037398),(1706,1855518784765689888),(1707,1148548762098712766),(1708,74961592138865116760277112),(1709,846777347407683748),(1711,38387859407305049750503455),(1712,255035295425001063863829135382),(1713,77078245444448234050519202),(1714,11363757332347545362452),(1715,11843381719552337100862),(1716,123709756727446),(1717,2535581006341135292622127065735221),(1718,7261652348470038079608838326902822),(1719,123159664599136),(1720,4686035998005652668447),(1721,1121523316177797284),(1722,76171514195261264894460068),(1723,1121496924677243013),(1724,125358419640452),(1725,11474167580812160262173),(1726,1080987069898653895),(1727,314474553190408538990576066592),(1728,2109625634075198725154377962881032),(1730,8191322758107861598354),(1731,1144052860663341242),(1732,1026940575633998021),(1733,6789217068525882196125),(1734,13245293703768039637030),(1735,309521886338974364513270726688),(1736,14093884496544365289527),(1737,68009825913684786888851607),(1738,14429167637),(1739,1004420922859913246),(1740,1400637077774827528),(1741,292173496529775496914805170198),(1742,93091568047714663261249556),(1743,14093884498194169970782),(1744,31133566412661804285370376),(1745,66498484090639526938181777),(1746,1000352269977598010409483690016),(1747,14362091606),(1749,990907379897245829),(1751,963857187447693335),(1752,1144046262788169902),(1753,1035947774888738918),(1754,11437512786193771044895),(1755,130307430326404),(1756,59489565169092874325779411905010057288),(1757,309519165960660268824102510624),(1758,11437445232199360462895),(1759,9187564042126802657476),(1760,108203214755541699263078479),(1761,1396151622304055327),(1762,9408961004756541432034),(1763,14020088513050138124341),(1765,2576175539736601708340871393149008),(1766,589329282504743889796995547270),(1768,7708197100478707247403394881036341),(1770,1035946125889290374),(1772,14093884491596093440062),(1773,1049447026616762533),(1774,107598678076772488547999780),(1775,68915560935102388437680260),(1777,131952670613609),(1779,4868293345967529398097962876371080),(1780,1121526065091354820),(1781,52896666541324006669254792),(1784,69520245219352135872135336),(1785,1121527164602982497),(1786,314473646385435442613838397520),(1787,14765711556),(1788,1035925232349929606),(1789,14428971029),(1790,8449437547608159789189),(1791,118210789040263),(1792,107598678099293235598630948),(1793,117661570228361),(1796,1126026915805282482),(1798,4612194980714980483113),(1799,14765670533),(1800,7268863942938726662278),(1801,136904701288617),(1802,1071984270166999175),(1803,120960373203077),(1805,2150098845719558045365482201071620),(1806,14020088505352482988085),(1807,68010194853064910488985750),(1808,8043649714781443809426),(1809,1873563973359403112),(1810,37783101313557161721536541),(1811,138003609215111),(1812,14899929286),(1814,136904567095465),(1815,122060220809351),(1816,2924853),(1817,118211594543254),(1818,9187347846801680384148),(1819,139102650605716),(1820,14094540948),(1821,1148544913002610895),(1822,11437445230550092947487),(1823,8597128597636841382036),(1824,292173496603584993957834391574),(1827,14093884498192558989367),(1828,4259615217133407037068699517697311712884391967),(1829,1441187619047702557),(1830,1441220604597878813),(1831,89464975227449398050234376),(1832,1000352269977598010409617891360),(1833,6198808639032118452264),(1834,123709152272532),(1835,126458737123534),(1836,120410952949910),(1837,1396185707164639263),(1839,1441187618913443871),(1841,309519165997544756919495245870),(1842,8449613206687204286623),(1843,120410617389204),(1844,11806488200064943972400),(1845,9408852908469007302810),(1847,108203030288100962167349295),(1850,860288145685758111),(1851,981897982155915292),(1852,869299743725289634),(1854,8523427206779433664659),(1855,8264965591174996852832),(1856,139103322169540),(1857,14765711493),(1858,139103322169477),(1859,1441221704109391903),(1860,945851176566060885467527635054),(1861,115457101795695841719599151),(1862,111225861386506744799698991),(1863,1040435979809628329),(1864,314473646274736963223181254703),(1865,76775645027646455489609894),(1866,55314223014629288371585052),(1867,475426708082689692630238068884),(1868,71939646596776408078729384),(1869,56825896815999337094086789),(1870,8892375605650314879142),(1872,3023169),(1874,79169669570593),(1875,96718677764131257546350633),(1876,15348222528170928521238),(1877,111225344864161882049978405),(1878,6789217066326523355284),(1879,591805161882311353947127013526),(1880,1013431426018943123),(1881,115457101795695838296924199),(1882,815249950523097250),(1884,108203546837467422882717769),(1885,9408915964910768808070),(1886,2576165636215955190222519139557405),(1887,107600485893726007131431013),(1888,13245334264205454065726),(1889,51181200588555842052574401777100816388),(1891,4888635188480499354405059534512278),(1892,21103786607833687818708173732050165766),(1894,124826276857169123925016614),(1895,9150666049822886010953),(1896,1022421581367271574),(1897,8855193845888011018268),(1899,119860593524808),(1900,2576153250165031468994611160285204),(1901,38386863053417298511839264),(1902,1008892084880941089),(1904,279804976653788186213557182484),(1905,14093884498194371297374),(1906,93091567993669817861308421),(1907,1148554809681158351),(1909,15975452360722967076886),(1910,14765432979),(1911,126459139006569),(1912,65894058146376852752597022),(1913,11437661439067005837365),(1914,810733704968315012),(1915,8194407950801318875095517702299680),(1916,51177428023221085793878941840464576518),(1917,2072663),(1918,1139547610224033888),(1919,8302034753246746378385),(1920,1139532215585407016),(1921,12885614656),(1922,12214526006),(1923,1387137825576951828),(1925,101167352012950),(1926,8117414157133615865989),(1927,67103020796430335752716433),(1931,15033098312),(1932,125358352932996),(1933,2576153250165031459983562205552660),(1934,11363716799951167463444),(1935,11474446838078146068542),(1936,2031703),(1937,1835095),(1938,67405547475812460155519110),(1939,35061247124809994245414941),(1940,136349911539740),(1941,125908712800453),(1942,4686035980413466746909),(1943,131956697014313),(1944,7674732831760427630725),(1945,68916446482411162749247630),(1946,93696437024583479422476329),(1947,1080956279209861169),(1948,7084261362870956777536),(1949,62870046294216368882516103),(1950,8458527442281703817503829112725540),(1951,855784545655636115),(1953,136349106503689),(1954,140204443664480),(1957,1607818055877165076),(1958,11363757365882650009629),(1959,1040455772629491847),(1961,15435874391),(1962,89469365737213464821440548),(1963,65894242622850078675615876),(1964,1080990367291875392),(1965,567621563838150974273397636781054133854309),(1966,71939277558301698171330695),(1967,11806488200064071442464),(1968,4543700508048247943509575008264255),(1969,8855301950424768430248),(1970,139653010145353),(1971,881448370804924729788666781701),(1972,2150098845719558013830938960642052),(1973,1135030266232430748),(1974,11437553330685716389941),(1975,13208949690512576405571),(1976,70126220825223339737153670),(1977,21103644591356310488466182758950354988),(1978,9371765736939972976680),(1979,1031425481885761669),(1980,117660630065216),(1981,14056991010046415265854),(1982,86871082803233),(1983,69520835582720337681768598),(1984,7342659925882862485639),(1985,14362288214),(1987,16644751446),(1988,9335065929422772338834),(1990,115457101795695841719476255),(1991,1035947775090065607),(1992,309520675531379683284700364822),(1994,819742003734659205),(1995,21104029996757999467943174895263260718),(1996,1121527164602982598),(1997,9298167931629485654164),(1998,8449622215535994978509),(1999,8449622215535994978376),(2001,122060220711091),(2002,8191322731717166416004),(2003,314474553079768606944965091376),(2004,5387052824449145184297),(2005,314472437607126708736328433696),(2006,4685909879623765975069),(2008,4686035998006323879967),(2009,37783470270965980770877486),(2010,314474553079777614144354091049),(2011,963857191810539654),(2012,8412679167448890220630),(2013,314474553190408538990575878175),(2014,8302034744997187920017),(2015,4686036011203483729982),(2016,269902968640626434001976442908),(2017,77076953830054865602134148),(2018,314474553079768606944965091369),(2019,172881887584468717800025651669693069017118),(2020,8301881597870711406732),(2021,129757943210147),(2022,2352920464364617543399433895665684),(2023,126457864577158),(2024,314474553079768622890031177759),(2025,314474553264290111771061764137),(2026,101167217795100),(2027,13171547294508356788286),(2030,314474553190408538988696821789),(2031,38388006967746293205090369),(2032,2531777676972748915800324392997263833619170441431098130498),(2033,8523395679379462021252),(2035,8412661152499820060804),(2036,64986847187275520993910935),(2039,314474553374993101358751350876),(2040,1035951624051941582),(2041,126458938482903),(2042,968375087236694163),(2043,38388007003775639509983263),(2044,309519165776233364882236907537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203c136852d0e61 0x1ca44be8d03125a 0x1e6c30e89af132a 0x19d439287831336) (w 0x1cc61ce80e31342 0x13dc2cc84731381 0xe74419852d133a 0x142427b86ec8b33)) (q (w 0x374470e842d0aa6 0x18d42cc88831196 0xd544ca899b0cea 0x16664d089070e62) (w 0x241ce87f31469 0x383448646ed9226 0x3a2c53947319232 0x24fc425897f126a))) (q (q (w 0x1b8437380f7009e 0xc44460812b04da 0x2da43e78a4717ba 0x20b42968acf162a) (w 0x29a461388291056 0x383416981a71422 0xe7407180790e0e 0x1cfc3f989f48e7f)) (q (w 0x1bb43cd8731073a 0x75c01785fb0b32 0x2407e81f30542 0x1e3403a40fd8942) (w 0x335207ec0fd0943 0x2e1c49088cb0f7a 0x16661c885530aea 0x1bb60f18b151e79)))) (q (q (q (w 0x13dc398c52d149d 0x1bb42a981b48e7f 0x30404f807e836b 0x6f4248849d017a) (w 0x142470789470872 0xe44384859912ea 0x1b441618f551056 0x28f453681e30fe2)) (q (w 0x1e0c54a89a91e5e 0x28f439f879b13fa 0x1666004878d00ea 0x2c543768cd51a25) (w 0x27f41c88f2f0b32 0x78c3c680750f36 0x16664d48a6d0012 0x3cc5d780430e61))) (q (q (w 0x240c3c187450ac6 0x28f43c6879b043a 0x7cc01780fd0b32 0xfd463240fd8542) (w 0x16662998a3c843b 0x1cfe52f8cd10249 0x326a1f3c3e718c9 0x14cc52f474199d2)) (q (w 0x203651e80fd0e8b 0x2c3c422ce0f0e81 0xc0c61748478afe 0x291a450cce90e82) (w 0x23ae7068a350a4e 0x152c475852914a5 0x149c19c454b8012 0xd54406854b13de))))) (q (q (q (q (w 0xce601782a106a2 0xce44cd85271339 0x13dc423433983e6 0xe3c58d87d68a97) (w 0x244a423c1b30012 0xbc42388eb8a66 0x211e1508351101a 0x2442380e311d5)) (q (w 0x2152423c2a106a2 0x3b6470783c11e7e 0x2e442c183751e02 0x3fa458885211c66) (w 0xe3c0718fad125a 0x268448389af0e12 0x240f9802f108e 0x152c5e984f706a2))) (q (q (w 0x1aac15083550672 0xce63bd82a106aa 0x211e51a8e0d1481 0xce462a86ab0a66) (w 0x20341aa83510012 0xce601781f30542 0xd2437d83750a41 0x25660f98c54926b)) (q (w 0x1d0423a822d1659 0xd242a0890e92ff 0x38cc45083751c1e 0x13dc3928b110a42) (w 0x214c1f48934921f 0x13fc45049358226 0x24d4487497f92fe 0x24d619c80fd0542)))) (q (q (q (w 0x383c719857b0029 0x25fe392897f09ee 0x2c444dcc5b70f41 0x284609280089377) (w 0x243c72c897f1375 0xce440680fd0542 0x10c6bb490f926a 0x25fe7d68912926b)) (q (w 0x211c3bd854b1486 0x2429989ef1272 0x44c674880d126a 0x256401782a1121e) (w 0x2f041f383a2908f 0x132471443a385f6 0x30942248abd1e62 0x383c07781c1073e))) (q (q (w 0x14cc48988ed09ee 0xe740f1867518ba 0x3cbc3c78b950fe6 0x24017880d12b2) (w 0x243c67488470746 0xce60eb82a10672 0x1f5a1d1c5331271 0x28c219cc02f0672)) (q (w 0xce4423c5330a52 0x243e2ad8e248673 0x2d224acc67511d6 0x19d4382887d156e) (w 0x1c9449a88a09377 0x57a49acc1d09ee 0x383c0778a698292 0x291427b8ff51142)))))) (q (q (q (q (q (w 0xf9449e808d195e 0x10641e083e91cf2 0xb0c47882090382 0x234436882d5047a) (w 0x1e142a38a650fe2 0x78c31b81d70e4a 0x27cc33a8a3300f2 0xe7448b83811c1a)) (q (w 0x24d4004899f0fe6 0x295c40681f30542 0xf9607e802f0672 0x22861c780e31dc1) (w 0x29142a58adb122e 0x241f28a631df6 0x295c40682a1126a 0x3f419c899f005e))) (q (q (w 0x37ec48843e583e6 0xb4c00486371636 0x152e2a589169223 0x29141aa89f3034e) (w 0x244452249359df6 0x247068a631df6 0x24441c7854a9223 0x298c77d8a45126a)) (q (w 0xd5400489f31c1a 0x295c4cf83e506a2 0xa8407e880d0672 0x1fa07ec02f03e6) (w 0x244274817d006e 0x2c445c88cb91992 0x44c72c8d4b1d8e 0x23c449e82c30412)))) (q (q (q (w 0x30444ba86d1047a 0x1e40da882b0fe2 0x8d40f189710c7a 0xe443c08a6509ee) (w 0x295c3c586bf17ae 0x3f432689d9005e 0x27ca048cc1d1466 0x24607e80910f32)) (q (w 0x27640488177133d 0x5de326897a8123 0x220bec15911e1 0x3f44ec809102ee) (w 0x15dc2b480148123 0x7ce0ce8f1a82ef 0x24211ecbb902cd 0x14cc048c0fd0f2e))) (q (q (w 0x1a3219cc9d50543 0xf9619c809106ea 0x152e5208efb1461 0x27ba31ec39f1c1d) (w 0x1a3607e87990542 0x154c45a86cf0115 0x2e1c1818ab911da 0x20ac465834b1822)) (q (w 0x3b6458a87bd0782 0x160c34480d9061a 0x39645888ed71992 0x78c49c81131d8e) (w 0x266c59c8fb10722 0xd5c1f286d90012 0x1c1427b872506a2 0x28d451889690366))))) (q (q (q (q (w 0x24407e864d005e 0xbe150868d0672 0x3f4045c78b1729 0x242017c02f0122) (w 0x22017c02f0a52 0x61404842a192f6 0xbe07e8781005e 0x115a048c2d30ba9)) (q (w 0x307a07ec2ef03c6 0x3da219cca431616 0x5d469b8405025e 0x82c3ef87f51062) (w 0x259c3e587d10fa6 0x3dc1e58a730256 0x2e442c1894d1e56 0x161c62b847309fa))) (q (q (w 0x12c0d3828b14aa 0x3c443b892700f2 0xce406c8505008a 0x3bb44d7864305a6) (w 0xbc19680051c26 0x280c5218a8d131e 0x4be1c58797152a 0x397c4a68c57183d)) (q (w 0xe441888b151056 0x3643c68a9b0e0e 0xbbc1c58a43131e 0xbc501812f0012) (w 0x5d61458a54825f 0x2ad2097c12f0671 0x38c42f5433986b6 0x3d921f2c1e319e2)))) (q (q (q (w 0x290c09784058f36 0x2417783e4825f 0x2bac4d78a65024a 0x1c7c1ff81d30f36) (w 0x29cc31a842d005e 0x11cc66444579486 0x141c1c585d58aca 0x38a2344c12f0a02)) (q (w 0x1a362248e331e4a 0x17543d0856b1992 0xbc196851308ae 0x35e40078011152a) (w 0x115e09785010a0e 0x1c1443e8ab71769 0xe5c60346cf8cea 0x1f7e54d8a030f42))) (q (q (w 0x115e5218457183d 0x280c3ef81af1b75 0xc1c05d835b11fe 0x26bc65e801718d2) (w 0x2a542a9802f065a 0x60c60f47df9536 0x1d6434a82610d7a 0x176c32483bb0be6)) (q (w 0x1404521809708ae 0xe2a22bc12f0932 0x1b3c4158c27180e 0x4bc2a9842d05a6) (w 0x1e5c1c5480d952a 0x249a22bc45710ef 0x1e842ba891181c6 0x24424b3c743126b))))))) (q (q (q (q (q (q (w 0x4bc4b38a9b0afe 0x2a6a488c87708ae 0x1a244068a551df6 0x24440048e13135e) (w 0x21dc54a8a730c6a 0x290c2028a031486 0x74c49a8008880b 0x132c70487df1c26)) (q (w 0x36c458986bd1b0e 0x1a5413082630512 0x17cc339875903a2 0x176c32483bb18c6) (w 0x12642808097080a 0x4be43b8457025e 0x74600480f10671 0x11cc2b2857119d9))) (q (q (w 0x13dc6fb818514ca 0x26d2097c175025e 0x35920bac015073e 0xf0c4d242898722) (w 0x2c3c07784748673 0x1b5c29f439f9c6e 0x16dc7f143bb8b06 0x185434c8d90880b)) (q (w 0x2d1c45f8209159e 0x390222bc729170e 0xf3457944998796 0x1d9c40d814e8d13) (w 0x1474290858301ee 0xc1470447df879a 0xbdc19843058e72 0xbde1968005066a)))) (q (q (q (w 0x1ce60d58ea11251 0x101a406c2ef13f5 0x149c4f8487791c6 0x3c41908e348a4f) (w 0x16d47144321875e 0x98406548e38892 0x244627c8e668197 0x19d446b85e31375)) (q (w 0x3ad451545e3956e 0x8ac5b049298d6a 0x2941fc818c926b 0x4ec5dc880892cf) (w 0x39c09c89671013 0x4f4517880892f7 0x16430c48098e76 0x83e69b820e931f))) (q (q (w 0x2e0419a8e8b1285 0x20ac5598acf156e 0xcb400284071052 0x2f2203c3cd0e52) (w 0xafe4f586bd057e 0x305a4a1c1011b5d 0x19da4d2c3cd1e6e 0x2e5c4d08919072e)) (q (w 0x23644688833156e 0x1334054822e936b 0xe5c15449fb8c32 0x36444da8921156b) (w 0x27d24dac729079a 0x24cc4fe89f10b26 0x17442ba8eaf136a 0x2af634c832d0aa6))))) (q (q (q (q (w 0x2252562c0151ead 0x3892563c8a90a52 0x394c4d64aeb8cea 0x2c4e488801a9613) (w 0x144c3668fcb0249 0xdd432688850c2a 0x21542158563084e 0x29121bace131152)) (q (w 0x14a47dc48558a5a 0x144421b8885983a 0xdd467180f309ee 0x32f21baceed1c26) (w 0x1f6c37b8d4f0e46 0xbc1968ce301e6 0x32f258dc3751c26 0x2c6c21585630c9a))) (q (q (w 0x384c017832d06ea 0x384c44243759dda 0x315258dc6490857 0xea449a4b2d820a) (w 0xea600c8bb9076a 0x24d621c876f11d1 0x50c5d18df70c36 0x2ce600784f71c52)) (q (w 0x377a596ce131659 0x2c6a5a4cd790df6 0x2ce632483751672 0x27cc47883cb0341) (w 0x295c52f893d1e8a 0x31520d0c99f1466 0x2e40d08b61824a 0x1744748785038e)))) (q (q (q (w 0x38a42908ba300ae 0x384c0178b1b0a26 0x12446bc80f10c9a 0x1bdc2848439093a) (w 0x19241ba800f1672 0x2c6e3fa89828343 0x2e8c6fb89350c31 0x10ac27b8e290286)) (q (w 0x18660d08375001e 0x17cc3a886cd0f41 0xc6418f8a2b1c12 0x176c392835b0a16) (w 0x1abc79583b28ea3 0x1bec28285ee8767 0x144418f8d728bdf 0xeac2f7875c926b))) (q (q (w 0xa443b982710f42 0xecc49a85050866 0x1d4437986fb09f2 0x176c7cc8c330456) (w 0x684392835b0c32 0x24d20d0c3750032 0x10aa115cc631e56 0x13e411583ab889e)) (q (w 0x8ae1ba81a1089a 0xeae1ba83ab0341 0x176c32487510c29 0x684033822b0756) (w 0xc7c6ba41a186ea 0x2ca427c82610a16 0x1ec422680671e56 0x1e5c0eb8eed0bb6)))))) (q (q (q (q (q (w 0x19243c68c63126a 0xc641228d748457 0x916631850b063e 0x1ca448a8ab513e1) (w 0x4044d28f028633 0x27c21bac8cf0632 0x250c4d283ab9e06 0xb9c1ba81bb0386)) (q (w 0x91437d85050522 0x1a6410485d30326 0x218423b8f4f097a 0x8ac15c8f991866) (w 0x1e0c1ad8525025e 0x10cc6378c690f1a 0x19243d88c63126a 0x16fc776802f0bb6))) (q (q (w 0x6843cb81d71c26 0x20cc43b82bc8457 0xeac6c883cd11b2 0x2ec10283290702) (w 0x3a4c34c89eb04c2 0xae403080670c2a 0xd6c017872318d2 0x124424e800f025e)) (q (w 0x1bec37b843908da 0x3c46838d790a22 0x4bc394822b0f2e 0x16fc709878d0a4a) (w 0x1582030c00f0342 0x14b44198a3d1956 0x19e7818e4711b2 0x27c2122ce03131d)))) (q (q (q (w 0x75c0178c5700ce 0x4bc2df878d0a4a 0x2c2c3ea8bd8857b 0x283c55489f111b2) (w 0xbc15e893301f6 0x4bc2df878d0a4a 0x1e448689fd0b06 0x91215ec99513de)) (q (w 0x315c2d48f3b057e 0x6540d2893311ce 0x75c4fa890d057a 0x20541c3820e834b) (w 0x2edc47b8d0305a6 0x247449089071232 0xf3419680051226 0x1fdc55b8ccb1c9a))) (q (q (w 0x236446888331042 0x69472383cd041f 0x1e3429285830b9a 0xbc09787170b7e) (w 0x27b43988afa834b 0x26a2122cab711ae 0x31ac4f682451e5e 0xe5c204882b156e)) (q (w 0x2452122c3cd0e52 0x91415ec9130a5a 0x174c0c983ab057f 0xbc39181a51402) (w 0x1494115879703ae 0x16fc709835b0f1a 0x184007812f0342 0x12743f041a58012))))) (q (q (q (q (w 0xeaa1d9c4f71bee 0x10ae0d083b306b6 0x266c51e8cab0ced 0xf345f0852d1052) (w 0x64c15f45058202 0x309a15fc02f0ba6 0x2454419856185a6 0x141446c899d149e)) (q (w 0x10ac15f85831c8e 0x1e5c01781a50766 0x384c3c685250456 0x18409781a10b7e) (w 0x1c5c10741a58012 0x1c8c70a420f879a 0x83c6c886990767 0x14246fb86f70756))) (q (q (w 0x1e5c01781a5085a 0x149409787290456 0x16fc709835b0f1a 0x69600480610342) (w 0x10b428486f70765 0x83c3948d910d32 0x16fc3c68525025e 0x9121d9c797005e)) (q (w 0x391c2c18a01034e 0x1e34292812f041e 0x75c007802f0b7e 0x280415e83b30f2e) (w 0x4bc1078e470b06 0xbc2df878d0a4a 0xeac3cb81d7001e 0x1840d28f191bee)))) (q (q (q (w 0x384c1ad822b001e 0x184a030c0090342 0x12e425e81a58e46 0x12347318b5c848b) (w 0x34046c78b851b22 0x1b6c5678be1156e 0xce472088291056 0xcb4002840915f2)) (q (w 0xece1e687290e2e 0x64c2e985a9157d 0xe045dc82970766 0x160c28243b3894e) (w 0x17ec08083b3057e 0x1e5c0eb8e13005e 0x293a15fc5bf0a4a 0x26741d9ca471f8a))) (q (q (w 0x1e5c709802f057e 0xe0409785bf0a4a 0x10456282450756 0x14446518329085a) (w 0x1bec37b84f909ee 0x158c67180f30fb6 0x8ac3cb8eed00c2 0x240d0835b0f1a)) (q (w 0x9163c181a080c3 0x18215fc52d1479 0x353a030c009048a 0x91667180f30fb6) (w 0x133440e84e11635 0x186c104805f0662 0x14143b185830d32 0x1ca438b83cd041e)))))))) (q (q (q (q (q (q (q (w 0x363a215c101089a 0x241c3828675034e 0x26544d08f751352 0xece1d989f0897b) (w 0xafc38b82d3080d 0x404282858d0b22 0x12f42d4c3b31e06 0x3e5a2f7c729065a)) (q (w 0x248448e86a30902 0x10ac1cb87630036 0x3c0c1e6820f0a0a 0x1ca438b832d000a) (w 0x1cc658489948c33 0x1d464f883971229 0x17bc39886198c32 0x17be37b84f909ee))) (q (q (w 0x1644490891d1911 0xe5c1c387630b1a 0x3c0c1e6820f0a0a 0x31b46ed82730ea2) (w 0xcb400283810c32 0x16a439487170c3a 0x2f8455489328b53 0x66c09587cb159e)) (q (w 0x15c02e80b9189e 0x2e44268858301ee 0x75c2d48a011746 0x2d2406c80f10bde) (w 0x4bc392861d0f36 0x1e343c185bf0a4a 0x3c640178e130f2e 0x10e42388481093a)))) (q (q (q (w 0x12f639884bc88e3 0x3c42f7850908e2 0x1ca412285631692 0x1494097861d0f36) (w 0x1843c687830e4a 0x6842df87970456 0x384c017832d1dda 0x141c71f40618012)) (q (w 0x3d7448041a18a02 0xe5c62f86070457 0x1134797820f0856 0x158c3a8801b1e06) (w 0x75c01780f3013a 0x1432215c5bf0a4a 0x1c8c0d0842b106e 0x17242e785710aca))) (q (q (w 0x4bc39484bd1206 0x15d42df85250f06 0xcb470987970ae6 0x32aa0d0c381005e) (w 0x13dc3a88f030a5a 0x8aa215c5750ae6 0xe5c4da8c5f0d32 0x6c2268f03041e)) (q (w 0x3cc04e85630ea2 0x260a107c1d7005e 0x2dc115c337102e 0x2ae45c984c50412) (w 0x2af417686f91ee2 0x104080811b0652 0x1d4400780470076 0x17546bc850d1992))))) (q (q (q (q (w 0x684392842b041e 0x173c2b885650aa6 0x240c38b85c90ba2 0x4bc39484bd1e5e) (w 0x15d42df85250f06 0xbc1968e130ae6 0x8aa0d0c3810f2e 0xca41768ab90412)) (q (w 0x38446978f330e46 0x24ca107cf2f005e 0x1fd40cd833b134a 0xad40a389830322) (w 0x185405d82690412 0xfc5e18e991726 0x1bdc65883290e46 0x1314107850d0df6))) (q (q (w 0x1c5c709832d0876 0x547978783025e 0x4043cb89030ac6 0x69465840bb805e) (w 0x17520a3c6fb0dee 0x26d4781419189ee 0x6962ba85530d32 0x2b40cd8af90755)) (q (w 0x4040d284cd0146 0x6c2ee844d0766 0x173c2b885650aa6 0x4bc39484bd0b92) (w 0x15d42df85250f06 0xbc1968e130ae6 0x2482056c1a10f2e 0x2be42c681a7080e)))) (q (q (q (w 0x1c5c7818505190e 0x3d8c71f41a58202 0x13144fd80a90e46 0x3cc4709802f065a) (w 0xec02081a50182 0x3cc709802f0a1a 0x10625389030ac6 0xd405d88651ec5)) (q (w 0x4bc39484bd099a 0x384c2df85250f06 0x54079802f065a 0x6963cb89030ac6) (w 0x69426280a91b99 0x54709802f065a 0x2a63cb89030ac6 0x51c30d8865045d))) (q (q (w 0x51e37b802f065a 0x66c57c8f3900cd 0x131405d886506ee 0x10437b80a9028e) (w 0xecc08d8101157a 0x158c07980150322 0x240c25e81a1015a 0x384c2a9802f065a)) (q (w 0x15d42b885650f2e 0x1ca42e485d10b9e 0x15cc2928783025e 0x9a46c340418b7e) (w 0x106c17f8e991c12 0x176c017832d0ac6 0x66c1ba40678c92 0xbc17380991bce)))))) (q (q (q (q (q (w 0x176c70a869918d2 0x317c49940998c92 0x66c41089a511b2 0x2e418c8943066e) (w 0xa442f982ed0526 0x824757809903fa 0x2ca434c84cb00c6 0x3d3c70a8c69089a)) (q (w 0x141c795847300ce 0x19241878b650a02 0x4bc38b80410bb6 0xcb43c185cf0ba2) (w 0x15943cb8e13005e 0x15cc29285750ae2 0x6c4e840418b7e 0x1063cd804080cf))) (q (q (w 0x291204cc35b0641 0x164c49e40a99f72 0x2a42948a5f14ae 0x103c710811b0316) (w 0xc942dd800f082e 0x13e427b85031bbe 0x26c2a9832d0df6 0x227447840ad9ed6)) (q (w 0x105c7d18ab10876 0x13b42a0842d0076 0x35247cd8e3f064e 0x22a407980431c72) (w 0x2a430e81d71746 0x3dac48180ad1e46 0x1e401787250132 0x2314424899f1466)))) (q (q (q (w 0x384c04d8a5f172e 0x295c2a987990f1e 0x1e140978c630082 0x1eac19340bb86b6) (w 0x4ac19a80d905da 0x24f40ca83dd01f6 0x232c41087d50176 0x295c48b8079172e)) (q (w 0x154c4cf8a3314be 0x26405687170136 0x318c09789030e4a 0xd6c3cc878f0f0a) (w 0x2d840178e130082 0x384c1ad8c631e46 0xb5447340998082 0x2f843fa899513fa))) (q (q (w 0x76c09587cb0fa2 0x574636819b179a 0x50c02b81c70c36 0x12ec26484c70b6a) (w 0x27407b85630b06 0x112471980d901e6 0x1d6c05480671c7e 0x1e8477d856b0af6)) (q (w 0x384c04c80410ebe 0x18746318903005e 0x26e392864d03ae 0x245c4f98aeb1e89) (w 0x1cfc631853314ae 0x18404c80410aa6 0x24392864d18c6 0x2ee62a899e815b))))) (q (q (q (q (w 0x1840208e13015a 0x13dc05440ad8012 0x4bc3d0809b1df6 0x2640208e13015a) (w 0x1c943268c6300c2 0x3bec520409b8012 0x266c51e812512b2 0x26c51989ef146a)) (q (w 0x384c63187250c9a 0x2403080990082 0x27cc57585248137 0x41452f8a57122e) (w 0x2f843e540ad8176 0x313c4f981058256 0x3640cd80bb024a 0x3c02b8d7902ba))) (q (q (w 0x13242da81c7022e 0x3dc09785830976 0x11247198e3b1c52 0x15ec054806709ee) (w 0x240c0568efb0ad6 0x384c04c80410aa6 0x3712054c02f065a 0x22a43d082ff1456)) (q (w 0x13dc0c182430bd2 0x2154709802f065a 0x2640208a33173e 0x2b605486490bb6) (w 0x17cc28083171c11 0x176c3a987591bd2 0x127c4de41478c92 0xc5c494877309f2)))) (q (q (q (w 0x244a0c8c5db03fa 0x16642998b95121e 0x6442f986730d56 0x75c017832d0836) (w 0x37cc0a386490bb6 0x158c17f8e088323 0x1dac0c885dd09ee 0x384c0568df30ede)) (q (w 0x10404c87a11ed6 0x2ec0548147061e 0x150a054ce130082 0x30a44de8271062e) (w 0x193435886cd1f96 0x2faa056ca150bb6 0x149410481a7072e 0x37cc30a891713e6))) (q (q (w 0x154c01785db015a 0x1e040978f6b0c9a 0x6463828d7e828f 0x27cc29281a7072e) (w 0x66e0178a57122e 0x26844d687310321 0x2f4c2948125132a 0x1e0409781470336)) (q (w 0x154c04d80a90f16 0x384c03080990082 0x38a204dc02f0012 0xd456340a98b06) (w 0x143437b8b931c2a 0x138c6a580a71e66 0x6740d7893d11e2 0x1abc4f9832d0326))))))) (q (q (q (q (q (q (w 0x98434b86d2824b 0x1abc3098e990972 0x35e4023850c828f 0x51c37c86f70652) (w 0x1c140928d7f0702 0x295c4f985251972 0x1042a98903165a 0xbc1968e130132)) (q (w 0x1e04097864d0e4a 0x13ec6c38e08808f 0x3a64454826905fe 0x2e7c65c86af1c2a) (w 0x176c326802f065a 0x37cc35780ac824b 0x1e043928047024a 0x11e0208e130c9a))) (q (q (w 0x2d943d08ee71e55 0x3e52056c5db0c92 0x38cc7148d790b6a 0x19c44284f70892) (w 0x15f402380ad1206 0x26c2bf80f10ada 0xcb403080410132 0x1060048e13005e)) (q (w 0x15dc758856900cd 0x18600f8066808f 0x2dd40b0808709dd 0x1cbc5734067801e) (w 0x112403182068133 0x26e40d8d9080c7 0x22056c4d711f1 0x1a84731412581e2)))) (q (q (q (w 0x6461c78f26828f 0x66e27c87371c11 0x66c4de868b1aa5 0x13ec182419b860e) (w 0x10945d180d08343 0x13dc2c38df71c1e 0x369c068c78b03ae 0x16fc2ef8efb0ef6)) (q (w 0x2e3a0d2c57f161e 0x15ec03042078706 0x14cc039420f8ad6 0xf340c888ea8457) (w 0x1c240d2877b025e 0x1e3c355802f0082 0x23644108e5a834b 0x2c3c2bf80d0845f))) (q (q (w 0x4bc1e68191122e 0x1e3456d877b051e 0xbc2ef8709034a 0x3caa068c7430082) (w 0x37dc45481a58192 0xd841078ac1139a 0x176c3248c630306 0x1e341478a5709ee)) (q (w 0x104184802f065a 0xa3e3c7878b03ae 0x66a148ca350a66 0x1af45f88269002e) (w 0x22520cdc5db0572 0x3a4c13882270342 0xbc196819b0d6e 0x75c02083091df6))))) (q (q (q (q (w 0x264432485db0f16 0x6946fb419b939a 0x60c560820f0ac6 0xd844e6819b09ee) (w 0x176c3248c631be6 0xa3c3c7877b0522 0x104184802f065a 0x346068878b03ae)) (q (w 0x2e5a0cdc0d91221 0x18dc1f241a1901e 0x1ca404d814e834b 0x15c47958d888137) (w 0x2c442c38d930aca 0x11cc3cb81d71c52 0x340c49f422789ee 0x396c28489470866))) (q (q (w 0x168c030812f0ae2 0x11cc11385a50b36 0x1e5c020802f09ee 0x1e6c79689f0851f) (w 0x2acc3de88cb051e 0xbc1778ad91016 0x4ba147c041073a 0xa3e14782918f06)) (q (w 0xa4e21685531bed 0x260215cc42d1bed 0x19d431a874d0526 0x232c4088881073a) (w 0x3442928ad90f7a 0x28cc017804105de 0x24f454e89f28527 0x295c18784050f0a)))) (q (q (q (w 0xe743c08a5f0526 0x149456c8b151056 0xbc02082ef01a2 0x16bc4de42d592e2) (w 0x192418786731fc6 0xa4c52b87490bb6 0x232c1ce87070d7e 0x238c39489710f7a)) (q (w 0xb540978e5b127a 0x149456c880b1566 0x10401782ef01a2 0x1e6479689f28527) (w 0xb54097829314be 0x104017828f148a 0x369c147c0d10a4a 0x32428c8d2e8527))) (q (q (w 0x37cc79585f30ede 0x37a42ed8649061e 0x1e043a6867315f6 0x25a43aa812f1c76) (w 0x156c3de85331196 0x1041778ad9073a 0x2e5427b80d1005e 0xa3e147829301a2)) (q (w 0x44007868d0c79 0xa4e27b802f065a 0x7a16ac0d11729 0xc160648bef0afa) (w 0x11bc23d87df0d59 0x1a641828563084e 0x1b347e5430789ee 0x127c6fb431783ae)))))) (q (q (q (q (q (w 0x3247958e77137a 0x60c18b83070042 0x10401784f7139a 0x8656086490bb6) (w 0x19242ce8df30d56 0xbc0208309065a 0xa4c20240c9851e 0x25e42998913180a)) (q (w 0xcb42fd83cd025e 0x1e044904317805e 0x1d3448c812f0cea 0x35e42a982931afe) (w 0x20ac06c8ab71616 0x13dc18b891f171e 0x1aac0d983910192 0xb54383802f05de))) (q (q (w 0x23aa064c041051e 0x32c41243178526 0x19246f9830f00c6 0xc24017832d0bb6) (w 0x74c3cc80d10082 0x158c5d183a280c7 0x23aa065c4f7131a 0xc3e227842701d2)) (q (w 0xaac18cc785025d 0x35e42c1830f0196 0x13dc01780411402 0xb54031879903ae) (w 0x18e14780c9062e 0x90c0c183051151 0x245c27b829303a6 0x176c324879b12e2)))) (q (q (q (w 0xc62064c02f065a 0x2e8c559893d1cb6 0x3a467888a91016 0x74c6bc899f01b2) (w 0x245c52b84f70526 0x324017804105de 0x2404155812e8193 0x89c2c185a50b46)) (q (w 0x3263cd80c88197 0x32e02080cb005d 0x363c465811d1dd5 0x251c1c886888307) (w 0x36409782ab1266 0x2c2c2c185a50b46 0x32c2ba82270f2e 0x344292802f0082))) (q (q (w 0x23346b241d38192 0x35e42c180d90a7e 0xbc27b82931402 0x4bc39480410722) (w 0x34429289f312e2 0x24f40ce8fcc844f 0xa4c6bc840501b2 0x27cc1c8822709ee)) (q (w 0xbbc0e98971122e 0x3442928707005e 0xc1a0e9c0c90082 0x13dc14980210486) (w 0x176c020802f065a 0x176c7738dc50c92 0x245c4b881d30c92 0x1092010c0c913e6))))) (q (q (q (q (w 0x37dc5f783611582 0x115c2a982930e4a 0x27cc1c88021025e 0xc241968971122e) (w 0x1494383802f05de 0x176c064804101a2 0x158a010c1d30c92 0x32c113c9cd17de)) (q (w 0x115c2a98c6f0f2e 0x4bc2ed87070722 0x10417786490f06 0x15d411340cb805e) (w 0x318c1b080cb121a 0x1924010879718de 0x149406481d30bb6 0xc24017832d00c6))) (q (q (w 0x8614780d10082 0xf34681818315e5 0x19d43c1812f0e52 0x1041c88707005e) (w 0x3445298797149e 0x18e010879b13e2 0x2bcc3b180dd0fd1 0x1c5c39483cd0d32)) (q (w 0x4bc0258e15046a 0x318c3c1889506c2 0x291c2ed8649138a 0x2fbc3cb8a4f00c6) (w 0x1e6c4f883910aea 0xbbc184832d000a 0x1c1c1478915005e 0x104068802114a6)))) (q (q (q (w 0x3261e58f9080c7 0x1c1c3a487b71ac9 0x1a8c18a8e8a8197 0x2912097c71707b6) (w 0x8451880630a66 0x28ca031c52d0043 0x1b0c5aa41838f36 0xe445868f6d0136)) (q (w 0x26e39487070202 0x32e071839d0195 0xa420e9c5290041 0x84020802f0136) (w 0x1063cd89ee805f 0x18c78b8063005e 0x2e5429240218042 0x860688021005f))) (q (q (w 0x1a746b28cd30ff9 0x346177832d000a 0x28f4113c7971465 0x8601081d300c6) (w 0x340a031c35d0011 0x90e44781d395a2 0xa3e49f85a5148d 0xa4602982990431)) (q (w 0x1fe440981e91075 0x19d47008e911bea 0x303c383887d0d36 0x223c4688ab70e52) (w 0x12141fe42938c3e 0xb7216ac6c70d96 0x9a4050872504a2 0x3ab46a784291752))))))))) (q (q (q (q (q (q (q (q (w 0x3c466f8911048a 0x70c1ae8a1d0aea 0x9463948b988143 0x1b1c420827512c5) (w 0x227c6dc8abb1c02 0x231c6e08acf10fe 0x2e5c56b88bf118a 0x1a6c12385d70e26)) (q (w 0x9a6394861f0cea 0x28dc06187971479 0x27bc1ae80090042 0x290c1ab89d506be) (w 0x1e3429242dd8f06 0x392a16ec5bf05ba 0x23b405089131956 0xf3446c88330dbe))) (q (q (w 0x28f434d89691b22 0x1ca40108a370f2e 0x1e0c521878d00ea 0x23441618f5a8143) (w 0xd1c55d828700ae 0x1c1421182230782 0xbec51a8afb116a 0x2844ea8c991642)) (q (w 0x290c0108a37143a 0x1d43cb8a3d0f06 0x722050c2dd0f1a 0xb2440287bd0616) (w 0x232c46281e904ea 0x5040ec84450a2e 0x91c7ef824313da 0x33dc51a861d0bae)))) (q (q (q (w 0x281404d89d51932 0x28dc34d87131472 0xe4438387290042 0x24e457d897c8137) (w 0x28c44ea826d1932 0x284004809b0186 0x1e5c51e8021146e 0x290c3c680750e52)) (q (w 0x35aa020c0410f06 0x2fba04dc5d70c3e 0x2bd455d40a18aea 0x147a16ec3d312ea) (w 0x2aea182c4ff0216 0x396c1ee882111b2 0x278c13588e4860f 0xc5e0d388da861f))) (q (q (w 0xc6617783cd171d 0x21a2190c4451d91 0x3f8219dc10b0222 0x302c56b88bf09a6) (w 0x1c4c34d86750c3e 0x16121aec7290bae 0xd742ac85c115fe 0x175c389888f0b8e)) (q (w 0x1a6c33a87290c3e 0x19e40f3885c86bb 0x1ccc4cf4375859e 0x3d8c023816686ef) (w 0x3cc406080a5014e 0x21c0db80450076 0x223438989a6808b 0xebc00440a791b2))))) (q (q (q (q (w 0xd6e1ad80088757 0x27041d7cf2b0a11 0xf962be8df68767 0x2e5a203c61f19f9) (w 0xd76382835d15a2 0x37a05dc79b0175 0x3cac6fb40df845e 0x2220dc20f045f)) (q (w 0x16e478744259962 0x33e45768f4c884f 0x19e475585e68853 0x2fc01a807e8857) (w 0x208456786e880ff 0x1c5c1e688b9115e 0x113e6838008889b 0x1d0c39883910249))) (q (q (w 0x844d14457932a 0x26bc4d4879f0d36 0x11c638387b488df 0x2223dc5ad1cad) (w 0x11dc23d4485979e 0xbfe17f800888f7 0x2dd224fcbc10011 0x62c0c78fbd013e)) (q (w 0x3c411e44b993c2 0x8f613e8c8281e3 0x221dac3b50011 0x7c400441fb83f6) (w 0xc8e191800883e3 0x22193c3270011 0x2a8c00444bb9542 0xc961928008897b)))) (q (q (q (w 0x221a8c3510011 0xca400443ad875a 0xcae19580088653 0x22262cad30011) (w 0xc2407a44c7954a 0x3b6076800881eb 0x22073c0e70011 0x3cc00440eb81d6)) (q (w 0xc7e18f800881e7 0x221acc3590011 0xd3c00441f583ea 0xbee17d8008869f) (w 0x2218dc31b0011 0x7dc00442fd85fa 0x7f60fe800883ef 0xd82100c2010011))) (q (q (w 0xc241b143618612 0xc7618e800886c7 0x221dcc3b90011 0x2e9c00443b7876e) (w 0x132e5e580088993 0x22268c7b30011 0x2ee400444d3962e 0x138e5d7800889af)) (q (w 0x2206ac30901a9 0x2f14004437f86fe 0x13ee5b3800889f3 0x2227fcc8d0011) (w 0x31e4004450198fa 0x141667080088a07 0x2206bc0d70011 0x33d400445079332)))))) (q (q (q (q (q (w 0x150e68880088a2f 0x222b4cd050011 0x362c004456b9206 0x12de25b80088aef) (w 0x22211c4230011 0x6c4004457b9966 0x161671080088363 0x222c9cce30011)) (q (w 0x2ddc004459d9bfa 0x16b65ad80088b53 0x222dccb050011 0x356c00445bb9b56) (w 0x171e42680088b83 0x222f7cad50011 0x3a5c004413b8276 0x186658080088c0f))) (q (q (w 0x2230dcb070011 0x3a3c004463d9a2e 0x193643580088c93 0x3bd233ccfd50011) (w 0xc247c446898612 0x1a3677680088d17 0x2234bc8a70011 0x2c0c004469d9c7e)) (q (w 0x1abe1848fe68d5b 0x22066c0cd0011 0xc244df460d8c1a 0x1af643c80088d63) (w 0x22361c7b10011 0xc2409646cb925e 0xc267bb8008825b 0x22366cb890011)))) (q (q (q (w 0x4c400446d39312 0x1ba66a780088263 0x2237ccd3d0011 0x25ec0044723942a) (w 0x1cde40480088e67 0x221d4c3a90011 0x337c0044245848a 0x2607880088e7f)) (q (w 0x34ea078c63f1461 0x2b9a3a9c5950b1e 0x1d8c5538755896a 0x42444a47598e52) (w 0x15f4030475b821e 0x369c522476f8ada 0x14cc3cd8a448ee7 0x39477247b19462))) (q (q (w 0x1dce3c687728f67 0x31123dac72915d1 0x13645b547d1943e 0x1e3428747db85ae) (w 0xd9c68788748fd3 0x22cc69c86c70f46 0x22dc44f88b1156e 0x22bc5678d9f1f7e)) (q (w 0x1bfc38587210e8e 0xf7c3e343678e52 0x163c2ca8ae707b2 0x1b1e3818ebc87b3) (w 0x1f1e00d80151de1 0x1fe666184711055 0x201626b8c370275 0x1922205c3cb0815))))) (q (q (q (q (w 0x1b744e948098c36 0x309c3be8a96901f 0x3e92408c9ab05a6 0x3a1465080c71c5e) (w 0x205e42585a309ee 0x20464ff88111521 0x1b442a98cb50fe1 0x1e940dd8a3f02ce)) (q (w 0xffc2a181db007e 0xe441c0874305a6 0x26ac66783971246 0xfe5488a6f0cea) (w 0x1e961cd81e70281 0x64240dc21117d5 0x2adc2a441918796 0x1ea22a4c707162a))) (q (q (w 0x3dc51f812b018a 0x314c7908a511096 0x309c3e6833d059e 0x38c2a4882b0812) (w 0x28944058669034e 0x156c53087291532 0x2b643de88cb0e9a 0x2a42062c6e7071e)) (q (w 0x156c53080c50f0e 0x2b643de88cb0e9a 0x1ca454c838f0dce 0x114c308825a818b) (w 0xa428e8d0d0c16 0xd8c28784f71096 0xf8c3e4832d094e 0x1e1c5488811059e)))) (q (q (q (w 0xb0c1e083ff0ef2 0x20ac2048c270536 0x1c9c0d380e30a92 0x1574396872b0cd2) (w 0x3144a485ab144a 0x156c53087291532 0x2b643de88cb0e9a 0x3f8a062c38f0dce)) (q (w 0x2cc449c8a17139a 0x168c3c381d71bc6 0x14dc5218537029a 0x281a12dc5371466) (w 0x301450b8bb3139a 0x75c6f18cad1662 0x14dc0a683c10f0e 0x5a40c88a331486))) (q (q (w 0x314390853704b6 0x69c20488b10e0e 0x1b7407185491056 0x232c3a6855b0e52) (w 0xe3c3738ad90f7a 0x2a640f98948818b 0x96e7eb84068323 0xe7439084711161)) (q (w 0x2bb456c433d81c6 0x39221b1c2ef1cb6 0x155c7e343e38e52 0x2cec7df88970c17) (w 0x18442ae8b3a8c23 0xc40f54611872e 0x2adc65a86cf1a16 0x8444e141eb8cea))))))) (q (q (q (q (q (q (w 0x294c13689e68d9f 0x3de2396ca631296 0x20463ca893304da 0x20464088795139d) (w 0x297c535863f15bd 0x160c3c985090936 0x396428f85e91972 0x13dc1d3870b1c66)) (q (w 0x28cc08985170e06 0x27cc49e89d912e2 0x14bc3968811148a 0xf441ef83db054e) (w 0x3caa153c3c1052e 0x13dc7408e331ad2 0xf7e29b89ee874f 0x3a2a2f4c02113fe))) (q (q (w 0x1c2c7c647938e16 0x209653481669023 0x390241bc4eb00fd 0xaa241dc2ef071e) (w 0xf3438b8e410dce 0xba61e682e8909b 0xbec1e08f7b1b8d 0x31fc10483470692)) (q (w 0x1c4c34d8729048e 0x74c55d48558cea 0x1b9c5ce880e83a7 0x203a430c3cd06d2) (w 0x1a6c40e83691116 0xda2434c3cd16fe 0x1d22435c211079a 0x124c2c048758dce)))) (q (q (q (w 0x1bac34f81c88927 0xc3418881dd03c2 0x21de0b6812a8393 0x1fe243cc0651f01) (w 0x33a428b48818722 0x84c10682c68a2f 0x221c46586050f7a 0x1a6c39484710e96)) (q (w 0x150a106c39d0e0e 0x34a2109c4d703f6 0xca2163c58f0b2a 0x22161da854383f6) (w 0x367244ac57d1b45 0x1e344cf489d8e06 0x229e63a89ab18aa 0x31d44d58c5506ed))) (q (q (w 0x268422b81d286ef 0x24b41d98cc907a6 0x268c2d285a10b36 0x13dc05d89950042) (w 0x1e5c4d48377135a 0x26ac4538c55133e 0x9b44c943b398ea 0x1cc416e82a9125a)) (q (w 0xecc2c38575120e 0x1ca43cb89a908de 0x26b44cf83770ebe 0x268c4a888a718aa) (w 0x26ac05d89950042 0x232c60740bb98ea 0x1c1c39487bd0ff6 0xece2ba873e86ef))))) (q (q (q (q (w 0x86205dc0bb0ca1 0x7f4265405380a6 0xe0e1c18f1c83fb 0xb3c1f887271909) (w 0x5ce13981730cfa 0x59a139c3d117f5 0x2dc222bc08701da 0x12d4338427584ea)) (q (w 0x36e2237c8910cda 0x1d8c3dc86e3107e 0x203a328c7131a8e 0x19b63898d0f0532) (w 0x2b2a398c0211fe5 0x13c2027cb7b009e 0x13c634d86e51a36 0xde2008c0111f29))) (q (q (w 0x36ca1bcc56701aa 0x26da2b3c9b70042 0x4444946e58b36 0x1a6c3ed47fb801e) (w 0x7360e682ea8fb7 0x2acc5678eb316f5 0xd0a448c3db0e2e 0x183a449c2fb0c36)) (q (w 0x3242307cd0315a2 0x1a6c5938acf101e 0x233664080ba914f 0x14a467cbdf0e95) (w 0x236e30085ff0592 0x5e2471c6ff1a49 0xbcc0f081c91856 0xc3437086eb05e2)))) (q (q (q (w 0x165a0bcc6310622 0x38c44e41c98a7a 0x3aec30b489d85de 0x48451448e58c2a) (w 0x1fbc4078b790a8a 0x1a6c453886b1052 0x1c6c527862b05a6 0x8d41e680211492)) (q (w 0x13ce0fb84f28243 0x3eda18ac3150ec5 0x108c24285630212 0x239e67d87648a8b) (w 0x3122475c7731f0d 0x97405d405b80b6 0x145e306851684bb 0x249a0fbc1f70175))) (q (q (w 0x1836480890b1fee 0x2262056cbc90159 0xf34108841d114e 0x1b9c5b9441d8d36) (w 0x1024720882b0db6 0x240e37a832491ef 0x29ba483ce2d0175 0x2bc4699490f8e0a)) (q (w 0x24a634d862b111e 0x2c5455b88cf1ac9 0x3e742b348cf8e0e 0x24b62e18a348acf) (w 0x1702497c7bd15f9 0xe041c885c183e2 0x16d42d78cb8926b 0x1bc625a86f09287)))))) (q (q (q (q (q (w 0x1b9c5ea89519b22 0xa9e1538e8a92b3 0x2b2a04cc4870131 0x2922243c7171e3e) (w 0x18fc53d49698042 0x87c26b463f8c52 0xd3c17d8cb70686 0x2de28380b692f3)) (q (w 0x63c130809f0465 0x141e1fb85b712da 0xbec21288651be1 0x2fc2708b1292db) (w 0x153c6b1446588ca 0x2afc50582610566 0x2d4273800902c2 0x2d60928575002e))) (q (q (w 0x13346b1873b0035 0x282c3c382e70566 0x2d405c808d011e 0x15c05ac12508ca) (w 0x209202ec05d00ca 0x98c1da808d1882 0x171c0528c5a8173 0x28ec2d583f7031e)) (q (w 0xbec19683171202 0x69c0ce875f0326 0x1fdc460893882c3 0x1c844a388b905a6) (w 0x1df44a587870dfe 0x12144a4862f0e1a 0x2ec104823307ea 0x98e17d8a1b1282)))) (q (q (q (w 0x15d40b387870d95 0xd2c1f783b5011a 0x24ac7be819304c6 0x67417d81611436) (w 0x2342ba800884c7 0x24ac159c3ef07ea 0x2d2173c2fb1436 0xd2c43c805900be)) (q (w 0x3df4495826305ce 0x64c1ff82fb1436 0x24da02cc161033a 0x186c11184bb01ce) (w 0x2bbc785834709fe 0x58402c834f0b8e 0x298202cc19d05f6 0x171c283805f9ade))) (q (q (w 0x24f41fb895f090a 0x16448b897111e2 0x6cc0d7819305f6 0x2da02cc1a7033a) (w 0x37e4119859d014a 0x3b408782fb067e 0x17a05ace7f010e 0xbec05a834306a2)) (q (w 0x131a05ac11307ee 0xfdc05a834f12f2 0x245c478893d1cfe 0x87c2e0813a816b) (w 0xd3c4bc8cb70686 0x158a05bc3f705f6 0x5fc04141618f0e 0x4ec0d880af0582))))) (q (q (q (q (w 0xca40fd80390402 0x33320bfc0ed0026 0xb04599808302ae 0x1dac0bf84d7015e) (w 0x24c7e440838026 0x20c35c813b09ae 0x1e1c1ff80ed0026 0x1b0c34840838326)) (q (w 0x4c21a8bbb094a 0x122049c09501da 0x24c27384910102 0xc7404a80ed0cba) (w 0x5dc04a8167076a 0xd4419f8083002a 0x3b405b877d05f6 0x4240b087870d76))) (q (q (w 0x16405a85ab021e 0x6bc0d9819d034e 0x16ea024c3f70326 0x240c0c68d2f02ae) (w 0x2fb415b86f30262 0x1241a189cb1be2 0x42405b816101da 0xbec2d583f7021e)) (q (w 0x6740d38059016a 0x1260c981af0366 0x39ac3e385a71dfd 0x3edc06780d30bb2) (w 0x24ac02e8c35126e 0x15dc10f889280bb 0x15d402e834f024a 0x113c49583ff05f6)))) (q (q (q (w 0x16405a80491efa 0x6bc0d9819d034e 0x1e0c79440498326 0x1244808113122a) (w 0x6740d38059016a 0x1260c981af0366 0x8c415188151225 0x5cc5478091095a)) (q (w 0x22dc3fb8ab7113e 0x19d416988b91162 0x1bfc3878ed3119a 0x246449289151242) (w 0x1d7c0d3891d1246 0x1e1c0eb80cd0bf6 0x2ec010877d0b56 0x16602483f70c92))) (q (q (w 0x300c14b821304e1 0x2a3c25686990462 0x1d7c1ff86750122 0x1760b980bb05a6) (w 0x2eec32f822911c9 0x2ec402285750012 0x1744798737010e 0x22dc55b889f0e3a)) (q (w 0x17ec38788cd1162 0x841ff81d7019a 0x1e1c36586490176 0xbec1fb8a5d0b56) (w 0x154c517880480bb 0x19d44f6874d0e4e 0x26cc34c8d568103 0x231c3fb889f0122)))))))) (q (q (q (q (q (w 0x197c03c80811196 0xfc5378675147e 0x334169805d11f6 0x192405d802103ae) (w 0x29742d587870d96 0x28ba01fc2fb07ee 0x1142ba80091a86 0x2639b80871762)) (q (w 0x1160eb85ab11f2 0x8401f8ba5121d 0x1b2c022877d019a 0xfdc32482fb14ba) (w 0x23f201fc3ff0f0e 0x1760eb85ab0012 0x840228ccf007d 0x1b2c02e80bb019a))) (q (q (w 0xfdc32482fb14ba 0xfe1ff877d0f0e 0x6bc01f800911dd 0x75c2b180590d96) (w 0x44c08487870c92 0xbec2d583f714ba 0x26024819307fe 0x252401fc52f1275)) (q (w 0x240248021033a 0x1760d38756808b 0x15ec1bf85cf1bcd 0xbec10e84d70f0e) (w 0x2060438809019a 0x524359873d0ef1 0x21c22b815f02ee 0x1e1c22480608107)))) (q (q (q (w 0x1ad43bc873b028a 0x20419f808309ae 0x3b454380b907de 0x67449589371efa) (w 0x168c086811500ba 0x64c1ff8009008a 0x67449e40098092 0x20608980458366)) (q (w 0x20401081b300bd 0x2402004c0490012 0x3b7202fc1ad0346 0x212c02c40838366) (w 0x16602e80830012 0x158a048c52f1229 0x135c36581390a86 0x7543c3818b0f7e))) (q (q (w 0x2974341895f0b56 0x24da049c2fb07ee 0x2341388457027e 0x135c2ba816302ce) (w 0x24ac11682290d96 0x254159834a812b 0x24c4958f7d05f6 0x1240ce81930012)) (q (w 0x2252049c0590f0e 0x32e426288a901da 0x6cc4788427011a 0x75409d84d7035e) (w 0x2974341895f0b62 0x164049804507ee 0x124004819305f6 0xfe227803e8013))))) (q (q (q (q (w 0x43c37c4049833a 0x49433c832709a2 0x1240a582fb0aea 0x1660d988f08093) (w 0x44c78585010aed 0x24e024804505f6 0x12404981b31add 0x132c1f58c968093)) (q (w 0x39c26b808d1152 0x140473a83ed01da 0x298424285ef068e 0x64c0d982fb12e2) (w 0x16402280490012 0x37ac1a14093835e 0x21c73a84d70072 0x3b427c8325064e))) (q (q (w 0x24c0d989711cfe 0xbec02281af00b2 0x11c03340398326 0xd416f84e109ce) (w 0x11e05280ed010e 0xab402388370ac5 0x294084810f043e 0x11e17d83f30686)) (q (w 0x261a033c2fb0aed 0x11c03381d70f2e 0x19e0ce892a808f 0xc92043c19d1291) (w 0x24fa049c2fb024a 0x1e5c4a381d309e6 0x1fa04ac0211282 0x251c27580bf00ae)))) (q (q (q (w 0xabc04a80bb1f6a 0x64c1e082b50576 0x844a08009129a 0x24ec296893880ff) (w 0x2ec204ac937021a 0x25401a8c350e62 0x108c1a182ad056e 0x135c1dc807500fe)) (q (w 0xbec0ce80930702 0xe4023808700ce 0x23e201ac0490326 0xd0c10488c30f2e) (w 0x23cc03a8e750702 0x140c26984bb084a 0x22b447a801301da 0x23fc08781090042))) (q (q (w 0xd40d78f7d11f6 0xe4024800905f6 0x2409285ee806b 0x23c79d4035806a) (w 0x11e0d389228073 0xd40d385371225 0x24641c081fc8093 0x246c49088551f6a)) (q (w 0x1d430e81a7124e 0x1e3405d87250f2e 0x12402383470446 0x20c00483c11cea) (w 0x43c17d8c710032 0x43c25e803500ba 0x33c03500ba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(4,1148518514655920161),(6,1769950938648330244),(8,100066162565253),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,2040039),(18,2576153255606599785452628997480489),(20,1148541614467727495),(21,10773348923201055662093),(23,16913473660),(25,128450877253388956818538501),(26,6789226064172949078049),(28,515045019694647706352442474631),(31,8301746488230206144542),(32,136904298537032),(33,14429757573),(34,123155906043937),(35,1116978477548445729),(36,6789226044381739778081),(38,3800484176835083935785),(39,11437512784544503603207),(40,108203214755541699262603271),(41,262464748901864310168371920935),(44,1008885485730537488),(45,118207567437959),(46,86871888109601),(47,711654509541597217),(48,131956026753228),(49,136901614182452),(51,6789226052078321172513),(53,10920940922624901677063),(57,136902150586440),(58,138555177050236),(59,13134550210372281212969),(64,8265109719557211693089),(65,123155771826209),(66,1207024624592855044),(67,1116979577060073505),(69,136905371910241),(72,117658214146076),(75,17047003262),(76,172883881487317051625025712916627483803678),(77,309519165776233375327597371445),(78,999917325649092740),(80,15100780691),(83,130568674500338612504674366),(84,14430027871),(86,131951059804241),(88,113260906021007),(89,515045321926098099812703469702),(93,1376296),(97,38388006967746290789048373),(98,74958013056127568376668189),(100,309520675531348156986387849238),(101,4612235516959246426141),(102,127008962437172),(104,422001312795394800300169552841032769847337),(106,100067571884085),(107,968361341596360756),(109,262463238002875734110222065670),(111,4685968444011242233887),(112,11363649242107861958661),(117,10000425012),(118,86321663090740),(120,963836848294928470),(121,10000310324),(122,702643465285042229),(126,257522057164172480027539349524),(129,1396163717401862163),(130,314465182133571978765392838664),(144,5050914267210340127817505995825190),(146,10537312308),(148,7727890247903576009709022910128169),(150,85771907293237),(151,314473646385435442612294574127),(152,1130504672546816052),(153,1896033036785582088),(154,4685909879624235917343),(155,1270082716897075218),(157,77075441242078467832651828),(160,37783101291044111051563044),(161,118211594215559),(163,2576175538829833561149505236582446),(166,1753209),(167,11437553318590417379350),(172,62870636581021727692275848),(174,66800826099900788803485832),(178,63477898356985088577031112086896042078),(184,5760439563852157033776580529463316),(186,981897979001733253),(188,32704533607949322257717609316852706240407930216468),(190,4543774787472845904955789741391888),(193,136902150455368),(194,17046683745),(196,68010157743385838343037070),(200,42208019294978109047797618029327982612),(205,14698127381),(207,108202698242201285109932073),(208,21104030014093089654154149078323462164),(210,309519165702297758803371040788),(212,93696104915636158239940630),(213,11806479219254303629329),(218,126035128849273409461723177),(228,105784551419035302683590686),(229,139103322169492),(230,38387896287281850947977286),(231,224307217989731),(232,1121502421094473780),(233,38388006967746293205024828),(236,38388006967746293205008432),(245,38091780377421361216578730962790555272452992466973),(246,10773348923201055662084),(247,10773348927599706152964),(248,95119098552372),(249,314471832295536066892524675092),(250,92919806599220),(251,125905154768936),(255,940927521831035346569444827156),(256,125905155432500),(257,1121502422301745206),(258,1026915284316102788),(259,287221736446438968159098896404),(262,95044101763244070989860468178763065620455105371545620),(263,139104328851662),(268,262460819745340580137078677510),(269,10847144917140509089798),(275,136905371680840),(277,136902150586465),(279,1031445275578392782),(281,1035923583082487942),(283,7727890247903465320234632484626505),(284,136902150701153),(285,8620598554945877501520764572459049),(286,911162256773433676025727131685),(288,125908510998661),(289,38388006967746293205286972),(290,120958628175924),(291,108505778346419773397311553),(292,2576123542324171682469133957726216),(293,12214607926),(294,139654957310078),(295,10920936402533539455012),(296,38388006945207401125904416),(297,126457663250599),(301,38388006967746293205073982),(302,8560118009300698333224),(303,1806001728584532012),(306,1085494519158989007),(307,136349240836228),(308,172884213936310199262715391661666451652673),(309,1441214007528095761),(310,123709488029855),(311,15237582629114559127646),(312,102266259734690),(313,14093884491595489222703),(314,93091568025197764837515309),(319,111225344864159680141066285),(322,105016045478050),(323,38388006967746293205024816),(324,11363757335096324431892),(325,17046683735),(327,8412728730129971986462),(328,262464748901864311817639362599),(329,21104030014092485154350854717103857717),(335,108203214755541697383882799),(336,136904768413748),(338,70622499146272975151635090492348579887),(339,7748194942846118547145597597253679),(340,38387896273750158593155101),(341,4686035996356385349663),(344,792358399828260159625506553904),(348,14765711429),(350,14362574876),(351,16107044951),(355,2576128491969815615461235752165404),(362,500914421643819640010615308132436888911916),(364,131951932645510),(366,38388006967746290789089311),(372,38387564200851425974476841),(373,13208440776058035019846),(379,6287839163020111044943508718927876),(380,14646976032994075500562),(381,12282388532),(382,12550823988),(383,12013690932),(386,122060220391571),(387,38388006967746290117943327),(388,1031425481684066356),(390,1387141674136010772),(391,96722920826060015942467638),(394,2576168112700828914875934930763838),(395,85771571175457),(396,314471831225602389870454767636),(397,98417364869172),(399,101715899752500),(400,1416251145350903081435342660979653779625672743),(401,846777896962129972),(402,846777896961998900),(403,828760198978109492),(404,846774597487591476),(405,846777896022474804),(408,1396149973036613654),(409,47757255910775859194552373),(412,37783285587324972227100694),(413,7932964730244871258176),(414,309521584181342487390324170781),(422,106115288719412),(423,101717107875892),(424,136901614297140),(428,106115288604724),(429,136902151184436),(430,172884213875445638384442215364310881337410),(432,864792845495894069),(433,4686035974915774210077),(435,2576175541247758991868556340953154),(436,314473646274736963220564008998),(438,1013428127752511638),(439,1035946125889290377),(440,9298154414233064145051),(441,8560329705974398378119),(442,287236245327359959558202499117),(443,420610109544294034534921802653665629536309),(444,76472897032376939128995893),(445,77077323003627120782090373),(446,999917328669073543),(449,11363716802699946532884),(453,17047486590),(460,17046683769),(463,1139528913761910897),(464,262462633392378466706752110620),(465,10603995166),(466,869298643609600157),(467,1139536614907371670),(468,631419243840446822990715346996),(469,106115556941876),(470,106115557072948),(471,1031445275578351822),(472,2535603293493525574025291447631910),(473,123709152272436),(474,103915459944500),(475,139100905906228),(476,139100905775156),(477,14094316844857841688631),(479,314474553079800153585719427120),(482,14352044306644888551455),(487,1567320846489067548),(490,144295676237479092629783422816950273032236),(492,34712080154090341327987238398079206686231716421663),(495,12885893184),(496,262462633466165444101101944862),(497,519972560685220443149892958278675641761823),(498,118211258908829),(499,8523265057949247488175),(503,1148522920622260386),(504,1148522919883980959),(509,1842008532686258180),(510,279808000370424893023302664236),(512,15436669071),(514,9408879927314166833284),(515,13134644792563942072388),(517,11806208971389683367967),(522,20771581045703949374912865425217019933),(525,9335133491116314910926),(526,314470925970277385176596537385),(527,13208440776058102145091),(528,4686036011203080773682),(529,1121500773101920308),(530,846777896961876020),(532,309521584181099266069793857565),(533,7464808182514804135206361469042733),(535,107598678045244540498288645),(536,1459208065542299652),(540,125358017388676),(542,108203214796074095909396553),(544,108202919607636518232317959),(547,12027664488512367419398),(550,13909417049207180025878),(551,123709487816756),(552,3137893),(553,126457663250566),(563,1135039063399170237),(564,13208413752811003355174),(565,15053020595190753755202),(567,285857938220870061722431707456769164950692345787301932),(568,15385147558008749203476),(569,1040455223410835663),(570,80273342496881),(572,3456759802610970293228846919682433648594952196),(573,140203169374423),(574,262463237744594295481530769412),(575,9335065931074389024913),(577,37783433336941040001228877),(578,1121500773102043188),(579,38387896201690914952224790),(580,14020088513050675093573),(581,3969690555134157295794631275832246199942234148),(583,8486470663285670854790),(585,9298167940976811319452),(587,594278926303732231058777817224),(588,292173496529775496914872295446),(591,1121499673590276148),(592,16711950460),(593,140202162643094),(597,13577312602189103489072),(600,14093884498194371043399),(603,81922609283100),(604,4868335444996472794894335831359633),(605,828757449729155124),(607,7637744768020833730696),(612,846777897297674292),(613,1121499673590530100),(616,6789226065278165745716),(621,11363757363134139375652),(625,1121496923536261172),(632,945894396807558010311237492819),(634,1787978535861379090),(637,1139514621251829812),(638,123709756727431),(640,828762948495392820),(642,139102315061300),(647,2031830),(651,594280437793124716511207915572),(652,122060489285767),(653,1031445275376517253),(658,138555176222816),(659,963875879883710528),(664,32702415028987521927355516848328005818250493804588),(668,13171538280711226884156),(671,14093884496543291547703),(674,616566683009358502742448963636),(675,1032479775680835256239520129065),(676,126035128867268016761905172),(677,14362312776),(678,123709487816852),(688,11806479219254303727645),(689,131951194325124),(691,69219305189670870863249510),(692,68916889231285581740482612),(693,15302025268),(695,1139531116677685405),(699,6789203555527171481652),(706,8043649714779698905140),(707,122060556394658),(713,120960373006388),(716,16107044961),(724,828762947757178932),(726,1121496923536334900),(732,896305396288897076),(737,1693419988264484965),(738,124826276857168573564903465),(741,15033876534),(746,69823878811473873018175636),(750,14899929223),(753,126035977494082992298827836),(756,15503720512),(757,107599010140684363212816420),(759,9371774752391269875764),(769,15435874401),(771,475426708082676179631124676660),(772,314473646385417427662821318694),(773,11602063193991935350354824634216382410221104119837),(774,5152182697260149988047995743748124),(775,314474553079768619039928582175),(776,11602063207603230047492104238926142863872901759005),(780,846777895552704564),(798,139100570230836),(799,1117019159009239113),(802,10921017467326362361892),(806,8117513257766230212660),(808,34897343597547565584627032955580259486736526458924),(816,279807395833728110513388732462),(819,7181353014),(821,1013428127618293917),(822,945894393560854487196821233711),(823,89464348029149190027550728),(824,14093884494345342033979),(827,11806425149670295044137),(835,1121521666641133632),(836,702644564997996597),(837,9335065929421161644085),(838,14765154356),(839,16644751480),(841,96718751479049958212427805),(842,1135039063399170220),(843,1126024165750923316),(846,8597128597636841111604),(847,886400735609443500039457857577),(852,172884214037719771400932070998304895778876),(853,12885696576),(854,103366442246196),(855,8412661139305344827445),(856,923345687764066357),(860,1148555357825917087),(862,7084378487251285475380),(867,314473343821745462803484106781),(870,58337423106472138188800052),(871,2576175541247426918920890756620310),(872,10920940906132697063460),(873,828762947891413044),(876,127008022913159),(879,11806488226453558583313),(882,74961702855361106359713912),(884,950360687451996212),(886,126038633730647414276530217),(887,130568490055422470280331314),(888,33854018585813373099032620),(913,1085494519158644788),(918,9297717512285737893918),(920,136904298946775),(921,5172564143276018035603335202086964),(922,77078282130749906077515828),(924,37783101282021518969380881),(927,120960373202996),(928,72544072541029185182908548),(930,131956428636233),(931,933444573054567718107344601165),(934,1711436585126035516),(935,140202430685341),(936,7896071240446439505981),(937,314468810017930061362114166815),(938,2251609938311388875172779078991902),(940,4259615217133325877717608864581077478777798686),(941,7896030709700805820502),(944,63473212966837899587181743815665393708),(947,1720444884026638398),(948,38387453479834795660148768),(951,131956228079773),(953,139104932773974),(954,8523364137141049639047),(955,9408857413717297979570),(969,115457101795697490987040815),(977,14020088509751603486811),(978,4612194981816908029997),(979,1751958533056086060),(980,1787969188669833225),(981,128107198849172),(982,1823994134176776196),(983,3318039),(984,136903560536150),(985,11363716796102272688133),(986,4686035998005518549021),(987,3121461),(988,1769972931565568044),(989,3514653),(990,3547445),(992,3318029),(993,8486502191235264528518),(994,1013431975908974737),(996,262470492037476332793191841836),(999,3449113),(1000,34896808379662800849669149034555489482536300724228),(1001,3514649),(1002,3547417),(1003,15301640289),(1004,3318043),(1005,2576145825548512402421472335216657),(1006,3547421),(1007,532377692803725957057456037941),(1008,1013428127752880263),(1009,3547423),(1011,3252517),(1012,16980386006),(1014,3252519),(1017,4612194980714644938793),(1018,3481897),(1019,3547433),(1020,2535581002713029497046704324870164),(1021,69521167673662056313372805),(1022,1783483730447679532),(1023,126035018231867610875183154),(1024,1819512527466643500),(1025,1842030525603495980),(1026,42373604926609097886983108837594243124),(1027,108203546837467422681391177),(1030,8782575547291691768124030245576745),(1031,13208422760010325221414),(1032,115457101795697490986917919),(1033,1711436585125765173),(1035,1148557008301645986),(1037,2576175535806817837663254319800352),(1039,89464237222577361335427080),(1040,3547447),(1041,14765670421),(1043,257511175503540295367743766536),(1049,3547457),(1050,3252551),(1052,11437661434118532382758),(1053,292173496603562474858977927190),(1056,3318087),(1057,3318109),(1058,72544072563549933911072914),(1059,1753185),(1060,3449161),(1061,140202833797270),(1062,314470017836872967925283397654),(1063,15053034108739421585474),(1064,14610298737421724516418),(1065,9187446928742395822239),(1068,933442456770242035414397665302),(1069,16912449657),(1070,287236245327382478658266857508),(1071,139103322128580),(1072,38387453524891682856165414),(1073,62642445476905408454064726708182335517),(1074,1135012671898640540),(1076,314470925970277376929588224038),(1077,314473646274736963220765335593),(1079,114859316620751259287593005),(1081,2292179711696774801765023678332960),(1082,14020088509751603200051),(1083,84627131806909561951125512),(1084,896320791733747847),(1086,3416421),(1087,3449189),(1088,309519165370242854677112946708),(1090,6567820099297731452980),(1092,3449191),(1093,3481959),(1095,14093884498193834369118),(1096,15237582629110666403887),(1099,4686036011203080994878),(1102,11363739320697814949917),(1103,3481969),(1104,4169419059958408093725),(1106,124826092412252981700476978),(1107,124826276857169123924754470),(1108,1008886589873487968),(1109,314474553079777614144219832368),(1113,314474553374993101358751350844),(1114,80273342496840),(1117,8523251547150365327510),(1118,38388006967746293204910118),(1121,38388006967746293205008422),(1124,15790975927630359339028),(1127,126038264890353077132386357),(1131,126035128867289459990233148),(1133,267898183950922342276890357488081325596423334580813864),(1135,108203546837467422882455593),(1136,299617157098853693286259228704),(1137,309521584181288422752305537053),(1139,2576168112700127722386565512773654),(1140,1144037465621373086),(1141,16980295766),(1147,2535593386949125638319018499899414),(1153,1130506872912248884),(1155,136904567095336),(1156,13134969046239419998249),(1160,14698127508),(1167,11806479210458210877493),(1172,314474553079777630087809523753),(1174,13872978430672996466760),(1175,15975425333627510358036),(1178,6752287546630352674877),(1185,8265145765949974241376),(1186,262474118076930293647676858374),(1191,14020088513049668231213),(1192,519972560624358358756936039308879915761708),(1193,10551960984264655495182),(1194,314471832996706020120186093616),(1195,126458266828947),(1196,519972560421509492735852279392877796507692),(1197,4464580473187998277652),(1198,314473344264642967556124311583),(1200,314473646385417427662821318697),(1201,14905541226988472623148),(1202,125352446599209),(1203,77077212143019243320066193),(1204,136903559790678),(1205,37783433390982034291671069),(1206,41875347296860095731911220940059484212),(1207,38387564200849226951163935),(1209,124826276857169123924820030),(1210,1441221704109490207),(1211,314473344264642967556929617951),(1214,38388007008281436214435871),(1215,47152792874854010675699743),(1218,37783212016539602115731488),(1221,37782658519626953905217568),(1227,8523395679379461947524),(1240,314470925933374897526839713823),(1243,1117012568181407864),(1244,76171182081805945098731679),(1245,126035128889807458127020068),(1250,125908846616709),(1251,7261734054629726861080875672330310),(1252,1117016417478754424),(1269,1144046262788145329),(1270,14020088513050473963580),(1288,1026874047126208553),(1289,13134545706772720951337),(1291,131956697145449),(1292,118210654445701),(1295,1720444884026351671),(1297,299617157098853693286393544736),(1299,1116972980930379896),(1300,108505778314892924187762710),(1303,9408965504507206557855),(1318,114852565098911131977130029),(1333,7748506937589557275769059312255070),(1339,14020088509751603200059),(1345,869283245211238428),(1348,37783433323410446352719904),(1349,11363649248705133256724),(1358,11806208974138932191261),(1359,626473226892776309469433274421),(1363,14093884498194169839678),(1364,14093884498192558907423),(1365,115459204999266211096936499),(1366,31133566412668951580811305),(1367,1148536116574019782),(1369,3383607),(1371,3416445),(1373,14093884498193834369086),(1377,115463853326544816277217311),(1380,11363739317949035880468),(1381,11437512784544503603222),(1382,115759001155155279460712518),(1383,3383679),(1388,1387177408264028189),(1389,136897519943744),(1390,287221736446443472858439221268),(1392,9150310206077084893214),(1393,3121473),(1394,136897654390848),(1395,2150173131189928875084353894891550),(1403,4686035992508765700127),(1404,314474552304843223513463783446),(1405,1080989263283986504),(1413,14765711508),(1415,16979828883),(1416,14899929238),(1418,3416373),(1420,38388006850631808615448607),(1422,21103786617748996635683662992473661471),(1423,3449209),(1425,125352446664809),(1426,1026920778719633462),(1427,3383655),(1429,14093884489945752133694),(1431,15385147558008749203492),(1432,131956831363177),(1434,314474553079777614144353992736),(1435,101166009729078),(1438,38385793119740276106379296),(1439,140204443664456),(1440,11400650854583918886972),(1441,309521886338902304169849552916),(1442,554644894855693584471312310320),(1443,2576175539735826751410799137669158),(1445,59488916131983744046680402108340305926),(1446,314474553190408538990710325280),(1447,257509664014224383754369138696),(1448,31133566403653505653219348),(1449,1017933926738911410),(1451,11843372709052802367539),(1452,14093426709),(1455,15532901661179784798246),(1457,1040455223410417811),(1460,3449129),(1461,314470926191642825358326612016),(1462,115461875015701),(1464,11363716799950899028004),(1468,11806488200064608370720),(1470,62871706505693199774892168),(1471,11437553318590417379366),(1472,1396180210076278806),(1473,75262384554053699334561942),(1474,14020088509750731038780),(1475,14020097521899197399100),(1477,2576128491667288936085707345477676),(1478,10920940888539839766533),(1479,287221736446443471758726266900),(1480,1040449725516660871),(1482,16912449633),(1483,14020097521898996146268),(1484,37783433354935644281241632),(1488,15301640279),(1489,1040449725516734599),(1493,131956831232041),(1494,123709890871368),(1497,1040423327975784488),(1502,7932987261437885997188),(1503,869298643609600052),(1507,11437553318590417354790),(1512,1396185707164516383),(1513,105563586043937),(1517,11437512780696078565398),(1518,11363487112520941248532),(1520,15237582613718174720022),(1521,2150190453584401461496005454520324),(1522,886400735498763035597200941135),(1523,1044961022799282309),(1524,15033172055),(1528,117661570228358),(1529,8117414157133750182035),(1530,62870636653085369849487502),(1531,5152356030023180206816579912515638),(1532,123709487833238),(1534,762637562868388334203147034674),(1535,10920927395334150496294),(1536,137454121574547),(1538,819741998432395327),(1539,1144038015242321948),(1540,139103657795686),(1542,7932955736241568268423),(1543,14020088513050473570349),(1545,7084252354570109820981),(1547,19647332212727234408218646),(1548,8302025743298779676831),(1549,8302025743298712887456),(1550,15034138720),(1551,139652339056713),(1553,14093884496544566927454),(1554,14430011540),(1555,1441220604597764125),(1557,2150190453584585897409895756611588),(1558,314468808837270880602240155676),(1564,1787965339640979460),(1565,3121509),(1566,13171538285660035973180),(1569,123709756727494),(1570,421967749342159459622661963987299036446724),(1571,118210789040275),(1572,14430027926),(1573,9150553435095270719608),(1574,1144050653183565944),(1576,60150848751903525773131908),(1580,108206203155103788065808425),(1584,7748766872050815147554488925798470),(1587,126451958226985),(1588,1044962122310688903),(1593,4686036011203685048382),(1595,285857938298936282707408083334315654616395251412582444),(1597,148380726276937133354443399985792811409452),(1599,108203214782563847118823462),(1600,13872514559911377379369),(1605,16643981409),(1607,66497856797758229383905413),(1608,14093884496544566927422),(1610,14362288200),(1612,136904567087273),(1614,1080943080238358569),(1615,1080990362929848399),(1616,139103322128532),(1618,14093884498194169970750),(1619,9297978754048064987190),(1620,9298194926832661831741),(1621,1134992872836702269),(1622,131949516365865),(1628,1008926177124515936),(1629,9371954918371362455710),(1632,108203214782563847118413862),(1633,11806425149670160670752),(1634,15089733919010300411908),(1636,1026940575902449812),(1637,1396180759832092691),(1639,1117018059497611305),(1642,1387177408263913501),(1643,15436906723),(1644,2393557084698662332589892580884502),(1645,4686022490505305563183),(1646,11363937525265336819765),(1650,74961333834901890245099640),(1651,2031713),(1652,1080982120351064196),(1653,14899929111),(1655,122060220588179),(1657,5152281742740121750094793346826382),(1663,8523395679382683246727),(1665,14020097521898996146236),(1668,14020088509750529458235),(1670,9150553421901131186296),(1671,14093884496544902029359),(1674,314474553374993096960435986461),(1676,123708011053128),(1678,108203214755541699464142895),(1679,4464643552723396763715),(1680,11363685274753373151252),(1681,107598678076773038438522948),(1683,120960709066900),(1684,262472305979671133941301526556),(1685,11806488233050628382752),(1686,67103316016394208050987140),(1687,108312969494662),(1688,11806479192865621934111),(1690,111225344864161882050388047),(1691,10920940921525859852293),(1692,933445177517486532621052477519),(1695,14056927926662725967904),(1696,118207567093831),(1698,13134604256868827963460),(1700,9298167939327006572692),(1706,1855518784765689888),(1707,1148548762098712766),(1708,74961592138865116760277112),(1711,38387859407305049750503455),(1712,255035295425001063863829135382),(1714,11363757332347545362452),(1715,11843381719552337100862),(1716,123709756727446),(1717,2535581006341135292622127065735221),(1718,7261652348470038079608838326902822),(1720,4686035998005652668447),(1724,125358419640452),(1725,11474167580812160262173),(1726,1080987069898653895),(1727,314474553190408538990576066592),(1728,2109625634075198725154377962881032),(1730,8191322758107861598354),(1734,13245293703768039637030),(1735,309521886338974364513270726688),(1736,14093884496544365289527),(1738,14429167637),(1739,1004420922859913246),(1740,1400637077774827528),(1741,292173496529775496914805170198),(1744,31133566412661804285370376),(1746,1000352269977598010409483690016),(1754,11437512786193771044895),(1755,130307430326404),(1756,59489565169092874325779411905010057288),(1758,11437445232199360462895),(1759,9187564042126802657476),(1761,1396151622304055327),(1765,2576175539736601708340871393149008),(1770,1035946125889290374),(1772,14093884491596093440062),(1774,107598678076772488547999780),(1786,314473646385435442613838397520),(1787,14765711556),(1791,118210789040263),(1796,1126026915805282482),(1798,4612194980714980483113),(1799,14765670533),(1802,1071984270166999175),(1803,120960373203077),(1805,2150098845719558045365482201071620),(1806,14020088505352482988085),(1807,68010194853064910488985750),(1809,1873563973359403112),(1810,37783101313557161721536541),(1811,138003609215111),(1812,14899929286),(1814,136904567095465),(1815,122060220809351),(1817,118211594543254),(1819,139102650605716),(1820,14094540948),(1822,11437445230550092947487),(1824,292173496603584993957834391574),(1827,14093884498192558989367),(1829,1441187619047702557),(1831,89464975227449398050234376),(1832,1000352269977598010409617891360),(1834,123709152272532),(1835,126458737123534),(1836,120410952949910),(1837,1396185707164639263),(1841,309519165997544756919495245870),(1842,8449613206687204286623),(1844,11806488200064943972400),(1847,108203030288100962167349295),(1850,860288145685758111),(1852,869299743725289634),(1854,8523427206779433664659),(1856,139103322169540),(1857,14765711493),(1858,139103322169477),(1859,1441221704109391903),(1860,945851176566060885467527635054),(1862,111225861386506744799698991),(1864,314473646274736963223181254703),(1865,76775645027646455489609894),(1866,55314223014629288371585052),(1869,56825896815999337094086789),(1870,8892375605650314879142),(1874,79169669570593),(1875,96718677764131257546350633),(1876,15348222528170928521238),(1884,108203546837467422882717769),(1887,107600485893726007131431013),(1888,13245334264205454065726),(1889,51181200588555842052574401777100816388),(1894,124826276857169123925016614),(1895,9150666049822886010953),(1896,1022421581367271574),(1900,2576153250165031468994611160285204),(1901,38386863053417298511839264),(1905,14093884498194371297374),(1911,126459139006569),(1913,11437661439067005837365),(1915,8194407950801318875095517702299680),(1916,51177428023221085793878941840464576518),(1918,1139547610224033888),(1921,12885614656),(1922,12214526006),(1923,1387137825576951828),(1926,8117414157133615865989),(1931,15033098312),(1932,125358352932996),(1934,11363716799951167463444),(1936,2031703),(1937,1835095),(1941,125908712800453),(1942,4686035980413466746909),(1945,68916446482411162749247630),(1946,93696437024583479422476329),(1953,136349106503689),(1954,140204443664480),(1957,1607818055877165076),(1958,11363757365882650009629),(1961,15435874391),(1964,1080990367291875392),(1967,11806488200064071442464),(1968,4543700508048247943509575008264255),(1970,139653010145353),(1971,881448370804924729788666781701),(1973,1135030266232430748),(1975,13208949690512576405571),(1977,21103644591356310488466182758950354988),(1983,69520835582720337681768598),(1985,14362288214),(1991,1035947775090065607),(1992,309520675531379683284700364822),(1995,21104029996757999467943174895263260718),(1999,8449622215535994978376),(2001,122060220711091),(2002,8191322731717166416004),(2003,314474553079768606944965091376),(2004,5387052824449145184297),(2005,314472437607126708736328433696),(2008,4686035998006323879967),(2009,37783470270965980770877486),(2010,314474553079777614144354091049),(2013,314474553190408538990575878175),(2015,4686036011203483729982),(2016,269902968640626434001976442908),(2017,77076953830054865602134148),(2023,126457864577158),(2024,314474553079768622890031177759),(2025,314474553264290111771061764137),(2027,13171547294508356788286),(2030,314474553190408538988696821789),(2031,38388006967746293205090369),(2033,8523395679379462021252),(2039,314474553374993101358751350876),(2040,1035951624051941582),(2042,968375087236694163),(2044,309519165776233364882236907537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc06084eb1241 0x181c1428fb50112 0xe0443283c11cea 0xffc17d842512da) (w 0x1fe05d891b120a 0xbec1a385010465 0x8403f80748127 0x1fe01080931d2a)) (q (w 0x24847ef8e2d1231 0x1fc0208797087e 0x246c48a878d00ea 0x230c49040418042) (w 0x1e5c10489351232 0x24c5c180751932 0x104089878d0da6 0xc5c48289271236))) (q (q (w 0x1240238021034e 0xd402e808300ce 0x20a004c0090326 0x11c0d3809104da) (w 0x29fa01ac00906a2 0x2a6c54a8a73080e 0xd4227850e8083 0x28ca01ac00906a2)) (q (w 0x19e53080498a6e 0x240d9803506a2 0x17401f8044806b 0xd4401a8087033a) (w 0x14dc49c40098012 0x252c3c68949006b 0xfc1d1893c807f 0x3e947428a32807f)))) (q (q (q (w 0x99a03fc4f71c5e 0x22a2048c5630f2e 0x24e45a80910a66 0x1434284857f01e9) (w 0x2be2da837c812b 0x250a05ac1130eb5 0x6bc02c40b78b4a 0x2e6010895680b3)) (q (w 0x3cd2067c0211cad 0x1c4456540d38e2e 0x4e6077817481cf 0x2f6a09fc70709b5) (w 0x1c4c7e941458e22 0x55e3828a4c8293 0x1a7a0afc2fb0d99 0x1c4402741618c56))) (q (q (w 0x58e0ce840a809f 0x28a20b9c6a71d21 0x1c6c42c41758e2e 0x5fe3858fee82ef) (w 0x22ca0c6c70b1a29 0x1c4421441a38e16 0x6c600e8732835b 0x1b1a0eac70906e9)) (q (w 0xa743364197832e 0x51e351814683af 0x25f20fdc3910a91 0x1c2c43141fd8e52) (w 0x87636e89c68427 0x2b0a114c71318c1 0x6dc402422d8e2e 0x8c613c8c7a836f))))) (q (q (q (q (w 0x2c72131c7130549 0x151c0da42678d36 0xa5e32c80ba84f3 0x2ea14ec2e10175) (w 0x7c405d42a585c6 0xab616d80ba83e3 0x2ea157c6570175 0x192c05d42b38caa)) (q (w 0xaee32780ba856f 0x2ea160c3570175 0xd4c05d42db86be 0xb861ac80ba85bf) (w 0x2ea171c2e50175 0x1ec05d407d80fa 0x7d60fa80ba80f7 0x2ea172c34f0175))) (q (q (w 0x88405d421f843e 0x89611280ba8443 0x2ea0fcc1f90175 0x18c05d42238446) (w 0x95e12b80ba80c7 0x2ea12ac2550175 0x8d411940bb84b2 0x81611a82048467)) (q (w 0x197212cc23506c9 0x8d432d42e7846a 0x8d611a8360862f 0x7aa18ec71307c5) (w 0x198c63b41eb8e0a 0x836315820c867f 0x185a1a7c1f70be9 0x2db41864353844a)))) (q (q (q (w 0x1b9c5fe4357965e 0x19cc3a687490aa6 0x2adc1ab81db0bee 0xd66159834e86af) (w 0xd2420c821f0749 0xb7c08983e9166e 0x18c392435f865a 0xbd4151895886c3)) (q (w 0x36440ab83350662 0x3021b2c729079a 0x22604482a500fa 0xd2460082230125) (w 0x2212152c2c11da2 0x3a6a1bac6f501da 0x5ec1f88181076a 0x1ae409d417b81da))) (q (q (w 0x4c607684bb0262 0x606542802114e9 0x3be403680510255 0x2e643e688870536) (w 0x1b842eb81fb1b1e 0x1c241c883110dce 0x2a5c1c8819080a3 0x7ee2d086e48323)) (q (w 0xa6e1e687170669 0xdf634284330bf1 0x36fc5188629149d 0x8452485090dee) (w 0xdfe219857114a2 0x17c434280f1149d 0x187421985090dee 0x15c42198df706fe)))))) (q (q (q (q (q (w 0x2fc403288ba81e3 0xdfe1a98e7905be 0x15606080550179 0x95a05ec5571cc5) (w 0x3a4049425783f2 0x159403043a581de 0x9e633a8278876b 0x1d1c1ee866707b1)) (q (w 0x2adc34d8c73111e 0x1c844578acf1162 0xd221ecc7290e16 0x3dfa1f1c223022a) (w 0xfae27b8c491c66 0x1d921f6c5e913ed 0x54c373816d02de 0xf34026416d8622))) (q (q (w 0xbcc1894025804a 0x14d4024404d81ba 0xe440da8e2282df 0x32021f8c63b0e02) (w 0xfce31d82791162 0xcaa073c3cb01cd 0x8440bb43f78702 0x10661e58adc8817)) (q (w 0x35821a4c7710691 0x109e49e804501f6 0x276402283910831 0x1c9416d82c113e6) (w 0x1140284429927a 0x27ca21ac6750c46 0x1ef421a84578f0a 0xa5c52f84071106)))) (q (q (q (w 0x296452d8a0d0852 0x3032214c7090042 0x2ab417689d90eee 0x1dec531842916a2) (w 0x10b47958a5719ae 0x15f406c81250a12 0x94c2298cb91c72 0x2c44251843b0b6e)) (q (w 0x11ec5198a591892 0x10a2129c4f70042 0x276431185d701fa 0x10b47958bbd14ae) (w 0x38e42be80d90a12 0x16dc2d98cb90272 0x13dc0108a5912e2 0x10a6077809c81fb))) (q (q (w 0x35ac21ac78114bd 0x188c2eb878513e6 0x28cc0108a5908cb 0x115c02280c8894b) (w 0x10dc67489d90e36 0x24f42528a570f02 0x154c01080f714b2 0x309421689710b0e)) (q (w 0x10dc2328a568193 0x10b4064810b1f86 0x161c2a98429184a 0x29644b880fd1c5e) (w 0x13dc010847b1466 0x56c4b340c984a6 0xca409d837111e2 0x297c37a83751ff2))))) (q (q (q (q (w 0x5ec02187810ef2 0x25c42ef8d790022 0x1d0c1298a3314b2 0x16cc0928c25085a) (w 0x15f465c8aaf0986 0x11ec27b80c90e7e 0x360207ec3ff0042 0x4ee314807905a6)) (q (w 0x4ec0adc063120d 0x42c49e80450796 0x1e0421b8a5f0126 0x296419680fd14ae) (w 0x49461282531466 0x15f465c8aaf0896 0x8423d80c90e7e 0x16b207ec4f714c2))) (q (q (w 0x115a0bdc10d1a5e 0x112c0bd89d901fa 0x15f46128cb9155e 0x11ec064873f024a) (w 0x298412984f70042 0x1245308f450193 0xb0c05d4049983a 0x5ee3168a3281fb)) (q (w 0x101a129c2c304a9 0x178c45843718a72 0xdd64ad85c301b2 0xadc2ed81f917cd) (w 0x1fec3448e3883f3 0x38a455785b71972 0x8423d84f71892 0x38e409684528897)))) (q (q (q (w 0x1e14530446588da 0x12964f98a330a6e 0x16cc2c3877b1ed5 0x25c42328cb9095b) (w 0x12ee010847b09ee 0x1f4c4188cc30869 0x12ec62480f70256 0x245c0d380e3071e)) (q (w 0x38f221aca3300f2 0x37fc55989d90796 0x31c09588a90f96 0x24f471c80d901e6) (w 0x2abc07b85b71972 0x296427b8c491c52 0x36646e140c78042 0x314225ec21101f6))) (q (q (w 0x12f44ec835105f6 0x16dc71c893d01b2 0x33c65c8017001e 0x296427b897108a6) (w 0x11ec5198079018e 0x25c421a84ad0042 0x23da063c917034e 0x27641e5871b01f6)) (q (w 0x16dc3b6893d0d2e 0x295c66b809d0cea 0xabc1cb80f314be 0x1c947a28d490f02) (w 0x13dc4b880630ef6 0x8452c8917034e 0x1ce405988f0886b 0x383c52f8a570926))))))) (q (q (q (q (q (q (w 0xf43c082af006e 0x1dec3928f451152 0x45408681c71c72 0x112c2db8cb90582) (w 0x12ec6248e29155e 0x8423d80c7086a 0x245c519853714c2 0x12941ff84f70092)) (q (w 0xf67078688806f 0x29dc39581df05a9 0x19d44f689bb1c4a 0x2adc169862b0e0a) (w 0x330c417889f1056 0x3072024c397034e 0x16140c34037806e 0x24c2d781110156))) (q (q (w 0x3ac04e8bbf082e 0x2ae1ad83270646 0x2743f785830b89 0x2ac0ed87ab049e) (w 0xda41e083dd127a 0xc2428b89d90422 0xdc53287290d36 0x1c9415784f70c52)) (q (w 0x1afc519852d148a 0x24a2055c35b12e2 0x4442c185210876 0x902059c4f70bba) (w 0x2cc45480c781e6 0x8441b483dd127a 0x2ac17d82ff13b2 0x18a45228725055e)))) (q (q (q (w 0x1a6c1ad8a330a5a 0x2ae01b8a650e52 0x2e5c6e582371465 0x1a6c38982450aa6) (w 0x187c382803714ca 0x11646fa41878cea 0x29142ee8583039a 0x28cc2b5852d0126)) (q (w 0x187c01b8a650e52 0x295c0c38a570cea 0x298a055c35b0156 0x2ae4f980ab0f1e) (w 0x27cc055879914bd 0x61e08588a88157 0x19a055c0ab00cd 0x2ae0558a590042))) (q (q (w 0x22920e3c3170e49 0x1c4c5938acf09e2 0x101c22e86c485ab 0x19d4311887b1132) (w 0x223c21d80a886b7 0xd6c5938acf05d6 0x298c3cc8a5f0d36 0xdc5328a570f1e)) (q (w 0x8452c852d148a 0x2a6519853714c2 0x276408583071279 0x143421b8ce90126) (w 0x11b423b85810852 0x33c2ee85871622 0x13dc01b8a6512e2 0x8452c852d148a))))) (q (q (q (q (w 0x297c519853714c2 0x10cc1f2435b8e86 0x2b6449e8917016e 0x8452c82ef060e) (w 0x44c358848e87cb 0x8421988e910a6 0x3bc674441789ee 0x150465d85811c66)) (q (w 0x10d627b8c251bee 0x3d4478841102b1 0x32ec2318b0b09b2 0xfac21d84011afa) (w 0x148471980b906de 0x10d4216843719d2 0xabc03c8417016e 0xf944ec83550e4a))) (q (q (w 0x236446987bd1092 0x1ca41ad85831846 0x13dc01b8a650e86 0x2a43cc8a5f0c52) (w 0x8452c852d148a 0x2b6c519853714c2 0x14dc53089f30156 0x8246b640a99466)) (q (w 0x2b3c0b28e890b06 0x63a055c69b164e 0x25ca07ac5230802 0x5665678dd91a82) (w 0x208455b8acf06c9 0x59645c88b1115e 0x118411fc7ef047d 0xf34108841d114e)))) (q (q (q (w 0x37fc049435b85a6 0x10c271436598a2 0x15ac1b2804381e6 0xa8417d83510ca6) (w 0xc9c1768b4687cb 0x1a743d585530702 0x105e39284f71616 0x245c04183971db5)) (q (w 0x3cc04e81250b06 0x84452b8705082e 0x1e2c14b865314c6 0x296401b8a650e4a) (w 0x29141f289d90042 0x28cc29b8a610a5a 0x11f220bc0a912e2 0xcc412782f503ca))) (q (q (w 0x223441087f7178e 0x36840cf82c50596 0x18c403c83cd0bae 0x194c1be419f8422) (w 0x312421d819f14ae 0x12f449e80b70222 0x27409280930106 0x36418f80f301d6)) (q (w 0x299452d8971141a 0x14b452280a9006e 0x18c03c802114b2 0x206a0f2c53714c2) (w 0x299448b8083072e 0x7ba162c0a9006e 0xb2c5c687a70fca 0x11421384bd0672)))))) (q (q (q (q (q (w 0x20743fa8a5b127a 0x24a0f7c2110662 0x7bc08580af815e 0xcc440e87f5049e) (w 0x244465c8e3301ee 0x1ca443586a7058a 0x295c21b878b14c6 0xdc53283cd0e26)) (q (w 0x84431880790152 0x38e4612802114b2 0x2914585855309ee 0x7be29b8a610a5a) (w 0x312428e80b70021 0x177c0cf8d790876 0x18c0f28e3903de 0x28341f289d9082e))) (q (q (w 0xdc5328a5b12e2 0x14b452284f70152 0x14dc530802114b2 0x3cc34e419f9466) (w 0x44442680930702 0x79639284f701ee 0x10ec2c18ec105d5 0x4120f7cc491622)) (q (w 0x177406d845b0b06 0x45c22082eb1cde 0x3dc0f2884d02ea 0x245c04185d703de) (w 0xabc31e8a570ad6 0xd6c03187250f42 0x296c506832d079a 0x2a42968a4507fe)))) (q (q (q (w 0x18a401b8a650d36 0x8452c819f14be 0x36e519853714c2 0x10c67480b906c9) (w 0x36c4ec82fb06a2 0x14b45308a45033e 0x36e4b88a330a6e 0x121405583c11aa9)) (q (w 0xd4400487130226 0x3582055c2a10c3a 0xeec5c7410585a6 0x3dc08f8acf1622) (w 0x1c5c2048e411052 0x2a401b8a65079a 0x24f208bc0db05de 0x44c49e411f83e6))) (q (q (w 0x2b3c1c08a6a833f 0x7963f887ef0dda 0x45c40c8123029d 0x298c3948391119e) (w 0x36c01b8a650f16 0x14b452284f70152 0x48e519853714c2 0x2c4405b84e90071)) (q (w 0x1640418081091e 0x840548193008a 0x291427b853714c2 0x48c4ec8a330a5a) (w 0x24f42a98fba8073 0x24c0898e0f00b3 0xdc5328c471892 0x28cc2968a4509ee))))) (q (q (q (q (w 0xe4401c812313b2 0x20606d87070152 0x38cc2c3811300b1 0x25c404084530982) (w 0x2984010803714ca 0x14b452284f70a6e 0xe409189d91466 0x36c38380a90722)) (q (w 0x38c05b811e80b3 0xdc532891708ca 0x13dc01080db0152 0x14dc530852d148a) (w 0x7ca040c5831466 0x299449e85bd0336 0x160c06d80a9006e 0xbb45a882c0823f))) (q (q (w 0xf047b08a5707d6 0x37dc76c842d0866 0x2dc71c857d01b2 0x38cc2c18081023e) (w 0x4542ee8dff0286 0xe443838059001e 0x2a406d803714ca 0x29642968a4509ee)) (q (w 0x28cc29b8a610042 0xe601c812313b2 0x38dc58780ef0125 0xe43c58a6280b3) (w 0xe6519853714c2 0x4aa091c4f71ba9 0x20b44b987cf08b6 0x24f41e989751052)))) (q (q (q (w 0xe3c08b89d90226 0x299448b808301c6 0xdc2968a4501b6 0xe452f86290152) (w 0x14dc530802114b2 0x276208bc0f71466 0xe4406182dd033e 0x48c08b805914c6)) (q (w 0x2a406d803714ca 0x8452c852d148a 0x297c519853714c2 0x1f7c4ec41178072) (w 0x36c08a819b80ca 0x2a42968a4509ee 0x299401c8a5f0d36 0x29840108a59006e))) (q (q (w 0x67e08b8a330a6e 0x106c6da8e591279 0x29c5318a571042 0x36c1e680c303de) (w 0x2a401b8a650e26 0x296401c8a5f0c52 0x10ec27b8e330042 0x14dc530819f1892)) (q (w 0x29e519852d148a 0x13b43ed82c302f9 0x11447483d30ed2 0x1a6c31480a9127a) (w 0xdc532803914be 0x38cc2ee858314b2 0x67c624840109ee 0x2984010852d148a)))))))) (q (q (q (q (q (q (q (w 0x45c0968a330a6e 0x2d44152417d81b6 0x7341e086e70e4e 0x396420d8a5703de) (w 0x10b458580d902fa 0x36c5328095041e 0xe452f802114b2 0x160c0078017006e)) (q (w 0x13dc71981170bba 0x29840cf8c490876 0x28cc2968a450a6e 0x8ba04ac0a713b2) (w 0x47c52b876f1cb2 0xe4438382430102 0x3124719809514c6 0x45c2ee8583033e))) (q (q (w 0x13dc52c803914be 0x14b45308a450042 0x299406d8a330a6e 0x123a01cc0a9006e) (w 0x20601084f700b6 0x2060408111030d 0x16a01dc03b1431 0xec040405b80ae)) (q (w 0x16453140818072 0x1c4c41d8f91122e 0x24f41e9802114b2 0x2a402280f714ca) (w 0x20405c810d13b2 0xec02d88a9006e 0xe603380db0072 0x3fd41a282b50465)))) (q (q (q (w 0x8fa033c303021a 0x3072040c62b1d9a 0x1a6c1bb40958072 0x2e60fb85a8814f) (w 0x24a08bc3891e39 0x7845a7411f81d6 0x844434406f80de 0x79c2f3417d8c56)) (q (w 0x1a0461e87070d02 0x29620c3c7070736 0x87c0af417b82f6 0x3a720afc3ad177e) (w 0x24a0cfc2bb0442 0x5600a801b003e 0x6e2d180290f85 0x16e42858e390769))) (q (q (w 0x77e0ef82f6803f 0xc9a0f0c1f10991 0x1eb472841e783ea 0x88c08a86d28443) (w 0xedc0f0423f85ca 0x332c11041e185ca 0x182110c32d000a 0x15405f808f0146)) (q (w 0x70c0dd88dc811f 0x4c00c80928147 0xa1412a4013803a 0x1c444ee40198682) (w 0x1254276401d8e1a 0x23406084bf052a 0x2fe3d68da4811b 0x3060768c8f0651))))) (q (q (q (q (w 0x2d4a076c28317e9 0x1b744b541c385fa 0x9561698162849f 0x342141c3891a11) (w 0xf0c3de88210722 0xe4440640d18792 0x1ec03e8562850b 0x279c073894a80f7)) (q (w 0x7dc15980ba80fb 0x39e08580928177 0x33a417d82e503cd 0x27142f188f283cf) (w 0xa562ba87c501de 0x10dc47981bd1e65 0x125a15ac10b0ac6 0x85c05f41c18382))) (q (q (w 0x5dc07280dd024e 0x20cc3de83910512 0x28dc51c8a4113aa 0x1c8429b88b9147a) (w 0x2cc421d851f01ee 0x13dc28e877d0e06 0xf7a05fc01d000a 0x14d401b80bf0f12)) (q (w 0x27b40f68cd4817f 0xa5410e87e51226 0x1ef455b8b27078a 0x22bc16782d70782) (w 0x238451188b91162 0x1c341c8819d0e42 0x28f451b8a411272 0x1e2401183df0a6e)))) (q (q (q (w 0xcb467481130cce 0x14d401b877d017e 0x10ec28f85130e06 0x14747178fcf1662) (w 0x14d401c402389ee 0x22c40f582b48073 0x1c8416b82c9180a 0x1bfc4708a23130a)) (q (w 0x32ac4898a41034e 0xf7c29b8a3d1472 0xe43be8789089e 0x142c286801d0aa6) (w 0x11b401185b903ce 0x2cc422984011f9e 0x13dc28e8e2f0a3e 0x33742fa401d8026))) (q (q (w 0x8e15b8f2b1a4e 0x1cec2a880d51c11 0x8e2ed84f70046 0x4e205fc53713a9) (w 0x1f449284050e9e 0xdec008407d8026 0x174c2488f1909de 0x212c2ba80230a22)) (q (w 0x7427b803908e6 0x1c4439088b90f7a 0x2462011c703017e 0x2484202837503f2) (w 0x35600987111202 0x28c0dd826b128d 0xe4406c80d50046 0x22746da807d0512)))))) (q (q (q (q (q (w 0x1df442580f70bd2 0xe400e84f708e6 0x22e43de88211066 0x1c0c05f87110e42) (w 0x24a011c0390f12 0x3c40fc80611cfa 0xa42398023142e 0x7427b85130072)) (q (w 0x2eb470740238026 0x11cc674853700fb 0x7427b80391096 0x11cc00f40238046) (w 0x4c27b80291c52 0x740118039003f 0x8e29a8036803b 0x146a01bcc390289))) (q (q (w 0x1e1c01c40a381de 0x344142401d803a 0x356009881681a3 0x28e4068878913dd) (w 0x743c38cac81e3 0x102c51b41458046 0x16e42858bad08e6 0x1bfc39088b901e2)) (q (w 0x14dc4ea87111482 0x3dc27b8029003a 0x354714843b1096 0x3c600981450046) (w 0x1f627b847300f9 0x1ef421b8d5706ad 0x22e44588a350782 0x1c3439083f11446)))) (q (q (q (w 0x1f400d8a370986 0x38a400e8391033a 0x212c0868093028a 0x9b449c84f70052) (w 0x14dc52086ff01e2 0x28f200dc02301aa 0x175451b87870092 0x164c4898241146a)) (q (w 0x27bc00d844f0b72 0x14dc5028a410f12 0x354078810d0126 0x8c42580291c52) (w 0x6e00984f7003a 0x6e00d85a30071 0x304a00ecff50e81 0x66449940238722))) (q (q (w 0x18202fc05f121a 0x7b402640618ade 0x3c61f483e280fb 0x19a43328d910ccd) (w 0x327405686c8828b 0x13c70d4177947a 0x1c4438183cd101a 0x81a069c82101a6)) (q (w 0x160c243419985e2 0x7ae3c58ce683cf 0x27520f6c77b0309 0xf041e68727054a) (w 0x28dc51a81ef039a 0x444290843b0a66 0x842df843311d2 0x81e3af858309ee))))) (q (q (q (q (w 0x1f7c49c84c100c1 0x28dc4ea869b01be 0xabc39282c10a66 0x13dc01082070872) (w 0x383c02c859903da 0x7ac27b85871bee 0x186009855319ce 0x7ae53f86291485)) (q (w 0x106407d86d51b35 0x81e071838f05de 0x28fa10ecd5913c9 0x1b5c18c42958c7e) (w 0x48a152c38f0552 0x2c2c7078689025a 0x339c15ac02109ee 0x1262030c55300c2))) (q (q (w 0xadc2f942bb81f6 0xb046748348858b 0x383c0c2824b0597 0x50c009858709ee) (w 0xbc627b8b0b05b2 0x1c1c1c884190745 0xe8a181c5bf008a 0x36418182f11f62)) (q (w 0xffc2df89b91616 0x48a178c0130b0e 0x242c67482cb0446 0x240409a8419124e) (w 0x4d601083ff00be 0x249c79582431231 0x4d42db85b50b5e 0x84178891b1242)))) (q (q (q (w 0x160c27b8e0f1bee 0xe4458580d90b0e 0x154c2ad80130e0e 0xb423c4135972a) (w 0x2dc414483c3059e 0x1ef448f840d1b7a 0x1c1c1c888331042 0x1c6c15d402d85de)) (q (w 0x18409a42bb85de 0x3f4206413599ce 0x24c415805b0286 0xa2407481b3162a) (w 0xb04493809713d2 0x383c392878101b2 0xe4414b84f71616 0x156c67381350aa6))) (q (q (w 0x6cc18c824a81d3 0xa5c39282c101b2 0x92e46788d081fb 0x3f458542cb8a7e) (w 0x154c07487070722 0xd12074c13519ce 0x4c73a82710602 0x1840748b9481fb)) (q (w 0x78c7a58a1280c3 0x16cc7958a3501d3 0x14cc51b8a4308f6 0x10b401083911f62) (w 0x37dc58580d90746 0x1d8209ac0130b0e 0x175c0da818711a2 0x290c51a87290c4a))))))) (q (q (q (q (q (q (w 0x3cac2998a05146e 0x160c2db85b50b5e 0x841c885871bee 0x155467381350026) (w 0x4d62a980610ab2 0x180a0c3c5b51cc9 0x7320dacce70042 0x10ec3eb8b510dce)) (q (w 0xc5c39282351bfe 0xe8a178c02107fe 0x10b42c182f1030e 0x1664178c2d312de) (w 0x161c6fb8b0b05b2 0x4c2a98b9503da 0xc062a982b483db 0x4d40308d9503da))) (q (q (w 0x2dfa030c1b519ce 0x22c03041b58422 0x2962030c13519ce 0x1a6c5a2408b9812) (w 0x295c52f818705a6 0x1e3453285830f1a 0x22c2c38df70ef6 0x207a09ac0130042)) (q (w 0x1a6c03c82d303ca 0x29945198a5f0e26 0x1dec3c685831b6e 0x13dc2c38df71c1e) (w 0x8404586250bbe 0x276209ac1350026 0x297c1608ef70576 0x11449e8a6514b6)))) (q (q (q (w 0xabc0c3878d0e4a 0x33a40cd40458b06 0x1a6c0ea896303de 0x3bf45328a5b14be) (w 0xb643bd80450f1a 0x161c6fb8b0b1c1e 0x4c010808b09ee 0xf3c421878b026a)) (q (w 0x52c03085530e86 0x7cc0c3893c808b 0x160c383839114ae 0x4d60f9828e8117) (w 0x29920cdc7970115 0x66c3cb81d58f02 0x3a43cb8a588337 0x2c2c21680d90336))) (q (q (w 0xe4401085871bee 0x1ca416540e98026 0x1e5c1608a6513b2 0x161c39287810b06) (w 0x4c14b839109ee 0x32453240e981d2 0x2994121808a8337 0x8452c8a5f0192)) (q (w 0x22e2c185250722 0x160c38383910269 0x7960f98946826b 0x79412181f31281) (w 0x160c3838391026a 0x220c3de8050826b 0x25340208675033a 0x29cc5468a2d1486))))) (q (q (q (q (w 0x4d453f8a9503d6 0x166c2d185a51e56 0x10b406c808b0b42 0x144c2c38df71616) (w 0x3a400985250042 0x1842a980450a4a 0x2acc77981588083 0x5c0334045879a)) (q (w 0x359c20440178042 0x1384273801480cf 0x22ac1e989308117 0x24c2074c2d31f6a) (w 0xc0209ac2c105ba 0x123416340418082 0x21c1e981fd00ce 0xe445128a851292))) (q (q (w 0x3bdc72041e58e52 0x160c17783cd0e2e 0x38bc4f2808701ee 0x1d044218ba31722) (w 0x1e441e780931522 0x2a143a18e85161e 0x10453084f70296 0x13f404941eb80c2)) (q (w 0x90e16c850a83db 0xabe54c80290f0e 0x160c21d89b114dd 0x35646ff8949074e) (w 0x3a1427b826d19d2 0xb1e54880d51532 0x21c60c856f08fd 0x1b7c47d8e510326)))) (q (q (q (w 0x279402283cd1052 0x7ac31f8a7b058e 0x2a640488a911086 0x3a145878791079e) (w 0x2a142a9874301aa 0x1845308a3f0296 0x3fc44db40918082 0x79433584e509be)) (q (w 0x29840a585fb0e26 0x1040488a9700c2 0x1b844118b8e83d7 0x252404381e507a6) (w 0x1c1c1c8855304da 0x1840208a6109ee 0x16947078fe28597 0xb2c4f2871703ca))) (q (q (w 0x52c2a981eb14f6 0x2a5c0308a6109ee 0x79600980410122 0x1e7a0f5c4330fc1) (w 0x2441ff875f03ca 0x154c27b82af0082 0x246020806114c2 0x79654b87070321)) (q (w 0xf4c0f986d51f55 0x168c2d28a991292 0x38c023838f0b06 0x9b44f242af9246) (w 0x1845308f2d0597 0xc0602080911246 0x147c41680f70265 0xe3c180894912ea)))))) (q (q (q (q (q (w 0x298415780e3008e 0x24449184f700c2 0x1e1c54c41338082 0x2e3c662846a8607) (w 0x25240f283d30b2a 0x4cc180807100da 0x15743c38a3f1532 0x1e4454b87070aae)) (q (w 0x11c1c78a25150a 0x2984048892301c6 0x1a2a0f2c04100c2 0x252410389e519de) (w 0xf601e850a840f 0x279453d869b0549 0x11c345826d16c6 0x11c103892301c6))) (q (q (w 0x298404882af1246 0x1040f28a9100c2 0x2e3c17987a883cb 0x16541e98a3f10a2) (w 0x4cc18081911292 0x2a5c38385570aba 0xe3c5128a8503ca 0x24449180e3008e)) (q (w 0x212a099c0410ebe 0x4cc54c84f7007a 0x2440308a610aa6 0x1aac4f940418082) (w 0x104048c79900c3 0x1043c780608267 0x1c4c34d831480c3 0x2c5459381788323)))) (q (q (q (w 0x81e3af87a083cb 0xa96520833313a9 0x276a179c1870a66 0x2daa180c9e70292) (w 0x2b434d8533193a 0x17b404685990c06 0x39e4208840f0826 0xfac5d583170782)) (q (w 0x841aa8ce90e4a 0x37dc2c385831c1e 0x154c58582d900b6 0x92046c01309ee) (w 0x29e453689e30e0e 0x2cc49f40259526 0xbbc06f8b5114e2 0x692056c69b0602))) (q (q (w 0x29f453389dd05de 0x2341798025015a 0x10b42c385830042 0x2c2c16c80d91bee) (w 0x81c0098553056a 0x104054813300c2 0x27541498a34804b 0x180c2998a411472)) (q (w 0x732046c0210b32 0x149452f8a570e52 0x312421d808d14b2 0x10e447480f10222) (w 0xb6401282db120e 0x2c2c70782b50b06 0x154c27b85871bee 0x184103875f0042))))) (q (q (q (q (w 0x14a012c0130266 0x8e435540619a3a 0xad2046c0250082 0x29943bf85250192) (w 0x154c012808d13e6 0x339c53040258082 0xb6428d8092811b 0x2c540a883108153)) (q (w 0x3ec1ee881919b2 0x38c17787171cb6 0x96012808c815b 0x8241128ecd14f5) (w 0x33fc0fc80928193 0x6e41af40f189ee 0x306c1838ae08267 0x148c4f28d2d14f6))) (q (q (w 0xf46ac812d132e 0x16fc2a98e0f0a16 0x27fc3ca8a9709ee 0x4b600980250082) (w 0x6962cd85a1045d 0x2b3c0648aab15b1 0x27b446588bf0f7a 0x279416f81a514de)) (q (w 0x16944a48195015a 0x1ca438385530b06 0x27fc3ca8a97073a 0x117c09540ad8082) (w 0x2b409641b98bca 0x142a056c0251246 0x7e40d28b110d12 0x28fc05682951d9e)))) (q (q (q (w 0x2a44012855309ee 0x81e71782d8815b 0x97a117c4f70a16 0x1ef455b886f1026) (w 0x219c36288a31136 0x19d4694855f0d42 0x11cc09c8fe28473 0x14ec29e8df514f6)) (q (w 0x3e3a12fc01309ee 0x3f8c6868ce51ad2 0x97c11c84811d06 0x16fc13689e5025e) (w 0x52c3948a25150a 0x7142a985d3099e 0x27fc3ca8a970cea 0x4be0098a910082))) (q (q (w 0x8e627b8e0f1ab1 0x7212fc553045d 0x10ec0e68a7b044a 0x279416f8c4b0a42) (w 0x4e44a48a6f0556 0x16842cd85a5034a 0x154c27b825f0b06 0x1e5454b8a910e52)) (q (w 0x95a00ec04113fe 0x1854224809313d6 0x8941a983731fea 0x7405642578bb6) (w 0x4b200ec0251532 0x2b60128553034a 0x72096c2b704ad 0x9402089ff0f12))))))))) (q (q (q (q (q (q (q (q (w 0xe743f98a6e803b 0x2a4400e8923015a 0x1044ff8795152e 0x28c6ac40ad804a) (w 0x16543e4425789ee 0x2a6412f80ac8527 0x97e0128553034a 0x20640778e5b0439)) (q (w 0x4bc13c850b1292 0x2a5c548855309ee 0x4be02089ff0f2a 0x154c27b86d90485) (w 0x1e5454b82ab13ca 0x252453d804113fe 0x4bc2c185a50292 0x2b412f8a6f199e))) (q (q (w 0x27fc3ca8a971532 0x7454880250082 0x9402089ff0f12 0x9402089ff0f3a) (w 0x2b6012879b003b 0x4be01284a10039 0x87600985530b0d 0x31fc1df881300c1)) (q (w 0x27d430f8675039a 0x273c60782c1120e 0x234c1838ab71112 0x1694447893311a2) (w 0x4bc394821d0b06 0x27dc4fe87130d36 0x1040568a0313f2 0x9400e87830042)))) (q (q (q (w 0x4be009858680c3 0x160c0d2814913e9 0x27dc3c18a030b0e 0x27f425080130042) (w 0x740208061015a 0x743cb8553004a 0x39bc298401d804a 0xab407e40258e36)) (q (w 0xb7c0998113053a 0x1c1c5a08d648083 0x15f42b6801480c3 0xe241cd87fc815b) (w 0x53c07f822081fb 0x35fa099c717079a 0x308a110c3910e0e 0x29ec0ca8abb02e2))) (q (q (w 0xb7c136812d1292 0x22fc4f287dd159e 0x1ca43a580611196 0x2a44383801d1532) (w 0x1e5454b839d01c6 0x2344918789011a 0x1bac0b681b882e3 0x38c3838ad90dc2)) (q (w 0x232c3ee87bd0faa 0x231443f88bf159e 0x28fc0ca839d0e9a 0x35944f2826d1292) (w 0x1d3446580e30f7a 0x2a5c1ce8a910cea 0x6e600e808d0f2a 0x6e412fc7891531))))) (q (q (q (q (w 0x28fc0b88a6f1d9e 0x8ba0b8c08d1246 0x12c10d41b9834a 0xb6456583371b96) (w 0x142c3f68c39099e 0x3844a480fd1832 0x1c5c72d80611122 0x1c1c5128a8505de)) (q (w 0x28fc767872909ee 0x1ef441088bf0cea 0x6e45378b971196 0x74548808d0aea) (w 0x3fd43a08a7a8097 0x166c064888f0272 0xb7c11c85830b42 0x13dc5488795152e))) (q (q (w 0x3c62064cacf0aea 0x36460c85111d06 0x279472d804b1292 0x232c45f88210192) (w 0x6e45378ecf172e 0x2a443ca8a97003a 0x2342ba81c5147e 0x27fc046825f02e2)) (q (w 0x1b840b6812a8097 0x1ef44a48311032a 0x1eec46888cb04da 0x11c43a589e50fa6) (w 0x741ce80611192 0x3263948707011a 0x29bc0f186750341 0x32449185750372)))) (q (q (q (w 0x2343ca8a97003a 0x395449140c99522 0x1e406480d901c6 0x13dc51f8a910c86) (w 0x12c046825f011a 0x4c138404b93fe 0x3860098bbe8193 0x13ea07ec01307dd)) (q (w 0x4c2bb41398026 0x5c6009899682db 0x34b20d0c0130b71 0x4c32641b98026) (w 0x8be0098bbc8437 0x27211cc0131fc5 0x4c0db409d8026 0x1fe009807e836f))) (q (q (w 0x145a138c01306fd 0x4c21442798026 0xab60098364852b 0x4c200cc0130031) (w 0x4c0af41318026 0x27fc3ce804a8027 0x35454c404b811a 0x3a1434483a682bf)) (q (w 0x4da179c08d0396 0x214001807110ee 0x1f9c0158b43018a 0x20043fe87c10fb2) (w 0x309c20482c906d6 0x20ac0a981550356 0x11c44c287d30f76 0xbcc54b87071192)))))) (q (q (q (q (q (w 0x28fc542801d0bbe 0xe3c07180471522 0x147a015c04b1246 0x13dc74286af055e) (w 0x21da038c04b011a 0x9b477c894900da 0xb240a989e50f7a 0x1eec0308d8f1196)) (q (w 0x31470e8b990fa6 0x1c454b86751192 0xe3c0158a6f0e12 0x74491804701c6) (w 0x12c0468a25150a 0x81a015ca91147e 0x15e427b81cb034a 0x1c6015806d811a))) (q (q (w 0x2a7c39381e71c4d 0x72c06c831901f6 0x21602583d3011a 0x27943a082c714f5) (w 0x19ac4a48087010a 0x2c3c16c8db71e32 0x13dc0e58e851d02 0x12c5378709011a)) (q (w 0x57c038802b010b 0x31340304071811a 0x36416c89e50052 0x740d2850b04ae) (w 0x15d427b804b0722 0xa412140c5811a 0x1c427b85750f3e 0x12c1ff808d0056)))) (q (q (q (w 0x1c63c8808c8057 0x9b44a441378056 0x3cb47dd89e502a7 0xe3c023808d003a) (w 0x556383804b1246 0x4dc54b808d0606 0x1ca403041378056 0x356406c8a9913ca)) (q (w 0x28c0d2850b0f0e 0x23400e84f70aea 0x1e4454b804b0722 0x28e09b802b011a) (w 0xa240a7811d0441 0x25d44a4826d13ca 0x232c41988210f7a 0x743c38a99170e))) (q (q (w 0x4de0258391011a 0x29bc3848071152e 0x2792015c02b0146 0x356453d8a9102fa) (w 0x1a2415781710f22 0x3540e58e851532 0x1c604684f70096 0x1fe40aa83031521)) (q (w 0x38c1c78071152e 0x23400e8923008e 0x1b4038c02b0096 0x3540428a9880db) (w 0x1e44038808d00da 0x314537406d811a 0xac0258a911c1a 0x4dc0368a9700e2))))) (q (q (q (q (w 0xae0368a970e0e 0x38cc72c820f075d 0x20a4349404b89ee 0x3a9a022c38f008a) (w 0xe441e98b8715c6 0xfa408983ea80db 0x3dac65d80ce80e3 0x4440254085856a)) (q (w 0x18d453340a380b2 0x3bc12040c58c52 0x37dc2be846481df 0x128c7958015026f) (w 0x8423d84f71892 0x244c02289ee82ab 0x28dc48380a305b6 0x57e51e802b0042))) (q (q (w 0x16451a811103dd 0x11449c891302be 0x28dc34d80df079a 0x1e3c4f78a3d0042) (w 0xf041f540458056 0x24e20afc02103de 0x454089839f12fe 0xb044838a3502be)) (q (w 0x1e3c4f78021146e 0x3dc41d891282bf 0x187c51a804b0146 0x37c1e680451272) (w 0x27bc0d9815f13aa 0x28dc389869b0f1e 0x14cc0158a3d0042 0x241c16d87a0808b)))) (q (q (q (w 0x114520835d146a 0x16fc00e85131486 0x8451b8a39140a 0x1162998a3d0056) (w 0x1d2c06784a71f65 0x232c6cb83c91c3a 0x1c6c01682bb1c82 0xb0407b89d505de)) (q (w 0x28e4502890702aa 0x1c1c3af8021146e 0x1e144f783910366 0x10c4240858082bf) (w 0xb041f1883d05b2 0x27541e082c91006 0x36448f840d022e 0x143441987bd005a))) (q (q (w 0x10b40f488cb1bee 0x2bec04d81410e9a 0xe444c2815f146a 0x13dc3c289ef0366) (w 0x28dc51c8a050b7e 0x1c1c51e802108f6 0x74022877b1482 0x38a2016c5330056)) (q (w 0x20742da888b18b2 0x3dc15a81a9041e 0x37c49c804b0146 0x1c4c34d802d1756) (w 0x28f40158021146e 0x44c02540458a66 0x27bc169896f1272 0x28dc02289d50f1e))))))) (q (q (q (q (q (q (w 0x14cc0168a3d0042 0xbc428440458056 0x1642bf829501b2 0x27bc45089131c6e) (w 0x13dc0228a350f1e 0xac0168021146e 0x290a022c533147a 0x14cc01580450ef6)) (q (w 0x42c12088b4808b 0x2cc489812305b2 0xcb417782a50f6a 0x290451e8021146e) (w 0x100420881c080b3 0x31241f58e3306de 0x3bc67440a389ee 0x235444f81770146))) (q (q (w 0x24e4042858b111e 0x2eac2df835500e2 0x28dc51e869b1482 0x290c02c89d50042) (w 0xe4469f8b8680b3 0x27ba038c7070366 0xd7451a807100b2 0x28e450285131486)) (q (w 0x290451e8021146e 0x2752038c78500b3 0x33a461586dd066e 0x904141874b0616) (w 0x3945598ab7165e 0x20a441580d901ba 0xe444c28cc30ff2 0x3dc03889ef0366)))) (q (q (q (w 0x28dc51c8a0502aa 0x29043838a3d0042 0x1e144f7407180b2 0x28f40388a351c1a) (w 0xb402280591482 0xb6015801d0a66 0x116015878d0129 0x3640304059805a)) (q (w 0xcec2ba82410046 0x24cc2d2836d025e 0xfb45018729060e 0x474754407189ee) (w 0x8841e68061119e 0xe4417787290e2e 0x10f47d98e1c810b 0x206444388cb1b7a))) (q (q (w 0x18423887bd0dc6 0x1c6c1c882ef0512 0x38c6038b0a8147 0x21453f80a301b2) (w 0x1c627b802100e2 0x100401d815d0481 0x11d418785d10b9e 0x20cc0978e290bba)) (q (w 0x4d446585a5060a 0x273c39483910e96 0x1403889dd13d2 0x241c16d82c10f42) (w 0x372a01dc7070042 0x19d45cb80df846e 0x299452b871b0d36 0x37a077c0c514b2))))) (q (q (q (q (w 0x19d45cb869b0e26 0x27d450189f701bf 0x2d6404d410b818a 0x21453f8a730146) (w 0x14077879b0216 0x13dc3838021065a 0x299406f8a568147 0x84062879b14b2)) (q (w 0x9b40fe894081df 0x29fc53389dd0cea 0x9b449f411d94b2 0x10ec5fb8fdf026b) (w 0x2b3c44785831c52 0x5065c382dd117e 0x6743de80d900a1 0x10b44a688cb0a1a))) (q (q (w 0x19d404d826d1c3a 0x5045168a7313d2 0x42c1c8811d0f42 0x314051866701de) (w 0x1c1c01085130076 0x251a01dc4f70a4a 0x232c136883312ea 0xe440428b8713c6)) (q (w 0x297c54a879b13fa 0x13dc29287070076 0x1463c180948077 0x7401680590076) (w 0xb04483403b8056 0x30c51a89d500b3 0x29044f7870704d2 0x28e4289878d0f36)))) (q (q (q (w 0x290c51e8021146e 0x7401d8a330f06 0x27201dc02d0056 0x26e7428573034a) (w 0x28e27b80951942 0x16840d285710029 0x3be3cd802a818b 0x1c454a808513f9)) (q (w 0x74196800501de 0x832038c02b09ee 0x242c4ee871301c6 0x3be00289e313d2) (w 0x27dc53f806d1281 0x1ef40bc406d8e0e 0x221c46581dd083e 0x1ca4238874b1686))) (q (q (w 0x69c3fc411d8e0e 0x1b408e89271406 0x69c7dd411d8046 0x2a5449089fd128e) (w 0x8c12080d9023a 0x3bc3cd826d19d2 0x15d421d80710cce 0x3140978b111c52)) (q (w 0x149438380950e62 0xb400e85130146 0xec01580211756 0xe440a08a728047) (w 0x1c1c036810b1c1a 0xe440ce8fba80db 0x1b454a89fd128e 0x8d4383832d04da)))))) (q (q (q (q (q (w 0x2543c6879b0a4a 0x7401183170e4a 0xac010803b005a 0x1d4677807e8047) (w 0x6743b48b350b06 0x2754136893907a6 0x1e6c4f7817d05a6 0x28f4521869b1466)) (q (w 0xb40118021146e 0x252011c02b0076 0xac0118783005a 0xa144658b868047) (w 0xb61e687170722 0x223a01dc0ff088d 0x147c21d8583159a 0x1b634d87130a42))) (q (q (w 0xaa038c79713e5 0x1aac03fc0230f32 0x8c015807f00e2 0x332400884a280e3) (w 0x8423d84f71af2 0x290404289d48023 0x2144ec407f9486 0x14cc042ca650a4a)) (q (w 0x1c943c582c100fe 0x28e329879709ee 0x61c43c86b10029 0x31240918e591c66) (w 0x2d3408983c11622 0x3ec438383911272 0x6cc2998a431482 0x8d43c584f70042)))) (q (q (q (w 0xffc05186530e4a 0x2dc0c3813681df 0x24f40898b111892 0x1d2c465883312ea) (w 0x149439487070722 0x1e2c11a80ef14ca 0xffc01084f70e4a 0x28e05186530f2e)) (q (w 0x1e2c160853300fd 0x1fe14b84f70e4a 0x1e2c3cb82c10109 0x1fc14b84f70e4a) (w 0xac3c5802280ff 0x1fc403587ac810b 0x2cbc07280dd12c6 0xe443948b43169a))) (q (q (w 0x78c38486251316 0x28e451b8a351482 0x840428533140a 0xac011807f0146) (w 0x61403881b3003a 0x2774136894080d7 0x1e5c4ec408594b2 0x3be09a8a56816f)) (q (w 0x13421780771855 0x175c5ff866f027e 0x18c405b80ef03c6 0x1ef443f8975010a) (w 0x231433388330fee 0xe445c3802d1196 0x1e402285250e0e 0xac010801d0a26))))) (q (q (q (q (w 0x1fc05182270046 0x1c400e802b0046 0x1e5c532401d80d6 0x1ac0158023003a) (w 0x7601580230f02 0x185413086b704e1 0x176c15b82251d26 0x2b643db8d028047)) (q (w 0x74347402b873a 0x110c2c881cc805b 0x176c16240458e52 0x2e1c7e08748809b) (w 0x1e544ff406b8e52 0xa7434a4071952e 0x211a03bc25d0be6 0x28e04a807f803a))) (q (q (w 0x744f8879b0059 0xb425080a2816f 0x3fe3cd8f0281df 0x2de05180b7005a) (w 0x30c085c78314a9 0x29244eb85250227 0xb4010801d0ee6 0x1e0c521411d8b7e)) (q (w 0x2754061c0c30247 0x4740778f530a5a 0x2dc051802d0042 0x4d615f8a4e823b) (w 0x3dca08ec01d023a 0x155c2ae843d0532 0x91c0e981d90f4a 0xe3c06f85d71186)))) (q (q (q (w 0x4de38987070c52 0x20a4415867d03c9 0x1c1c1698cc304a2 0x4fc02c8a46827f) (w 0x292c504838f026e 0x7401680211492 0x1dcc51885250216 0x38c2df802d003a)) (q (w 0x12840164137834e 0x5062968136827f 0x7643d282911fbd 0x45c02c8a351186) (w 0xcb4071838f014e 0x28dc51c8a050e0e 0x50409b81230042 0xff466040a7805a))) (q (q (w 0x2f7456c811717c6 0x20a44158b27162a 0x330c03785570aba 0x29c5d582d31102) (w 0x281451c8a370e32 0x4dc09f87070282 0x38c1c7802d0042 0x7408e8135034e)) (q (w 0x8a2037c0b70146 0x19ec5938acf1716 0x330c5cc88290cfa 0xf441e3872905a6) (w 0x7415e40a79f6a 0x1dcc529406f80de 0x47478b852d023b 0x4fe0878092826f)))))))) (q (q (q (q (q (w 0x8400e81131491 0x44e07780a3005a 0x44c29680c3146d 0x2dc01680a30042) (w 0xf1c02940c381de 0x3f7c0e988c307a2 0x291c52a81138f4a 0x29244eb80590f06)) (q (w 0xb4010801d1496 0x847a941418722 0x28d40898a4282ab 0x28e44ea80590f06) (w 0x5040aa852d0722 0xb405180ef0186 0x1e6c4f84113816e 0x576358834a8283))) (q (q (w 0x20400a8f2b0412 0x572040c5830b3e 0x4f405884ef1e56 0x62c0c784b90ba6) (w 0x6ec05a8e1f0102 0xb747da893b0782 0x28c403c82d30722 0x15d47068a47138a)) (q (w 0x291c4e280930216 0x15d400e8a4913ae 0x84051806f0142 0x2dc70680c3005a) (w 0xb2058c11301de 0x2df2085c0b102aa 0x204045801500d2 0x387c04f84b90312)))) (q (q (q (w 0x560dd8575021e 0x29c414851504dd 0x5447681af04d6 0xb747da89390782) (w 0x28e416983910e52 0x48c7068a35140a 0x275451a89c50126 0x3834058810b0a5a)) (q (w 0x15d407780c3016e 0x2eac051806f0142 0x5601680210226 0x5600a801d0269) (w 0x2912037c1090125 0x5403f80818f2e 0x3c8a00ec01d005a 0x7400a802d0f2e))) (q (q (w 0xe44394824a802b 0x251401b401d9c8e 0xcb400280150ffa 0xde0278944805b) (w 0x4b2027c27704fd 0x34a011c02305be 0x208400a814f01f2 0x343c2558ae680ff)) (q (w 0x1d640a383e11dc6 0xcf408b867b0aae 0x1c2c38180e3031a 0xc32051c729002a) (w 0x29e00a8f07047a 0x14e2ff80530c01 0x29a058c21f0685 0xf82027c69b009e))))) (q (q (q (w 0x45c63981ff053e 0xc42053c0150e06 0x2de00a870310ea 0x13dc7428b0f0e81) (w 0x34e67f80928187 0x3fd427b85751089 0x3e629b801481df 0x15d427b8e170471)) (q (w 0x8bc1d3410b8b4a 0x14a087ce811d0a 0x1c3437386eb054e 0x2d8c07841138d36) (w 0x6c52940f18b4a 0x1e741f641179536 0x204c7e082828247 0x2532096c0150e06))) (w 0x299209ac93b0036 0x34209eca450036 0x34600a87030e22 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1491011),(4,100609676443681),(6,1769950938648330244),(8,77078208505920241999790228),(9,869298644212678696),(10,983093),(11,9187446923794593243177),(12,472950223541218124266982146088),(13,17114521721),(14,63473291565764388728528949),(15,77077876478043214352932916),(16,2040039),(17,76775645023141754136092712),(18,32702359277124525600797663009032324197346728927276),(20,1148541614467727495),(21,38388006967745190472073245),(22,421967749321857242071613557776188390293508),(23,16913473660),(25,128450877253388956818538501),(26,10604191774),(27,3456780220052176224606156717081309568133562407),(28,15034146937),(29,98530627489893313900109847),(30,990907377212645429),(31,10604216350),(32,7932969247039175237672),(33,1121514516997251124),(34,38388006967746293205229647),(35,1116978477548445729),(36,309519165776233361033744687133),(37,9335133491116113125526),(38,1062976521021718568),(39,7464689343595578715618050641862676),(40,17114800224),(41,3991994022093203360272890240148300787284803624),(42,7674638256168252833927),(44,136904567087144),(45,14429528199),(46,86871888109601),(47,864778000343506977),(48,37783433282875301598502932),(49,136901613223976),(51,314473646569839811512922243104),(53,517250301749847984589461162467229849583644),(54,4361238044941013272419515744706658),(55,824246153117745284),(56,1117016410968490048),(57,136902150586440),(58,138555177050236),(59,343044507402265591544284910129212891922472),(61,1080944184649654312),(62,6247705149970195509010254652399620),(63,8782597827190121262928602880876548),(64,1121528812728483926),(65,123155771826209),(66,8486470603907814309918),(67,1116979577060073505),(68,7674624745369370665000),(69,123709689569425),(70,16644833400),(71,4868318109604165922084120947654791),(72,136905372729408),(73,9798992004),(74,1835104),(75,17047003262),(76,172883881487317051625025712916627483803678),(77,1139536614907371669),(78,122060220309636),(80,15100780691),(81,157164166899813705862450845675527224868688263759637063850564763677),(83,19084584039674593738643556593301972979410235882771879041417236),(84,72543998776573635515793542),(85,41376582540004405519032963642356564016),(86,14832746653),(87,968387730009636996),(88,7010591510958326538280),(89,4361111770523534340076616561385513),(90,824246153117728854),(91,114859316620748507757060116),(92,8449437548705657290792),(93,72846230033291969760231464),(94,2535581007851997329148947311476765),(95,12214804534),(96,66497856856305024539598900),(97,76473413568235899295555741),(98,1031448024693031127),(99,125908510875700),(100,12483674284),(101,4612235516959246426141),(102,127008962437172),(103,136904097587406),(104,130870832136719333870444585),(105,69823657405502941157277828),(106,140204712927447),(107,968361341596360756),(109,15033172020),(111,2576175539736601690325922993635401),(112,106115557081140),(115,968361341193601156),(116,3691789775305025165071558646399017),(117,10000425012),(118,62870525936592130573213838),(119,594281042625068485042953830557),(120,8523427210077968523304),(121,10000310324),(122,69521425950588288814538902),(124,598069),(126,140200551833772),(127,136904297865280),(129,1396163717401862163),(130,279805581116707001826910928918),(133,1040455223410417821),(135,1139536614907371703),(137,2341921085449246437984643217344912472208596384052312113192),(139,1134976383652405334),(142,136903559970902),(143,81922609938484),(144,5050914267210340127817505995825190),(145,132506251477056),(146,10537312308),(148,7727890247903576009709022910128169),(150,63140865363456266290670448475032166428),(151,14899970263),(152,631411988735849494144059744308),(153,53175407692844692977876917000006270980),(154,711638018477965342),(155,136904231796860),(156,139100905914420),(157,279805581411868421654376161312),(158,1008875593884500054),(159,824246153117843588),(160,1121520016635379776),(161,118211594215559),(162,1720444883825246273),(164,38388006967746293205286953),(166,1753209),(169,9150598488685877854238),(171,14020088513049668362285),(172,1022603457747123634779745738814),(173,136904566013992),(176,108203214796074095909134377),(177,1441187618577842207),(178,62642445476904501538289544504690532374),(182,828760199649271860),(183,1835129),(185,38387896246749454301323311),(186,13245334262553636167702),(189,1035951067718557792),(191,38388007003782237519675484),(192,8053940326),(193,136902150455368),(194,17046683745),(195,1031446924644360351),(198,38388007003777839204311069),(200,314473646385435442613838282814),(203,38387859353240412939870237),(204,35061247124809444355211284),(205,67707778705505348010049632),(207,1085494518957334568),(208,109411407282228),(209,38388007003782237519675452),(210,1031448024693047511),(214,37783396254276416444817437),(216,631416521322206814367086944308),(218,93696436957034982704324649),(219,631415917375805841116434145332),(220,8191322755906690662532),(225,1017933926738911284),(227,9187559539077065146409),(228,105784551419035302683590686),(229,139103322169492),(231,224307217989731),(232,1121502421094473780),(233,38388006967746293205024828),(234,1121528813399818336),(235,115465624213968196416708655),(236,38388006967746293205008432),(239,51509978423472536965222422688752123908),(240,1139511322648936488),(245,8449622213886727463047),(246,1013430327111204996),(247,64985297399527713002004542),(248,95118829191208),(249,314471832295536066892524675092),(250,90718635196456),(251,125905154768936),(252,127008962027560),(253,9150598493086072537208),(254,4686036004053637832735),(255,940927521831035346569444827156),(256,125905155432500),(257,1121502422301745206),(258,1026915284114505769),(265,7646782895130054720405976321114141),(268,262460819745340580137078677510),(269,990907380098187316),(270,14899929181),(271,100617059360808),(273,100616522227752),(275,136905371680840),(277,136902150586465),(278,14094708658023879335967),(280,18112881625602677411431079099828224049),(281,1035923583015108649),(284,1040453574142976132),(285,8620598554945877501520764572459049),(287,968374534258720808),(290,120958628175924),(291,108505778346419773397311553),(292,2576123542324171682469133957726216),(294,139654957310078),(295,37783322710517592034361373),(297,6789149506832339181608),(298,11806425149669825126431),(300,1116998273120780329),(301,38388006967746293205073982),(303,1117016415599050872),(305,8620910540316525224013882622099503),(306,1085494519158989007),(307,2576145825548512433942821435940895),(310,123709488029855),(313,14093884491595489222703),(314,93091568025197764837515309),(316,72543998754043544495751220),(323,38388006967746293205024816),(325,17046683735),(327,8412728730129971986462),(329,21103644603739337658778825546034151455),(331,136905372803112),(333,11437553318590417354774),(336,136904768413748),(340,38387896273750158593155101),(341,4686035996356385349663),(342,7932928714643803881604),(344,792358399828260159625506553904),(345,132506789388328),(347,128108608659496),(348,14765711429),(351,16107044951),(357,9150598488684267241526),(362,68625756314934713543938613200231874610),(364,131951932645510),(366,38388006967746290789089311),(367,106115288719400),(368,106115287646248),(369,132503030603816),(370,101717106917416),(371,1117024664621465641),(372,38387564200851425974476841),(373,13208440776058035019846),(379,6287839163020111044943508718927876),(380,14646976032994075500562),(381,12282388532),(382,12550823988),(383,12013690932),(385,1117025213839556728),(386,122060220391571),(388,1031425481684066356),(390,1387141674136010772),(395,1080992019110461481),(396,314471831225602389870454767636),(397,98417364869172),(398,63473212974265539158703144723340951583),(400,1416251145350903081435342660979653779625672743),(401,846777896962129972),(402,846777896961998900),(403,828760198978109492),(404,846774597487591476),(405,846777896022474804),(408,1396149973036613654),(412,37783285587324972227100694),(413,7932964730244871258176),(414,309521584181342487390324170781),(415,34894767858756870447681648983888226573354873077804),(422,106115288719412),(423,8560320698773867495464),(424,136901614297140),(428,8892362092100639424552),(430,172884213875445638384442215364310881337410),(432,136904767340584),(433,4686035974915774210077),(435,2576175541247758991868556340953154),(436,314473646274736963220564008998),(440,37783101291044113199169596),(444,76472897032376939128995893),(446,1085495068914720932),(449,11363716802699946532884),(453,17047486590),(460,17046683769),(464,262462633392378466706752110620),(466,10537312390),(468,631419243840446822990715346996),(469,106115556941876),(472,2535603293493525574025291447631910),(473,123709152272436),(476,139100905775156),(490,144295676237479092629783422816950273032236),(492,172884214037729677036866542886198855614495),(496,262462633466165444101101944862),(499,8523265057949247488175),(502,12885737536),(505,37783396506509884636176425),(507,828752501322260532),(509,1842008532686258180),(515,13134644792563942072388),(522,20771581045703949374912865425217019933),(527,13208440776058102145091),(528,4686036011203080773682),(529,1121500773101920308),(530,846777896961876020),(533,7464808182514804135206361469042733),(540,125358017388676),(542,108203214796074095909396553),(547,12027664488512367419398),(550,13909417049207180025878),(551,123709487816756),(552,3137893),(555,1148554809210306624),(563,1135039063399170237),(564,13208413752811003355174),(567,285857938220870061722431707456769164950692345787301932),(569,1040455223410835663),(573,140203169374423),(577,37783433336941040001228877),(578,1121500773102043188),(580,14020088513050675093573),(581,3969690555134157295794631275832246199942234148),(583,8486470663285670854790),(591,1121499673590276148),(592,16711950460),(597,13577312602189103489072),(600,14093884498194371043399),(603,81922609283100),(612,846777897297674292),(613,1121499673590530100),(616,6789226065278165745716),(625,1121496923536261172),(634,1787978535861379090),(638,123709756727431),(642,139102315061300),(647,2031830),(652,122060489285767),(658,138555176222816),(659,963875879883710528),(674,616566683009358502742448963636),(677,14362312776),(678,123709487816852),(688,11806479219254303727645),(691,69219305189670870863249510),(692,68916889231285581740482612),(693,15302025268),(695,1139531116677685405),(737,1693419988264484965),(741,15033876534),(750,14899929223),(757,107599010140684363212816420),(759,9371774752391269875764),(772,314473646385417427662821318694),(773,11602063193991935350354824634216382410221104119837),(774,5152182697260149988047995743748124),(775,314474553079768619039928582175),(776,11602063207603230047492104238926142863872901759005),(780,846777895552704564),(798,139100570230836),(799,1117019159009239113),(802,10921017467326362361892),(808,34897343597547565584627032955580259486736526458924),(816,279807395833728110513388732462),(819,7181353014),(821,1013428127618293917),(824,14093884494345342033979),(827,11806425149670295044137),(835,1121521666641133632),(837,9335065929421161644085),(838,14765154356),(839,16644751480),(852,172884214037719771400932070998304895778876),(853,12885696576),(854,103366442246196),(862,7084378487251285475380),(871,2576175541247426918920890756620310),(872,10920940906132697063460),(876,127008022913159),(879,11806488226453558583313),(884,950360687451996212),(887,130568490055422470280331314),(888,33854018585813373099032620),(913,1085494519158644788),(918,9297717512285737893918),(920,136904298946775),(922,77078282130749906077515828),(924,37783101282021518969380881),(927,120960373202996),(928,72544072541029185182908548),(930,131956428636233),(931,933444573054567718107344601165),(936,7896071240446439505981),(937,314468810017930061362114166815),(938,2251609938311388875172779078991902),(944,63473212966837899587181743815665393708),(947,1720444884026638398),(953,139104932773974),(954,8523364137141049639047),(969,115457101795697490987040815),(977,14020088509751603486811),(979,1751958533056086060),(981,128107198849172),(983,3318039),(984,136903560536150),(985,11363716796102272688133),(988,1769972931565568044),(990,3547445),(996,262470492037476332793191841836),(1000,34896808379662800849669149034555489482536300724228),(1002,3547417),(1003,15301640289),(1008,1013428127752880263),(1009,3547423),(1011,3252517),(1012,16980386006),(1019,3547433),(1022,1783483730447679532),(1023,126035018231867610875183154),(1024,1819512527466643500),(1025,1842030525603495980),(1027,108203546837467422681391177),(1031,13208422760010325221414),(1032,115457101795697490986917919),(1037,2576175535806817837663254319800352),(1040,3547447),(1043,257511175503540295367743766536),(1049,3547457),(1050,3252551),(1052,11437661434118532382758),(1056,3318087),(1059,1753185),(1061,140202833797270),(1062,314470017836872967925283397654),(1063,15053034108739421585474),(1069,16912449657),(1070,287236245327382478658266857508),(1071,139103322128580),(1072,38387453524891682856165414),(1074,1135012671898640540),(1077,314473646274736963220765335593),(1081,2292179711696774801765023678332960),(1086,3416421),(1087,3449189),(1092,3449191),(1095,14093884498193834369118),(1096,15237582629110666403887),(1099,4686036011203080994878),(1103,3481969),(1107,124826276857169123924754470),(1118,38388006967746293204910118),(1121,38388006967746293205008422),(1127,126038264890353077132386357),(1131,126035128867289459990233148),(1133,267898183950922342276890357488081325596423334580813864),(1135,108203546837467422882455593),(1136,299617157098853693286259228704),(1137,309521584181288422752305537053),(1139,2576168112700127722386565512773654),(1140,1144037465621373086),(1141,16980295766),(1147,2535593386949125638319018499899414),(1153,1130506872912248884),(1156,13134969046239419998249),(1174,13872978430672996466760),(1175,15975425333627510358036),(1191,14020088513049668231213),(1192,519972560624358358756936039308879915761708),(1193,10551960984264655495182),(1194,314471832996706020120186093616),(1197,4464580473187998277652),(1198,314473344264642967556124311583),(1200,314473646385417427662821318697),(1202,125352446599209),(1204,136903559790678),(1207,38387564200849226951163935),(1210,1441221704109490207),(1211,314473344264642967556929617951),(1250,125908846616709),(1252,1117016417478754424),(1288,1026874047126208553),(1291,131956697145449),(1295,1720444884026351671),(1297,299617157098853693286393544736),(1299,1116972980930379896),(1303,9408965504507206557855),(1345,869283245211238428),(1348,37783433323410446352719904),(1349,11363649248705133256724),(1358,11806208974138932191261),(1363,14093884498194169839678),(1364,14093884498192558907423),(1369,3383607),(1371,3416445),(1373,14093884498193834369086),(1380,11363739317949035880468),(1383,3383679),(1392,9150310206077084893214),(1394,136897654390848),(1395,2150173131189928875084353894891550),(1403,4686035992508765700127),(1404,314474552304843223513463783446),(1405,1080989263283986504),(1413,14765711508),(1415,16979828883),(1416,14899929238),(1418,3416373),(1420,38388006850631808615448607),(1423,3449209),(1425,125352446664809),(1426,1026920778719633462),(1427,3383655),(1429,14093884489945752133694),(1432,131956831363177),(1434,314474553079777614144353992736),(1438,38385793119740276106379296),(1439,140204443664456),(1445,59488916131983744046680402108340305926),(1451,11843372709052802367539),(1455,15532901661179784798246),(1457,1040455223410417811),(1460,3449129),(1468,11806488200064608370720),(1471,11437553318590417379366),(1472,1396180210076278806),(1474,14020088509750731038780),(1483,14020097521898996146268),(1488,15301640279),(1489,1040449725516734599),(1493,131956831232041),(1494,123709890871368),(1497,1040423327975784488),(1512,1396185707164516383),(1513,105563586043937),(1520,15237582613718174720022),(1522,886400735498763035597200941135),(1523,1044961022799282309),(1524,15033172055),(1529,8117414157133750182035),(1532,123709487833238),(1536,137454121574547),(1538,819741998432395327),(1543,14020088513050473570349),(1547,19647332212727234408218646),(1551,139652339056713),(1553,14093884496544566927454),(1554,14430011540),(1555,1441220604597764125),(1558,314468808837270880602240155676),(1565,3121509),(1569,123709756727494),(1570,421967749342159459622661963987299036446724),(1587,126451958226985),(1588,1044962122310688903),(1593,4686036011203685048382),(1599,108203214782563847118823462),(1600,13872514559911377379369),(1605,16643981409),(1608,14093884496544566927422),(1610,14362288200),(1615,1080990362929848399),(1616,139103322128532),(1618,14093884498194169970750),(1619,9297978754048064987190),(1620,9298194926832661831741),(1621,1134992872836702269),(1622,131949516365865),(1633,11806425149670160670752),(1636,1026940575902449812),(1637,1396180759832092691),(1639,1117018059497611305),(1643,15436906723),(1645,4686022490505305563183),(1651,2031713),(1653,14899929111),(1657,5152281742740121750094793346826382),(1663,8523395679382683246727),(1665,14020097521898996146236),(1670,9150553421901131186296),(1671,14093884496544902029359),(1676,123708011053128),(1679,4464643552723396763715),(1680,11363685274753373151252),(1681,107598678076773038438522948),(1685,11806488233050628382752),(1688,11806479192865621934111),(1690,111225344864161882050388047),(1691,10920940921525859852293),(1692,933445177517486532621052477519),(1698,13134604256868827963460),(1700,9298167939327006572692),(1708,74961592138865116760277112),(1711,38387859407305049750503455),(1716,123709756727446),(1720,4686035998005652668447),(1724,125358419640452),(1725,11474167580812160262173),(1727,314474553190408538990576066592),(1730,8191322758107861598354),(1734,13245293703768039637030),(1735,309521886338974364513270726688),(1736,14093884496544365289527),(1739,1004420922859913246),(1741,292173496529775496914805170198),(1755,130307430326404),(1756,59489565169092874325779411905010057288),(1761,1396151622304055327),(1774,107598678076772488547999780),(1787,14765711556),(1799,14765670533),(1802,1071984270166999175),(1811,138003609215111),(1812,14899929286),(1815,122060220809351),(1822,11437445230550092947487),(1827,14093884498192558989367),(1829,1441187619047702557),(1831,89464975227449398050234376),(1837,1396185707164639263),(1844,11806488200064943972400),(1856,139103322169540),(1858,139103322169477),(1859,1441221704109391903),(1862,111225861386506744799698991),(1874,79169669570593),(1884,108203546837467422882717769),(1887,107600485893726007131431013),(1889,51181200588555842052574401777100816388),(1895,9150666049822886010953),(1901,38386863053417298511839264),(1911,126459139006569),(1921,12885614656),(1922,12214526006),(1923,1387137825576951828),(1926,8117414157133615865989),(1932,125358352932996),(1936,2031703),(1937,1835095),(1941,125908712800453),(1953,136349106503689),(1954,140204443664480),(1958,11363757365882650009629),(1961,15435874391),(1964,1080990367291875392),(1967,11806488200064071442464),(1970,139653010145353),(1971,881448370804924729788666781701),(1973,1135030266232430748),(1975,13208949690512576405571),(1985,14362288214),(1995,21104029996757999467943174895263260718),(1999,8449622215535994978376),(2001,122060220711091),(2003,314474553079768606944965091376),(2004,5387052824449145184297),(2013,314474553190408538990575878175),(2015,4686036011203483729982),(2024,314474553079768622890031177759),(2027,13171547294508356788286),(2030,314474553190408538988696821789),(2031,38388006967746293205090369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da0a3c7910e59 0x24ba05bc39b1a42 0x1c844ad88b904f6 0x24a0a7c0150e06) (w 0x1c0c1c141558fc2 0x9d4734415d802a 0x57e1c680150e06 0x541e6803716fd)) (q (w 0x27540618a32806f 0x6c52340c39226 0x14d404c417194e6 0x357c36484ab0f26) (w 0x3a34351827307a2 0x26616480150e06 0x3e41f687951481 0x5de00a8535012a))) (q (q (w 0x3e43458b631271 0x25438f814b0a1e 0x143a0bcc0150a6a 0x1c7c0bc80c38186) (w 0x5429a86bf01f2 0x65c35f80c282f3 0x14d407c871f02f2 0x57401b8179802a)) (q (w 0x1c8445c87bd1042 0xde00a87030e16 0x38c09381330185 0x227c04c803701ca) (w 0x22dc4198821159e 0x1c2c39088b9115e 0x1afc07c87030e3e 0x143a01bc0150a6a)))) (q (q (q (w 0xdc1cc80998036 0x1c7c0bb8a371482 0x2a5201bc0f9002a 0x28f2061ca4f0036) (w 0x25407c81278f22 0x3e0a099c0150a6a 0x29020bec3990036 0x28e407c80370266)) (q (w 0xde4795403781f2 0x285a0c4ce810bb6 0x43c0c4418b8f22 0x5427b84730316) (w 0x25451b8a410313 0x281401b80150a6a 0x14d400a403781f2 0x3e401b8a308317))) (q (q (w 0x53a01bc0150a5e 0x2540e5818901b2 0x6c521870b0a6a 0x4ca0a7c01501f2) (w 0x2540bb818902f2 0x6c521814f0a6a 0x3e401b8a37002a 0x152a01bc0f91482)) (q (w 0x1fa01bc03701f2 0x5438187bd0f66 0x1fe196800505de 0x14d404a87911959) (w 0x5dc03f88b90e42 0x6c3818a391486 0x3e401b80150e22 0x65c587891280ff))))) (q (q (q (q (w 0x3a1449c89650126 0x275436c826d021e 0x28dc1cc80f9002a 0x1fc29a809502ee) (w 0x5400d803701f2 0x3e42a580f91482 0x27bc3ca8a32806f 0x1d9c3718be480ff)) (q (w 0xf340a28d910ca2 0x1a6c09380948267 0x57c1318133029f 0x208441988b705de) (w 0x144c59388b90f7a 0x1c0c39088af159e 0x57e00a807f0e1a 0x14c5a586a5088d))) (q (q (w 0xf4c453812682ef 0xc4c013812b020e 0x22bc45c87bd0faa 0x5438687030e42) (w 0x9e00080030a26 0x1fac400884102ed 0x51c51e41078f72 0x67420188a70257)) (q (w 0x41c3758311004e 0x1ebc59380010432 0x22e43de815d1002 0x22bc5678513028a) (w 0x1fc38687030e42 0x44c0934001802a 0x1e9c3f280011d86 0x2b3c2898145164e)))) (q (q (q (w 0x1ef403f815d115e 0x1c3438187211172 0x357c0954001802a 0x2540008f07009e) (w 0x22dc44f88b90f7a 0x5438687030e42 0x603f851302be 0x9e06c81cb1465)) (q (w 0x53c02940018002 0x22e43de815d1516 0x2b3c2898145164e 0x1c343818721115e) (w 0x9c2eb801500fe 0xdc0c5815f0002 0x20d4436400181f2 0x17fc2578db90b2e))) (q (q (w 0x1d9c6af86e30e5e 0x1a9c0eb83d10ec6 0x1c844578acf164e 0x400a870d0e06) (w 0x3e40c5807f0a26 0x325400a4001806e 0x5ea000c0f90002 0x3e40c585fb024e)) (q (w 0xdc00a80010c4e 0x9e29788ea8003 0x13e4ea810f1469 0x25402789091d01) (w 0x20840da88b110fa 0x1c0c31787211172 0x325403f80150e1a 0xdc0c58001002a)))))) (q (q (q (q (q (w 0x6c521400181f2 0x54027cc95006f 0x2902000c0f90002 0x2752000c00101f2) (w 0x28c44f789390082 0xde01b8a308083 0x41e493801b1229 0x2adc45c87bd016d)) (q (w 0x3d3405140b79162 0x1c01640a3802a 0x73c37784f50006 0x224450f88030ffa) (w 0x1b042ab8ab3159e 0x18440587bd0cfa 0x3d34065802b12b6 0x543858703073a))) (q (q (w 0x28d2003c2ef0e52 0xae518893901e2 0x28c4489810b1271 0x407c8007146e) (w 0x2922003c18b012a 0x21c40e4402d810a 0x2b3c1f08803154e 0x22bc05b86a30712)) (q (w 0x5fc1b38d390346 0xac33a86330b86 0x28143818007005a 0x3e401b87290e16) (w 0x62c04a80150002 0x62c0918094800f 0x1e07c8007147a 0x28c4489854d1465)))) (q (q (q (w 0x1c06c80e301f2 0x44407a40078316 0x2a0c2ba8bf30152 0x27bc489893915f6) (w 0x2b24015c3811462 0x22e43de86bf0bf6 0x308c2c18c730782 0x1a6c1b38acf0e52)) (q (w 0x1c844578b27083e 0x54313870d0e06 0x2b9c0158b84805b 0x25401680a70962) (w 0xd9c3a383c10b06 0x31cc611841f0146 0x1afc2fd87290d36 0x2adc45c87bd016e))) (q (q (w 0x22bc5678b271162 0x189c39088b7113e 0xdc00a870d0e06 0x1e744f7402b802a) (w 0x1060208912805b 0x18651e802d0129 0x336c3e8402b8056 0x2b3c45c882105de)) (q (w 0x107c6078041115e 0x38c07287290d36 0x40c5802b01ba 0x2c9c4588ab701f2) (w 0x1c0c3138721115e 0x18400a80070e1a 0x62c07c8015006e 0xae68c89ee800f))))) (q (q (q (q (w 0x106244867f1a45 0x28e400a852f000d 0xc03e400781f2 0x73c3f387ff09ea) (w 0x4b431988030ffa 0x236460787211022 0x165458a8ab7115e 0x206455988210b1e)) (q (w 0xf7472d82ab035a 0x54385870305de 0x3bc48940038e52 0xb7c5918afb031a) (w 0x27bc5d989d50046 0x1d7c00a8a31146e 0x40018a330d7e 0x3e450280070316))) (q (q (w 0xe0c580f900c2 0x303c7b787531845 0x1d1c55b8b27159e 0x31cc39088b1115e) (w 0x1c0c35f869b0c4e 0x8e39480150e16 0x407c800300c2 0xda001c0070316)) (q (w 0x28e4001801501f2 0xe00a852f01f2 0x1aa003c52f0029 0x19c55b858f0b2a) (w 0x7f41e9882b0cc6 0xe44381819d12ea 0x1ca400a870b01c6 0x28c42a6891280fb)))) (q (q (q (w 0x3e400380e301b2 0x1aa042c18b012a 0x163c2ca8ab7140a 0x7f40f9882b0cc6) (w 0xe4400a870312ea 0xc642758ea48147 0x19ac13689d50f3e 0x28c51889391226)) (q (w 0x1d0c00a87030e3e 0x29e3af839107fe 0xc340ff85e1067d 0x163c5678b15156e) (w 0x20a4415848d0332 0xf4c0f981971f76 0xe44381897503fa 0x69c39480150e16))) (q (q (w 0x24e413689d48153 0x69c18c80a91462 0x543818a05014e 0x2141c8818b01f2) (w 0x2540008003000e 0x3e400380370316 0x392c0354003802a 0x32944158b85096a)) (q (w 0x233c00e88cb11b2 0x1c2c38180d1079a 0x1e1c88729002a 0x24e403e80a90145) (w 0x16fc00389d504da 0x28c427b8a39140a 0x9b44ad89d4800f 0x540168939195a))))))) (q (q (q (q (q (q (w 0x69401e81b8803b 0x154c36c84731c1e 0x275419e8a35146e 0xd8c32083f30046) (w 0x38c1ce801d0056 0x5438587030296 0x1c51884f71472 0x7607c80010006)) (q (w 0x6940508e2f0125 0x28f41f98a35138a 0x74489802d0aea 0x3e451884f7000e) (w 0x400a870b0006 0x54297801502de 0x14bc00a80f9006e 0x3240e18001802a))) (q (q (w 0x9940cf83591e56 0xe00085db0e46 0x1dc3568c690125 0x7e41a7849b08ce) (w 0x7dc2ed82b7009a 0x562003c00105c2 0xf34457844d01ee 0x10cc0aa40158d36)) (q (w 0x328442f8e8501d6 0x442d84f70072 0x2e4184811e803b 0x417d82e5047e) (w 0x14dc00e8c948047 0x10dc0c380d2803b 0x40ad402b89ee 0x740178a968073)))) (q (q (q (w 0xf600b82ac805f 0x13617d83510086 0x1ae51f878b1479 0x289a03bc03919cd) (w 0x3a1474080eb03d6 0x1dc03eca610396 0xbc27b801d0072 0x26c0e540778002)) (q (w 0x1f400e8c8a810b 0x401784f7003a 0x3dc1e6810480fb 0x24e4055804b13aa) (w 0x28f451b82d312de 0x1dec0108a4313de 0x2f4c29980010f16 0x12e00084f70a0a))) (q (q (w 0xb4c124804d13b1 0x20c52c8a5f00f2 0x2145198a6513e6 0x1e2c3bd8bab0096) (w 0x13dc03e80210a0a 0x12e0008077005e 0xbc025878f00f9 0x12c00e868e8097)) (q (w 0x1e340258136803b 0x296200ec02f003a 0x1a6c435402f8a66 0x41008be68097) (w 0x46c03283a8809b 0x294517818f1206 0x15d40d881b707f2 0x40de85ab024a))))) (q (q (q (q (w 0xbfc075832680cb 0x2b9c5598bd080ef 0x155c2ae85fd1052 0x288c72580670d4a) (w 0x32ac0d382a91afe 0x1ca41e68a371226 0xdc51c8003089e 0xcb400287431462)) (q (w 0x16fc388801d0dfe 0x1f651e802d0002 0x1f2041c001018d 0x1f6297816f0a6e) (w 0x363c15486c11445 0x1d0c1e68cab034e 0x244c39487110dfe 0x3d471780e6810b))) (q (q (w 0x24e41e081bf0b4a 0x2cc451b83d918e6 0x20c04289ef000e 0x28c401b84f7089e) (w 0x1bfc19680050e86 0x435f85bf003a 0x5bc03e852f0a6e 0x2166bd8dc280fb)) (q (w 0x1a47a182e30175 0x1f404640698002 0x9f414080328137 0xfec034842d01b2) (w 0x85c6fb850b08de 0x155c2ae884f0412 0x2be447b83310aa6 0x2acc5678ccb19d6)))) (q (q (q (w 0x1a943538829105e 0xf34154840900ce 0x2a1400285df0e52 0xacc1be81fb09ee) (w 0x27fc1cb804703ee 0x248c00e832d0f3a 0x29ec38d809b089e 0x1f45288a910006)) (q (w 0x26c54883030002 0x272410d400380fa 0xadc2398e150c26 0x1a6434d8a7b0bb6) (w 0xe5c27b87290552 0x42278923003a 0x2a7436d8b568067 0x25242a9871b1b36))) (q (q (w 0x3dc686821b14f6 0x212c0148e29003e 0xe5c0198a990b46 0x248c04184f7003a) (w 0x1f4528809b089e 0xce00080030d7e 0x3dc07d8bf91291 0x169468680f480d3)) (q (w 0xf041ee894915c2 0x2f43a440a18b7e 0xc8c21e83810e96 0x2e0417686eb05ea) (w 0x208455b8889066a 0x236446888d3042a 0x1a40508abb06d2 0x1c6c54c87290d36)))))) (q (q (q (q (q (w 0x1c31f8a7b0f12 0x1afc01989ff05c2 0x113c04189230006 0x743a18a510136) (w 0x28fc0fb832d000a 0x1da001c00100fa 0x3c8400140078002 0x38f430889128007)) (q (w 0xdc51b844f079a 0x14d40b7814d1472 0x208419680050a6e 0x1bfc63387211172) (w 0x3ea2019c0010e22 0x288c0d2868d0a32 0xf346558bad1f3e 0xdc22784f704ca))) (q (q (w 0x1d0c29b816f029a 0x134388801d0dfe 0x13600086470bb6 0x3d7c69589511c8d) (w 0x13401940698e52 0x17ec019404d803a 0x22bc4198acf00d2 0x288c39083951172)) (q (w 0x13406183cd195a 0xce388801d0dfe 0x292452c844f1235 0x5342278912809b) (w 0x1a6000853702de 0xda019c033034e 0x49419581db0da2 0x2de447081070702)))) (q (q (q (w 0x309c3fb86410dfe 0x1c4464088b91066 0x400e803305a6 0xdc11d8a3680ef) (w 0x1e4727804c80fb 0xb4c35f82e700fa 0x113c518404d8002 0x1f600089131466)) (q (w 0x245c734812507ed 0xac204dc001027a 0x24ec477838100ca 0x4092844f0656) (w 0x30945d184b680cb 0x245448084f70056 0x76c003809b00ca 0x1342ed807d0c8a))) (q (q (w 0x309c03b81af0366 0x22dc41987f704aa 0xcc64082d31172 0xffc12c8711003a) (w 0x14bc0008003065a 0x319c3678a368057 0x28f4016816e8067 0x3ec019404d8a6e)) (q (w 0x3d437588388067 0x16940df83c10c02 0x24e41088c730d36 0x14d40198a33146e) (w 0x22e4410864113de 0x13464088af164e 0xea019c01d0e22 0x1bac3dc8337107e))))) (q (q (q (q (w 0x1814300867d0962 0x1a6c1eb83db06ce 0x292c524821118e6 0x2084320832d000a) (w 0x22bc5678b271172 0x13401987111902 0x7b2019c037003a 0x20c5d68f9f0d1a)) (q (w 0x13dc29a8a3308e6 0xac51880010066 0x35a4062402b8006 0x14dc01540339622) (w 0x113c046402b8a5e 0xee000802b1246 0x363a026c02b1915 0x12d42ae853d0462))) (q (q (w 0x3b6c41386db05ea 0xf3459e886b1036 0xcb40028397034e 0x2a42032c7290422) (w 0x27fc050879d0c12 0x1e4542872900ca 0x28fc31882110bf6 0x1de1e5813a80cb)) (q (w 0x2a4403b878913fd 0x34344a481950f0e 0x177c0328a991096 0xec51f8003003a) (w 0x29440268a610106 0x68462140038056 0x27242b3850b09fa 0x29840018a7b08e6)))) (q (q (q (w 0xac52884f7009a 0x2fc001cf210002 0x8e011814c8057 0x24e201dc14b00d1) (w 0x24655826d12ee 0x1afc0308a31006e 0x400e86ff0e86 0x20c13c89ee809b)) (q (w 0x20cc2b08a310002 0x1bfc38587211172 0x1f401b8a3d003a 0x8c29a816f009a) (w 0x43408a8092806f 0xda026c0330106 0x14bc015803b0a6e 0xac066802318ce))) (q (q (w 0x13404640238002 0x8c00189e514a2 0x1e040c240039e42 0x2cc073848e8047) (w 0x35c05780ac8057 0xde00084f70e7e 0x32ac489855b1035 0x8446b88939006e)) (q (w 0x14cc0d989d5146e 0xe40108743012a 0xee00e80030106 0x32ac654813b1241) (w 0x1d0c1e68af9072e 0x278c65380e880c3 0xc1402e806113ba 0x177409780930aa6)))))))) (q (q (q (q (q (q (q (w 0x113c01980c501ee 0x1d0c01d87970e62 0x20c01c8021003a 0x75201dc0010006) (w 0xec00187970046 0x24e407d81048047 0x2746a44061980a 0x6cc03085b7006e)) (q (w 0x290c5198a3d08f6 0xde27b80210e86 0x401b853301b5 0x1860178a36806f) (w 0x8403080370b95 0x251c1cb8084806f 0x1e0c4a640619242 0x113c02e806100ee))) (q (q (w 0x27a453f80010422 0x24c18287831486 0xdc39880c50bba 0xe4041803b0046) (w 0x8e0018021003a 0x20201bc0390005 0x291201cc003108e 0x48452a88470f06)) (q (w 0x275c01b82110072 0xc01080231492 0xc3cb80908047 0x41b040398046) (w 0x35c401589388077 0x1e141088a331486 0x27bc51b8a3d0f36 0x14cc02ec4f70042)))) (q (q (q (w 0x18600e80030106 0xda41ee802b1279 0x8440308a5f0d36 0x845d5808309ee) (w 0xbc00e87290006 0xc041805d0042 0xf741b4402b803a 0xcec108869b1266)) (q (w 0x1e6c01983ed13fa 0x20c00e87290056 0xae00180211756 0xbe000844f0335) (w 0x280a019c45714c9 0x176001879b0f06 0xac02e80610065 0xc01180370072))) (q (q (w 0x275410189ce8057 0xae01180030056 0xac4f887b10005 0x41d940238046) (w 0x14b411380028057 0x28f201cc0230a52 0xcc441088d91576 0x74080852d0422)) (q (w 0xf3400180211ea6 0xde01b80230072 0x28ca01cc5290045 0xe4145805d8f06) (w 0x8c29680370006 0xdc7828022806f 0x14b40c189ee806f 0xdc01c80230006))))) (q (q (q (q (w 0xde05a893a8047 0xc01186530541 0x16400140398002 0xbec01e8a3080b3) (w 0xf2030c00106a2 0xf6000835105f6 0xbec184853300c1 0x8c02c800306a2)) (q (w 0x293a030c5290002 0x1840118a5f009a 0xdc242404d8072 0x295459a83c107a6) (w 0x400480211492 0x1e0c0a082d3006f 0x18400e804d148a 0xbec1848059007a))) (q (q (w 0x4001802306a2 0x108c0378484807b 0x2cd457b83c11272 0x240108a371486) (w 0xafc169852d0002 0xd4417d8309007a 0x16400e80030072 0x36a00ec0010046)) (q (w 0xc030801d0f06 0x3c0c01e401d8002 0x1e6c5f4401d803a 0xc030803d003a) (w 0x76315804a8007 0xc9a011c0010645 0x419240398002 0x12e000834c807b)))) (q (q (q (w 0xcaa026c0010651 0x409240598002 0x19600080ea80c3 0xbea037c00101e5) (w 0x418d40778002 0x20600082fc80f3 0x1322041c0010771 0x4265408d8002)) (q (w 0x26e00084848123 0x138a051c00109a1 0x424f40a58002 0x2a600080e0814f) (w 0x35a055c0010271 0x439a40ad8002 0x2ce00082f8815f 0x15aa05bc0010ad1))) (q (q (w 0x450840b98002 0x2f6000816c8177 0x1092062c0010845 0x42f740c78002) (w 0x32e00083a08193 0x113a066c0010c31 0x461640d18002 0x35e00086ac81a7)) (q (w 0x1ba206cc0010d79 0x415040db8002 0x38600081d081bb 0xd42071c0010c79) (w 0x412240e58002 0x3a600083aa81cf 0xb82031c00100c5 0x42a240eb8002)))))) (q (q (q (q (q (w 0x3c600081f481df 0xb92004c0010011 0x40f840f38002 0x3e600081e081eb) (w 0x8fa082c0010261 0x4009410b8002 0x10e00080428027 0x30200fc001003d)) (q (w 0xe5437840018002 0x1aa444b8fbf070e 0xb6437d8cfe8183 0xf2087c0590046) (w 0x27c679411381d2 0x46e2928a96822b 0xda43738d8d101d 0x1fc520411f8e2e))) (q (q (w 0x27dc3cd8a7a80ff 0x48e4b48a508243 0x23a092c13d14c1 0x3c340498111022a) (w 0x15bc04185790116 0x6f42d280ad00f6 0x20e1698e8680f7 0x2e00580b30841)) (q (w 0x2792047c8650465 0x252056c70b0e2e 0x31c04940b399ce 0x1bc04940c781ae) (w 0x3c401c411580ca 0x43406c412780de 0x42c093809300ca 0x162032c07701e6)))) (q (q (q (w 0x3c604980d981e2 0x1dc0858013018d 0x1bc06c401381d6 0xb6407840d98126) (w 0x42e030811281e3 0x15206bc0d701b1 0x3c21c8f19093a 0x1dd406340558006)) (q (w 0xee14b803a81b3 0x88c08a410d8166 0x2d40518113868e 0x1e82051c077024e) (w 0x1f5a05ac75f021a 0x254c49c410d8006 0x4442c484b30fc6 0x4cc06b802511b2))) (q (q (w 0xe041c9838505d6 0x3dc10a884d02ea 0x1a6c0f785d7023e 0x28dc4898717079a) (w 0x844ea8a3900d6 0x6cc392861d0e3e 0x18c3b980e3021a 0x10e408888e880d7)) (q (w 0x2cc299806a821b 0x2d43b980650d56 0x33a035c0950166 0x1ca05ac12f1ed6) (w 0x35e2039c7990e8a 0x3c00184f700c2 0x18c07480cd01e2 0x3e059806b0f32))))) (q (q (q (q (w 0x28dc489855b06b9 0xc51a8a391482 0x8400980050a66 0x3c059806b00e6) (w 0x1b40868114801f 0x2c2c7078df7025e 0x154c001875f09ee 0x188c2eb870501be)) (q (w 0x295c52c85251466 0x1ac0108073001e 0x2cc3c780030166 0x8ac035400f80d6) (w 0x1b600780b3148a 0x245443e8ebf01c1 0x37c362855b1136 0x1a6c33a8a3109aa))) (q (q (w 0x2914382806d0c3e 0x3c08e8123148e 0xc059871f00d6 0x2ea007c0030176) (w 0x10c156406b8006 0xe94026404380ee 0x1b62918fa30222 0x10a007c00f0129)) (q (w 0x8444304017802e 0x22f416680d28087 0x1ca4312821112c2 0x1c4c33a81291a06) (w 0x3772039c7050d36 0x35a066c3c11fae 0x3cc10f82230156 0x3e791800e8157)))) (q (q (q (w 0x322067c0c50229 0x31a064c0770226 0x14dc51a40a98152 0x1e5c53740d38006) (w 0xc0078a6d01a6 0x3862c1822c81af 0x10631087010081 0x3c649d80d11201)) (q (w 0x163c06080410f91 0x3efc44b8d0f096a 0x2b3c43e83d312ba 0x22e44198d2b115e) (w 0x1c844588ab702ae 0x35c394870b0e02 0x10417a831c8183 0x3040b58165066a))) (q (q (w 0x55c43e88b91042 0xf3439488b1156e 0x1c844578acf1c8e 0x10638580d70e02) (w 0xc27b80b91b09 0x3c3c8885a821b 0x6bc1688b788223 0x16fc30880688227)) (q (w 0x147df86650082 0x10600783cd065a 0x160c0208ceb02c9 0x1c043858721112e) (w 0x452020c3cd01ae 0x2eb42c1850b1c5e 0x32ac0d3847300ce 0x13dc068807d1dde))))))) (q (q (q (q (q (q (w 0x1d0c39480410c72 0x3c2df83cd0222 0x106001870b01ae 0x1ff201fc26d007d) (w 0x34c40608d0f0016 0x22e4419819d1abe 0x2adc0ab88af159e 0x1c2c38087211162)) (q (w 0xd2005c0d70e52 0x2c00780bf04da 0x2e08880410cce 0x2c31d80651649) (w 0xc06b83ff0082 0x16fc29b807e8017 0x3c29b802c806b 0x1944e7400b8016))) (q (q (w 0x2e005814c805b 0x45470785651991 0x169467f823908e6 0x28f2020c00309ee) (w 0x46a005c00b0a6e 0x2c00785bf0f22 0x306020894880ff 0xa4a088c0d1001d)) (q (w 0x15742ab86810546 0x363c04282a900ce 0x248c1cb8d7f010b 0x21c07d83390222) (w 0x35c38287291292 0x2a1419680050e2e 0x21e1e6807f0016 0x19c53d855d0c15)))) (q (q (q (w 0xe5c0208d7f0552 0x5a40888923008e 0x1ca400785bf010e 0xcb400287170e0a) (w 0x1fc06b800b150a 0x1e744ff4087879a 0x2c0078087023b 0x29ea043c00f0f2e)) (q (w 0x356436c85830ec2 0x13dc2858e0f022a 0x155c3408829159e 0x363c20485530aba) (w 0x1ca41e983971fba 0x474095ca250e0a 0x25240888923032a 0x2c06b800f13ca))) (q (q (w 0x3c3cb808700fe 0x1e5c165800e80ff 0x2c007808700fe 0x3f7419c808480ff) (w 0x6543828729072e 0x1d52042c3dd01f6 0xaa4033855d0aae 0x11c1cb83cd1afe)) (q (w 0x2a14394800f0b7e 0x27940568923144a 0x2c3cb8a50810f 0x293a03fc07f001e) (w 0x4ba08ec07f0222 0x3f7403385530b06 0x1d43948705072e 0xf4c08e89210f1a))))) (q (q (q (q (w 0x27f406b8947033a 0x1c4c527800f0f36 0x2c548802114f2 0x327c573412d80fe) (w 0xaa4033855d0aae 0x3c2df83cd1afe 0x19e1cb8729034e 0x1c14033826d13c5)) (q (w 0x288406b878d00ea 0x3c3cd89fd1502 0x8453c8713149e 0x4b40b4800b1522) (w 0x2e03f811d1242 0x18449140679e42 0x1fe1c08397007a 0x81206bc6fb016d))) (q (q (w 0x59c000804d051a 0x1bec000c00300c2 0x3c3cb8066809b 0x15d406b810a80cf) (w 0xafa06bc00301d2 0xf2005c00b00ce 0x23c063406780c2 0x1dc01080c50686)) (q (w 0x1a6c021408f81ca 0x32a47d340438016 0x31e00582d30086 0x2c29b8015146d) (w 0x4340708938802b 0x5400780410a6e 0x22bc56788b91042 0x2b406986330b86)))) (q (q (q (w 0x3b200ac0bf0016 0x24c0458205013e 0x2fcc786856f021e 0x1d742e68e26813f) (w 0x3a0408a8db700aa 0xc0e585731d0a 0x25d402ac2c30702 0x3c2df811b02c6)) (q (w 0x2c4f286df11f6 0x392c02a8b78817f 0x252403d8923008e 0x1d7c36f88fb017e) (w 0x16fc08d83ff0d7e 0x279400583cd001e 0x19847b38c4480ab 0x1b5c397842b0916))) (q (q (w 0x10f464886710dce 0x2b3c43e889f1996 0x20ac4178ab3164e 0x47c10a80551052) (w 0x14005869b0bae 0xf345428a6f015a 0x1560018a3f13ca 0x29ec00780bf0181)) (q (w 0x252203dc01500aa 0x3c020810d01c2 0x20a45598acf13ca 0x15453d807b017f) (w 0x18d451f4055802a 0x54537800b00aa 0x15e404f40558006 0xe040c980470b4a)))))) (q (q (q (q (q (w 0x19dc5bc894911f6 0x1afc00780830226 0x10c53d82d3079a 0x2fc001800b199e) (w 0x333c12c804314f6 0x544f2811b00aa 0x2c1ff800f0b7e 0xe5c03440438006)) (q (w 0x248c042808680ab 0x279454280ad000a 0x3440018a6f0e0a 0x560078043002a) (w 0xfa021c3ff00c9 0x2c00780430106 0x2c8c496403f802a 0xfc4168b1f0a6e))) (q (q (w 0xfe001800b0e16 0x13dc05c8e850e81 0xc00586bf001e 0x99c0a9406994f6) (w 0x46c0218ccf00d2 0x16fc01f8a6f144a 0xc00a800b001e 0x1a60218014807f)) (q (w 0x333c169805511c1 0x2c38586ff00d2 0xc01f80150012 0x4ac068892280ab) (w 0xc5378009001e 0x5401f805502a6 0x12840074015801e 0x299c1cb82dc807f)))) (q (q (q (w 0x156001800b1232 0x391c034c451080d 0x19d46c78ca71952 0x37dc21680550e0a) (w 0x34408685830b92 0x1ca43a1800b001e 0x841e9819d02d2 0x213202ac015007e)) (q (w 0x1a6c0d3839701ee 0xa3c53389191622 0x3c068800b13b6 0x169410e407b8006) (w 0x1f4078891b01be 0x344010800b0b7e 0x14a03ec705001e 0x1c4c34d85d70856))) (q (q (w 0x2774593887f113e 0x22fc46288c70cce 0x340c1e683d1078e 0x1f40d383971b1e) (w 0x2c03d87050cea 0x187401f87290042 0x15400a80630e4a 0x2a2469b82f680a7)) (q (w 0x2da438b80fb0c6e 0x27740c08a671566 0x20c59a8829105a 0xb4c394819d07a6) (w 0x299a02ac0030016 0xc00589db003a 0x3c06880c6803b 0x1ee00586370e86))))) (q (q (q (q (w 0x10ec1c081db00d9 0x7642d2885d1216 0x24c434d80491fbe 0x1c1433a807b13ba) (w 0x14c1698055003a 0x1c7c010800b000a 0x5401f8729001e 0x39400b8042803b)) (q (w 0x294a00ac015003a 0x5e00a800f0fd2 0xffc35f875f0f3d 0x7600580170e86) (w 0x21f40128455080d 0xb3c46883870952 0xa1c55d81d30322 0x187c2eb8fdf048e))) (q (q (w 0x740108a490d36 0x2c00b87290cea 0xf3400a8a4b148e 0x7600a89d70006) (w 0x68c1c080670ea1 0x3cc03b83ff0c66 0x5c33a8705003a 0xc00a8a470016)) (q (w 0xe1c1ca88da804b 0xd0c1e08d8f050e 0x175c1238c7f0412 0x48c389869b0c3e) (w 0x1ca43828675004a 0x291c00580f3002e 0x1dc19680151496 0x96001801d0012)))) (q (q (q (w 0x1d442a981bb0001 0x23840bf893b0702 0xffc007870b1abe 0x74004863700ee) (w 0x5452387050cea 0x5c005802505a6 0xe0405340438006 0x2944091803703b2)) (q (w 0x9416980170086 0x1d7c00a8a47003a 0xd400ac0030016 0x3c00a8071001e) (w 0x2c34d8468802f 0x3c2508016803b 0xf9c3ba80a8802f 0x277c19782d4804b))) (q (q (w 0x19d42eb801d06ce 0x1c844578b2701a6 0x1ca434d8c730c4e 0x1bfc38580050016) (w 0x34448d401d802e 0x2c0078a750426 0x36142c1860c806b 0x44427b80b90082)) (q (w 0xd4007875f0426 0x1bfc38586330e42 0x1400e80d30016 0x351200ec003002e) (w 0x5fc2a9801d0572 0x1c84458887d0cea 0x1bfc38580d30c66 0x29ba00ec00b002e))))))))) (q (q (q (q (q (q (q (w 0x223a01bc0030d0e 0x37dc2c1842d00d2 0x37c2a9800b025e 0x840908f5913de) (w 0xdc38286bf13fe 0x10e005800f002a 0x39c21680a104b5 0x28fc06f85531bee)) (q (w 0xdc30f85fb0e0a 0x3ac00a800b001e 0x235a029c00f0f36 0x239c21688d102a2) (w 0x3ec6fb8fd11552 0x27242c1819507ba 0x11cc6c289231292 0x13dc06880b90082))) (q (q (w 0x2b433a8729001e 0x1afc51f8ecf13ca 0x10609080030016 0x10c3cd89e500a6) (w 0x3c00a801d006e 0x34d41ea4043802e 0x32c029c8990aba 0x1e8c5938b97129e)) (q (w 0x4a41eb83b1117a 0x8440a488df02e6 0x1c5c090869b12c2 0x27e44ff89cf0042) (w 0x1c1400287290b7e 0x3c01b86370cea 0x253c02940558016 0x22f43d18b27172e)))) (q (q (q (w 0x237c0b980730252 0x1a6c4b082110292 0x1c14394800f0b7e 0x10400586370cea) (w 0x1e6c0568a8513ca 0x7401b804300aa 0x5c00a800f000a 0x106088890c803b)) (q (w 0x12c03b80d90069 0x1a6c39082130082 0x199c3858d1f06ce 0x19d40d18381065a) (w 0x1bfc00580d30c66 0xd600a801d002e 0x54009832d0059 0x8407281c68027))) (q (q (w 0x2c00a86bf13fe 0x3562016c0030026 0x2e5c2a984f701ce 0x1a6c0a481290b06) (w 0x4c33a87050e26 0x12c00a80370016 0x5c00e802d0f36 0x482009c035001e)) (q (w 0xb40258013004a 0x3c00e8077006a 0x3ac06b4013802a 0x1bec015401d838a) (w 0x24540e2801d0002 0x1c842a983810426 0x1c2c319817f0346 0x27c45258a09001e))))) (q (q (q (q (w 0x291c33a8705002a 0xc00b800b0026 0x43cd8a508003 0x4c007801513e2) (w 0x2caa009c52f0003 0x56000800b0d42 0xa6c37588071469 0x234c41088890202)) (q (w 0x1e3403a8abb11b2 0x276c01083cd14ce 0x4005800f14de 0x1fa200bc0030026) (w 0x7600780010a26 0x179c42b80310019 0x21f426e8103080e 0x234416b84831042))) (q (q (w 0x3644143819111b2 0x1ca400785bf079a 0x1a6c02286750e0a 0x11141238eb90bae) (w 0x36000800b1fbe 0x96654860f1281 0x18c016cf210001 0x17ac61d8d028063)) (q (w 0xf40ed861d0702 0x1bec06d842d0e4a 0x15d4030802b0a22 0x23da01ac00f0016) (w 0xde48d8ca9034e 0x40401b861f0019 0x19d40008715079a 0x3c2df80130236)))) (q (q (q (w 0xc840e9400d8016 0x277446181d91fbe 0xd40068ca713be 0x46c018802d0042) (w 0x2c00785bf003a 0x5c00280130002 0x3c3c68258801b 0xbd40ef848a803b)) (q (w 0x542c68d370dd6 0x21f45b48b810536 0x82c5598acf17c2 0x305c414882b105a) (w 0x11c1e6810116f2 0x1e340718a8513ca 0x4c0008715003a 0x18dc00783ff000a))) (q (q (w 0x2c00682d3002e 0xe040dd804c802b 0x3e9c4a085750056 0xb4c31b82e9018e) (w 0x16fc009811b0016 0x3e5a00ec00f0042 0x76409481610912 0x175c12389550292)) (q (w 0x744ef89dd0d36 0x1ca400287150042 0x2bdc00b86750e0a 0x16fc00980150236) (w 0x34000800b05a6 0x6ec05b401d801e 0x1fc49186fb0aea 0x25247d38381072e)))))) (q (q (q (q (q (w 0x2bdc00e89e504b2 0x3416980150236 0x2c00785bf002e 0xc1ff80130002) (w 0x27bc2968000801b 0x2e84000400d801a 0x1e6c00640138006 0xb2006c02d001e)) (q (w 0x10fc6554015807e 0x40058fdf03a6 0xd401280150e86 0x46406283c10026) (w 0x2c3af80c90172 0x39401080010a26 0x543a1800d005a 0x3fc00740138006))) (q (q (w 0x4e009802d0002 0x49c06480b9027d 0xb407280770ebe 0x4e0018013001a) (w 0xe944168b5f0149 0x29c1c088651986 0x22f449f81090126 0x3141a182090466)) (q (w 0x18ac59a83c10136 0xb4072802100ee 0xb4c58c83ff0e86 0x5400080130016) (w 0x5e001800d0012 0x23c65483c11b1d 0x1ca43a180e5006a 0x3400483ff0026)))) (q (q (q (w 0x5c53386750e0a 0x54005802d0042 0x1e6c00740098006 0x334077400f805a) (w 0x244053803d03b6 0x1a6c0948d030702 0x438a85130d7e 0x3401680e500ee)) (q (w 0x27d433a87050026 0x540058009001e 0x2400789f70006 0x29ba000c02d0042) (w 0xe62004c00301a6 0x45c01380010036 0x492005c52f0002 0x2a5c06a800d99ce))) (q (q (w 0x40058a9914a2 0x40be400b9e42 0x4e1e588f6801f 0x561cb81b30829) (w 0x10b43c383711521 0x4547078c250aa6 0xa40868d0d072e 0x34427b884b1246)) (q (w 0x4942d1800b0012 0x3c54c8a5119ce 0x3002004cf210002 0xd0a005c093015e) (w 0x295407c80ab01fa 0x40798077022e 0x241ff80650a5e 0x1dc1fa80b0801f))))) (q (q (q (q (w 0x454005401781e6 0xf041a182230017 0x5c05e810711c6 0x295431080a3026a) (w 0x1c342fd8cd702e2 0x3cc09383ff00ca 0x14bc001800100ee 0x232007c009001e)) (q (w 0x15c07e80f50032 0x2c11183470686 0x3cc03b8127017a 0x3c54c800b802e) (w 0xffc2fd8cd70012 0xe62004c0030002 0x6c0a6400f8002 0x1e1c006400f801e))) (q (q (w 0x36000800f1532 0x561e5824f0029 0x322c09285a3003d 0x29ec54c8a51001a) (w 0x3c840008009001e 0x24c02b80188013 0x3cc03b80070046 0x35240828cc8800f)) (q (w 0x11ec00887ab1af2 0x2a6a006c4f70e4a 0x3e0008009049a 0x22008c0011485) (w 0x2241de40178076 0x35e428580810ba2 0x18c1ff803900b2 0x4a00cc0030012)))) (q (q (q (w 0x2742d2894d01f6 0x23fc045801900de 0x249c0d383970e72 0x1c6c27b80d10e62) (w 0x1d0c004802114fe 0x45218a730cea 0x14cc5328c1f0006 0x3c00b8a951486)) (q (w 0x3e00089e9012e 0x32009c009167e 0x4a006c0030042 0x240078f450a66) (w 0x244c00a8d968027 0x34030806f013a 0x275451a87050e86 0x211c00180010b7e))) (q (q (w 0x4c0048063001e 0x14cc004800f00ba 0x3e004800f00a2 0x49c0528007019d) (w 0x1dc03180970192 0x2c0008009001e 0x240108cd707fe 0x2a62003c003001e)) (q (w 0x264004c0010732 0x27fc3c48a60801f 0x240038ce7001e 0x40038ae50013) (w 0x24031800c8027 0x1d0c4f7852700c2 0x1c50189f30026 0x50c129400d8002))))))) (q (q (q (q (q (w 0x454439807900b6 0x1db46a4805f0dfa 0x2d423d85830b6e 0x27dc30f8cd709ee) (w 0x27bc26a89f50042 0x18c501878113fa 0x400389f30012 0x24342ad85270006)) (q (w 0x4c3a18675001a 0x1e044fe89ef13ea 0x1c4f980091406 0x335c00580030002) (w 0x1c0048a030042 0x280c3c180030002 0x1e0008009000e 0x243c280010715))) (q (q (w 0x24003879b000e 0x2ea004c06b000f 0xc0038a331e46 0x443c38a3c8017) (w 0x14a405d400d8016 0x2ea008c003000e 0x4404a40138a5a 0x14dc3cb8a98802b)) (q (w 0x1e1c00a800d0002 0x14dc54c4017802a 0x2a4429580c28033 0x5400b8a950f06) (w 0x28fa006c001001a 0x2c5218783009e 0x5c4537400b8002 0x3d9200ac0010006)))) (q (q (q (w 0x4c53040178002 0x4e001800702de 0xc05d877b14c5 0x4c00b852d000e) (w 0x14b400540138016 0x29140178916802f 0x295c52c852d0092 0x1c7c01080050022)) (q (w 0x37400180070002 0x4c0598021062e 0x1c005800d0d7e 0x35452840058006) (w 0x12453d4011952e 0x3442d18923003e 0x400c401394a2 0x6429b80108033))) (q (q (w 0x3c51280128023 0x1afc00a80110032 0x1c002800b001a 0x249a005c00b0a5a) (w 0x295453f802f0092 0x1c7c2df878314e6 0x1c00080210942 0x343c18a2d0006)) (q (w 0x36000800b000a 0x3400087830515 0x27fa002c0050016 0x14059800f04be) (w 0x1e0c4f9400b8002 0x2c0028a030012 0x2ec01940098002 0xc003800b000a))))) (w 0x2c004879b0002 0x2e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h12 h28 h44 h64 h76 h100 h106 h122 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,Z4077,Z929,Z929⟩,Z1608,Z2616⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3780,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u21 Z1086 21),Z4154,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1905,Z2771⟩,⟨⟨(R u12 Z522 12),Z3940,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u121 Z1274 121),(R u106 Z2148 106),(R u57 Z2948 57)⟩,⟨⟨Z762,Z4009,Z762,Z762⟩,Z1500,Z2379,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z969,Z4095,Z969,Z969⟩,(R u37 (R u1 Z1677 1) 37),Z2649⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,(R u21 Z1141 21),(R u101 Z1940 101),Z2814⟩,⟨⟨(R u12 Z570 12),Z3957,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1331,(R (R Z2220 u108 108) u123 123),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z785,Z4026,Z785,Z785⟩,Z1521,Z2413,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1015 u28 28),(R Z4112 u100 100),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1775,Z2665⟩,⟨⟨Z405,Z3874,Z405,Z405⟩,Z1180,(R u101 Z1995 101),Z2860⟩,⟨⟨Z657,Z3974,Z657,Z657⟩,Z1384,(R u101 Z2304 101),Z3155⟩,⟨⟨Z817,Z4043,Z817,Z817⟩,Z1553,Z2437,Z3378⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1060 85),Z4138,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u44 Z1836 44),Z2700⟩,⟨⟨(R u12 Z470 12),Z3899,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1219,Z2046,(R u57 Z2922 57)⟩,⟨⟨Z719,Z3990,Z719,Z719⟩,(R Z1441 u76 76),(R Z2352 u42 42),(R Z3232 u64 64)⟩,⟨⟨Z897,Z4060,Z897,Z897⟩,Z1574,Z2554,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3557,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z4083,Z936,Z936⟩,(R (R Z1629 u28 28) u64 64),Z2623⟩,⟨⟨Z285,Z3787,Z285,Z285⟩,⟨(R u85 Z1106 85),Z4158,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1910 37),Z2795⟩,⟨⟨Z550,Z3944,Z550,Z550⟩,Z1288,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2955 57)⟩,⟨⟨Z772,Z4013,Z772,Z772⟩,Z1507,Z2390,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z4099,Z980,Z980⟩,(R u101 (R u65 Z1703 65) 101),Z2653⟩,⟨⟨Z336,Z3837,Z336,Z336⟩,(R u21 Z1145 21),(R u37 Z1959 37),Z2829⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3961,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1339 u122 122),(R u44 (R u12 Z2230 12) 44),(R u57 Z3106 57)⟩,⟨⟨(R u12 Z790 12),Z4030,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1532,Z2417,Z3321⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨Z1022,Z4126,Z1022,Z1022⟩,Z1808,Z2675⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,(R u101 Z1999 101),(R Z2884 u64 64)⟩,⟨⟨(R Z670 u69 69),Z3978,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1392 u123 123),(R u101 Z2316 101),(R Z3180 u64 64)⟩,⟨⟨Z830,Z4047,Z830,Z830⟩,Z1558,(R u128 Z2464 128),Z3428⟩⟩,⟨⟨⟨Z141,Z3747,Z141,Z141⟩,⟨(R u85 Z1066 85),Z4142,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1882 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z492 106),Z3904,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1233,Z2053,(R u57 Z2926 57)⟩,⟨⟨Z724,(R Z3994 u100 100),Z724,Z724⟩,(R u21 Z1452 21),Z2359,(R Z3236 u64 64)⟩,⟨⟨Z903,Z4064,Z903,Z903⟩,Z1585,Z2565,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z4087,Z945,Z945⟩,(R u128 Z1641 128),Z2639⟩,⟨⟨Z289,Z3816,Z289,Z289⟩,⟨(R u85 Z1111 85),Z4162,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1932 101),Z2801⟩,⟨⟨Z556,Z3948,Z556,Z556⟩,(R Z1311 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3003 57)⟩,⟨⟨Z776,Z4017,Z776,Z776⟩,Z1513,Z2399,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,(R Z4104 u100 100),Z984,Z984⟩,(R Z1734 u42 42),Z2657⟩,⟨⟨(R Z349 u69 69),Z3859,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),(R u37 Z1970 37),Z2839⟩,⟨⟨Z621,Z3965,Z621,Z621⟩,(R Z1362 u28 28),(R u44 Z2240 44),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z795 12),Z4034,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1540,Z2424,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,Z4130,Z1031,Z1031⟩,(R Z1813 u100 100),Z2682⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,Z2019,(R u128 Z2903 128)⟩,⟨⟨Z681,Z3982,Z681,Z681⟩,Z1424,Z2325,(R u128 Z3186 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4051,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1562,(R u128 Z2477 128),Z3436⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3757,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4146,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z504 106),Z3909,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1242 57),Z2064,(R u121 Z2939 121)⟩,⟨⟨Z740,Z4000,Z740,Z740⟩,(R u85 Z1481 85),(R u106 Z2366 106),(R u128 Z3247 128)⟩,⟨⟨Z920,Z4069,Z920,Z920⟩,Z1595,(R Z2588 u122 122),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z4091,Z957,Z957⟩,Z1653,(R Z2645 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3826,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1130 21),Z4166,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1936 101),Z2806⟩,⟨⟨(R Z560 u76 76),Z3953,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1317,Z2196,(R u57 Z3013 57)⟩,⟨⟨Z781,Z4021,Z781,Z781⟩,Z1517,Z2406,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R Z4108 u100 100),Z992,Z992⟩,(R Z1761 u100 100),Z2661⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,(R u85 Z1168 85),(R u101 Z1985 101),Z2852⟩,⟨⟨Z645,(R Z3969 u100 100),Z645,Z645⟩,(R Z1366 u28 28),(R u44 (R Z2244 u42 42) 44),(R u121 Z3138 121)⟩,⟨⟨Z806,(R Z4038 u100 100),Z806,Z806⟩,Z1545,Z2428,Z3334⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z4134,Z1038,Z1038⟩,(R u44 Z1823 44),Z2691⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,Z1206,Z2030,(R u57 Z2916 57)⟩,⟨⟨Z708,Z3986,Z708,Z708⟩,Z1431,Z2343,(R u128 Z3198 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4056,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1569,Z2511,Z3447⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3774,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u21 Z1080 21),Z4150,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1896 101),Z2766⟩,⟨⟨(R u12 Z515 12),Z3914,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1256,(R u121 (R u106 Z2096 106) 121),(R u121 Z2943 121)⟩,⟨⟨Z749,Z4004,Z749,Z749⟩,(R u85 Z1488 85),Z2371,(R Z3263 u123 123)⟩,⟨⟨Z925,Z4073,Z925,Z925⟩,Z1599,(R Z2593 u122 122),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4078,Z930,Z930⟩,Z1609,Z2618⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3783,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u85 Z1103 85),Z4155,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1906 37),Z2776⟩,⟨⟨Z528,Z3941,Z528,Z528⟩,(R u121 Z1277 121),(R u106 Z2150 106),(R u57 Z2950 57)⟩,⟨⟨Z763,Z4010,Z763,Z763⟩,Z1501,Z2382,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z35,Z3598,Z35,Z35⟩,⟨Z970,Z4096,Z970,Z970⟩,(R u37 (R u1 Z1678 1) 37),Z2650⟩,⟨⟨Z333,Z3832,Z333,Z333⟩,(R u21 Z1142 21),(R u101 Z1941 101),Z2815⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3958,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1336 u122 122),(R (R Z2221 u108 108) u123 123),(R u128 Z3096 128)⟩,⟨⟨Z787,Z4027,Z787,Z787⟩,Z1527,Z2414,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,(R Z4113 u100 100),Z1017,Z1017⟩,Z1782,Z2666⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u101 Z1996 101),Z2863⟩,⟨⟨(R Z666 u69 69),Z3975,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1389 u123 123),(R u101 Z2307 101),Z3158⟩,⟨⟨Z818,Z4044,Z818,Z818⟩,Z1554,(R u44 Z2440 44),Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3727,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1062 85),Z4139,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1841,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z471 12),Z3900,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1220,Z2047,(R u57 Z2923 57)⟩,⟨⟨Z720,Z3991,Z720,Z720⟩,(R Z1443 u76 76),(R Z2355 u42 42),(R Z3233 u64 64)⟩,⟨⟨Z898,Z4061,Z898,Z898⟩,Z1579,Z2560,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z4084,Z941,Z941⟩,(R (R Z1631 u28 28) u64 64),Z2626⟩,⟨⟨Z286,Z3789,Z286,Z286⟩,⟨(R u85 Z1107 85),Z4159,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 Z1911 37),Z2796⟩,⟨⟨Z551,Z3945,Z551,Z551⟩,Z1296,(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3000 57)⟩,⟨⟨Z773,Z4014,Z773,Z773⟩,Z1510,Z2392,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,Z4100,Z981,Z981⟩,(R u101 (R u65 Z1704 65) 101),Z2654⟩,⟨⟨Z343,Z3841,Z343,Z343⟩,Z1154,(R u37 Z1960 37),Z2832⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3962,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,(R Z1340 u122 122),(R u44 Z2231 44),(R u57 Z3111 57)⟩,⟨⟨Z791,Z4031,Z791,Z791⟩,Z1533,Z2418,Z3322⟩⟩,⟨⟨⟨Z88,Z3660,Z88,Z88⟩,⟨Z1023,Z4127,Z1023,Z1023⟩,Z1809,Z2677⟩,⟨⟨(R u65 Z440 65),Z3879,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1193,(R u101 Z2000 101),(R Z2885 u64 64)⟩,⟨⟨Z671,Z3979,Z671,Z671⟩,(R Z1393 u123 123),(R u101 Z2317 101),(R Z3181 u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4048,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1559,(R u128 Z2469 128),Z3432⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3752,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u85 Z1068 85),Z4143,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u106 Z495 106),Z3905,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1234,Z2057,(R u57 Z2927 57)⟩,⟨⟨Z731,Z3997,Z731,Z731⟩,(R u21 Z1461 21),(R u106 Z2361 106),(R u128 Z3239 128)⟩,⟨⟨Z904,Z4065,Z904,Z904⟩,Z1586,Z2567,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z946,Z4088,Z946,Z946⟩,(R u128 Z1642 128),(R Z2641 u123 123)⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨(R u85 Z1112 85),Z4163,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1933 101),Z2802⟩,⟨⟨Z557,(R Z3949 u100 100),Z557,Z557⟩,(R Z1312 u28 28),Z2170,(R u57 Z3010 57)⟩,⟨⟨Z777,Z4018,Z777,Z777⟩,Z1514,Z2401,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z61,Z3619,Z61,Z61⟩,⟨Z985,(R Z4105 u100 100),Z985,Z985⟩,(R u106 Z1755 106),Z2658⟩,⟨⟨(R Z352 u69 69),Z3860,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u37 Z1971 37),Z2849⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,(R Z1363 u28 28),(R u44 (R u12 Z2241 12) 44),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z796 12),Z4035,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1541,Z2425,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1033,Z4131,Z1033,Z1033⟩,(R Z1814 u100 100),Z2684⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,Z2025,Z2908⟩,⟨⟨Z694,Z3983,Z694,Z694⟩,Z1425,Z2329,(R u128 Z3187 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4052,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1563,(R Z2483 u108 108),Z3437⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3761,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1076,Z4147,Z1076,Z1076⟩,(R u101 Z1892 101),Z2753⟩,⟨⟨(R u106 Z505 106),Z3910,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1245 57),(R u57 Z2083 57),(R u121 Z2940 121)⟩,⟨⟨Z745,Z4001,Z745,Z745⟩,(R u85 Z1482 85),(R u106 Z2367 106),Z3251⟩,⟨⟨Z922,Z4070,Z922,Z922⟩,Z1596,(R Z2589 u122 122),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z4092,Z959,Z959⟩,Z1659,(R Z2646 u123 123)⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u21 Z1131 21),Z4167,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1937 101),Z2811⟩,⟨⟨(R Z562 u76 76),Z3954,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1322,Z2214,(R u57 Z3014 57)⟩,⟨⟨(R u12 Z782 12),(R Z4022 u100 100),(R u12 Z782 12),(R u12 Z782 12)⟩,Z1518,Z2409,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1011 u28 28),(R Z4109 u100 100),(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1765,Z2662⟩,⟨⟨Z402,Z3866,Z402,Z402⟩,(R u85 Z1169 85),(R u101 Z1986 101),Z2855⟩,⟨⟨Z647,Z3971,Z647,Z647⟩,Z1367,Z2276,(R u121 Z3143 121)⟩,⟨⟨Z807,Z4040,Z807,Z807⟩,Z1549,Z2429,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z4135,Z1040,Z1040⟩,(R u44 Z1827 44),(R Z2696 u100 100)⟩,⟨⟨(R u12 Z460 12),Z3896,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1213,Z2031,(R u57 Z2918 57)⟩,⟨⟨Z713,Z3987,Z713,Z713⟩,Z1433,Z2345,(R u128 Z3200 128)⟩,⟨⟨Z883,Z4057,Z883,Z883⟩,Z1571,(R u121 Z2516 121),Z3456⟩⟩,⟨⟨⟨Z173,Z3775,Z173,Z173⟩,⟨(R u21 Z1081 21),Z4151,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1898 101),Z2767⟩,⟨⟨(R u12 Z518 12),Z3915,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z2944 121)⟩,⟨⟨Z756,Z4006,Z756,Z756⟩,(R u85 Z1490 85),(R u106 Z2372 106),(R u128 Z3291 128)⟩,⟨⟨Z926,Z4074,Z926,Z926⟩,Z1601,Z2594,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,(R Z4079 u100 100),Z932,Z932⟩,(R Z1627 u28 28),Z2619⟩,⟨⟨(R Z270 u5 5),Z3784,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1104 85),Z4156,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1907 37),Z2791⟩,⟨⟨Z531,Z3942,Z531,Z531⟩,(R u121 Z1280 121),(R u106 Z2152 106),(R u57 Z2951 57)⟩,⟨⟨Z767,Z4011,Z767,Z767⟩,Z1503,Z2385,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3608,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,Z4097,Z971,Z971⟩,(R u101 (R u65 Z1692 65) 101),Z2651⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,(R u21 Z1143 21),Z1957,Z2823⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3959,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1337 u122 122),(R Z2222 u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u12 Z788 12),Z4028,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1529,Z2415,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,Z4124,Z1019,Z1019⟩,Z1785,Z2667⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,Z1187,(R u101 Z1997 101),(R Z2880 u64 64)⟩,⟨⟨(R Z668 u69 69),Z3976,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1390 u123 123),(R u101 Z2310 101),Z3178⟩,⟨⟨Z819,Z4045,Z819,Z819⟩,Z1556,(R u44 Z2448 44),Z3388⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1064 85),Z4140,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u12 Z473 12),Z3902,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1227,Z2051,(R u57 Z2924 57)⟩,⟨⟨Z721,Z3992,Z721,Z721⟩,(R Z1445 u76 76),(R u106 Z2356 106),(R Z3234 u64 64)⟩,⟨⟨Z899,Z4062,Z899,Z899⟩,Z1580,Z2562,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z943,Z4085,Z943,Z943⟩,(R (R Z1632 u28 28) u64 64),Z2630⟩,⟨⟨Z287,Z3792,Z287,Z287⟩,⟨(R u85 Z1108 85),Z4160,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u37 Z1913 37),Z2797⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,(R Z1309 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3001 57)⟩,⟨⟨Z774,Z4015,Z774,Z774⟩,Z1511,Z2394,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,Z4101,Z982,Z982⟩,Z1712,Z2655⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,(R u85 Z1156 85),(R u37 Z1961 37),Z2837⟩,⟨⟨Z618,Z3963,Z618,Z618⟩,Z1341,(R u44 (R u12 Z2232 12) 44),(R u57 Z3112 57)⟩,⟨⟨Z793,Z4032,Z793,Z793⟩,Z1537,Z2420,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,Z4128,Z1026,Z1026⟩,Z1810,Z2678⟩,⟨⟨(R u65 Z441 65),Z3880,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1195,Z2009,(R u128 Z2887 128)⟩,⟨⟨Z677,Z3980,Z677,Z677⟩,Z1421,(R u101 Z2320 101),(R Z3182 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4049,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1560,(R u128 Z2471 128),Z3433⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3753,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u85 Z1069 85),Z4144,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z502,(R Z3906 u100 100),Z502,Z502⟩,Z1235,(R Z2058 u100 100),(R u57 Z2928 57)⟩,⟨⟨Z736,Z3998,Z736,Z736⟩,(R u21 Z1467 21),(R u106 Z2362 106),(R u128 Z3240 128)⟩,⟨⟨Z906,Z4066,Z906,Z906⟩,Z1591,Z2583,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4089,Z954,Z954⟩,(R u128 Z1647 128),(R Z2642 u123 123)⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z1128,Z4164,Z1128,Z1128⟩,(R u101 Z1934 101),Z2803⟩,⟨⟨Z558,Z3951,Z558,Z558⟩,(R Z1314 u28 28),(R u44 Z2175 44),(R u57 Z3011 57)⟩,⟨⟨(R u12 Z778 12),Z4019,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1515,Z2402,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z4106 u100 100),Z989,Z989⟩,(R u106 Z1756 106),Z2659⟩,⟨⟨Z395,Z3861,Z395,Z395⟩,(R u85 Z1166 85),(R u37 Z1972 37),Z2850⟩,⟨⟨(R Z643 u5 5),Z3967,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1364 u28 28),(R u44 (R u12 Z2242 12) 44),(R u121 Z3132 121)⟩,⟨⟨Z797,Z4036,Z797,Z797⟩,Z1543,Z2426,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1036,Z4132,Z1036,Z1036⟩,Z1819,Z2686⟩,⟨⟨(R u65 Z449 65),Z3884,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,Z2028,(R u57 Z2914 57)⟩,⟨⟨Z697,Z3984,Z697,Z697⟩,Z1427,Z2332,(R u128 Z3188 128)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4053 u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1565,Z2488,Z3439⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3762,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u21 Z1077 21),Z4148,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1894 101),Z2764⟩,⟨⟨(R Z506 u76 76),Z3911,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1248 57),(R Z2086 u42 42),(R u121 Z2941 121)⟩,⟨⟨Z747,Z4002,Z747,Z747⟩,(R u85 Z1484 85),(R u106 Z2368 106),Z3252⟩,⟨⟨Z923,Z4071,Z923,Z923⟩,Z1597,(R Z2591 u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4093,Z962,Z962⟩,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨⟨(R Z323 u5 5),Z3828,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2812⟩,⟨⟨(R u12 Z566 12),Z3955,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1325,(R (R Z2217 u108 108) u123 123),(R u57 Z3015 57)⟩,⟨⟨(R u12 Z783 12),Z4024,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1519,Z2411,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1013 u28 28),(R Z4110 u100 100),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1771,Z2663⟩,⟨⟨Z403,Z3868,Z403,Z403⟩,(R u85 Z1170 85),(R u101 Z1987 101),Z2856⟩,⟨⟨Z648,Z3972,Z648,Z648⟩,Z1369,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z812,Z4041,Z812,Z812⟩,Z1550,Z2432,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,Z4136,Z1041,Z1041⟩,(R u44 Z1829 44),(R Z2698 u100 100)⟩,⟨⟨(R u12 Z462 12),Z3897,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1214,Z2033,(R u57 Z2919 57)⟩,⟨⟨Z715,Z3988,Z715,Z715⟩,Z1435,Z2349,(R Z3209 u122 122)⟩,⟨⟨Z894,Z4058,Z894,Z894⟩,Z1572,Z2537,Z3458⟩⟩,⟨⟨⟨Z179,Z3776,Z179,Z179⟩,⟨(R u21 Z1083 21),Z4152,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1901 101),Z2768⟩,⟨⟨(R u12 Z519 12),Z3916,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z759,Z4007,Z759,Z759⟩,(R u85 Z1493 85),(R u106 Z2373 106),(R u128 Z3293 128)⟩,⟨⟨Z927,Z4075,Z927,Z927⟩,Z1603,Z2601,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R Z4080 u100 100),Z934,Z934⟩,(R (R Z1628 u28 28) u64 64),Z2621⟩,⟨⟨Z284,Z3786,Z284,Z284⟩,⟨(R u85 Z1105 85),Z4157,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 Z1908 37),Z2792⟩,⟨⟨Z538,Z3943,Z538,Z538⟩,Z1282,(R u106 Z2161 106),(R u57 Z2953 57)⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,Z1504,Z2388,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z4098,Z972,Z972⟩,(R u101 (R u65 Z1698 65) 101),Z2652⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,(R u21 Z1144 21),Z1958,Z2824⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3960,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1338 u122 122),(R u44 Z2228 44),Z3105⟩,⟨⟨(R u12 Z789 12),Z4029,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1530,Z2416,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1020,Z4125,Z1020,Z1020⟩,Z1787,Z2674⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1189,(R u101 Z1998 101),(R Z2881 u64 64)⟩,⟨⟨(R Z669 u69 69),Z3977,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1391 u123 123),(R u101 Z2311 101),(R Z3179 u64 64)⟩,⟨⟨(R Z826 u76 76),Z4046,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1557,(R Z2459 u64 64),Z3401⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1065 85),Z4141,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z491,Z3903,Z491,Z491⟩,Z1230,Z2052,(R u57 Z2925 57)⟩,⟨⟨Z723,(R Z3993 u100 100),Z723,Z723⟩,(R u21 Z1449 21),Z2358,(R Z3235 u64 64)⟩,⟨⟨Z901,Z4063,Z901,Z901⟩,Z1584,Z2563,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z944,Z4086,Z944,Z944⟩,(R u128 Z1636 128),Z2636⟩,⟨⟨Z288,Z3810,Z288,Z288⟩,⟨(R u85 Z1109 85),Z4161,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1915 37),Z2798⟩,⟨⟨Z555,Z3947,Z555,Z555⟩,(R Z1310 u28 28),(R (R u106 Z2168 106) u122 122),(R u57 Z3002 57)⟩,⟨⟨Z775,Z4016,Z775,Z775⟩,Z1512,Z2398,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,Z4102,Z983,Z983⟩,Z1728,Z2656⟩,⟨⟨Z346,Z3858,Z346,Z346⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2838⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1352,(R u44 (R u12 Z2233 12) 44),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z794 12),Z4033,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1538,Z2421,Z3326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1029,Z4129,Z1029,Z1029⟩,Z1811,Z2680⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,Z2011,(R u128 Z2893 128)⟩,⟨⟨Z678,Z3981,Z678,Z678⟩,Z1422,(R u101 Z2322 101),(R Z3184 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4050,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1561,(R u128 Z2475 128),Z3434⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3756,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u85 Z1073 85),Z4145,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z503 106),Z3908,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1239 57),(R Z2060 u100 100),(R u57 Z2929 57)⟩,⟨⟨Z737,Z3999,Z737,Z737⟩,(R u85 Z1475 85),Z2365,(R u128 Z3245 128)⟩,⟨⟨Z908,(R Z4067 u100 100),Z908,Z908⟩,Z1592,Z2586,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4090,Z956,Z956⟩,(R u128 Z1648 128),(R Z2644 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3825,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1129,Z4165,Z1129,Z1129⟩,(R u101 Z1935 101),Z2804⟩,⟨⟨(R Z559 u76 76),Z3952,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1316,Z2181,(R u57 Z3012 57)⟩,⟨⟨Z780,Z4020,Z780,Z780⟩,Z1516,Z2404,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z4107 u100 100),Z990,Z990⟩,(R u106 Z1758 106),Z2660⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,(R u85 Z1167 85),(R u37 Z1974 37),Z2851⟩,⟨⟨(R Z644 u5 5),Z3968,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1365 u28 28),(R u44 (R u12 Z2243 12) 44),(R u121 Z3137 121)⟩,⟨⟨Z805,Z4037,Z805,Z805⟩,Z1544,Z2427,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1037,Z4133,Z1037,Z1037⟩,Z1822,Z2688⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,Z1202,Z2029,(R u57 Z2915 57)⟩,⟨⟨Z707,Z3985,Z707,Z707⟩,Z1429,Z2339,Z3192⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4055,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1566,(R u57 Z2490 57),Z3446⟩⟩,⟨⟨⟨Z160,Z3763,Z160,Z160⟩,⟨(R u21 Z1078 21),Z4149,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1895 101),Z2765⟩,⟨⟨Z512,Z3913,Z512,Z512⟩,(R u57 Z1251 57),(R u121 (R u106 Z2093 106) 121),(R u121 Z2942 121)⟩,⟨⟨Z748,Z4003,Z748,Z748⟩,(R u85 Z1487 85),Z2370,Z3253⟩,⟨⟨Z924,Z4072,Z924,Z924⟩,Z1598,(R Z2592 u122 122),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z4094,Z967,Z967⟩,(R u37 (R u1 Z1672 1) 37),Z2648⟩,⟨⟨Z331,Z3829,Z331,Z331⟩,(R u21 Z1140 21),(R u101 Z1939 101),Z2813⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3956,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1328,(R (R Z2219 u108 108) u123 123),Z3052⟩,⟨⟨(R u12 Z784 12),Z4025,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1520,Z2412,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1014 u28 28),(R Z4111 u100 100),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1773,Z2664⟩,⟨⟨Z404,Z3873,Z404,Z404⟩,(R u85 Z1171 85),(R u101 Z1988 101),Z2859⟩,⟨⟨Z650,Z3973,Z650,Z650⟩,Z1375,(R u37 Z2296 37),(R u121 Z3150 121)⟩,⟨⟨Z813,Z4042,Z813,Z813⟩,Z1552,Z2435,Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4137,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u44 Z1833 44),(R Z2699 u100 100)⟩,⟨⟨Z465,Z3898,Z465,Z465⟩,Z1218,Z2045,(R u57 Z2921 57)⟩,⟨⟨Z718,Z3989,Z718,Z718⟩,Z1438,(R Z2351 u42 42),Z3211⟩,⟨⟨Z896,Z4059,Z896,Z896⟩,Z1573,Z2541,Z3460⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3778,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u21 Z1085 21),Z4153,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2770⟩,⟨⟨(R u12 Z520 12),Z3917,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u57 Z2947 57)⟩,⟨⟨Z761,Z4008,Z761,Z761⟩,Z1496,(R u106 Z2374 106),(R u128 Z3294 128)⟩,⟨⟨Z928,Z4076,Z928,Z928⟩,Z1606,Z2615,Z3522⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
