import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2695053 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 123710025195735) (lf 3408231)) (node (lf 7674638256168252850312) (lf 66524816023605) (lf 136904835915977) (lf 98966650126366)) (node (lf 87971199107208) (lf 1613893) (lf 991351) (lf 123158187999296)) (node (lf 30239321546759) (lf 16040845519) (lf 3490055) (lf 30239321546759))) (node (node (lf 11074183301) (lf 1466419) (lf 1876069) (lf 3449251)) (node (lf 10537345173) (lf 33539064504349) (lf 1941613) (lf 15435874339)) (node (lf 7010483411371519295630) (lf 56630687883271) (lf 113643491687329514818043960) (lf 16643981379)) (node (lf 1384489) (lf 6107586579) (lf 3408169) (lf 1384489))) (node (node (lf 13356032135) (lf 103366241173668) (lf 108203214755541699262988326) (lf 98965710602256)) (node (lf 47832446984199) (lf 1564735) (lf 7584210993) (lf 11275206696)) (node (lf 123708011454623) (lf 99135754491495030974873608) (lf 16980590780) (lf 15033303136)) (node (lf 10994736881380318609442) (lf 103367511432038939215151126) (lf 3473719) (lf 10994736881380318609442))) (node (node (lf 110511187370117) (lf 855784546461073558) (lf 62129454243881) (lf 109961363914776)) (node (lf 7896026205551489900690) (lf 106115557105825) (lf 2023651) (lf 12214362166)) (node (lf 29139809902597) (lf 1794243) (lf 8389599329) (lf 16643981424)) (node (lf 12684992653) (lf 66526426882073) (lf 3408215) (lf 12684992653)))) (node (node (node (lf 1204359) (lf 1450033) (lf 123710025097375) (lf 3539303)) (node (lf 10403111059) (lf 35737953443865) (lf 136904835899561) (lf 117658348077086)) (node (lf 32437673631771) (lf 13758963909) (lf 974935) (lf 136352327729216)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 3473689) (lf 88859811084653856798556166))) (node (node (lf 4764803079) (lf 3691405331) (lf 107598678076773038304034852) (lf 3219847)) (node (lf 10537312389) (lf 106115557187741) (lf 139104127590605) (lf 16912449571)) (node (lf 18144022470681) (lf 118210990497927) (lf 16712122600) (lf 117661166649416)) (node (lf 31339370061833) (lf 14698602707) (lf 3162411) (lf 31339370061833))) (node (node (lf 22541129293829) (lf 1499191) (lf 9076870068535266394278) (lf 117657408552976)) (node (lf 100615985504407) (lf 4228309023) (lf 974965) (lf 105565196386356)) (node (lf 123708011454621) (lf 128107132035269) (lf 778303) (lf 15301738596)) (node (lf 1925295) (lf 118211661586583) (lf 3227973) (lf 1925295))) (node (node (lf 7379454313395251101828) (lf 1107989974220062870) (lf 62129454227529) (lf 10201464856)) (node (lf 48932092846089) (lf 869299194305052832) (lf 2056403) (lf 123157516910646)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 3162371) (lf 88255274378863047984037892)) (node (lf 3288719399) (lf 16846151899) (lf 3539287) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 62125695639569) (lf 15101313184) (lf 3482023)) (node (lf 29139004465171) (lf 1531963) (lf 1049465172316979368) (lf 11274616867)) (node (lf 981886983952621714) (lf 15369609413) (lf 7986667575) (lf 14362894422)) (node (lf 127005875314855) (lf 123709085573265) (lf 3440927) (lf 127005875314855))) (node (node (lf 79187223900077411688054791) (lf 12282388627) (lf 130307497435301) (lf 3441023)) (node (lf 1237015) (lf 106115557138589) (lf 1135037413930401964) (lf 11274838056)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 8389615707) (lf 136352864600136)) (node (lf 89464347826474012186542088) (lf 14094467220) (lf 3178801) (lf 89464347826474012186542088))) (node (node (lf 40134926016521) (lf 93696104730989123407855654) (lf 9076870067985174806694) (lf 86871619387416)) (node (lf 100615985488019) (lf 106115691372703) (lf 974899) (lf 117659824472116)) (node (lf 123708011454609) (lf 1044949476249747592) (lf 1024097) (lf 136354877866086)) (node (lf 7315267629) (lf 1108007568553951382) (lf 3408201) (lf 7315267629))) (node (node (lf 17043571204103) (lf 31339772813337) (lf 57731139051561) (lf 100066027552796)) (node (lf 84628054252196339615170568) (lf 565315) (lf 1728691) (lf 15772074038)) (node (lf 99517413499013) (lf 1695823) (lf 3252619) (lf 99517413499013)) (node (lf 7449600047) (lf 68725718605853) (lf 3514795) (lf 7449600047)))) (node (node (node (lf 10000343173) (lf 106114751766697) (lf 1859683) (lf 3539315)) (node (lf 99516071190675) (lf 12685107355) (lf 909419) (lf 13422362659)) (node (lf 846764701413179532) (lf 47834058006599) (lf 16577781975) (lf 1925187)) (node (lf 127005875298439) (lf 941365585509941392) (lf 3211559) (lf 127005875298439))) (node (node (lf 10134610055) (lf 93091568025198314593337364) (lf 1062975421309026468) (lf 83572547584016)) (node (lf 47830433718279) (lf 139101174472861) (lf 7449927727) (lf 123156577386536)) (node (lf 106113677910169) (lf 40136939708425) (lf 1135045110511911098) (lf 15772336214)) (node (lf 128104984289417) (lf 48934106488855) (lf 3506485) (lf 128104984289417))) (node (node (lf 110511187370119) (lf 93696104730988573316399126) (lf 57731273498697) (lf 100065759117336)) (node (lf 118209782210711) (lf 860289795624386718) (lf 811059) (lf 12080513076)) (node (lf 417827) (lf 1679555) (lf 991297) (lf 16643981419)) (node (lf 15906250925) (lf 66526963769431) (lf 3244363) (lf 15906250925))) (node (node (lf 96217938911367) (lf 31339772715033) (lf 66527500509225) (lf 136349911810076)) (node (lf 720660063086346376) (lf 1614019) (lf 8389566565) (lf 12885450816)) (node (lf 1026915284316102788) (lf 16040730831) (lf 3482023) (lf 1026915284316102788)) (node (lf 11879702671) (lf 6376087639) (lf 3457381) (lf 11879702671))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 123710025195679) (lf 3424615)) (node (lf 1543675923) (lf 31339638497305) (lf 136904835915945) (lf 100066161770526)) (node (lf 87971199090824) (lf 55530505183301) (lf 8121147479) (lf 125357211287616)) (node (lf 56628540153895) (lf 14966972559) (lf 3375385) (lf 56628540153895))) (node (node (lf 13221666949) (lf 3691421747) (lf 107598678076773038304280644) (lf 3506553)) (node (lf 99516071190661) (lf 33538661785629) (lf 68727060930661) (lf 1925155)) (node (lf 8191210140627843104910) (lf 118211393167559) (lf 16712122600) (lf 16644595832)) (node (lf 31338833174565) (lf 1761491) (lf 3457321) (lf 31338833174565))) (node (node (lf 1122313) (lf 103366241173652) (lf 108203214782563847118569510) (lf 100065222246416)) (node (lf 87421443301523) (lf 4362592311) (lf 62129722499121) (lf 136350717116456)) (node (lf 106113677893785) (lf 99135754527523827993837576) (lf 139105000063164) (lf 136354475212896)) (node (lf 1433773) (lf 103367511405016791359471638) (lf 3506487) (lf 1433773))) (node (node (lf 110512261111941) (lf 1107989974220161190) (lf 66527500755017) (lf 117657945423896)) (node (lf 7896026205551489900678) (lf 869299194305052832) (lf 2023635) (lf 13087719478)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 8389533793) (lf 16912449648)) (node (lf 15906349229) (lf 66526426767385) (lf 3424599) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 1004422578034032798) (lf 3375473)) (node (lf 14161207443) (lf 66524816023593) (lf 128108474212521) (lf 10604118046)) (node (lf 50029859676187) (lf 125907840344261) (lf 974903) (lf 138551351017536)) (node (lf 88859811120685952352403462) (lf 62127843385361) (lf 3490073) (lf 88859811120685952352403462))) (node (node (lf 2617434119) (lf 12282405043) (lf 130307766132933) (lf 3416479)) (node (lf 12147990677) (lf 139101174472891) (lf 139104127590573) (lf 98967321215016)) (node (lf 18144022470673) (lf 127007083520135) (lf 2040040) (lf 125357748158536)) (node (lf 57728186064937) (lf 14430134419) (lf 3195179) (lf 57728186064937))) (node (node (lf 40133852209157) (lf 31339772796967) (lf 8781695141208057757862) (lf 9664593936)) (node (lf 100615582834823) (lf 106115691405495) (lf 958547) (lf 12080144436)) (node (lf 106113677861009) (lf 1044949476249747652) (lf 14093861976347205419070) (lf 136354743648356)) (node (lf 128655344124076) (lf 135804653068439) (lf 3293509) (lf 128655344124076))) (node (node (lf 918828891648401540) (lf 9076653868811560468630) (lf 62129454227497) (lf 136349643374616)) (node (lf 84626873552489231146975240) (lf 106115624206496) (lf 2056371) (lf 125356540198966)) (node (lf 99517413531813) (lf 15906480325) (lf 3187075) (lf 99517413531813)) (node (lf 4228259887) (lf 14967070875) (lf 3359067) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 91882494649641645491191824) (lf 123709957996704) (lf 3359091)) (node (lf 29139004497941) (lf 4228358203) (lf 1117020816129196200) (lf 12080021539)) (node (lf 85837127663781805736280084) (lf 15369543813) (lf 16712130791) (lf 15033172035)) (node (lf 100617059360903) (lf 123709085556937) (lf 3473695) (lf 100617059360903))) (node (node (lf 10134560903) (lf 1482805) (lf 1062977070778040516) (lf 3473791)) (node (lf 47830433718291) (lf 139101174472885) (lf 1957999) (lf 13087604776)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 8255135803) (lf 138551887888456)) (node (lf 89464347826477860678582280) (lf 14094467220) (lf 3375413) (lf 89464347826477860678582280))) (node (node (lf 40134926082057) (lf 93696104730989123407855638) (lf 1908841) (lf 10200834072)) (node (lf 118209782145171) (lf 106115691307167) (lf 1007699) (lf 123157382692916)) (node (lf 7084274890716363292816) (lf 1044949476249731208) (lf 1024065) (lf 138553901154406)) (node (lf 7315365933) (lf 1108003719927611542) (lf 3457353) (lf 7315365933))) (node (node (lf 25840603766799) (lf 66524279136309) (lf 66528037642313) (lf 105563585773596)) (node (lf 84628054252200188107210760) (lf 581699) (lf 1126035161941164210) (lf 12214730806)) (node (lf 125906229502117) (lf 7449731143) (lf 3293443) (lf 125906229502117)) (node (lf 7449468943) (lf 1826911) (lf 3375461) (lf 7449468943)))) (node (node (node (lf 11074084997) (lf 106114751766673) (lf 6913040483) (lf 3252619)) (node (lf 10268876947) (lf 16845889723) (lf 1941739) (lf 14362001443)) (node (lf 1302559) (lf 56630687899719) (lf 16577781943) (lf 1925315)) (node (lf 819750800968704134) (lf 1728595) (lf 3227943) (lf 819750800968704134))) (node (node (lf 11208351879) (lf 93091568007182266614972436) (lf 1892455) (lf 86871082516496)) (node (lf 47832447000599) (lf 139100905971869) (lf 131407143362735) (lf 125355600674856)) (node (lf 123705863954585) (lf 57729259986953) (lf 2072701) (lf 14362214486)) (node (lf 792726454291169416) (lf 52232641470535) (lf 3522869) (lf 792726454291169416))) (node (node (lf 110512261111943) (lf 105015642742935) (lf 57731273498665) (lf 105563317338136)) (node (lf 118209782145159) (lf 1581121) (lf 679987) (lf 136351522422836)) (node (lf 811043) (lf 1794253) (lf 925793) (lf 16644923512)) (node (lf 12684992677) (lf 53332287348761) (lf 3293515) (lf 12684992677))) (node (node (lf 113811198828687) (lf 66524279136297) (lf 136904835916005) (lf 138548935098396)) (node (lf 720660063086346376) (lf 1630403) (lf 8389566517) (lf 13087801408)) (node (lf 1368103) (lf 14027448463) (lf 3514795) (lf 1368103)) (node (lf 16040468655) (lf 52232909938719) (lf 3506533) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 123710025162959) (lf 3457383)) (node (lf 10134659219) (lf 66524279119913) (lf 128108608430249) (lf 105563719991326)) (node (lf 1269787) (lf 55530236715013) (lf 8121147447) (lf 126456722931776)) (node (lf 56627600613383) (lf 1712209) (lf 3408153) (lf 56627600613383))) (node (node (lf 13221798021) (lf 3959857203) (lf 107598678076773038304280612) (lf 3539321)) (node (lf 10268876933) (lf 68723570810909) (lf 62129722662989) (lf 917539)) (node (lf 8191210140627843072142) (lf 127007486189767) (lf 16712122600) (lf 16912449603)) (node (lf 31339370061863) (lf 1794259) (lf 3506473) (lf 31339370061863))) (node (node (lf 22541666164743) (lf 99517749035156) (lf 128108608413863) (lf 105562780467216)) (node (lf 100615582834835) (lf 4228341815) (lf 7583965233) (lf 138549740404776)) (node (lf 123705863938201) (lf 99135754527527676485877768) (lf 16980476092) (lf 138553498501216)) (node (lf 1532077) (lf 103367511432038939215052822) (lf 3522871) (lf 1532077))) (node (node (lf 110512261243017) (lf 1107989974220161174) (lf 57731273269289) (lf 126454038577176)) (node (lf 7896026205551422750854) (lf 106115624304816) (lf 2023603) (lf 109963377180726)) (node (lf 55528894341157) (lf 7315497029) (lf 8389533761) (lf 138555109113976)) (node (lf 15906218125) (lf 104576584825608357357961242) (lf 3473751) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 62125695672361) (lf 1843297) (lf 3408241)) (node (lf 14161240211) (lf 66524816023577) (lf 136904835670185) (lf 136350046027806)) (node (lf 837756402579759250) (lf 15369576645) (lf 7986798679) (lf 13422362691)) (node (lf 100617059377319) (lf 62128917192721) (lf 3522841) (lf 100617059377319))) (node (node (lf 4764917767) (lf 12550840499) (lf 130307766132901) (lf 3359103)) (node (lf 12147925125) (lf 139100906021021) (lf 139104127393965) (lf 100066832859176)) (node (lf 18144022437905) (lf 127007486173319) (lf 2056315) (lf 126457259802696)) (node (lf 89464347826477860678582308) (lf 1720516) (lf 3244331) (lf 89464347826477860678582308))) (node (node (lf 22541666230281) (lf 31339772698647) (lf 9076843046387410583718) (lf 136349106503696)) (node (lf 118207768879239) (lf 106115691405471) (lf 958515) (lf 13087703092)) (node (lf 123705863905425) (lf 936859236700815496) (lf 1024121) (lf 138553766936676)) (node (lf 1417261) (lf 1108007568553951430) (lf 3342661) (lf 1417261))) (node (node (lf 918828892453707908) (lf 35737953558581) (lf 66527500738633) (lf 138548666662936)) (node (lf 84628054144109948558278664) (lf 106115489988768) (lf 1859795) (lf 126456051843126)) (node (lf 125905692598437) (lf 13758931085) (lf 3195139) (lf 125905692598437)) (node (lf 3288719375) (lf 14698569883) (lf 3391835) (lf 3288719375)))) (node (node (node (lf 2483200005) (lf 106114751783081) (lf 123709957996704) (lf 3391859)) (node (lf 29138736029701) (lf 4094124083) (lf 1117020815994978472) (lf 12214255651)) (node (lf 88521223397525) (lf 8412634141899923931268) (lf 16712130775) (lf 15301640259)) (node (lf 127005875364007) (lf 123709085556881) (lf 3522847) (lf 127005875364007))) (node (node (lf 11208302727) (lf 93089501971846011145191444) (lf 1062977070778040484) (lf 3506559)) (node (lf 30238650343447) (lf 106115557073053) (lf 7584211047) (lf 109962437656616)) (node (lf 123705863954589) (lf 8486466154191170060422) (lf 16980599003) (lf 123159664394326)) (node (lf 89464347826477860678565896) (lf 1605780) (lf 3391797) (lf 89464347826477860678565896))) (node (node (lf 84122371432583) (lf 93696104703966975552176150) (lf 62129454243941) (lf 92369177608216)) (node (lf 100615985488007) (lf 864796144299327646) (lf 1007667) (lf 126455917625396)) (node (lf 303139) (lf 12175328519692063703106) (lf 991345) (lf 917611)) (node (lf 11879686309) (lf 1108007568553853078) (lf 3490121) (lf 11879686309))) (node (node (lf 96216999387271) (lf 35737953558569) (lf 66528037642281) (lf 117658213859356)) (node (lf 84628054252200188107194376) (lf 680003) (lf 8121131109) (lf 136351656640566)) (node (lf 125906229436549) (lf 14027448519) (lf 3326211) (lf 125906229436549)) (node (lf 11879702695) (lf 6510338135) (lf 3391845) (lf 11879702695)))) (node (node (node (lf 13221568645) (lf 106114751733905) (lf 15504023779) (lf 3375481)) (node (lf 10537312403) (lf 16845856923) (lf 1958123) (lf 15033172003)) (node (lf 86441664369572614550798358) (lf 47833655336967) (lf 16577650871) (lf 917571)) (node (lf 1035927981531660455) (lf 6107619411) (lf 3309863) (lf 1035927981531660455))) (node (node (lf 11208417415) (lf 93091568025196665124454420) (lf 108203214782563847118798918) (lf 9663963152)) (node (lf 47832446984211) (lf 139100905906333) (lf 131407344681134) (lf 126455112319016)) (node (lf 106113677910161) (lf 99135754527527676485877828) (lf 16980590828) (lf 136353804124246)) (node (lf 1044931881915957412) (lf 103367511432038939215151174) (lf 3359031) (lf 1044931881915957412))) (node (node (lf 84122371432581) (lf 135802505322647) (lf 66528037642343) (lf 10201096216)) (node (lf 6715326495144419672198) (lf 35738356260913) (lf 111830139851395718072385586) (lf 138550545711156)) (node (lf 1351717) (lf 1695939) (lf 925761) (lf 16912449643)) (node (lf 11611185293) (lf 66526426882121) (lf 3342667) (lf 11611185293))) (node (node (lf 6493974569610265067656) (lf 66524279136281) (lf 128108608659657) (lf 10603487262)) (node (lf 87971199107220) (lf 1728707) (lf 7852564533) (lf 109964048269376)) (node (lf 30239724216359) (lf 14966972615) (lf 3547567) (lf 30239724216359)) (node (lf 12819226791) (lf 6376054863) (lf 3539301) (lf 12819226791))))) (node (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 123710025162911) (lf 3506535)) (node (lf 10403094675) (lf 66524279119897) (lf 136904835899593) (lf 10603749406)) (node (lf 17044376608787) (lf 11953832472922519257092) (lf 974951) (lf 12885819456)) (node (lf 56628540137479) (lf 62128917192777) (lf 3424537) (lf 56628540137479))) (node (node (lf 1105927) (lf 3557187603) (lf 107598678058756990325784612) (lf 3187075)) (node (lf 12147957909) (lf 106115557187765) (lf 68726792429645) (lf 16643981347)) (node (lf 1318945) (lf 127008023060679) (lf 2040054) (lf 16913031292)) (node (lf 31339370061861) (lf 1728659) (lf 3522857) (lf 31339370061861))) (node (node (lf 40133852209159) (lf 846776247694688404) (lf 9076870068535266394310) (lf 9664225296)) (node (lf 87421443301511) (lf 4228309039) (lf 111225344864161882050265136) (lf 100067638165556)) (node (lf 106113677893777) (lf 99135754527527676485861384) (lf 909375) (lf 126459138850916)) (node (lf 1532079) (lf 103367511432038389123694614) (lf 3547567) (lf 1532079))) (node (node (lf 6198790635083801870468) (lf 1107986125593821334) (lf 66528037642341) (lf 15771828248)) (node (lf 1253401) (lf 106115624304800) (lf 2056419) (lf 117659958689846)) (node (lf 55528894275589) (lf 14027432133) (lf 8121098337) (lf 55528894275589)) (node (lf 1433647) (lf 14967070931) (lf 3490135) (lf 1433647)))) (node (node (node (lf 106662426886276) (lf 62126769446953) (lf 15101313232) (lf 3441009)) (node (lf 1220629) (lf 66524279021593) (lf 1117020816129425576) (lf 138549069316126)) (node (lf 981886983818403986) (lf 13490495621) (lf 7986798647) (lf 14362001475)) (node (lf 127005338443943) (lf 123709085573321) (lf 3375389) (lf 127005338443943))) (node (node (lf 4765048839) (lf 12148170899) (lf 128108474179749) (lf 3383707)) (node (lf 6641530511650192507012) (lf 106115557138605) (lf 1067481769849749676) (lf 105564391079976)) (node (lf 18143888220177) (lf 8486466157489772093634) (lf 1024123) (lf 13422690376)) (node (lf 89464347790445215167578120) (lf 1720468) (lf 3309867) (lf 89464347790445215167578120))) (node (node (lf 40133852274697) (lf 93694038668630720082395158) (lf 9076870068535266164902) (lf 138548129792016)) (node (lf 118209782161559) (lf 106115691372719) (lf 974931) (lf 109963242962996)) (node (lf 123708011454617) (lf 1044945627757707400) (lf 1024113) (lf 15435956326)) (node (lf 4094042157) (lf 999917328870719638) (lf 3375433) (lf 4094042157))) (node (node (lf 1171471) (lf 31339772813353) (lf 66527500738601) (lf 10469269532)) (node (lf 84628054252200188107210772) (lf 1597507) (lf 1859763) (lf 12214689846)) (node (lf 125906229469349) (lf 15906480269) (lf 3227907) (lf 125906229469349)) (node (lf 7449485359) (lf 1126021967331868826) (lf 3318163) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 106114751783057) (lf 15101198496) (lf 3506547)) (node (lf 29139004465157) (lf 12819341499) (lf 893035) (lf 12885426211)) (node (lf 103914386186389) (lf 1630279) (lf 16712130743) (lf 15435874371)) (node (lf 127005338427527) (lf 123709085524113) (lf 3178789) (lf 127005338427527))) (node (node (lf 13355786375) (lf 93091568025198314593337380) (lf 1044961022799544484) (lf 3539327)) (node (lf 47830836387863) (lf 139101174472877) (lf 7449927759) (lf 117659019165736)) (node (lf 88521357598865) (lf 1646665) (lf 16980598971) (lf 125358687682646)) (node (lf 97318121808009) (lf 1761367) (lf 3473717) (lf 97318121808009))) (node (node (lf 92919001325703) (lf 93696104730989123407757334) (lf 66527500755045) (lf 98966247473176)) (node (lf 118208171532423) (lf 864796144030826654) (lf 811091) (lf 15772057652)) (node (lf 319523) (lf 1695949) (lf 991329) (lf 1925232)) (node (lf 12685025453) (lf 53332287348809) (lf 3539273) (lf 12685025453))) (node (node (lf 96217938927759) (lf 35737953558553) (lf 62129453998121) (lf 10469900316)) (node (lf 88520954929289) (lf 811075) (lf 8121131061) (lf 138550679928886)) (node (lf 810742502202318980) (lf 14966989007) (lf 3350935) (lf 810742502202318980)) (node (lf 12819243183) (lf 53332690001951) (lf 3424613) (lf 12819243183)))) (node (node (node (lf 13221601413) (lf 797232803100295312) (lf 1053968771944571074) (lf 3408249)) (node (lf 12147925139) (lf 1548349) (lf 2056427) (lf 15301640227)) (node (lf 86441664369572614550765582) (lf 56630687948871) (lf 2039929) (lf 1597552)) (node (lf 1035923583082487942) (lf 5839151123) (lf 3375401) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 93091568025198314593222676) (lf 108203214782563847118798886) (lf 92368640737296)) (node (lf 47832447049751) (lf 9298010295745849426076) (lf 7584211053) (lf 15771959336)) (node (lf 123705863954577) (lf 99135164195684672269221896) (lf 139105000063164) (lf 138552827412566)) (node (lf 1044931881915957384) (lf 103366625961301253300994070) (lf 3408183) (lf 1044931881915957384))) (node (node (lf 92919001325701) (lf 135801968320663) (lf 62129454243913) (lf 13087473688)) (node (lf 7895918115861830975622) (lf 106115691421857) (lf 2056439) (lf 105565330604086)) (node (lf 29140078370853) (lf 1794255) (lf 794689) (lf 16913358972)) (node (lf 15906218149) (lf 48934106505241) (lf 3359063) (lf 15906218149))) (node (node (lf 7674638247921714299016) (lf 35737953542185) (lf 128108608659625) (lf 92369580261406)) (node (lf 84122707067016) (lf 1859779) (lf 2023543) (lf 117660629778496)) (node (lf 56628003282983) (lf 16040714439) (lf 3383707) (lf 56628003282983)) (node (lf 11745419407) (lf 6376054815) (lf 3359079) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9e18d83d70779 0x1da602a805d001d 0x98613084e504d1 0x3a134c22b04c9) (w 0x17d23b5c05900c2 0x133c1df476d8c56 0x15fc2ef83bf878a 0x133e07983c58b06)) (q (w 0x177a035c36d00d5 0x1dc62e7876f8c5e 0xc6c2328343077e 0x110426c82548ee7) (w 0x15e42bd86050b86 0x60c1df85e50bce 0x15e6288831b08ca 0x160c2bdc62f0b79))) (q (q (w 0x1dd611180ef04a6 0x704163817d04a1 0x15c42cb85ad02d2 0x42b4856f0ad6) (w 0x21c08641698a16 0x1dbc2c14115822a 0xf022b5c3c10ad3 0xeba2cbc4d109b6)) (q (w 0x1de629e877789d2 0x1dee05f822304a5 0x1df604c80a3001d 0x1dfe06180c7001d) (w 0xf3e1e784e307a9 0xec21eac4050646 0x8e23c0c0ad061e 0x14f436e47838126)))) (q (q (q (w 0x1e1e29e87648f0b 0x1e2629384df0a79 0x1d1438581410d1d 0x1e3609d81008f17) (w 0xb3616682d30395 0xeba3c7c1390201 0x5043844791814e 0x13723c9c7430d1a)) (q (w 0x148a309c57f0c26 0x16aa3cac5130902 0x18442f245ab8c52 0x15ec2d947978c0a) (w 0x1e6e246852a8f33 0xf4a3cec48b0865 0xc241d6479f864e 0x1e8e19483ce8f43))) (q (q (w 0x9423d2c2190395 0x133411a47a78b7a 0x29c3554235847e 0x17fc317860a847f) (w 0x1eae05386c68f53 0x1b623d6c0a70db9 0x17bc2ed47af814e 0x176e0e083550b5e)) (q (w 0x149a3d8c5150a4d 0x27c00747b38a2e 0x1ede15985408f6b 0x1ee62da862b0c3d) (w 0x15023ddc3a3075d 0x14dc0e542bb8576 0x1efe0ea81ca8f7b 0x3a3e0c62b0b69))))) (q (q (q (q (w 0x17c42dc47c38e46 0x1f1e0c682608f8b 0x1b4e369814f0d91 0x17fa3e4c4a10a89) (w 0x1f362f987cb8c5e 0x7023e7c53507dd 0x137c2a045af8b5e 0x32c062800e8fa3)) (q (w 0x1ed605687b48fa7 0x9423eac3a307a1 0x7d417147d78586 0x144c29142e383fa) (w 0x17a2222c4450fb3 0x1f6e2e283c70afa 0x3a3eec30d086d 0xebc1e88023010a))) (q (q (w 0x1f7e1d183e9075a 0x42d6861b0add 0x10dc0ef84b08fc3 0x14e427947e38866) (w 0x1f9611182368a73 0x1f9e28483f50779 0x72a3f4c22304a1 0x109a156c2ad057a)) (q (w 0x15dc2ba42bd82c6 0x15de2f885e68aeb 0x58c0d645e78b86 0x128c37947eb88d6) (w 0x179c1df47ed8dd6 0x1dee288877a8fdf 0x17522f3c5e704a9 0x15f42c645d58be2)))) (q (q (q (w 0x15c42b780008b1b 0x15c62bf87a68adf 0x1e9e0fe81f505c9 0x169a3f8c22b0481) (w 0x15f42e245a78afa 0x1fce0c781ca8b8b 0x7022bec57d0b75 0x16b40e045bb8fc2)) (q (w 0x1f8623887488b5b 0x72a2ecc5d906a9 0x18ac2c247f5854e 0x83c3f545b58b6a) (w 0x1fde0ed82428fd7 0x16242e9c6110ba5 0x1fee25584348ff3 0x1ff628580b504ad))) (q (q (w 0x168a3ffc76f0b65 0x179c1e145a38c22 0x200605883be8bcf 0x200e36f82890d59) (w 0x200c13b82790d5d 0x95c268824e9007 0x95e05b8682849f 0x952402c55b0e0d)) (q (w 0x7400748078446 0x202e18984369013 0x952406c025001d 0x8e22bfc57f0b7a) (w 0x1326264858b0f8a 0xed22dec7f901e5 0x18bc2cf47c58626 0x179e28885e6901f)))))) (q (q (q (q (q (w 0x1fd2032c0650205 0x49c20947f5855e 0x1e663cc82389023 0x1092409c3a30761) (w 0x131a40ac23b09b2 0xacc1c286f70fda 0x9400d8243069a 0x205e37981790042)) (q (w 0xacc40cc54f0ded 0x50416c481b8de6 0x70c0e282ed05ca 0x90440b881d83aa) (w 0x5e2307c60f1036 0x205e1218021103a 0x13e4212481d9036 0x90415986f70fda))) (q (q (w 0x180c21f81a3103a 0x12d430786210bee 0x13fc37586f30836 0x149c229848709ca) (w 0x1b1c40186ed0a56 0x68e13c82830342 0x68a2fbc54f0db1 0xffc1df460f8f66)) (q (w 0x10f23f6c3df0636 0x1bca40ec3c309ae 0x504208481f8a9e 0x1fb41df868307e6) (w 0x1fd2410c31b07be 0x208e17582e7042e 0x209629384e30759 0x10b412048278602)))) (q (q (q (w 0x149c26f84e50a7e 0x209c1a1442d8a56 0x20842ef862f0b9e 0x1b9418d83df0162) (w 0x13ac0ea82409043 0x3b2414c1d90a7e 0xb322b4c7ed0ad2 0x904173881702e6)) (q (w 0x20b604f83ae9057 0x4940908403021e 0xb4e16982eb03f2 0xec42c1808f01d9) (w 0x1dcc2ef83010c5e 0x2dc09483ff0fda 0xb4a417c3df00a6 0x19c441786830282))) (q (q (w 0x1bc415887f5054e 0x1a0c0a0882a85a7 0x90c0558671105e 0x149c27184e505a6) (w 0x14c3d886e71042 0x1bc437686e508ca 0x183c3d986c71006 0xb4e13c82830342)) (q (w 0x183e12280250761 0x354271800f0f6a 0xb44130826301a2 0x1fa068c22b0e46) (w 0x1bc398864d072e 0x47c0218053009a 0x18842c1859101da 0x1fe2ef85e30c5e))))) (q (q (q (q (w 0x152c2f1c4b50ec1 0xe5c1a6482189a6 0x10c02683010c9a 0x160c2f980ed084e) (w 0x132c410862d0c5e 0x1fc3f683c10e62 0x106c1ff80b70a1a 0x42c2ed462d88b6)) (q (w 0xe0420748218212 0x20ce2a787649063 0x72c0ef87610a8a 0x1fc43ad82cb059e) (w 0xa0c36d82790dea 0xc341d64835851e 0x14c1ef8568906f 0x7540bc88370e62))) (q (q (w 0x20d413184e305ca 0x2ac05686790252 0x6843f88243011e 0x1a3405b822b0ea2) (w 0x1b6c13c86f501a2 0xd3a2b4c28f0506 0x153c3b0434f891e 0xa3c41cc765091f)) (q (w 0x1b6c38485690566 0x15a614782d30506 0x72c0b8c1710fe1 0xb2c16787c30fea) (w 0x99c13180db01a6 0x8ac2b4873d0a3a 0x1d6c38486db0dea 0x9e4147828305a6)))) (q (q (q (w 0x34c0b887c285a7 0x72c3fa826701b6 0x98c165875b059e 0x18c20b8c22b0a36) (w 0xe3c41845698c42 0x1e1a41dc75b097a 0x114427387610a9e 0x1fd43f881df1076)) (q (w 0xb2c3ad82cf0396 0x1c24115851b04c6 0x7042d585988f0f 0x6bc08481f30316) (w 0x169408f811d0a96 0x17c426985910c62 0x161c2c583c10c42 0x1d6409480ed00fe))) (q (q (w 0x7ce1ff85090d4e 0x11c40f980ab0cf1 0x1cc4013805307be 0x2143c3874b01be) (w 0x7741218173011e 0x1cf43f8815d03aa 0x1fd40e581cd02e2 0xb4416582cf0d1a)) (q (w 0x99c13180b10582 0x1b6c37a822b0a36 0x10ec073875b0e12 0x11ec20e844c82e3) (w 0x144c29341f38a26 0x1400180de88e3 0x16ae3d886e68b4b 0xa0c169847102e1))))))) (q (q (q (q (q (q (w 0x1b420b8c279051e 0x9440942d38f62 0x7f413280d30f86 0x91412187f50326) (w 0x2b428e822b0eb6 0xeac1e947878db6 0xf4a409c51d01a6 0x1f0a41dc51d0746)) (q (w 0x20fe01e883d81a6 0x1c2439e87871076 0x5c414782830f66 0x7f43fa88348f0f) (w 0xa3c3ad82830db6 0x20dc4178730906b 0x169406f8179074e 0x68420681410f26))) (q (q (w 0x76c38483b701ce 0x21061d387c29077 0x6543a8883b05d5 0xac43fa867903ea) (w 0xf43da82450486 0x1c24391875b04ca 0x1ed41d7483b8456 0x50417348438e46)) (q (w 0x6bc40785de908b 0x1cc402984650fda 0xb940ea8179106e 0x574422868d016e) (w 0xc0c987f50fe2 0x1d6c0bd81a11086 0x20ec271851b0ea2 0xa0c38486db106a)))) (q (q (q (w 0x177e3c38171051e 0x1e1e159875f0fe9 0xaa615482b50395 0xad637e84870e05) (w 0x14a22efc7b30bbd 0x138c41746fd890e 0x50433885270d06 0x1e9c37282eb0562)) (q (w 0x1bb40d181f503fa 0xa0c36385ab033a 0xa3c37a81a11006 0x5e4120419d84f2) (w 0x6720d1c1c5045a 0x9e414786f508e2 0x3b20b8c1710bbe 0x9020cec3450ff2))) (q (q (w 0x20bc34145df902e 0x10540a481410ce2 0xcdc197837d06ea 0x1bb427183b705f6) (w 0x206c2ef432f8a26 0x139419786e5090e 0x16ac293852b0342 0xa3c14186f50d8e)) (q (w 0x1ed4121432f84f2 0xb3c01f85ab8fea 0x8ac17d826304ce 0x16ae0ca85aa8e07) (w 0x8ac17d87030082 0x99a3fcc7b30eb6 0x9a240dc03f0082 0x67c0ba82cf107e))))) (q (q (q (q (w 0x206c3ad8703048a 0xf2429c48358456 0xb3c3d382690566 0x8ac40d819f038e) (w 0xbec41a841f0e06 0xcd41af87b50eb6 0xbec0d087f90666 0xcdc115881b0f66)) (q (w 0x21401087c28667 0xf2611582430fe2 0xcca1bfc37f0979 0x176a199c32f051e) (w 0xf2220fc4b70972 0x98c13382cf0fea 0x1ecc115881b0eb6 0x1cf225cc28f065e))) (q (q (w 0x3a41cd83a30786 0x5e401281af0762 0x6843da824502ba 0x18442cf85e5051e) (w 0x17fc30280b10c5e 0x70c167844104d2 0x67c283841b08b6 0x1ecc11581a10ea2)) (q (w 0x3a6210817b051e 0x206c3ad82fb0b55 0x5d442041af8456 0x1ed418682450762) (w 0x176e26b84408b57 0x6bc07485ab0e95 0x8ac40d82fb062e 0xcbc3d983330e62)))) (q (q (q (w 0x3a60b884b9051e 0x188429786310a95 0x10f429f86030eca 0x1d2c2f1841b08b6) (w 0x1fd43f8817303be 0xb2c16783ff0396 0x344130868d0582 0x1ed20d7c7b30eb6)) (q (w 0x940bc433385f6 0x12e612285ab0762 0x1040cf81c30666 0xbec18b81a1035e) (w 0x6be3d987510456 0x75433c812900fd 0x1fc404780ab03ba 0x1fb40e587f50486))) (q (q (w 0xb2c16780b707fe 0x344130868d0582 0x1cc419a83df0082 0x1d6c11582fb035e) (w 0x1063d9873d0ea2 0xcd419982af0971 0x1474020803f0792 0x137c27184ff0a36)) (q (w 0x68411587b301d2 0x5c419782fb051e 0x5c43d9832e8083 0xa3c14180410db6) (w 0x1c243d988028083 0x1060d0828f0082 0x912074c0350201 0x5c605181030036)))))) (q (q (q (q (q (w 0xf1a0d7c13b0efe 0x17042f2825909b6 0x152c26a8258865f 0x188430886310b82) (w 0xad219ac6030c0a 0x110c21f831b0836 0xffc38384b5066a 0x6bc34282c9056b)) (q (w 0x12e622986fb0162 0x114c16480bf0569 0x16ae05380fc856b 0x12e415a86850276) (w 0x1b7c0c1826f0d92 0x13fc28a85170dfe 0x196c382852709ca 0x19b215ac52b0082))) (q (q (w 0xb3c15446318a9e 0x20aa342c2eb05da 0x1c0e0a082cd055e 0x114c22184b50cd1) (w 0x2fc1ff832e8ff3 0x18c4334432f8592 0x50441586318566 0x1814308832f0ca2)) (q (w 0x60c33381a10ff2 0x18c42ef46518cb2 0x194418d8661090e 0x198c32c826f0cae) (w 0x139427f85150a2e 0x194629581a10a4e 0x1a3c16483ff0669 0x16408080b1035e)))) (q (q (q (w 0x91420d877d087e 0x1c9c24381790e9a 0x5c427f84530e66 0x29c122433589ca) (w 0x484201810e8ff3 0xbac04c81f9024a 0x7e62a783348243 0xacc15784b5029e)) (q (w 0x20d61c98416866b 0xadc41a84af0f09 0x1b3c243854f0dba 0x137c0a783350dae) (w 0x20d40ec84ae866b 0x121c2a786dd0a7e 0x20fe26f86d70d9e 0x205c0ea842d03f1))) (q (q (w 0xcd4176883f0482 0x145c272814f096a 0xcd608583e483f3 0xabc0bc87af0489) (w 0x68439784870bbe 0x13940a781710a2e 0xacc21685de902f 0x7e440b86d8885b)) (q (w 0x7e60c181a10636 0x1cec2a7842d0e7d 0x13940d081f90da2 0x14ac13785170a2a) (w 0x105a0fcc0410ca2 0x18ac30684c7070a 0x53c37984b50bea 0x183615985de8beb))))) (q (q (q (q (w 0x58c20d85f50849 0x1bac0d0860d0d8e 0xadc25787888beb 0x14fa40bc5170de2) (w 0x17d440bc8170942 0x13940a7883509be 0x183436384fd0a2e 0x1bac379854f0dee)) (q (w 0x1b9c18d86e5090e 0x14ac22981a103f2 0x145427280410ca2 0x183436341f98a2e) (w 0x108427c84fd0dee 0x5e43d582448beb 0x1b1c0b885df055e 0x177e210814f0342))) (q (q (w 0x44c2f5862f0b1d 0x44e1ce810b066a 0xcd62a585690c05 0x10922b4c517103d) (w 0x17fc31785f3102e 0x124425a8835087a 0x58c2b486f70de6 0x108420d85f50bbe)) (q (w 0x53c29584530342 0x139426f80410ca2 0x145c15a81f909fe 0x1e2421588248843) (w 0x1bcc2a786f70ad3 0x145c29584210dd6 0x137c3c887848843 0xe1426384a109c6)))) (q (q (q (w 0x110c2ff862f0c16 0x105c22984ff096a 0x1394216458f829e 0x177e36c842d8a2e) (w 0x1d8a2f5c6110c09 0x9622c7c58f0bbe 0x110426c84d70fb6 0xcbc16486110c0a)) (q (w 0x114c39d80bf07fe 0x177e0c1851509fe 0xac415381210fe9 0x6bc415870301fa) (w 0x53c3ab871f0d16 0x139428b81a10bbe 0x9bc2c785f70a9e 0x6840fc84210306))) (q (q (w 0xad402086510a56 0x7e620384148243 0x8f215ac80f0bfd 0x89c04883c70ffe) (w 0x1cc2dd4091873e 0x47c084810700e2 0x149a038c12b023a 0x1e4436a40738242)) (q (w 0x138c28b86ed04de 0x10403986650a4e 0x1cfc1ff868e80e7 0xd400c8068820f) (w 0x42608080fd04ce 0x3f2090c6110bf1 0xec2210c1010032 0x294081858f803a)))))))) (q (q (q (q (q (q (q (w 0x17d600e83b48bbf 0x90a039c47100e5 0x2643b445f9814e 0x5360a6810101fa) (w 0xb342ffc1f505d5 0xb32301c2af0fea 0x182e17382ed0436 0xb3410b8077040d)) (q (w 0x182c15787f50c06 0x183627582428c07 0x2032317c54d0cd9 0x19461d783b50116) (w 0xa1432b82b30c5d 0x150433646658cd6 0x98c375c4df0a9a 0x196411582cf0f4e))) (q (q (w 0x1c0e142865704f6 0x19b23c2c2cb0395 0x77c2a687db8a8a 0x196414286570fe2) (w 0x1c0c33381cb04f6 0x8ac37582630596 0xa1432b827b0cb2 0x1f6c2a6866a8fff)) (q (w 0x199c0e587f103be 0x195c13d86590596 0x19ac3328703050a 0x146c04282688fb7) (w 0x9a2406c19f001e 0x84406803d0dd6 0x1ffc3ed87f10486 0x196411586650e06)))) (q (q (q (w 0x19ac142827b0cae 0x1040d0865f0cb6 0x8ac2fc404180e6 0x3a601e80e88cbf) (w 0x684171865f0336 0xd8429c465f829e 0x1f4a17fc2fd05fe 0x72417f853982e2)) (q (w 0x72612f822b029e 0x7243fa871b0a71 0x8ac15382b3029e 0x7240a780fc8393) (w 0x8bc40483b08393 0x17fc3fa453989e2 0x9ec0e486f10bff 0x1d6c2ff41c9829e))) (q (q (w 0x197c05381c9029e 0x8ac01a819a8393 0x66a07cc24301f2 0x66e0fe825b007a) (w 0x127c24d853f0ebd 0x1fc417681d50396 0x29c07c41d58f0e 0xd43be40f9829e)) (q (w 0x1fd438d80fd0202 0x1cba07cc14f01f2 0x3e212dc73b0636 0x6840e481fd0336) (w 0x1d6c13d86f081f3 0x7260fb87be8337 0x7522ffc2b30ded 0x75616782cb0a76))))) (q (q (q (q (w 0xbfa32fc14f0b55 0x197c3e9825d0e36 0x8ac0b882cb03aa 0x29c1d841d5829e) (w 0x1f4c27182f905ff 0x5c40ea826104c6 0x1eda0eac14f0456 0x7dc41481cb0536)) (q (w 0xa6e15982e705da 0x1d9232fc14f0dee 0x53c32f827b0536 0x66e16d80730336) (w 0xd1a14dc42f05fd 0xda420b465f8716 0x15d62ba80008ccb 0x123a375c1830ea1))) (q (q (w 0xf3a378c2db00e6 0x153437847038802 0x3e40ea419b8336 0x3e60cd82db00e6) (w 0x66e23a846f0e91 0x29c17e82f90761 0x53c0b885ab0fa6 0x194412241d58456)) (q (w 0x40c01987230a72 0x10bc0bc4539829e 0xec40b88245085f 0x14ac29384e309ca) (w 0xbb415781a10a72 0x14e607c8209029e 0x14e2040c3970101 0x2fc3454539814e)))) (q (q (q (w 0x14e42d546518de6 0x15342ff4539829e 0x9ec104814f05da 0x3e607c81d50a72) (w 0x99a0eac20104c5 0x806115826903fa 0x9a6384855d0ec1 0x8040e5453981f2)) (q (w 0x10fa2d5c4df0a6e 0x138c3c845ff8836 0x1c6e2aa87068de3 0x14e629c80f90516) (w 0x12e23bec7f70489 0x1bfc38286df034a 0xc07244b980e6 0xa6c0bc46ff800a))) (q (q (w 0x149a14dc2450efa 0x1eac14d47058fa2 0x9d437181af0dfe 0x3e411981a10972) (w 0x139427187b10a56 0x149c28b851309fe 0x84438341af8a72 0x1bec039814d0c8a)) (q (w 0x3e60d7853901f2 0x3e413a855d0de5 0x3e629c85270a2e 0x11020a6c1f504c1) (w 0x6be286831b0836 0xb3c0e581df0a89 0xacc17282410596 0x199c317829b8456)))))) (q (q (q (q (q (w 0x84433444b98412 0x82417245398c72 0x196c25c86588c5f 0x3e4020828f04f6) (w 0x12e43d987088973 0x19163d9866a8c73 0x97e167825f1075 0x9141d8830d02f1)) (q (w 0x106c3e684268ccf 0x1d2c18085ff09f2 0x81c41b834f0966 0x1ed401c803f0066) (w 0x1d4441787310cce 0x138c28d868d0b4a 0xb3c12f826301a2 0x1c8c3b286790fea))) (q (q (w 0xac4159822b0eb6 0xedc0d08645055e 0xe8c30740d18a12 0x34c007822b015a) (w 0x1c8c068873d01b6 0x18e40d581a70f66 0x10410481a50972 0x8443b140d181f2)) (q (w 0xcd42ff425f8c9e 0x20219ac5e30563 0x1d84108864d02a2 0x129c41040818412) (w 0x47c08e842503da 0xc6426b85910bf6 0xefc1e086210be2 0x3b403f85870b16)))) (q (q (q (w 0x13e4040873107be 0x7340ee81730e96 0xb2c16783ff0396 0x98c34681290582) (w 0x35401c80330cf2 0xf2404780ab007a 0x8ac28482430482 0x1c843ac866b0162)) (q (w 0x1d6c14d87650d4e 0x36c1e440398412 0x18bc12e80390e7a 0x69c0d480d10f66) (w 0x12e407c80410356 0x64c42140398c72 0xb3c100826109c6 0x1cc203fc75b0fea))) (q (q (w 0x20431680d187be 0x66433c87510252 0x2ac01a881b0076 0x7740b9874b0f6a) (w 0x8241218241011e 0x1a3416087230456 0xb3c16581cb05a2 0x1ed201ac75b0c5e)) (q (w 0xe8c12183d31036 0x8ac13380350e7a 0xcd201ac7230cd6 0x1d2c2a087650a5e) (w 0x1d4439e817307fe 0x13fc28d851d0482 0x1a340e5803509be 0xb0416882cb059e))))) (q (q (q (q (w 0x1d6c115807f0c5e 0x69c01c86390f66 0x3e402081a50356 0x200c32d40358972) (w 0x19ac13c86f48073 0x38c00480e08077 0x50416682ea80ff 0xbb40a885388103)) (q (w 0x1bda06ac2090c62 0x149c0d0842d103e 0xe401d80d504f2 0x68402084b9006a) (w 0xa2c322403581f2 0xa2407c82750cb2 0xf41314035806a 0x2941d7403981be))) (q (q (w 0x10613184f10077 0x1f4c02084e30075 0xb3c17581f504c2 0x1b2415b82ab0396) (w 0x1b34145840d0da6 0xee01a82850dae 0xec020c54d0db9 0x72a01dc285006a)) (q (w 0x40a06ac2b70556 0x10206fc0a50bea 0x1dac08484eb0a7e 0x1f4c07e81010136) (w 0x72c10d81d901be 0xbb417382cb059e 0x103436986c90342 0xa1436b86cd0516)))) (q (q (q (w 0x14fa020c03b006a 0x15340e586dd03b2 0xbb417382cb059e 0x1b2402084df0dae) (w 0xa14145840d0da6 0x1d4201dc03b006a 0x71c15f404188a2 0xc5c02040e18386)) (q (w 0x1c8c06f87d28083 0x1b6c13f8709029e 0xbaa06fc03b006a 0x20e2071c2cf029a) (w 0x53c06f80e301aa 0x1b6c13f87090eb6 0x151207cc03b006a 0xb9c16581cb03b2))) (q (q (w 0x3e4176875b01c6 0x1b6c13f8709029e 0x20cc06f803b006a 0x177a01dc03b0ec2) (w 0x1ecc01d40df89c6 0x3e62e385948077 0x3f4080809b0ed1 0x1b6c13d86c68213)) (q (w 0xa1413786f4823f 0xe5c20b411f823e 0x1a043bf8108829b 0x110c3028611065e) (w 0x12d40a686cf0636 0x149c28980df0daa 0x144436c82110c82 0x6ac20686d30d9a))))))) (q (q (q (q (q (q (w 0x1b1c13a8073034a 0xb4c01a803b023e 0x42601a803b023e 0x2064412842b0a79) (w 0x149c26f85130922 0x53c29581a1029a 0x1bcc10886430dbe 0xd408f827f00e6)) (q (w 0xee084826f0076 0x1ce32b828f0db5 0x1cc14282830cd5 0x9e43d986c680e7) (w 0xd401d80730cae 0x9bc3d986588213 0xec03981090506 0x10c42574035806a))) (q (q (w 0x13c41b582450efa 0x29c3c883b50ef2 0xec24d87788077 0x11d4397403b814e) (w 0x7c035410988f2 0x47e17d833080d7 0x12f20c9c2f90629 0x126c2574199893a)) (q (w 0x69e24d84b0834b 0xdfa0d4c5150a45 0x55c0c541ab893a 0x6260ab81888317) (w 0x6ba0e6c2f1060d 0x14343b341af88b2 0x7b628587d683bb 0x1fb20fac27f0fd5)))) (q (q (q (w 0x142c1974201816e 0x98609e860a84bb 0x44a13ac3610fbd 0x126420f411387f6) (w 0x9fe09e860284f7 0x20b4c15502d1 0x15b400042858ae6 0xc62c080308003)) (q (w 0xd520e0c5a90381 0x17b41f242898bba 0xa3e30a84dc8517 0x137214dc61909b9) (w 0x18ac14542bf8c2e 0xa3e315828e8517 0xc2183c5f10b15 0x189c0e040318be2))) (q (q (w 0x631480008383 0x172218ac61b0b35 0x17bc2e5432f8c36 0xa162f782848663) (w 0x3a19ac35d001d 0xbe400742fd85fa 0xbbe177800e85f3 0x3a17dc2fb001d)) (q (w 0xd84007434f86b2 0xd66359800e86ab 0x3a1aec727001d 0x1c4400743618e3e) (w 0x360068362801f 0xd8a003c00706c5 0x137c13a400b8016 0xd8e0b1881484eb))))) (q (q (q (q (w 0xbf21bfc1630851 0xebc1da83a7061e 0x89c11285ba8793 0xf9611a823902c2) (w 0x1c005800d0f85 0x146c226441f8eb6 0x171412944298322 0x6940f18540885b)) (q (w 0xed41b584e908f3 0x8e2248c779075e 0x2941ac449d8f72 0xc742b744af8136) (w 0x12c61e083bf073e 0x12ce23384730e55 0x115e22b84670e9d 0xbe223cc4790a79))) (q (q (w 0x3141ac44b9874e 0x86c3c244bd8196 0x137617682e7042e 0x85c29cc2cf05d5) (w 0x90226ec4dd01aa 0x68c116856d8042 0x15040ec87bc8347 0x6142dd41d98a8a)) (q (w 0x77c0bc417f82fe 0x13ac12082430042 0x72a0c2c5450a82 0x10fa10dc21b042e) (w 0x8b620d84b50306 0x6b22b9c1830bfd 0x1d2a2c0c15702aa 0x1b223ac47508d6)))) (q (q (q (w 0x60c220436d86da 0x27c05682ee8b0f 0x8b6285822c8b17 0x10f22c8c18104a9) (w 0x1a7a2cac41b096a 0x166e0aa815b084a 0x47206bc0d70f45 0x128c21140f981f2)) (q (w 0xbc417b87150e4a 0x169616082e8823b 0x16c22d4c0db1079 0xf320e0c2130382) (w 0x15d42e64213864e 0x8ac1214327839a 0x147406c87d48b63 0x171e26c844081b3))) (q (q (w 0x17260ab81550361 0x17fa016c02d0881 0x16c20f7c1ef03d2 0xac01645cb8566) (w 0xb62c686248057 0x1fc22e6c0530361 0x13ac2a045dd8566 0x91e15982470bbf)) (q (w 0x3d22f1c0530689 0x540d845ed80a6 0x17be00682fa802b 0x34003800b001d) (w 0x16a41e8400f8e72 0x1df433345a98a3a 0x17c63c0822f013e 0x147419480db07a5)))))) (q (q (q (q (q (w 0x17d622886ea81b7 0x6ca2fdc50f0ae5 0x174c1a345ff856a 0x180e07983890b12) (w 0xd0a302c4e90759 0xdcc2204343860a 0x143c20d845b0ae6 0x15443b243738306)) (q (w 0x182e1d187a08ae7 0x183e2ad85570ec1 0x1822308c0070325 0x15c42cf46158b8a) (w 0x170c18380ea8ae3 0x186623b87e08c2f 0x9fc41182030fe9 0x192c09ec13d04c2))) (q (q (w 0xca42f742618eae 0x2c1b0427f8646 0xec22f7c757001a 0x15b4121461b813e) (w 0x18862a887628adb 0x1a22313c615049d 0xacc3824629816a 0xc0c25384228c57)) (q (w 0xdac0c944a789f2 0xbc419e870c8c5b 0x634131462f85e6 0x111c2228448831b) (w 0x10c621883b2888b 0x3f40808059095d 0x18405281028c63 0x30c06383590c73)))) (q (q (q (w 0xe3c20a46418c62 0x1e2232bc4090c8b 0x38432cc835034a 0x38629584870466) (w 0xae432dc54f0d89 0x75c360821f01c2 0x196a070c2e705d6 0x1afc070821701aa)) (q (w 0x38617582e70d82 0x9b40ebc7b30d59 0x1b12070c0e10d5e 0x1aac360854f0076) (w 0x71c16b40e181c2 0x71e16d824905aa 0x40c08080a50979 0x190407081c70d5a))) (q (q (w 0xd6404d80fc85ab 0xb540308059097a 0x190407081c70d5a 0xa5c10f82ec838f) (w 0x1ecc16c4297838a 0x1b1214bc14d052e 0xa5c0e1854f0cb2 0x71c357852b090e)) (q (w 0x386360864101c2 0x40404c805906b1 0x18e425e41c781fa 0xa5e13986ad0c62) (w 0xb5603080a30205 0x22c2f841c7838e 0x8fc081805906b2 0xa5c35582d5038e))))) (q (q (q (q (w 0x1b02045c0e10d86 0x22c0a786af0aba 0x38c06a82e68117 0x12ba070c0c905a2) (w 0x3f408083d3006e 0x71e28e80cf0746 0x71c205835b0731 0x38420b841106ee)) (q (w 0xa04357814f09ba 0xec35587b30d86 0x11e2045c08b0d7e 0x137c1b480e18856) (w 0x149c2958789104a 0xec35582730d86 0x71e04586ad082e 0x1abc136803b0d55))) (q (q (w 0x22c35681c7029e 0x7427882fe8117 0x22c32d417182e2 0x1534362408b8d82) (w 0x8fe2a786c0838f 0xefc26b824d0881 0x9363b787cb077a 0x1ae4136c55b0d81)) (q (w 0x138c293408b8116 0xa5e1d383ae8503 0xb5e35d84670d81 0xbf202ec05d0205) (w 0x31c08043bd80b2 0x10ba233c055026e 0xcc081442f804a 0x1df40bc44af81fa)))) (q (q (q (w 0x176c0ee44bd848a 0x18c623986c083bb 0x18e623d841d0865 0x67a0eac20303a9) (w 0xf41ac4641807a 0xf61328263010a 0x144c23d841d0889 0x11163cb843c86b3)) (q (w 0x1e5c2204659877e 0x1a061d183ac8ccf 0x16c2217c77d085d 0xf6115856d007a) (w 0x16c63b787cb1039 0x196e36082b30cb5 0x1b120e4c2cb0391 0x149c26f8541047e))) (q (q (w 0x7243f8423f8cb6 0x9f411f86c28393 0xb9c17681c90d5a 0x196c04586550d7e) (w 0x1a262e783448393 0x13c1c584b50b62 0x1ad436083df0636 0xb62359c453090e)) (q (w 0x1acc0d181790386 0x15b412182410d7a 0x1adc29584e50a26 0x2d436187b10a4e) (w 0x1954356827d0a16 0x71a0bcc67f0116 0x77c3d986c30a8a 0x1fc416782cb0396))))))))) (q (q (q (q (q (q (q (q (w 0x18fc32d86bf02f2 0x1ae40e4814102a2 0x1f4401e417984da 0x9f42a686ad0d8a) (w 0x19540bc823f0d86 0x137201ec65b0116 0x75c361417982a2 0xf4355828704e2)) (q (w 0x1b0a01ec08b0caa 0x200c357828d0f66 0xf60458655007a 0x22e20d84550849) (w 0x10140d1c38f081d 0x55c0ac8250838f 0x75e05d83c28393 0x13ca11fc57b0c39))) (q (q (w 0x8c1d7428d883a 0x53c20842d9875a 0x13ce04980ee89bb 0xbba2b6c58b075d) (w 0xfb416c83af010e 0xcf41c3871c87db 0x162e09d8410867b 0x18fe054830f0769)) (q (w 0x184207cc0f90bd1 0x3e41e346118626 0xbba07cc2f505e6 0x1c4a32ac00d000e) (w 0x77c0bb465b8aae 0x1aae15c85448cff 0x161a28cc5190f3d 0x15022c3c2f705e6)))) (q (q (q (w 0x10c42a246ad8572 0x1abe18683b08863 0xbba359c5550e39 0x17a235cc0870152) (w 0xda4308442d885a 0x105c1e483b50812 0x43c09a86b90822 0x150429e82990222)) (q (w 0xbbc38c82d909d2 0x4d42af8712826b 0xf262408716826b 0xaf617b82f10579) (w 0x4d637c83ed0269 0x1ae408c801f0765 0x13a429b81110266 0xfb415c82ef0a82))) (q (q (w 0xe4420a4111826a 0x4d62be85fc8267 0x1502177c4e30761 0x4440878299053a) (w 0x14441e1411187da 0xf4214ec2f505e6 0x2341d743ed8a2a 0x9c4129408d810e)) (q (w 0x442308c223016a 0x154c37c408d811a 0x143c23285868223 0x1c5427c811c8d73) (w 0x1c942a7871c8d77 0x3e2046c08d0d7b 0xa7207cc2c907fe 0x2ec1ef84b5088a))))) (q (q (q (q (w 0x1ec4289870f0e2e 0x142c17b82f30a4e 0xbcc05d83c6853b 0xb24308444585ea) (w 0x1afe229852a8c23 0xbd411184fb057d 0xafe297850b05ee 0x1b1e08e87cd0b0d)) (q (w 0xf42364c3a30799 0x1be201fc3cd007e 0xdac0d246cd8aba 0x1b4e22f871c8d9f) (w 0x1b5628a83a3007d 0x14aa15fc2bf0d95 0xa7432e45698ad2 0x116438e8491014e))) (q (q (w 0x14f22b4c5690e2a 0x209426f819306d6 0x1b8e19b86d78a4e 0x43c25482990a89) (w 0x28420483eb0016 0x2fc32e86870b16 0x18242e282550176 0x1ac40c18587006a)) (q (w 0x2438c86e30912 0x1b2c11185110006 0x1c7422f87130ad2 0xfac2c546e38e2e) (w 0x45c087810d015e 0x148c26f85410532 0x15a400180090dc6 0x148a08bc7130e2e)))) (q (q (q (w 0x1de41da84e30856 0x45e08b83af0922 0x105c1f583770815 0x45c35e45698822) (w 0x49c07c41178e1e 0x1c4c28881050ad2 0x3e63878687017e 0x1042082c55d0e39)) (q (w 0x195c41a800b07d6 0x41437c43eb8282 0x1c3407c871907d6 0x1ec42388713022e) (w 0x1b1a07cc6e1011a 0x1c5438e86b109f2 0x1c942298487091a 0xbcc1ed81d6820b))) (q (q (w 0x1b2a08bc51105ea 0x1e3c05386f903ea 0x197402c80c701fe 0x181c2d38577022e) (w 0x1ac40c185870c12 0x121c24687150e3a 0x1444046852b08a6 0x1c5c37087b10e1e)) (q (w 0x161a046c0f908e2 0xf1c2f285eb0d7e 0x2fc17982f507ee 0x1e6c35840ff8a22) (w 0x1c3c046868701fe 0x11c438b86e10f62 0xbcc3f3408d81f2 0xcf207fc3d705ea)))))) (q (q (q (q (q (w 0x174c36982f105e6 0x1c341eb80ff0bca 0x1c5c3d8870f011a 0xeba046c0f908e2) (w 0x1acc39040f98142 0x1512046c08d01ff 0x101c06b41178cca 0x7d6111823881af)) (q (w 0x1e4219ec3a3106d 0xc341da43eb8746 0x14622b4c0a707ef 0x2c32a45198746) (w 0x6f40fe82ea8b17 0x162e38c858a83fb 0x162a32ac3a70d5d 0x162a32bc401080a))) (q (q (w 0xbea332c4090806 0xd9c20b46bd807e 0xeb4274853c8d8f 0x1b8e1b383690da7) (w 0x1b8c2c583a50f9d 0x1bee09d840a8dd7 0x4ec37fc7b10815 0xd6c1ab840f082e)) (q (w 0x111405d842c8277 0x1c163d8870e885b 0x1c1237fc1410dfd 0xfcc28582c3085a) (w 0xd5c20b86ff0df2 0x10b609d865d06b6 0x23c37fc281075d 0x161c38b471181de)))) (q (q (q (w 0x138c291879508a6 0x1e6c18486b1075a 0x49c38883df0e1a 0x17942c685eb082e) (w 0x197422280bb0bd2 0x10b426887050276 0xa7438e430987e6 0x1ac4229879b0e1a)) (q (w 0x197418482790a56 0x1c84370840f0276 0x143c2c3413b8d66 0x1acc29387208613) (w 0x1acc2958720885b 0x5043328414888b 0x60c37c825d0d0e 0x1b322c3c2f30aba))) (q (q (w 0x197420b8665829e 0x1ac43cd870d053a 0x17ac3d8870f0b0e 0xbcc28784b5087a) (w 0x1acc39086e105ee 0x4ee22284530276 0x1c8409d84710e2d 0xafa09dc71d0d66)) (q (w 0xcfc2ea83a50ada 0x14c37082f105e6 0xfba14ec13b070a 0xf7c38783a904ea) (w 0xfa13ac08d053a 0x1dc419f429d8752 0x1c3c28883df03ae 0xbcc0298275053a))))) (q (q (q (q (w 0xe1437082f105ea 0x137408842758276 0x44638682750cba 0x148c082c1050791) (w 0x1c3c1d4821284eb 0x9d428785110e2e 0x1acc39086e10222 0x114438b41118a76)) (q (w 0x1f2c0d986b902f6 0xd042eb85cf0b4e 0x191c23b821100a2 0xde41ba871d0e1a) (w 0x4442c5838f0722 0xe1437082f105e6 0x1aea088c0350276 0x1ae40bd871703e6))) (q (q (w 0x169c3b687cb0366 0xd042eb85d10b9e 0x191c23b821100a2 0xe441ba871d0e1a) (w 0xbc4179858b071e 0x84e29d8035070a 0x44427384ed07dd 0x1c8409d8213011a)) (q (w 0xfba088c6e10d66 0x44404684df09c6 0x1acc39086e10426 0x139c23c41118276) (w 0x5ec38b81f308a2 0x169c3e581b30d72 0x1441a085d70b9e 0x1c7438686470422)))) (q (q (q (w 0xe3c1c8837906ea 0xe1417882f30b16 0xd7c37541f3806a 0x1b84291845303e6) (w 0x444392813b011a 0x131a0f9c6b30e42 0x84425a86b90f52 0x1c74386864708ee)) (q (w 0x12842c5838f0722 0x234370853d07de 0x138c2898717070a 0x44439281f309be) (w 0x23609d86b30e42 0x114c21184bf0e39 0x144c14685230e2a 0x133426a87170a96))) (q (q (w 0x93c12981830442 0x15dc2e2876d0c6a 0xb241e385e90bc2 0xfa42018687017e) (w 0x1c3c2c5851107ce 0x2341f9865706ee 0xbc417a82f3006a 0x1acc39086e105ee)) (q (w 0x120c294408d8276 0x1b2c27e811c8223 0x122405386d70e2a 0x1994295810301be) (w 0xd041ef80430cba 0x181c3b685d50c5e 0xcdc22f843d0c02 0x13fc17b82f105e6))))))) (q (q (q (q (q (q (w 0x1c5c25a85150e1e 0x1c3438e811d8a26 0x234358842d0f36 0x4ec1c286b30e42) (w 0x1c8408e8526811b 0xe4c38683850d66 0x47609d808d0e3a 0x18e437186bb0e49)) (q (w 0x1db43e586b90e2e 0x1441a085d10b9e 0xbcc08e86b108ee 0x1acc39086e105e2) (w 0x1c341b48367070a 0xe54323871d0726 0x1c12028c13b011a 0xcdc1c3862f07ae))) (q (q (w 0x174c22980510e26 0x1ac41848716811b 0x234386848d0902 0x23622986e10bd6) (w 0x1b3208ec4fd0579 0x1b2c29387d10566 0x414300876d023a 0x1c5c38a850f0612)) (q (w 0x123424084870d62 0x1f9a082c4530dc2 0x1c343d8870f07ae 0xbcc04685e5020a) (w 0x14ac028871305ea 0x14432d408d8e3a 0xf42028c08d0e42 0x19fc219408d8752)))) (q (q (q (w 0x1952082c4ed086e 0x164080411d8136 0x1ecc028413b8196 0x15943b240ff81fe) (w 0x9520f9c7610e12 0x7ec0cc42138b2e 0x7ee10a87a48333 0x5da110c51b04c5)) (q (w 0x10742144025804a 0xe3c1c9800a84eb 0x118c239874e851b 0xa1c27b8520853b) (w 0xafe2cb8252857b 0x1dbc2bd80bb0a22 0x1d5c00385ee85e3 0xbd609484f285e7))) (q (q (w 0x7b213ac47f04e9 0x83c2c0859f0af6 0x5640ab84530d4a 0x110415a858085ef) (w 0x1a84352831b041e 0x56c0ab845308f6 0x3bc0168520841f 0xc263d8869a805b)) (q (w 0x110219fc5630d49 0x56c0ab850d0636 0xe1e25a843e8683 0x16021e4c54d0d4d) (w 0x155435243e78422 0x1ecc216c6a707d3 0x118e2a686a8888b 0x1a9a25fc4270d3d))))) (q (q (q (q (w 0x55c0f644c78a56 0x12d435241ed82b2 0x114c0ad8157087e 0x9162788244887f) (w 0x55c290823f04a9 0xe6c1d7423f82b2 0x13563ec86a0899b 0x13ce1f486bf0d4d)) (q (w 0x1a5a263c3e9098d 0xfa4353862b05ee 0xec3298279098e 0x95217bc4450d2a) (w 0x209c21344ff8176 0x1db42bb81d70996 0xc6c1ef86010c0e 0x1a8434d850f035e))) (q (q (w 0x120c3d886990d3e 0xbdc348848d0912 0xfa435384f3098e 0x5540ab803b0ca6) (w 0xee222869502b6 0xc2217bc4890a55 0xfa622286950a22 0x144c295843f0d41)) (q (w 0x135221fc7cb0a4e 0x17cc212808b08a6 0x55427c84a3087e 0x4f433e408b82b6) (w 0x9541f380bf0c7a 0xd0430485c50b4e 0x1a443508699006a 0x55c244847b090e)))) (q (q (q (w 0x114c1f486a302b2 0x1a543d8869b0a56 0x22c34f413d888a 0xfa401d86a9027a) (w 0x154c34b408b8d4a 0x22e01d86a90116 0x1a7401d833f0d51 0x55c1c3408b8116)) (q (w 0xec231413d82b6 0x17c201dc08b0d4e 0x4bc07a408b874e 0x8f4152866e867f) (w 0x5540ac808f0142 0xebc01d869309f6 0x13ec147839b0f82 0x5640ad803b0d26))) (q (q (w 0x166c25186a4870f 0x13ec22984890d3e 0xfa6292803b0d26 0x23c0ad84cd051d) (w 0x1f0427d82870476 0xec349815502b2 0xe1c32987b30d4e 0x9c41f0823e887f)) (q (w 0x8fe05d803b0d26 0xec43578301097d 0x1732222c15b02aa 0x1a42231c15502ae) (w 0x1a84289846307d2 0x1a9c22286990682 0x17ac2d184fb047e 0x9c405d82550b82)))))) (q (q (q (q (q (w 0x5640ab803b0d26 0x8fc35f83c8847f 0x1a54138823b011e 0xe6c1c38653087e) (w 0x56c0aa8159051e 0x1f0401d869309f6 0x10ca11fc52f0eda 0x4f4350438786d2)) (q (w 0x1804293813d8a26 0x1a942a686a7047e 0x55c13884fe847f 0xf2601d869302b2) (w 0x153435386bf047d 0xfa614f823c847f 0x69221fc29f0f91 0x1a621b7c36f03ca))) (q (q (w 0x13a41d9420f841e 0x14ac243820e888b 0x109421f8236841f 0x14fc04783e888c7) (w 0x109418084a10762 0x18042be876d084e 0x138c09e84fd0c12 0x149c34f86a509be)) (q (w 0x56413786910912 0xec349815b02aa 0xbbc293413d88a6 0x8ec213808f0602) (w 0x1824300857d0eda 0x1a7c35084fd035e 0x123424484830d32 0x56c0aa815902ae)))) (q (q (q (w 0x4f4229803b0d26 0x1aa429587b30d2a 0x4e434b42ef847e 0xb74047867d01f6) (w 0x8dc05880bf0086 0x9542e485810476 0x17142d3857d0392 0x1a4c0aa815902ae)) (q (w 0x1a5409e84530076 0x8fc354852b0f66 0xbaa07dc2ef0d22 0x19f40f686970272) (w 0x160416080bf0412 0x15ec2d181c904aa 0x23c11d85b30b6e 0x109c18082810762))) (q (q (w 0x5640ab80fb0bfa 0x1a4409e815b02aa 0x1aa43d9869505de 0x13f42958453047e) (w 0x118a07dc03b0d26 0xf242df87c10eda 0x56427e80fb0ca6 0xec349815b02aa)) (q (w 0x1aa43d98695027a 0xee2958453047e 0x82431e814b05d5 0x16041f386530582) (w 0x17142d383c90392 0x1a6434b83410c12 0x121c10786a50d42 0x1a4401d869f08f6))))) (q (q (q (q (w 0x1ecc34a813d05de 0x8fc354852b08a6 0x3ee1bb84168077 0x10b209ec14f09ba) (w 0xee18485090076 0x1a9401d85550d4d 0x52e1d183ec8077 0x16520aac4610459)) (q (w 0x13f41bf415788aa 0x56e28881d682b3 0x16c20e4c21503f9 0x13f41b141d78a1a) (w 0x7f6287824c83db 0x113a107c5110425 0x17ea109c44b09c2 0x141c0ab422d88b6))) (q (q (w 0x8fe1d3882c82af 0x16e361805b0f85 0xaea126c16b0bb9 0x462055c0ab0eee) (w 0xaee2a2828186de 0x13dc15e82870939 0x20c01585ba85bb 0x8ec11b81eb0526)) (q (w 0x15f43f48255035a 0x143c11185c50b4e 0x8da0f5c03b0306 0x15f40f581ad039e) (w 0x73e0c182230b4e 0x7bc0f885710359 0x8b40c1850f08b6 0xac041828483d7)))) (q (q (q (w 0x8ec2138255002e 0x167c3e0876d0af6 0x14411184fd0b42 0x58c287841b0492) (w 0x5e01d818308b6 0x15f40e780110475 0xae12480510446 0x4c19c83650399)) (q (w 0xac2fe8427084a 0x16bc19880170362 0x60c22d844109fa 0x88c0f5841b0a1e) (w 0xec116849902c6 0x14cc1d0829a802f 0x176419781cc8107 0x20c19341cd86ca))) (q (q (w 0xd940e88017039a 0x17f421384250672 0x92402884fd0056 0x6b4116849906e6) (w 0x116c22081b10052 0xec20d850f0306 0xae1b585448053 0x139417f842f0ff1)) (q (w 0x20e053852709c6 0x7362bd876f041d 0xf7c1cf80b30785 0x109a0e7c50d0636) (w 0x4d627e823b026a 0x7ae149829504a1 0x106c0f7c31b0879 0x83e05d80f083e3)))))))) (q (q (q (q (q (q (q (w 0x15343b1422d84fa 0x13c43c842938aaa 0xc6c1e142438486 0x129421142958a1a) (w 0xa6e26b84cb0606 0x8a605e822904a9 0x40a02ec0a300b9 0x159c3b140a3829e)) (q (w 0x1d24236872e85df 0x158417742ff8966 0x140c28286e685df 0x1bd4288873c8613) (w 0x15543a043098612 0x90e0538242864f 0xacc197c54d0e89 0x1bc429343318486))) (q (q (w 0xcc619887430673 0x90c15983390ae5 0x13c41d742438662 0x90c2ab83308673) (w 0xe341c4872e8487 0x3ee07d84108663 0xd0616480bf049d 0xd8e1ca8391000d)) (q (w 0xd9623c84ab0a79 0x9ea038c03b00e1 0xec1f2427b8076 0x5fe01d817e86df) (w 0x15d2000c03b0001 0xec2b743738076 0xa1601d828486ff 0x12c21c4c03b0b59)))) (q (q (q (w 0xec0e0438d8076 0xa142ce81888077 0x1cdc0b186b68313 0x15742af87408383) (w 0xe861b98288850b 0xeac28e80d307a1 0xec60b1823a8757 0x6f60df801b0379)) (q (w 0x105a039c0730079 0x78c08c43c3829e 0x2941da41e383ca 0x641a641e5861e) (w 0x94a00cc30f076a 0x88c28882710176 0xf260c187e8869b 0x1d5a1e8c1830ff9))) (q (q (w 0x121c29543e58a9e 0x7be26c81ee87cf 0x1d7c24f849b0a79 0x74c00b43e587ca) (w 0x88c1e48237058a 0x1f2c2bd87c10a0e 0x16843b684250b3e 0x74e22d841b02c6)) (q (w 0xfa6131864104c9 0x6b21f6c30705e9 0x2ec1df442383a6 0x9ac18b8800885b) (w 0x10ca217c51b08a2 0xf02012c435004a 0xd401e40bd817a 0x112e241852a886b))))) (q (q (q (q (w 0x8e011808705f5 0x108a043c3a305b1 0x116c0c1816309fa 0x77618d81dc8847) (w 0x772128c5c704a1 0xeb20eec76f0f96 0x5740da444f8326 0x58c27e823688c3)) (q (w 0x118e0108176846f 0x1102216c3f50859 0xb44175417f82fe 0x120e05487c488db) (w 0x11602280b901e1 0x6c40da81e90315 0x62e02681b48173 0x11320c2c2b30309))) (q (q (w 0xb8c13541e989be 0x150417484df03b2 0xe4c179426b87ca 0x123615982ec889b) (w 0x72a24cc3e50b55 0xf9413282cb059e 0x5600880148937 0x5a224ec5df04d5)) (q (w 0x5a60b1822302be 0x82e106820b0711 0x8360af82a30469 0x10ca221c1830885) (w 0x12ac0bb449f89ce 0x72e1f281ca82ef 0xab2166c3e50599 0xf943f142ad87ca)))) (q (q (q (w 0x12961f287f48947 0x1a12154c3e50551 0xf9404044b187ca 0x3561f280d48103) (w 0x1a259c3e51045 0xf940ec400787ca 0x86e1f2821a83b3 0x32005c3e50015)) (q (w 0xf9413f400d87ca 0x5e61f2817884ff 0xa320fdc3e503f5 0xf941b1428d87ca) (w 0xf961f287f286c7 0xd7215dc2b90575 0xe3c1468007001a 0xaac0fd44bf8726))) (q (q (w 0x133610a81d8898f 0x7ea246c2b3091a 0x135617682e70596 0xaac06a81fb0a71) (w 0x106c21244dd89aa 0x109e20d842689e7 0x1a0a27fc0b705e9 0x4a401645258282)) (q (w 0x14a62818287016e 0x1512236c4c708d9 0x14c414541db83b6 0xb2e16581ca8517) (w 0x1352263c5250dd1 0xb04092446d88da 0xacc30687b68a4b 0x11b60a0846c8a63)))))) (q (q (q (q (q (w 0x20210cc2190599 0xadc155853383f6 0xb2e16782ca8a73 0x135425882150551) (w 0x145c08842a98292 0x56e333815a8223 0x72a167c409083d 0x31c3c644b18956)) (q (w 0x15c1ae44d580ae 0x1bec207405f80be 0xd5c1ad8369082e 0x1d4228bc4790a7a) (w 0x153c39742138426 0x1d022a6c7330a7f 0x94a2b0c7450a9e 0x17942e285eb03de))) (q (q (w 0x7be28882950bd2 0x19620abc31b02ad 0xc7e28483fd063e 0xff61c78393083d) (w 0x3ba18ec31d0741 0x75c34445678b6a 0xd322b6c4b50636 0x8c43e1456f8b8a)) (q (w 0x15be2a4856e8ae3 0x15ce28685110dd9 0x9d618b82750ea1 0x14f208fc11f08a1) (w 0xc2e254830b093e 0xb9a24fc2cd05cd 0x14e410cc2ed0432 0x50410c45398282)))) (q (q (q (w 0x15d63e580288433 0x6b40b4c16102d1 0x7dc0ec41ad8412 0x17cc2d3857483ef) (w 0x106c0b184250bfa 0xa0c01e44258446 0x6d418a820a8507 0x1e9c1f4420b8172)) (q (w 0x8341b7431584c6 0x8d421f81ec841b 0xdbe0a0849e83db 0x10da1f4c1690475) (w 0xb5a0bbc43302ee 0x42435a419b8336 0x6fe0fd81be85af 0x32609c80c901c5))) (q (q (w 0x64412682cb0441 0x93416542218456 0x10fe26682e88867 0x127e05d80b7098d) (w 0x8d2263c1270b49 0x11743a344cd8b6a 0x9cc0fa45758e92 0x13ce22d84f28b03)) (q (w 0x5fe113822502fd 0x1bca113c7950e5d 0x102420745878f66 0x14dc258458b871e) (w 0x1656254853c8963 0x15122cdc36908f1 0xab615685410962 0x1fea258c59b0a79))))) (q (q (q (q (w 0x160a0edc4ab03b6 0x81408f459b85e2 0xdb203cc07b00f2 0x11a414d401f803e) (w 0x8162888228823f 0x7c2114c4f70b01 0xf8411641f18a1a 0xa6e13c83d0845b)) (q (w 0x108a1b6c50f0791 0x143c22143c984de 0x108e1ed842c87a3 0x77200bc26f002d) (w 0x9bc0e941dd8a1a 0x1e60ff807883a7 0x14a20ffc50d0cb1 0x116c212442d8126))) (q (q (w 0xa60b18028884b 0x14aa0b4c26f02d1 0x138c1d6836b01c2 0x38629384df0a7a) (w 0xdb20f8c45903e1 0x13f40e9436d84de 0x10b61f0842c83a7 0xa2212c4fd0849)) (q (w 0x14c107402984de 0x110e26f8522841f 0xa2291c5350a2d 0xf42294c7cb0b46) (w 0x16fc30082550772 0xee422045818306 0x14342df8601049e 0xb3e20182ce8773)))) (q (q (q (w 0x167636184350bd9 0x160a220c6150881 0x13642f3457f8afe 0x56e05d851102b6) (w 0x16960c1862702a9 0x17942e285eb04a1 0x18c416b42518bd2 0x100c20841098212)) (q (w 0xcae19582fa85af 0x1502201c4570ae9 0x1174396445789ce 0x1db40f6445d8e5e) (w 0x3ba0f6c1630f82 0xf14077456b8ad6 0x15d629a8478878b 0xed22d5c3a5083d))) (q (q (w 0x1f740bb85ad8042 0x11f620e847d061a 0x202a2d7c09d052d 0x5322d6c3130b5a) (w 0x13405b864d0f26 0x167407a80ef0e62 0x10422cec7430d86 0x1e4c3468835059e)) (q (w 0x5440a645b18e86 0x2dc075804d0c9a 0x16741ef87310b62 0x16ee38487430d86) (w 0x171e3a5847503d9 0x766174821703b1 0x105c09683970c99 0x4b609387430b62))))))) (q (q (q (q (q (q (w 0x4841a384c302b1 0x8ec00085b7060a 0x2e405982250b32 0x11407881b50416) (w 0x58c2c285a10ba2 0x1d643a585c709fa 0x623b80530e42 0xeba059c1950395)) (q (w 0x7dc17640b9815e 0x1e8420f415985ce 0xcaa0fbc4e90a6a 0x13c4118842905b2) (w 0xe941fe420b89de 0xc3c03182d906a6 0x10a40ea81aa80c7 0x150422b84eb0892))) (q (q (w 0x15c20d5c1910a36 0x1f1c13181bd0066 0x35416f82e1037e 0x64428d81ab0556) (w 0x1762019c11109ba 0xf041c6839d023e 0x64e1b381928223 0x137410582df04c5)) (q (w 0x12140c8851b0356 0xb1c1cf81888323 0x1dbc17881cd0782 0x2ec12480510a22) (w 0x6ae27e83b08313 0x83c398847d0e96 0x16fc2e187c1060e 0x6f636182230506)))) (q (q (q (w 0xf04265839f07d1 0x92402883f5058a 0x88c28882550302 0xe041be84508303) (w 0x137c27385350816 0x3461f080d0837f 0xbe20eac3851021 0xc4c188800b001a)) (q (w 0xd14181831c8417 0x5240ac4225868e 0x1ac16581d88477 0x111415c811903c6) (w 0xae40a486ab0a82 0x46615c823a80d7 0x7340c4802f077d 0x1caa017c76f0176))) (q (q (w 0x62630c872f08d6 0x95a079c58301e5 0xe7c05e41cd8176 0xb1c0be87e8817b) (w 0x1d603a807c82fb 0xeb203ec0c10b21 0x76617e80c185f2 0x2c0f1c007001a)) (q (w 0x156c11387608477 0xee2113c3d707b2 0x8dc3e085810a8e 0x60c111845b0836) (w 0xf642ad8760846f 0x9b63cd826c84af 0x182416085c506d9 0x82414f801705ca))))) (q (q (q (q (w 0xf2411b82a30542 0xf9c07c87490cee 0x1c1c137852709c6 0x156c2c3874f0cd2) (w 0x95c13682270a12 0x5e206828507b6 0x5c07cc55b0e5d 0x156c36c401787ae)) (q (w 0x20e2958083044f 0x3e211bc55b0cd1 0x95c11b80830f36 0x5e1ed83d7002e) (w 0xd82041c3a50759 0x15fc07740f98136 0x8de05d82230306 0x17ac0d580970051))) (q (q (w 0x16fc2e087c10b46 0x8a204bc26f0446 0x95e13980ef0b6a 0xf042cb84cb0471) (w 0x16142c187c10ede 0x2dc04982f504db 0x1ce119866b00e6 0x24c136c26d01dd)) (q (w 0x170a139c287016e 0x2fc1a6827107da 0x24c09882368543 0x2fc3f7877a846f) (w 0x7b42c242a38592 0x17143b782be858f 0x140c29086250c3a 0x5ae0b58240857f)))) (q (q (q (w 0xb9e326804f0e61 0x132201ec26f0079 0x9b613680ef09a2 0x2c17e80af0765) (w 0x12a4105800d000e 0xb6431683ac85eb 0xb2415043038a7a 0x15f400a81aa8543)) (q (w 0x109427985fd0b4e 0x88c27e845b02c6 0xb2c18a40158306 0xec024837e861f) (w 0x5f40e882c50712 0x1fa40d8820500fa 0xf2422d8097002a 0x88c288818303a6))) (q (q (w 0x1260b1824900a2 0x24c09885670355 0x1dbc0c082f08263 0x16142c187c10af6) (w 0xc4e26680f48303 0x110218ac5bd0689 0xc762f3825509ae 0x192a163c2c7041d)) (q (w 0x26c1b0833108ce 0x10c07e80df068a 0x19442e7878f0272 0x96c2bc81dd0162) (w 0x1243a483e70e5e 0x1ab43a786770306 0x14ac26f851308a6 0xfd41db86690a4e)))))) (w 0x12612487070eaa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1551071083815917783889446734630344801848245856253742620692),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981902380337037398),(10,32644797613768524266119209),(11,6510288983),(12,114362699792517),(15,108313439338637),(17,896324638145159302),(18,71335183677961894102401192),(20,7261835529744121302002566739337220),(21,139101979844796),(22,20106967047813607907177487843408920596),(23,68623464320935181372710996273331904516),(24,129659876868988179732037639),(25,76473118420313125609087096),(26,15099961385),(28,4990002658265853808802149428289682),(29,277330607695589446404865884176),(30,92362802389045),(31,1108007568553951367),(32,614092617205122999913261350983),(34,693273021577830168731614085127),(36,2821383207462736634737997727522461319822647320),(40,1491011),(45,74960817064825511073480744),(46,815239503753126021),(47,9297920205609078169724),(49,74961961118777638483173496),(50,905316444572688532),(53,9335065917328345768084),(56,389300641935207681905832873525591345864708),(57,2765521099626134241445978514297290581627625501),(58,53199193144125146398785671),(60,609136323133382041685091147919),(62,767558490878600102642631122951),(63,963870386419859607),(64,1013416030843011231),(65,1794244),(67,1761413),(69,110513066672275),(70,1108007568822427798),(72,160632552899383761503378287184471839129619),(75,93997782959210404992327709),(81,1013416029299310728),(85,16980025501),(89,1040433780786299047),(92,7748443244663047078020),(94,103367511432038939214929939),(96,115458519908484),(100,869295345141801113),(104,1117002664724062233),(106,139101174472878),(107,1013428127148531847),(108,122060220588191),(109,968389382095954055),(112,2072825),(113,869295345141809302),(116,91819959591047),(121,124522606299482950872514568),(124,689132665597624432),(125,15101190304),(127,67),(130,70126147096801536703266948),(131,1135024764445753439),(132,109962438058089),(136,266422067352974076714173375407685570973149247089852420),(137,2474681780119004701627357191184404),(138,837758051981418645),(139,1139534414541717664),(140,139103321989277),(142,125907571515539),(143,13134590742770001485897),(144,3481957),(150,74960816947709376209362969),(152,16783471058410490938723294546621571094),(153,1013431975841890449),(154,2109620692288900960889202582781972),(157,905324141154082951),(158,123708951240857),(165,136904097587350),(166,123708548317329),(170,13208377720165559099433),(171,13208377720165559361609),(172,139101174464672),(173,17282053251296826546188015769621938201),(180,51509734935509093791522631834990166022),(181,846776247694762153),(184,815239503753060485),(187,626467786025566774630070681732),(188,1139534413736370321),(190,93696104703966975753576489),(191,32702415023542671729326757736682542253991788879876),(192,25668804577164683203320776468117646953780466597908),(194,1139536063003795624),(196,125357748199465),(197,732891937394506634678811959313),(198,9076653868811560542377),(200,9335092943324827803817),(201,1026935627428962436),(204,16040706225),(205,125355600846953),(206,17281748995341499459303909360840900616),(209,123709957988553),(210,130307430383788),(211,138554371571884),(212,16712007895),(213,93091014604860055328464916),(214,231996579631211779956112978608272136035334740787740678),(215,13208332683068834390054),(222,28410759457485532691610486187304120535599523504148),(223,76473819396604421326815390),(224,8412679160296561352741),(227,123709488226505),(228,8560158541147924627616),(229,12483674284),(230,819741999438700567),(231,12618036865012607426579),(233,10957829906074121445417),(234,123709956956193),(235,1022571721747150195846537592854),(236,9798992004),(237,1139538264443338925),(241,119860593524870),(242,13490135173),(244,9261310487124506099878),(245,93696104726487173115076646),(246,1032518461159475436245003608084),(247,149741523498464220750431028799845119221782),(248,13208364209366677250121),(249,138555109671032),(250,93091568025198314727579668),(251,9335183041156771029112),(252,1013428127618302111),(253,106115355779241),(254,8376892688969619483514553105850423),(255,2231322579063310946033274303594518),(256,12618036865012607475737),(258,11437373169657520111635),(261,125908712800453),(262,3434472669205577010997255577311417814017540102),(263,5679292592766211999118377204523028),(265,74962182511230070920511590),(268,1013416031648293023),(269,106115355779217),(272,9335092938926110187689),(274,245448422574926069058715598029328151317532899547348996),(275,12080390196),(276,11363739317949035880468),(278,84629271876933285769805832),(282,11363464596172608667668),(283,160630392964740320843905568956520660705305),(285,14631420108),(287,1482899),(289,123158255804569),(290,116010624778388),(291,1139516820744863892),(294,9334921796642577686697),(295,11437260579666835849238),(296,6957158679337665959704388629356582),(299,2454389457624683023001919437324308),(301,963880278937100359),(302,15643230826159879274527),(303,1134986279256465449),(304,869294244556046352),(308,16644571256),(309,626455997559808350313472327830),(310,15620214017937585642841472216059789332),(313,164716273609436450311920312545943029522457),(314,74961850249144416401670215),(317,33551491928950896100589612),(319,8043748802220925706372),(320,8744783615018199654548),(321,92362802372633),(322,1835073),(324,15053020595190753755202),(325,126035128804232467466305562),(326,1013429776953188487),(327,126035018231867610875183154),(329,2064505),(330,103366958002694580072947734),(331,1212563),(333,93695551328666361425813529),(334,126451958227017),(336,26599578012717785949642777),(337,232759326963731765112273805343),(340,1013416031312748701),(342,139103590269085),(344,2474746158744072567562368006471718),(346,2941225),(349,9335079428125684375700),(350,113643491687322916674248729),(351,20106926453280817346578104861594148886),(355,2821185841862051452058385165881779029905973268),(357,106115691372716),(358,106115691282591),(359,9150598493085333971064),(361,136901277958196),(362,905323041642455173),(363,123709756276895),(364,1720453),(366,2454463747326441678224943078383636),(369,869298093920936096),(371,9150485859658302169097),(375,16912425057),(376,1022566885453503855081363529753),(377,119860593524848),(378,626469297182805269617078141080),(379,16711983273),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,125357748330601),(385,1139548159980749000),(387,3514649),(388,136353804632183),(389,1139538264443166921),(391,609136019684324926227008028840),(393,1785000614852978234564148115701768),(394,17281748995341499459411999600389832712),(398,160630559239934251580816217814850313961494),(399,272378244514564321168350371862),(403,15033376864),(407,138553498476640),(409,109413554888838),(410,113809252466820),(412,1466516),(414,15369691337),(415,693273020434010430175254290440),(416,11437373169657520111647),(417,812120101569158100485777981445),(422,11437373172956055117849),(423,112709740839044),(426,120406322233476),(428,136905171460325),(430,1134987379439861884),(433,1013429776952729733),(434,139104999801005),(438,11437445230550093045801),(439,1013416031648317599),(441,1842008532686258180),(447,1787965337157812228),(451,8560320698774741164228),(464,262470492037476332790507159556),(469,122060220588179),(478,7785431306752970793092),(479,12617996333166656798742),(481,123709018349721),(482,1906764406486890619787100750528532),(484,3800484172986658979881),(487,122060220711062),(488,108202919607636518030991401),(490,1013428127551529110),(498,1040433780048076967),(499,16711983305),(501,14429888665),(507,15369576596),(513,126459139006569),(527,1117012568181407864),(528,87971199107205),(529,12618009843414642122777),(531,107598678058758090038738980),(534,299616552193145460409961259033),(535,465545827166514644037136952800634645184599),(536,9335083941073039696020),(537,9334921801040758481065),(538,15100870713),(543,9334921800491338113184),(545,16846364904),(549,16711999657),(550,8302016732800856170608),(551,1026936177453236356),(555,16980402364),(558,1035937873579024456),(560,89466598545432033873960968),(561,810742502202318997),(563,87421443252359),(566,9335065917328345866399),(568,2040039),(570,1117018059497611305),(572,139104999997644),(577,15369216133),(582,1139516820744904864),(583,16644022392),(584,16980410516),(588,9335183005420965167254),(589,9076667379610442629270),(590,76471679389625042762727574),(591,58337386136381010359820311),(593,9298203974172413624516),(594,106115557138606),(595,107599010100150317097787465),(599,87971199090823),(600,139104999997649),(601,869299193835159697),(604,116011698274436),(606,8412530547011919970436),(607,9298172442926567202940),(611,869298093987192865),(615,1906764406486890619787100750528520),(618,1013402835562471559),(622,1139516820879122592),(639,693273021577830175329086578713),(651,9335178526563302555801),(652,127008023060630),(657,9335079445721830310041),(658,8191075032088662097983),(660,8621046651157975999391358970568708),(664,139101174407316),(665,8301904130163506225311),(668,1139534413736255647),(671,13422796872),(678,16913072200),(688,16913268832),(692,125907571744921),(693,19608019702233996458672799008914849812),(694,2292169807873896990894045488398344),(695,15975308257629519126553),(697,126456051982423),(698,139103523528908),(699,3514711),(700,2089320948503085798942478038278166),(701,3383607),(702,3547445),(703,84931392511760914035556374),(707,16711024694),(709,123708951306399),(710,3547417),(711,115458654150789),(714,139105000005837),(717,695750715082163462507994734617),(718,3122441915818494849117514878058429473506926612),(721,3481897),(722,279805582444872575684694056982),(723,3547433),(724,74961592138865116760277112),(725,1117008719890710648),(726,127558718603397),(727,1286291),(728,9150490350062179713054),(730,2531609),(733,381157460427062359511378393312653373284372),(738,3547447),(739,69291141344005636432722367122680127508),(741,1139516820879220884),(745,3481929),(746,3514697),(748,14610298737421724516418),(749,108203214755541698256355366),(750,1139516820879220900),(753,812120101089506725772310945817),(757,3481959),(762,41211057931422660685249863994376003623),(763,12080619572),(764,103366241173657),(767,108504929485408270180204552),(769,141573583313592097826610571093599747973128),(770,2056388),(773,14430085321),(775,2031713),(776,11437512780696078508057),(777,124826092412252981700476978),(778,2941239),(779,93996048654502607250948104),(781,115461875736723),(784,16912351329),(788,7895918079571503816727),(789,139104932602037),(790,1067478469435760772),(799,13490167941),(802,1013431975842226336),(808,819742001116930071),(815,812122821762932697843544236040),(832,1761476),(853,139104060186781),(854,139104999710877),(855,125908175888532),(862,74357129229057803246780548),(867,123708817055904),(868,135254830145734),(871,130307430326444),(873,16980476100),(874,136904097587335),(881,16980254925),(894,136905708314825),(895,2039956),(897,1013430327111630998),(909,12885893184),(950,3416421),(951,3383639),(953,2089320948503085798949074168365064),(954,19607897943394122334570776875350802452),(960,115462211281029),(961,762606125262424593148619759641),(965,9297884160865784561694),(969,9150310206077084893214),(970,16711999689),(972,93998262389909286474366996),(973,16711753897),(974,8707894651363880632489),(976,14094541001),(979,106115489980583),(982,1134991228737126452),(983,84122639663156),(984,2040023),(985,2039991),(987,139104999710901),(989,1761428),(992,3416373),(993,1116972980930379896),(994,15369142405),(995,855784546259771542),(997,3383655),(1000,16980566204),(1006,1044961022799585444),(1010,93091568025198314727579684),(1012,93696104730989123407880230),(1026,12885696576),(1027,93696104703966975753502742),(1029,1044961022799282309),(1033,118210789040275),(1039,12214837302),(1048,131406740717775),(1049,138555109081201),(1050,123708817088672),(1051,15369650377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695053,get4 s2695053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c18086030c95 0x23c14083b3024e 0x1cbc0c48053058e 0x13a400a874f0f2a) (w 0xae435586ad0942 0x88c3a481310cee 0x121c22140df8176 0x15e433b872f0d5a)) (q (w 0x4c606f80bb046e 0x2ec1fa8181041d 0x51e29a82f28273 0xab435684a90976) (w 0x24c0ed8677004a 0xd6420e872f0272 0x4c43a7879508f6 0x142401e804901be))) (q (q (w 0x1b04383875507ea 0x183c00b855b0b0e 0xc0a00bc40d050a 0x14ac26f84e30912) (w 0x5c30785270f36 0x136c18e4017844e 0x18ac383402582b6 0x5c307855f0ab6)) (q (w 0x15f4022820c802f 0x9ca022c6250b1a 0xeca024c3ff0252 0xafa06fc43908c6) (w 0x4c605f83ff0592 0x4e61ff81290ad5 0x4a4164859b0b39 0x5ec2fa415b87fe)))) (q (q (q (w 0x1220c0c0bf049e 0xb2024c3e10a06 0xa1c05d834d098e 0xf8415e86250b8a) (w 0x9f409841898a06 0x776049822883b7 0x8361f083dd0cc1 0x104a113c3ff0545)) (q (w 0xa8433c42298f26 0x9ce16c844e846f 0x9213ec31b03fd 0xc9c3a140258176) (w 0xc6c0124281802e 0x2c06042a38306 0x13a4052809b0dc6 0x145c24884170a46))) (q (q (w 0x51c23c42bf829e 0x19dc0a482ba8607 0x1d240f6808f0126 0x1edc01586048577) (w 0xc0c15d86d90566 0x19a427a85210c3e 0x10d428186c10e92 0xa0415f85550336)) (q (w 0x1554334431d876e 0xafc18e83e10657 0x1c6a18ec281076e 0x15403a43318ab2) (w 0x86c1a2c35500eb 0xaac06a83990136 0x20dc16c83af003e 0x20c2a086ad06ca))))) (q (q (q (q (w 0x1b8c1798535074a 0xcc42aa814f082e 0x13dc02282bc868f 0x1b6408481e70126) (w 0x20dc14f80d50cee 0xe942a086ad0f6e 0x1b0421a85030a6a 0x1161f087550e3a)) (q (w 0xacc27384e901bd 0x37e2a2853d056e 0x114179820b0952 0xc741a385550cd2) (w 0x1b62022c2810662 0x148430f82bb030a 0x1d2433484f507c2 0x66c21a85030d82))) (q (q (w 0xa041988555027a 0x224087419b808a 0xb3403d81250246 0x12434581410812) (w 0xaac06a86770db2 0xa7c15b82b90566 0xdbc345407b86be 0x13dc33483e103b6)) (q (w 0x2c413541e78db2 0x3d607a80f1024e 0x23c049806b0ced 0x79c37982cb01ea) (w 0x1b6415e86250b1a 0x12ac1f084350a06 0x14c08484eb0a8a 0x150427488370e5e)))) (q (q (q (w 0x9207ac6690d82 0x79e1db818304b6 0x15042748431048d 0x65c196845084d7) (w 0xc3c37941978976 0xcd40cb874f03ce 0x3d413580ad013e 0x14dc41b81cb0212)) (q (w 0x12ac26f84e909d6 0x1ec2a2854108ae 0x140c360866907c2 0xcc42aa813d086a) (w 0x11614080450336 0x3d633b81dd0db1 0x1a2a0cdc39d0741 0x1bcc21681dd88da))) (q (q (w 0x11720f3c6770db2 0xd1c15f429d853a 0xa7c15c80f48577 0x14e4345430f887e) (w 0x15543a484f503b6 0xedc15d832b07c2 0x79a18ec281008a 0x13dc2aa86f30552)) (q (w 0x27c01c41e78466 0x172c23684990fa2 0x1edc1158433049a 0x155436c86f30566) (w 0xaec195831d03ce 0xe61408045076e 0x93620781410815 0xc0c371883506b6)))))) (q (q (q (q (q (w 0xedc01c82ff0aaa 0x13ac12040398502 0x90615987b702de 0x5041a682c1061d) (w 0x189434585c50afa 0x13dc15e81e703b6 0xf8428185550db2 0x9041db82bb0656)) (q (w 0x76e14080450072 0x5341df833b0e5d 0xd34116864b0a92 0x1dbc1838127025e) (w 0x16cc2dc82570af6 0xae433b80f50126 0x155436c83e1053e 0x2ec01c824103b6))) (q (q (w 0x1141db82bb0656 0x12a40a340f58502 0x7720a3c5450a82 0x3d433b86f30092) (w 0x1b640a3829f0572 0xcac01c82410aaa 0x11414083b70576 0x62404784908073)) (q (w 0x6940b586d903ce 0x1ec3a4854509ea 0x13ac29b81fb0aaa 0x114195835708f2) (w 0x1261408039027a 0x1a2c0a082cd087d 0xa1c0f384ab0262 0x1ec36c854509ee)))) (q (q (q (w 0xf8402482410aaa 0xe409e80450656 0x20c422340498502 0xbfc07ac325071e) (w 0x1122098c4530806 0x72c14e84bb031e 0x14dc09884ab106e 0x150422b84df09d2)) (q (w 0x114c2aa807b0a8a 0xe409e832b0092 0xe619880450502 0x9f2022c085015d) (w 0xa8a024c73101a2 0x1ee288873101a2 0x4c641b81a30b55 0xd4c03183a700b5))) (q (q (w 0x11a436187310f42 0x12c43a5847506d6 0x16e229876108f2 0x1932031c13d057d) (w 0x6cc02680fb02a2 0x6fc2a5817b0982 0x17143a885a30c6e 0x1b0c0c085a50b82)) (q (w 0x2ec3a58509086a 0x157438480630cd6 0x139c26f83b70ec2 0xdf41c083f30a5a) (w 0x107c204868d0592 0xe414084790a6a 0x5ac0d28544828f 0x53623c84eb0566))))) (q (q (q (q (w 0x1d44223848504e5 0x171431b854b096a 0x51c0a686db069a 0xe041be868d0592) (w 0x19ac28483f30812 0x1d842ae870900c6 0x13a427384df076e 0x11e429a841f0a5a)) (q (w 0x19e20a3c0390502 0x1b6c16381190126 0x10d433580d10e62 0xde4223416b8d86) (w 0x1f0c3c9832d0826 0x23c056809f02b6 0x15140d281df048e 0x5ac05582b30cf2))) (q (q (w 0x1b0c24a807b0ea2 0x137c3a58709086a 0x107c0d180d109ce 0x56e33584790a6a) (w 0x55c024856f0c11 0x1cc405d841b096a 0xa841ba82288303 0xf9425d867908a2)) (q (w 0x1c2415b80d50572 0x52411b87928313 0x1d440c482ed031f 0x7ec0a686db0302) (w 0x51c0d180d102b6 0x139c29b8535083e 0x1d2c00b847909be 0x157438480630cd6)))) (q (q (q (w 0xe41db82810ec2 0xba40cc8448828f 0x12b40e582cd05c6 0x151422b84df0a6e) (w 0x1ec15987b70ea2 0x19ac3a5849502d6 0x5041ab83b700c6 0x3c20adc6c3086a)) (q (w 0x16e401783070096 0x19e404982390b66 0x88c05d829f0572 0x16c429c815a805f) (w 0x1c2400b840b0236 0xedc14087610aba 0x51c1ad83570072 0xbc409480f28313))) (q (q (w 0x2ac1ff82c90cf2 0x56c0b580530d1a 0x2ec3a5873101a2 0x10d41db80630cd6) (w 0xe4c20740ab8d86 0x56e3cc834c81e7 0xbc33c85490126 0x9c4111829f0572)) (q (w 0xda40c78412805f 0x13f40c0802f0a8a 0x344398874b002e 0x6841db80630cd6) (w 0x51c0c480f30156 0xe43b0855d0e12 0x1040ce402f8502 0xe2c3d382030ada))))))) (q (q (q (q (q (q (w 0x19340e582e5009e 0x544256808f03f6 0x1f442988537024e 0x1edc246854508ae) (w 0x2ac01786db0566 0x624079873101a2 0x18c33580bb028e 0xa043b0855d0e12)) (q (w 0x178a017c039076e 0x169c2ea81b5098a 0x55c18d86090c0e 0x1ac33c404180a6) (w 0x104000808f0126 0xbc37a874b02c6 0x18c33580d10e62 0xedc3b0855d0e12))) (q (q (w 0xe43618281086a 0x1060c286da8003 0x1d842ae87090002 0xc1432f40018072) (w 0x1db43b785d30222 0x16142c185890157 0x2dc049804f01da 0x1b6c33c864d07fe)) (q (w 0xaa409381510f26 0x34400084dd029a 0x1d6439080170e62 0x18c335874b0a12) (w 0xedc3b0855d0e12 0x107c1b8802f0dea 0xe414084790a6a 0x16142e380408223)))) (q (q (q (w 0x1c2421a86c30b76 0xb040bd82b08083 0x21425a826504ce 0x5340c880af0ea2) (w 0xfcc0a4808f0082 0x4b407d849105b2 0x14d420f81110346 0x137c27484eb0a5a)) (q (w 0x1d2c284801708f2 0x157438480630cd6 0x1bd41db82810ec2 0x2aa020c039005e) (w 0x16142c185890632 0x1b6c04980ed033a 0xe2c2b687510442 0x19341ff80b7009e))) (q (q (w 0x49c0a887930cf2 0x34400084dd0552 0x1d6439080170e62 0x18c335874b0a12) (w 0xa043b0855d0e12 0xe401786f5076e 0x3cc08d840a8003 0xd5c1ad80010b62)) (q (w 0xa0400b83b70082 0x601c87610aba 0x26c10b807505f1 0xebc16c80d5003e) (w 0x20c2a083650d5a 0xe6420f8535074a 0x53c09e84170dc6 0x8d405e8168803f))))) (q (q (q (q (w 0x1f043b78549058a 0x160c1a6807d053e 0x83c0de81590b0a 0x19e415080930f26) (w 0x1ec11187510232 0x14243ac8721002e 0x7c33580d10e62 0x10d43b0855d0e12)) (q (w 0xe436d86c30502 0x167c2308436805f 0x75c1808419098a 0x2dc3b980490ada) (w 0x3441f982cf0d1a 0x12d43618053086a 0xe62020c7310636 0x12741bd80d500ee))) (q (q (w 0xe142b680b1024a 0x1e4c346841305a2 0x12639887090ec2 0x2dc2b681d5099d) (w 0x124c020804907fe 0x400b843b0636 0x19ac029843501a2 0x1d842ae8709003e)) (q (w 0xe436187310502 0x14dc05981be8083 0x1262a285410956 0xa7c15c80730cf1) (w 0xfcc167868d0092 0x10ba024c509076e 0xb2c20f81950976 0x13ac29b85350396)))) (q (q (q (w 0x1dbc2a285410956 0x13fc0398583053e 0xffc20e84350cd6 0x1f0c0cb841e80c7) (w 0xab404e80a90a6a 0x146c20e86ad00d6 0xd7c0bc839880d7 0x48c0928089021e)) (q (w 0x56406a82ab00f2 0x1e4c346841305a2 0x124035867900c6 0x1043a8841d0a36) (w 0xedc36d802f0dea 0x3440008509002e 0x1574384801f0cd6 0xbe01c82810ec2))) (q (q (w 0x1d4403d80410de9 0x12ac20f81cb032e 0x14dc29a80ad0f86 0x27c2a2845709be) (w 0xbc15987b704d6 0x1c2400f866b0002 0xa0421a87610aba 0x37a017c0390d86)) (q (w 0x1c2401784a90622 0x401c87610aba 0x10629c868c805f 0x9c4384831b044e) (w 0xab417181e88093 0xc5c0a482b90d5a 0x9c415082270cf2 0x11fc020c041083a)))))) (q (q (q (q (q (w 0x34439880490ea2 0x90436d801f0cd6 0x15b413a40498e12 0x24c027838b033a) (w 0x1e4c33c864d016e 0x1374154812702a2 0x12437a40638e12 0xbc12086db00c6)) (q (w 0x1cc400f866b01a2 0x15743848281002e 0x5e00080390ec2 0xdf409e8019015d) (w 0x12a4098841f06ee 0xe9c29e86ad0f6e 0x20dc186808309d2 0xa04000801707ee))) (q (q (w 0xe43b0855d0e12 0x1b6c02086f48003 0x1d2c06882410066 0x11a433586c30ea2) (w 0x1cc400f847708be 0x5e22987090ec2 0x137c27380f503ed 0x7c02d853c803f)) (q (w 0x1d843a584550ea2 0x4f4057401f88a6 0x1ab43db85ad083e 0x13a427683a7074a) (w 0x7c1fb88370616 0x1c240008453002e 0xa0401c87610aba 0x152c26983c68003)))) (q (q (q (w 0x7e1428700802f 0xb0416281ad05d5 0xce2748272805f 0xca01cc5eb04b9) (w 0x1812019c4b10dc6 0x1062a285410856 0x12610582f50da5 0x13a42ca800b05f9)) (q (w 0x1241d685af0906 0x10422140498416 0x384000405b8a82 0x18e26d82948003) (w 0x11941ef85110545 0x1ce05280f880d7 0x1d626b83bb0879 0x177203bc48b0fb9))) (q (q (w 0x1c17e407982de 0x1f6052810480f7 0x138c06a82df0319 0x24c016408389e2) (w 0x12c1a1402d850e 0x27e108818a8113 0x136c03a861504a5 0x2a60a4841080eb)) (q (w 0x1f61da807d0759 0xe62055c50b0c21 0x12c2056c35b06be 0xe9429a80ad106e) (w 0x2b6208813f081e 0x452016c4730059 0xe941d783ef0532 0x104429a85410a6a))))) (q (q (q (q (w 0x1cf2056c401015a 0x2dc09c40b381c2 0x155439d40b78a12 0x2b405980ad017b) (w 0xdf400c40b38002 0x3ce0fd82e481bf 0x87c3d387d104c5 0xacc0b982cb05ca)) (q (w 0x6140bc85dd0456 0x151428c862c81eb 0x70c15b819f0d02 0x1474069849b04ce) (w 0x161188009000a 0x7b42d0809f0e75 0x19d407cc46f0126 0x70407081190e7a))) (q (q (w 0x198c35b86490e6e 0x10d400080050da2 0xf32002c17901ea 0x21c05c41058646) (w 0x70407c40b98746 0x192439b873d0cea 0x2e436886630d6e 0x5e400280e10232)) (q (w 0x1607a84350002 0x21c2d484050091 0x1af207cc73d0746 0x12420286c90756) (w 0x43e28e83a3010e 0x43c07080bd01f1 0x407a80050166 0x1ca41f1802c800b)))) (q (q (q (w 0x20c3e388370162 0xaa433a82df01aa 0x1cec28084dd024e 0xb603c86d109ee) (w 0x12ac29b82cb01e5 0x198c01685450a82 0x2cc03c80f9021e 0xb607080050002)) (q (w 0x1e600080bd0e79 0xac0a6408381c2 0xac00640f38566 0xeac132840505be) (w 0x137405c823101a6 0x147434080f30552 0x14059802d0106 0xb62028104800b))) (q (q (w 0x78a05cc4050c89 0x2cc09d883501f6 0x102a079c005029e 0x35406480e3019e) (w 0x3ec20b8399022e 0x3cc0a780b30822 0x1a02002c00502f2 0x2c00680b385f2)) (q (w 0xe62064c39506c6 0x3ec20080c90dc6 0x33e0a783c30822 0x8ea071c4050265) (w 0x33c05c80ad106a 0x71c00540cf829e 0x182c1d180ad0182 0x1d942b187428183)))))))) (q (q (q (q (q (q (q (w 0x61c190802481e7 0x82c1d640258a22 0xabc153853281eb 0x105a07cc4350432) (w 0x56a064c0e30192 0xa1440240e38446 0x121c0d44105881a 0x16cc29485b6821f)) (q (w 0x5040fc41118446 0x36620380d8822b 0x4663d885550f85 0x3c000854f06b9) (w 0xd541a783350232 0x466202803e801f 0x1d9201fc401007d 0x11dc3b041238002))) (q (q (w 0x4b600081f2824b 0xd2c098c3870945 0xe4c14681e28267 0x4ee0c188068273) (w 0x3d2010c02102ed 0x4fe1d184050802 0x3920a3c3a70c35 0x1004046414d852e)) (q (w 0x56e05083b482b3 0x9442f585db078d 0x1b140c1846504ba 0x2fc1ff8509086a) (w 0x15743b140bf8636 0x1bda0b5c0e102d3 0x5ac385416f8f66 0xf420b5c0e1029e)))) (q (q (q (w 0x97c25a81b3056a 0x1d4c18d81830ec6 0x14ac29384530a26 0x15421a86c50e66) (w 0x26c1ae805f00b2 0x40407e84210086 0x1d32021c0e102d6 0x94c399809707ce)) (q (w 0x142c21a86c5017e 0x5a02ac2c90446 0x181c2f585770c66 0x1d8c18d8157096a) (w 0x1e6c17b87330e9a 0x1a3c08382c900aa 0x10c3a980b1018e 0x1ec4293873f0a26))) (q (q (w 0x26c1ae87ad0a16 0x384050867b014a 0xebc00e84b8802f 0x5140ad84af0206) (w 0x138c00b83ae803b 0x3843d985270dee 0x9fc1918006802f 0x1562a780168087)) (q (w 0xf4a02cc0010db9 0xc057405f8086 0x16602c82d28007 0x1e6c21a40bf8bee) (w 0x3ae04780ea818f 0xdfa05fc0bf0db5 0x1b22023c04b008e 0x1841de404b8a2a))))) (q (q (q (q (w 0x1b60f0806c80c3 0x1b62080c0a50b1d 0xbea05fc0bf0aaa 0x12c36a814b010a) (w 0xe00480028097 0x8e1d6802307dd 0x51633180930ce9 0x52e21b880b05f1)) (q (w 0x52e0a5817503b1 0x1ca20abc39f008d 0x34439e820d07c6 0xcc4096873c81a3) (w 0x56e177832e825b 0x1cc2079c0f30ec1 0x42608486c3024a 0x342092c093067d))) (q (q (w 0x9bc00a40d181ce 0x1ae13c806a802b 0x5f201fc3a9007d 0x88c014416b84de) (w 0x5ce25b831e8053 0x38a0bac279041d 0x153c3a640e384e2 0x13ec11c41778002)) (q (w 0x105a0bcc22304e2 0x1e0a0bec3ad0692 0x4d20c0c4fb054a 0x6c408880130022) (w 0x88c0c181d30fca 0x1b12008c1630836 0x2ec0b740138002 0x19b2088c0170cda)))) (q (q (q (w 0x1cfa09ac3df002e 0x1e2c29241118222 0xc413b825900de 0xdcc0238025030e) (w 0x136c08f82890bb2 0x17142bb8295039e 0xfcc08383ff07f2 0x5cc0ff86090c0e)) (q (w 0x1d3420d81f10112 0x14ac3d984890dee 0x173c28687250eba 0x117c18d81d70be6) (w 0x112c3a984b50e7e 0x9dc03a81ee804b 0x1cca018c50d0586 0x19b43b180250f36))) (q (q (w 0x444362840d002e 0x1e6c09a8732804b 0x9639f86c5004a 0xe142ec80470449) (w 0xa540e78415023e 0xfe401885770f16 0x7fc303808907e6 0x7c42e785f302e6)) (q (w 0x1d3408d81d70836 0x122437b807f096a 0x14ac3d9876308a6 0xc6c00b866d07be) (w 0x1e6c22587330ea6 0x1b1420687250eba 0x1ec401280b10e7e 0x1ac3d8873e804b)))))) (q (q (q (q (q (w 0xc601280170cda 0x1f040d580950051 0x17042f585a30b7e 0x1342ff81548053) (w 0x1d8c12f874d08a6 0x12cc1f3852b0c9e 0xb043c5822300b2 0xd4127834104aa)) (q (w 0x5a438580170cda 0x940c1850f081a 0x1ec439f80310e66 0x1d8c0aa874c808f) (w 0xc4399802507ce 0x9602385c10bd6 0x14540ac84bf0229 0x2ec05a873f0d1e))) (q (q (w 0xc439980250162 0x5a438580170cda 0x5c2388752802f 0xe9441b401782de) (w 0x40400d8244804b 0x154439a401b814e 0x11e25280be8063 0x2a02cc2b3017d)) (q (w 0xeb201fc03f0232 0x156c3b1406f8d8e 0x1fe07b817080eb 0xb0433b80970fd1) (w 0x82417682e50286 0x60c00883c9053e 0x1b0401e874f09fa 0x1e6c22984810e92)))) (q (q (q (w 0x1bcc285852b07ce 0x30c0ec403d8e5e 0x1941f384bc8113 0x12ba04ac099045e) (w 0xb5404a81d90f5e 0x256397803d017e 0x2540a785510e81 0xf405f862b0ec6)) (q (w 0x18ac310403d8f66 0x14ac271817c812b 0x1cbc04a87410a4e 0xf9c3a44097817e) (w 0x88c0c182550052 0x1e543a740998176 0x26633480990163 0x31c01e80970b0e))) (q (q (w 0x1424397879b0d82 0x26628880988187 0x104420b84010899 0x1cbc061873b0172) (w 0xee026803a8173 0x1abc3ee80210265 0x138c2118317061a 0x1d2424386fd09c2)) (q (w 0x9542e180290aee 0xa0c36082330306 0x2c405d85110446 0x1ec439d87b30de6) (w 0x2e43a0879b0cd2 0x8604b803d0e5e 0x7440b581eb0075 0xa400881b1092e))))) (q (q (q (q (w 0x116c00a83c903a6 0x60c111850702c6 0x6042da81248023 0xc1c07584bc802b) (w 0x13414d85c30f02 0x1d3c27184e50592 0x1e54293868b0c96 0x1d040a0815107ce)) (q (w 0x1e6c3608279012a 0x1cbc01081270176 0x1cea010c03d0cd2 0x862c380210f62) (w 0x1e6c36082710131 0x2fc3d986f30cd2 0xa6397803d0042 0x13f43ca80110e9d))) (q (q (w 0xa439d810f0e92 0x1bcc138879b0d82 0x19a401080bf0f66 0x4616d803d0e5e) (w 0x2b430581c705e5 0x155c3a080010e76 0x443b0872f0526 0x204c0ac80428023)) (q (w 0x2f2010c51d01a6 0x5c3a240298002 0x10e2b286728077 0x5d2026c0010e89) (w 0x22407e409587be 0xce01984168113 0x4dc233805d0111 0x22605380be80bb)))) (q (q (q (w 0x1ea04bc0bb0c51 0x2661c9838f051a 0x1dd203dc00b00f5 0x54406440a784e2) (w 0x3bc2da81788163 0x1e6c29f40b984e2 0x1ada061c0e1002e 0x64c1d640c78f62)) (q (w 0x153c00940c985b2 0x34e1ad85748027 0x4e3608013018d 0x7d203ec30d00f9) (w 0x155436040c789f6 0x2fa009c0130d86 0x8cc05740eb855e 0x3de11f80be815f))) (q (q (w 0x2fa045c08b017d 0x15a405f410184c2 0x43e3db80be820f 0x2fa088c3eb017d) (w 0xccc05f41158486 0x46e16a80be8233 0x12208fc5f9017d 0x3e405f40498466)) (q (w 0x116119804481f3 0x2fa099c147017d 0x8cc00141358296 0x6e00d80be8007) (w 0x2fa03fc07f017d 0x8cc03e405d80ba 0x2fe027812480fb 0x1cfa092c55b0e69))))))) (q (q (q (q (q (q (w 0x1cfa09bc0e10a9e 0x3ec11d414381c2 0xe3c09c4117822e 0x4d427686ae8273) (w 0xd2c1a980370232 0x185c05540378266 0x53c08d411984e2 0x29605287c48237)) (q (w 0xcdc00882d9001d 0x82007c3a301b6 0x3e00780218c16 0x103c1cb81530821) (w 0x79400384010267 0x147401680d90c7e 0x2cc305800f0746 0x1e01083a301b6))) (q (q (w 0x44007c2931065 0xf3c011800c8043 0xb6402280af07aa 0x8e30583a309be) (w 0xb63b080c11065 0x17a059c5550de5 0x17e01f80dd02b2 0xca41ea87030015)) (q (w 0x4cc19b80208017 0x71414c86cf0a86 0x71c11d4021821a 0x2c1e5802107de) (w 0x145416c83ad05f2 0xcf41d1805f09be 0x232003c60b000e 0xf5400684010046)))) (q (q (q (w 0x182c00480f7010a 0xe8c16c81d88013 0x1e004800701ae 0xeb417c80cd0015) (w 0x182c1d181e50136 0xb405483308013 0x2c1e5809d0c7e 0x2400385150c16)) (q (w 0x1c04e863f03b2 0xfc0ec400b8012 0x1c31f809d0016 0xebc30583a30012) (w 0x4438340078746 0x1cf402a873a8013 0x2f4005c73b024a 0x86000873c801b))) (q (q (w 0xcdc0088079001d 0x1841a984870746 0x121c096830d023a 0x474030830d06a6) (w 0x121c079400f8746 0xe94007809900fa 0xda40d34011823a 0xc3403b879d02da)) (q (w 0x46008800f09da 0xe94007809902b5 0x2a007c011023a 0xe8c01480118002) (w 0x183c3a1400f801e 0x20dc00781068047 0x73404b86e6801f 0xe9c1d2807a805b))))) (q (q (q (q (w 0x17e05d80b880ab 0x1860bd81830425 0x1de077817b0afd 0x3c09e80d30475) (w 0x198a007c14f106a 0x3e003800f0002 0x137c29380070041 0x1ee0038029021e)) (q (w 0xcdc00380c300f1 0x1f6012804880f3 0x34c09c824d082d 0x2ac04f863a810b) (w 0x58c0f685bf0b42 0x5dc39b408d84e2 0x19c1a88453011a 0x5240a880190006))) (q (q (w 0x3ec2c5808f06fa 0x21424881a3071e 0x39c19b82db0012 0x4c03d8007001e) (w 0x37c057400380f2 0xe9c04c81a30d5a 0x941fb807d09d2 0x39c03d8003106e)) (q (w 0x9b439e4003801e 0xa7c07080d104ae 0xb409382710006 0x182003c1410492) (w 0x8540098109057a 0x188c12a817b040e 0x160c18382c10af6 0x3440e580ef014e)))) (q (q (q (w 0x16c25585370612 0x3e2a285410082 0xe041be802d000e 0x9241f984050706) (w 0x49c13882230006 0x3a003c0fb0282 0x9c411180030492 0xc240688076801f)) (q (w 0xb8406a80e1040e 0x924016800f05be 0x49c13882230006 0x1141e7400f8282) (w 0xdd400780870033 0x1c207837b06f2 0x23c07d8149027a 0x9cc2748478800f))) (q (q (w 0x1e1ab8003000e 0x1cf433c80b70f25 0x3e093827104ae 0x34400780010289) (w 0x1504016829f01c2 0xebc274839b0746 0x3ec0a48141000e 0xc16d840d0492)) (q (w 0xdd400c4007827a 0xe8c054840f075e 0x43318405010e 0xbfa003c13d000e) (w 0x1ca41d180ad01ea 0x384398400f8002 0x3e0038003001e 0xbfa00cc0010e75)))))) (q (q (q (q (q (w 0x6406780ad0092 0x3c003800308e6 0x1d2c23487608033 0x114c0d480ad0092) (w 0x1c0078019019e 0x860708020801f 0x22007c019001e 0xcac16e83e30aaa)) (q (w 0x23c11d802b053e 0x1a041d183af015a 0x3c003822305b6 0x84007c0290a0a) (w 0xb9c05a81188033 0x384047868d0cd6 0xcc24881270282 0x6405680490162))) (q (q (w 0x3e0038003001e 0x53c2a08535022d 0x26c1a24019801e 0x8ec02a821b075e) (w 0x294371839900da 0xae406a8033082e 0x3c0a780190556 0xbe2001c003000e)) (q (w 0x21c01580f7007e 0x137c27480830d02 0xe0018059021e 0x32003c51f0041) (w 0xce408f400d8222 0x46c04581d88033 0x860a78065095e 0x12bc00683b70299)))) (q (q (q (w 0x9602e814f01fa 0x28c00d84af00d1 0x6e0108025029e 0x204010c0f701c9) (w 0x9607583b7036e 0x82014c1c9008d 0xbac166800d076e 0x3f401280290372)) (q (w 0x3ac00684af0206 0x45400c801b029e 0x76403f80a2801b 0x45400680c50196) (w 0x22408a814f01fa 0x6603a803a801b 0x6428f87b10021 0x4200dc54f0023))) (q (q (w 0x6c3a740218aa2 0x28400e402588e2 0xdb4102802e803b 0x16cc2db857b0b46) (w 0x3fc01a8183018e 0x2c0a78755004a 0x14ac229851f0f62 0x19dc15287b30de6)) (q (w 0x440108741003a 0x1cc013808f001a 0x6ba014c01b0dfe 0x66c309402b8072) (w 0x109c04885b3060a 0x44a017c41b047a 0xa44095827b07e2 0x6ec10e81fb0c96))))) (q (q (q (q (w 0x12dc017815d02ca 0x4842f584a703e2 0x141c29784fb01fe 0xf419b825b0eaa) (w 0xa94379822308a6 0x34008801d0cee 0x53c0748027011e 0xffc3d9865100ae)) (q (w 0x1bfc03984d50d16 0x106c28f87b10016 0xa400984890e92 0x6c01087410a56) (w 0x8743254025804a 0x59c0b281bb00e2 0x164c2db823d02ba 0x1d241ff82c9004a))) (q (q (w 0x122402b868b0ca2 0x3a4014801309aa 0xa9437f808f00e6 0x1bcc111801d0cee) (w 0x53c29587b30016 0x843aa87410f62 0x13ec28f80ff0036 0xaa005c00d0022)) (q (w 0x874009400d8636 0x4e24480128023 0x4c200dc0070075 0x121c37e803709c2) (w 0x155c193401d861a 0xc00280b28043 0x1bca010c0210662 0x84149402580d6)))) (q (q (q (w 0xb5c204823a8043 0xe441ca823a804f 0xae2ad86208053 0xbe00180050de9) (w 0x1c243b080231066 0x1ec4019c7610aba 0x21c09f804a806f 0xf6091873c8073)) (q (w 0x5840af87cb02fd 0x54189858309b2 0x1194029812f017e 0x8e200ac2a50126) (w 0x160c3e0876f00c6 0xa2a01fc0f10b0a 0x1a020c3fb0216 0x1582022c033006e))) (q (q (w 0x1d2015c0450056 0xdc00d40458002 0xcc01b81368037 0x6a023c0370e76) (w 0xcc015801b881a 0x4ec04a872c8093 0x16cc2dc857b060e 0x105a025c0bb02f2)) (q (w 0xb432182d70052 0xc6c01f8015093e 0x1bb436f83df00a6 0xd402586ef0dca) (w 0x144049840d006e 0xcc23880470ae6 0x192a00ac2a509f6 0x49c09782eb0022))))))))) (q (q (q (q (q (w 0xf7c071805f0582 0x153c00486f30e0e 0x12427d82a5002a 0x1ecc01580470126) (w 0x6c01940118066 0x6e015854f002b 0xa6383800b0cd1 0x4601980110036)) (q (w 0x5601585530029 0x153c00440118022 0x540248011066e 0x3c00286708023) (w 0x3c2a7867a801f 0x12402180330016 0x2e00886770056 0x322007c0130a55))) (q (q (w 0x52420b852709c6 0xa43d98025001e 0x1cbc238874f0e0e 0xdc39d85530023) (w 0xcc005802b0036 0x154c004400b8092 0x12400d800b066e 0xc00286f28017)) (q (w 0x16010800a8007 0x2e01087b10ec9 0x9a2009c0390f75 0x4c00f40158042) (w 0x8a009c015020a 0x840058013005e 0x8401e400b8f62 0x1c00c80138016)))) (q (q (q (w 0x154c003c00b0026 0xe741f880408017 0x1c010848e8027 0x662a78006802b) (w 0x52007c00f0029 0x6439d401b8f62 0x14ec00e401b8036 0x760028015000e)) (q (w 0x6600a80190051 0x14ec035801d0a99 0x3c00d8019000e 0x153c3a7400b8016) (w 0x5423880070016 0x52003c007103e 0x402003c0070f66 0x1407c400b800a))) (q (q (w 0x3e01d8764800b 0x1ec400ac0210045 0x6401881428033 0x15440228015802a) (w 0x6402680148033 0x153c00c8740802b 0x1c3a44015802a 0x843d88760800f)) (q (w 0x400740198e76 0x842a98015081a 0x843b040018032 0xffc09483c4801f) (w 0x10541c283148037 0x1bc013812f009e 0x6c34581410016 0xc6c003845907be))))) (q (q (q (w 0x1ecc37980bb0e9e 0x6400886770052 0xcdc27183af011e 0x5429384710012) (w 0x2e00780010e0e 0x3b425381570bb1 0x160c2f98013051e 0x4a40fe85e10496)) (q (w 0x1a2c1ff8201001a 0xebc047800b000a 0x14bc27c867702e6 0x5c00880bb09c6) (w 0x116418d86f30a4e 0x1ecc001833707be 0x438380090052 0x1c7400c8509002a))) (w 0x11c43a7841b0eaa 0x122000c007001e 0x854f0042 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h64 h81 h92 h106 h108 h110 h120 h122 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695053 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1168 85),Z2409,Z3786⟩,⟨Z404,Z1407,Z2681,Z3964⟩,⟨(R (R Z616 u92 92) u108 108),Z1712,(R u63 (R u57 Z3000 57) 63),Z4070⟩,⟨Z944,(R u101 Z1998 101),Z3347,Z944⟩⟩,⟨⟨(R u65 Z69 65),Z1235,Z2541,Z3861⟩,⟨(R u106 Z498 106),Z1506,Z2753,Z4003⟩,⟨Z771,Z1785,Z3076,Z4097⟩,⟨Z989,(R u57 Z2083 57),Z3509,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1336 u92 92) u122 122),Z2618,Z3901⟩,⟨Z532,Z1553,(R u64 Z2868 64),(R Z4030 u120 120)⟩,⟨Z813,Z1841,(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4137 u120 120)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2193,Z3577,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z182,(R Z1388 u92 92),Z2654,Z3928⟩,⟨Z561,Z1646,(R u121 Z2936 121),Z4051⟩,⟨Z897,(R u101 Z1898 101),(R u64 Z3276 64),(R Z4162 u120 120)⟩,⟨(R u85 Z1110 85),Z2233,Z3718,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,Z2417,Z3792⟩,⟨(R u65 Z443 65),Z1411,Z2688,Z3971⟩,⟨Z621,(R u106 Z1749 106),(R u63 (R u57 Z3011 57) 63),Z4076⟩,⟨Z959,Z2029,Z3436,Z959⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),Z2567,Z3868⟩,⟨(R u106 Z503 106),Z1529,Z2796,Z4013⟩,⟨Z778,Z1800,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4104⟩,⟨Z1006,(R u121 Z2102 121),Z3517,Z1006⟩⟩,⟨⟨Z153,Z1341,Z2642,Z3908⟩,⟨Z544,(R u63 Z1572 63),(R u57 Z2914 57),Z4035⟩,⟨Z819,Z1856,(R u64 (R u63 Z3221 63) 64),(R Z4144 u120 120)⟩,⟨(R u85 Z1068 85),Z2211,Z3635,(R u85 Z1068 85)⟩⟩,⟨⟨Z190,(R Z1392 u92 92),Z2659,(R Z3936 u120 120)⟩,⟨Z585,(R Z1656 u128 128),(R u121 Z2940 121),Z4056⟩,⟨Z906,(R u101 Z1934 101),Z3317,Z906⟩,⟨(R u21 Z1130 21),(R u101 Z2316 101),Z3724,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1201,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3830⟩,⟨Z465,Z1447,(R Z2696 u120 120),Z3981⟩,⟨(R Z670 u69 69),(R u106 Z1755 106),(R u57 Z3015 57),Z4084⟩,⟨Z971,Z2046,Z3463,Z971⟩⟩,⟨⟨Z113,(R u121 Z1277 121),Z2586,Z3883⟩,⟨Z512,Z1538,(R Z2803 u120 120),Z4020⟩,⟨Z790,Z1813,(R u57 Z3111 57),Z4111⟩,⟨Z1013,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3545,Z1013⟩⟩,⟨⟨Z160,Z1363,Z2646,Z3919⟩,⟨Z550,Z1585,(R u57 Z2922 57),Z4040⟩,⟨Z823,(R Z1869 u108 108),(R u64 (R u63 Z3267 63) 64),Z4151⟩,⟨(R u21 Z1080 21),(R Z2219 u108 108),Z3653,(R u21 Z1080 21)⟩⟩,⟨⟨Z305,Z1397,Z2663,Z3945⟩,⟨Z589,(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z4060⟩,⟨Z926,Z1958,Z3322,Z926⟩,⟨(R u21 Z1144 21),Z2339,Z3763,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1219,Z2488,Z3841⟩,⟨Z488,(R u85 Z1481 85),(R u37 (R u21 Z2716 21) 37),Z3993⟩,⟨(R Z723 u110 110),Z1770,(R u121 Z3039 121),Z4092⟩,⟨Z982,(R Z2060 u120 120),Z3500,Z982⟩⟩,⟨⟨(R u65 Z125 65),Z1311,(R Z2592 u122 122),Z3895⟩,⟨Z521,Z1542,(R u63 Z2824 63),Z4025⟩,⟨Z809,Z1822,(R Z3155 u127 127),Z4128⟩,⟨Z1034,Z2179,Z3569,Z1034⟩⟩,⟨⟨Z176,Z1367,Z2650,Z3924⟩,⟨Z557,(R Z1605 u127 127),(R u57 Z2927 57),(R Z4046 u120 120)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R u64 (R u63 Z3271 63) 64),Z4156⟩,⟨(R u85 Z1106 85),Z2229,Z3665,(R u85 Z1106 85)⟩⟩,⟨⟨Z343,Z1402,Z2667,Z3958⟩,⟨(R Z612 u92 92),(R u101 (R u65 Z1692 65) 101),(R u57 Z2951 57),Z4065⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),Z3335,(R Z932 u81 81)⟩,⟨(R u85 Z1158 85),(R u63 Z2394 63),Z3780,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2412,Z3787⟩,⟨(R u1 Z408 1),Z1408,Z2682,Z3965⟩,⟨(R (R Z617 u92 92) u108 108),Z1724,(R u57 Z3002 57),Z4071⟩,⟨Z945,(R u101 Z1999 101),Z3432,Z945⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1239 57),Z2562,Z3863⟩,⟨Z499,Z1517,Z2764,Z4006⟩,⟨Z774,Z1796,(R (R (R Z3099 u108 108) u122 122) u128 128),Z4098⟩,⟨Z991,(R u121 (R u106 Z2093 106) 121),Z3512,Z991⟩⟩,⟨⟨Z141,(R (R Z1337 u92 92) u122 122),Z2619,Z3902⟩,⟨Z539,(R u63 Z1560 63),Z2875,Z4031⟩,⟨Z815,Z1842,(R (R Z3209 u110 110) u122 122),Z4138⟩,⟨(R u85 Z1060 85),Z2194,Z3578,(R u85 Z1060 85)⟩⟩,⟨⟨Z183,(R Z1389 u92 92),Z2655,Z3930⟩,⟨Z563,(R Z1653 u92 92),(R u121 Z2937 121),Z4052⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),(R u64 Z3278 64),(R Z4163 u120 120)⟩,⟨(R u85 Z1111 85),Z2243,Z3719,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,(R Z2434 u127 127),Z3826⟩,⟨(R u65 Z447 65),Z1412,Z2689,(R Z3977 u120 120)⟩,⟨Z622,Z1750,(R u63 (R u57 Z3012 57) 63),Z4077⟩,⟨Z962,Z2030,Z3437,Z962⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),Z2579,Z3875⟩,⟨(R u106 Z504 106),Z1530,Z2797,Z4017⟩,⟨Z779,Z1801,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z4106⟩,⟨Z1007,(R u121 Z2106 121),Z3519,Z1007⟩⟩,⟨⟨Z156,Z1343,Z2643,(R Z3914 u120 120)⟩,⟨Z546,Z1580,(R u57 Z2917 57),Z4036⟩,⟨Z820,(R Z1865 u108 108),(R u63 Z3237 63),Z4145⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2215,Z3639,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1393,Z2660,Z3937⟩,⟨Z586,(R (R Z1657 u92 92) u128 128),(R u121 Z2941 121),Z4057⟩,⟨Z920,(R u101 Z1937 101),Z3318,Z920⟩,⟨(R u21 Z1131 21),(R u101 Z2317 101),Z3733,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1206,(R (R Z2485 u110 110) u128 128),Z3833⟩,⟨Z471,(R u21 Z1449 21),(R Z2698 u120 120),Z3983⟩,⟨Z694,(R u106 Z1758 106),(R u121 Z3027 121),Z4085⟩,⟨Z979,Z2048,Z3464,Z979⟩⟩,⟨⟨(R u65 Z116 65),Z1288,(R Z2588 u122 122),Z3884⟩,⟨Z516,Z1539,Z2806,Z4021⟩,⟨Z806,Z1814,(R u57 Z3124 57),Z4112⟩,⟨Z1014,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3563,Z1014⟩⟩,⟨⟨Z161,Z1364,Z2647,Z3920⟩,⟨Z554,Z1587,(R u57 Z2924 57),Z4041⟩,⟨Z824,(R Z1870 u108 108),(R u64 (R u63 Z3268 63) 64),Z4152⟩,⟨(R u21 Z1085 21),(R Z2220 u108 108),Z3656,(R u21 Z1085 21)⟩⟩,⟨⟨Z308,Z1398,Z2664,Z3946⟩,⟨Z590,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),(R Z4061 u120 120)⟩,⟨Z927,(R u37 Z1970 37),Z3325,Z927⟩,⟨(R u21 Z1145 21),Z2382,Z3775,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1222,(R u57 Z2490 57),Z3854⟩,⟨(R u106 Z489 106),(R u85 Z1488 85),(R u101 (R u85 Z2736 85) 101),Z3997⟩,⟨Z724,Z1773,(R u121 Z3040 121),Z4094⟩,⟨(R Z983 u81 81),Z2064,Z3501,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),Z1312,Z2594,Z3897⟩,⟨Z522,Z1545,Z2851,Z4026⟩,⟨Z810,Z1828,Z3158,(R Z4129 u120 120)⟩,⟨(R Z1036 u92 92),Z2181,Z3570,(R Z1036 u92 92)⟩⟩,⟨⟨Z177,Z1384,Z2651,Z3925⟩,⟨Z558,Z1606,(R u57 Z2928 57),Z4047⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u64 (R u63 Z3272 63) 64),Z4157⟩,⟨(R u85 Z1107 85),Z2230,Z3668,(R u85 Z1107 85)⟩⟩,⟨⟨Z346,Z1403,Z2675,Z3959⟩,⟨(R Z613 u108 108),(R u101 (R u65 Z1698 65) 101),(R u57 Z2953 57),Z4066⟩,⟨Z936,(R u101 Z1988 101),Z3337,Z936⟩,⟨(R u85 Z1159 85),Z2395,Z3782,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2413,Z3789⟩,⟨(R u65 Z434 65),Z1409,Z2683,Z3966⟩,⟨Z618,Z1728,(R u57 Z3003 57),Z4072⟩,⟨Z946,Z2011,Z3433,Z946⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2563,Z3864⟩,⟨(R u106 Z500 106),Z1519,Z2765,(R Z4009 u120 120)⟩,⟨Z775,Z1797,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4099⟩,⟨Z994,(R u121 (R u106 Z2096 106) 121),Z3514,Z994⟩⟩,⟨⟨Z149,(R (R Z1338 u92 92) u122 122),Z2630,Z3903⟩,⟨Z541,(R u63 Z1566 63),(R u64 Z2879 64),Z4032⟩,⟨Z816,Z1843,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4139⟩,⟨(R u85 Z1062 85),Z2195,Z3579,(R u85 Z1062 85)⟩⟩,⟨⟨Z187,(R Z1390 u92 92),Z2657,Z3933⟩,⟨Z564,(R (R Z1654 u92 92) u128 128),(R u121 Z2938 121),Z4053⟩,⟨Z901,(R u37 Z1911 37),(R u64 Z3279 64),Z4165⟩,⟨(R u85 Z1112 85),Z2299,Z3721,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1195,Z2435,Z3827⟩,⟨(R u65 Z450 65),Z1413,Z2693,Z3978⟩,⟨(R Z665 u69 69),(R u106 Z1752 106),(R u57 Z3013 57),Z4079⟩,⟨Z967,Z2031,Z3439,Z967⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2580,Z3880⟩,⟨(R u106 Z505 106),Z1536,Z2799,Z4018⟩,⟨Z782,Z1810,Z3105,Z4107⟩,⟨Z1011,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3521,Z1011⟩⟩,⟨⟨Z158,Z1349,Z2644,Z3915⟩,⟨Z547,Z1582,(R u57 Z2918 57),Z4037⟩,⟨Z821,(R Z1866 u108 108),(R u64 (R u63 Z3265 63) 64),Z4146⟩,⟨Z1076,(R Z2217 u108 108),Z3641,Z1076⟩⟩,⟨⟨(R Z298 u69 69),Z1395,Z2661,Z3938⟩,⟨Z587,(R (R Z1658 u92 92) u128 128),(R u121 Z2942 121),Z4058⟩,⟨Z922,(R u101 Z1938 101),Z3319,Z922⟩,⟨(R u21 Z1132 21),(R u101 Z2320 101),Z3735,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1213,(R (R Z2486 u108 108) u128 128),Z3835⟩,⟨Z473,(R u21 Z1452 21),(R Z2699 u120 120),Z3985⟩,⟨Z698,Z1761,(R u121 Z3028 121),Z4087⟩,⟨Z980,Z2052,Z3467,Z980⟩⟩,⟨⟨(R u65 Z117 65),Z1309,(R Z2589 u122 122),Z3885⟩,⟨Z518,Z1540,(R u63 Z2811 63),Z4022⟩,⟨Z807,Z1815,(R u121 Z3137 121),Z4124⟩,⟨Z1015,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3564,Z1015⟩⟩,⟨⟨Z172,Z1365,Z2648,Z3922⟩,⟨Z555,(R Z1602 u127 127),(R u57 Z2925 57),Z4043⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u64 (R u63 Z3269 63) 64),(R Z4154 u120 120)⟩,⟨(R u85 Z1103 85),(R Z2221 u108 108),Z3658,(R u85 Z1103 85)⟩⟩,⟨⟨Z332,Z1399,Z2665,Z3951⟩,⟨Z591,(R u37 (R u1 Z1677 1) 37),(R u57 Z2948 57),Z4062⟩,⟨Z929,(R u101 Z1985 101),Z3327,Z929⟩,⟨(R u85 Z1156 85),(R u63 Z2388 63),Z3776,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1225,(R u121 Z2516 121),Z3858⟩,⟨(R u106 Z492 106),(R u85 Z1493 85),(R u101 (R u85 Z2742 85) 101),Z3999⟩,⟨Z747,Z1774,(R u121 Z3041 121),(R Z4095 u120 120)⟩,⟨(R Z984 u81 81),(R u57 Z2076 57),Z3505,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1313,Z2615,Z3898⟩,⟨Z528,Z1546,(R (R Z2856 u120 120) u127 127),Z4027⟩,⟨Z811,Z1839,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4130⟩,⟨(R Z1037 u92 92),Z2191,Z3572,(R Z1037 u92 92)⟩⟩,⟨⟨Z178,Z1386,Z2652,Z3926⟩,⟨Z559,Z1608,(R u57 Z2929 57),Z4048⟩,⟨Z883,(R u101 Z1894 101),(R u64 (R u63 Z3273 63) 64),Z4158⟩,⟨(R u85 Z1108 85),Z2231,Z3670,(R u85 Z1108 85)⟩⟩,⟨⟨Z400,Z1404,Z2676,Z3961⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 (R u65 Z1703 65) 101),(R u57 Z2955 57),Z4067⟩,⟨Z941,(R u101 Z1995 101),Z3339,Z941⟩,⟨(R u85 Z1166 85),(R u63 Z2399 63),Z3783,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1180,Z2415,Z3791⟩,⟨(R u65 Z437 65),Z1410,Z2687,Z3967⟩,⟨Z619,(R Z1734 u42 42),(R u63 (R u57 Z3010 57) 63),(R Z4075 u120 120)⟩,⟨Z956,Z2028,Z3434,Z956⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2565,Z3866⟩,⟨(R u106 Z501 106),Z1527,Z2770,Z4011⟩,⟨Z777,Z1799,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4100⟩,⟨Z1000,(R u121 (R u106 Z2100 106) 121),Z3515,Z1000⟩⟩,⟨⟨Z150,(R Z1339 u122 122),Z2641,Z3904⟩,⟨Z543,(R u63 Z1571 63),Z2882,Z4034⟩,⟨Z817,Z1844,(R u64 (R u63 Z3220 63) 64),Z4141⟩,⟨(R u85 Z1066 85),Z2196,Z3620,(R u85 Z1066 85)⟩⟩,⟨⟨Z188,(R Z1391 u92 92),Z2658,Z3935⟩,⟨Z565,(R (R Z1655 u92 92) u128 128),(R u121 Z2939 121),Z4055⟩,⟨Z903,(R u101 Z1932 101),(R u64 Z3281 64),Z903⟩,⟨Z1129,(R u101 Z2313 101),Z3722,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1200,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3828⟩,⟨Z459,Z1414,(R Z2695 u120 120),Z3979⟩,⟨(R Z669 u69 69),(R u106 Z1753 106),(R u57 Z3014 57),Z4083⟩,⟨Z969,Z2042,Z3451,Z969⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2583,Z3881⟩,⟨Z506,Z1537,(R Z2802 u120 120),Z4019⟩,⟨Z788,Z1812,(R u63 (R u57 Z3106 57) 63),(R Z4110 u120 120)⟩,⟨Z1012,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3524,Z1012⟩⟩,⟨⟨Z159,Z1362,Z2645,Z3916⟩,⟨Z548,Z1584,(R u57 Z2921 57),Z4038⟩,⟨Z822,(R Z1868 u108 108),(R u64 (R u63 Z3266 63) 64),(R Z4150 u120 120)⟩,⟨(R u21 Z1078 21),(R Z2218 u108 108),Z3652,(R u21 Z1078 21)⟩⟩,⟨⟨Z300,Z1396,Z2662,Z3941⟩,⟨Z588,Z1659,(R u121 Z2943 121),Z4059⟩,⟨Z924,(R u101 Z1941 101),Z3321,Z924⟩,⟨(R u21 Z1133 21),(R Z2325 u110 110),Z3756,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1216,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3840⟩,⟨Z476,(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),Z3987⟩,⟨Z703,Z1765,(R u121 Z3029 121),Z4089⟩,⟨Z981,Z2055,Z3488,Z981⟩⟩,⟨⟨(R u65 Z118 65),Z1310,(R Z2591 u122 122),Z3886⟩,⟨Z519,Z1541,(R u63 Z2823 63),Z4024⟩,⟨Z808,Z1818,(R u121 Z3138 121),Z4125⟩,⟨Z1027,Z2170,Z3568,Z1027⟩⟩,⟨⟨Z175,Z1366,Z2649,Z3923⟩,⟨Z556,(R Z1604 u127 127),(R u57 Z2926 57),Z4045⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R u64 (R u63 Z3270 63) 64),(R Z4155 u120 120)⟩,⟨(R u85 Z1104 85),Z2228,Z3660,(R u85 Z1104 85)⟩⟩,⟨⟨Z334,Z1400,Z2666,(R Z3957 u120 120)⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),(R u57 Z2950 57),Z4063⟩,⟨(R Z930 u81 81),(R u101 Z1986 101),Z3328,(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),Z2389,Z3778,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1231 u120 120),(R Z2537 u81 81),Z3859⟩,⟨(R u106 Z495 106),Z1500,(R u101 (R u85 Z2746 85) 101),Z4001⟩,⟨Z749,Z1782,Z3052,(R Z4096 u120 120)⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z3508,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1314,Z2616,Z3900⟩,⟨Z531,Z1551,(R u64 Z2861 64),Z4029⟩,⟨Z812,Z1840,(R (R Z3206 u122 122) u128 128),Z4131⟩,⟨(R Z1040 u92 92),Z2192,Z3574,(R Z1040 u92 92)⟩⟩,⟨⟨Z181,Z1387,Z2653,Z3927⟩,⟨Z560,Z1635,(R u121 Z2935 121),Z4050⟩,⟨Z894,(R u101 Z1895 101),(R u64 (R u63 Z3274 63) 64),Z4159⟩,⟨(R u85 Z1109 85),Z2232,Z3716,(R u85 Z1109 85)⟩⟩,⟨⟨Z402,Z1405,Z2677,Z3963⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 (R u65 Z1704 65) 101),Z2999,Z4069⟩,⟨Z943,(R u101 Z1996 101),Z3341,Z943⟩,⟨(R u85 Z1167 85),(R u63 Z2401 63),Z3784,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
