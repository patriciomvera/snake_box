import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2695053 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3691421747) (lf 62129453998121) (lf 125356405981236)) (node (lf 7674638247921714299016) (lf 1564735) (lf 16712122600) (lf 138553766936676)) (node (lf 50029859676187) (lf 1044945627757707400) (lf 3244331) (lf 50029859676187)) (node (lf 127005875364007) (lf 1108007568553853078) (lf 98965710602256) (lf 127005875364007))) (node (node (lf 13221568645) (lf 103366241173668) (lf 68726792429645) (lf 12214730806)) (node (lf 12147925139) (lf 869299194305052832) (lf 1024097) (lf 12147925139)) (node (lf 53328528777233) (lf 15906513101) (lf 3293509) (lf 53328528777233)) (node (lf 128104447402149) (lf 16980385949) (lf 123155503644696) (lf 128104447402149))) (node (node (lf 11208417415) (lf 855784546461073558) (lf 974899) (lf 15033172035)) (node (lf 100615582834835) (lf 55530236715013) (lf 3252619) (lf 100615582834835)) (node (lf 319523) (lf 62128917192721) (lf 3359067) (lf 319523)) (node (lf 7315267629) (lf 1843297) (lf 10603749406) (lf 7315267629))) (node (node (lf 92919001325701) (lf 1531963) (lf 8389566517) (lf 136352864600136)) (node (lf 84626873552489231146975240) (lf 8486466157489772093634) (lf 3490073) (lf 84626873552489231146975240)) (node (lf 810742502202318980) (lf 1613973) (lf 3441009) (lf 810742502202318980)) (node (lf 11879702671) (lf 1892455) (lf 917539) (lf 11879702671)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 136904835899593) (lf 136351522422836)) (node (lf 82814444134824463330082835) (lf 4228309023) (lf 1024123) (lf 917611)) (node (lf 1302559) (lf 1695949) (lf 3391797) (lf 1302559)) (node (lf 1035923583082487942) (lf 48934106505241) (lf 123154966773776) (lf 1035923583082487942))) (node (node (lf 1105927) (lf 1499191) (lf 1957999) (lf 13087801408)) (node (lf 12147957909) (lf 106115489988768) (lf 991297) (lf 12147957909)) (node (lf 106113677910169) (lf 1695823) (lf 3457353) (lf 106113677910169)) (node (lf 792726454291169416) (lf 1826911) (lf 136349643374616) (lf 792726454291169416))) (node (node (lf 40133852209159) (lf 1107989974220062870) (lf 811059) (lf 15436636262)) (node (lf 100615582834823) (lf 15369609413) (lf 3375365) (lf 100615582834823)) (node (lf 29140078370853) (lf 123709085556881) (lf 3375461) (lf 29140078370853)) (node (lf 12684992677) (lf 6913040483) (lf 136350046027806) (lf 12684992677))) (node (node (lf 6198790635083801870468) (lf 1548349) (lf 974935) (lf 14362214486)) (node (lf 84628054252200188107210760) (lf 8486466157489704943750) (lf 3473695) (lf 84628054252200188107210760)) (node (lf 56628003282983) (lf 52232641470535) (lf 3539315) (lf 56628003282983)) (node (lf 16040583343) (lf 108203214782563847118569510) (lf 105564391079976) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 1049465172316979368) (lf 13087719478)) (node (lf 7748434236364146507923) (lf 106115691372703) (lf 2072701) (lf 16912449643)) (node (lf 8191210140627843104910) (lf 1794255) (lf 3359031) (lf 8191210140627843104910)) (node (lf 31339370061861) (lf 1794203) (lf 86871619387416) (lf 31339370061861))) (node (node (lf 4764917767) (lf 93696104730989123407855654) (lf 7584211053) (lf 125357211287616)) (node (lf 47830433718291) (lf 680003) (lf 8389599329) (lf 47830433718291)) (node (lf 106113677893785) (lf 14966972615) (lf 3293515) (lf 106113677893785)) (node (lf 10994736881380318609442) (lf 52232909938719) (lf 123155772080156) (lf 10994736881380318609442))) (node (node (lf 22541666230281) (lf 35737953558553) (lf 2023651) (lf 1597552)) (node (lf 100615985488007) (lf 47834058006599) (lf 3383707) (lf 100615985488007)) (node (lf 55528894275589) (lf 6107619411) (lf 3506533) (lf 55528894275589)) (node (lf 3288719399) (lf 107598678076773038304280644) (lf 12214255651) (lf 3288719399))) (node (node (lf 1171471) (lf 106115557187765) (lf 7986667575) (lf 126458870415456)) (node (lf 720660063086346376) (lf 99135754491495030974873608) (lf 3211559) (lf 720660063086346376)) (node (lf 56628540203047) (lf 103367511405016791359471638) (lf 3219847) (lf 56628540203047)) (node (lf 62125695639569) (lf 62129454243941) (lf 138549740404776) (lf 62125695639569)))) (node (node (node (lf 78582687194285503361908741) (lf 93091568007182266614972436) (lf 2056427) (lf 125356540198966)) (node (lf 29138736029701) (lf 860289795624386718) (lf 778303) (lf 138555109113976)) (node (lf 18144022470673) (lf 1053962173398220994) (lf 3522871) (lf 18144022470673)) (node (lf 89464347790445215167578120) (lf 1843405) (lf 105563317338136) (lf 89464347790445215167578120))) (node (node (lf 11208302727) (lf 93696104730988573316399126) (lf 111225344864161882050265136) (lf 138551351017536)) (node (lf 47832446984211) (lf 1728707) (lf 3162371) (lf 47832446984211)) (node (lf 123705863905425) (lf 53331750395977) (lf 3424599) (lf 123705863905425)) (node (lf 1925295) (lf 123710025195679) (lf 10603487262) (lf 1925295))) (node (node (lf 84122371432583) (lf 66524279119913) (lf 1859795) (lf 16913031292)) (node (lf 7896026205551489900678) (lf 56630687883271) (lf 3375385) (lf 7896026205551489900678)) (node (lf 125906229469349) (lf 1794259) (lf 3424615) (lf 125906229469349)) (node (lf 7449600047) (lf 128108474179749) (lf 15033172003) (lf 7449600047))) (node (node (lf 96217938927759) (lf 139101174472885) (lf 16577781943) (lf 136354475212896)) (node (lf 87971199107208) (lf 128107132035271) (lf 3506473) (lf 87971199107208)) (node (lf 100617059377319) (lf 1108007568553951430) (lf 3441023) (lf 100617059377319)) (node (lf 106114751766697) (lf 62129454243881) (lf 13087703092) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 3959857203) (lf 136904835916005) (lf 126455917625396)) (node (lf 7674638256168252850316) (lf 4362592311) (lf 2040054) (lf 15435956326)) (node (lf 981886983952629915) (lf 1044949476249747592) (lf 3309867) (lf 981886983952629915)) (node (lf 127005875298439) (lf 53332287348809) (lf 100065222246416) (lf 127005875298439))) (node (node (lf 13221601413) (lf 103366241173652) (lf 139104127590573) (lf 136351656640566)) (node (lf 10537345173) (lf 106115624304816) (lf 1024065) (lf 10537345173)) (node (lf 53328528744465) (lf 1679557) (lf 3342661) (lf 53328528744465)) (node (lf 97318121808009) (lf 2072781) (lf 126454038577176) (lf 97318121808009))) (node (node (lf 13355901063) (lf 1107989974220161190) (lf 1007699) (lf 15033983072)) (node (lf 118207768879251) (lf 11953832472922519257092) (lf 3293443) (lf 118207768879251)) (node (lf 417827) (lf 123709085573321) (lf 3391835) (lf 417827)) (node (lf 7315365933) (lf 15101321425) (lf 117658348077086) (lf 7315365933))) (node (node (lf 110511187370117) (lf 4228358203) (lf 7852564533) (lf 138551887888456)) (node (lf 84628054144109948558278664) (lf 7896134315035445444742) (lf 3522841) (lf 84628054144109948558278664)) (node (lf 1026915284316102788) (lf 14094467220) (lf 3482023) (lf 1026915284316102788)) (node (lf 12819226791) (lf 108203214782563847118798918) (lf 16643981347) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 12550840499) (lf 136904835899561) (lf 138550545711156)) (node (lf 10134659219) (lf 106115691405495) (lf 8389615707) (lf 1925232)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 3473717) (lf 86441664369572614550798358)) (node (lf 1384489) (lf 53332287234073) (lf 9664593936) (lf 1384489))) (node (node (lf 2617319431) (lf 31339772796967) (lf 7584211047) (lf 109964048269376)) (node (lf 12147990677) (lf 1597507) (lf 925793) (lf 12147990677)) (node (lf 123705863954585) (lf 7449731143) (lf 3490121) (lf 123705863954585)) (node (lf 1044931881915957412) (lf 6510338135) (lf 138548666662936) (lf 1044931881915957412))) (node (node (lf 22541129293829) (lf 31339772813353) (lf 679987) (lf 1925187)) (node (lf 118207768879239) (lf 15369543813) (lf 3482023) (lf 118207768879239)) (node (lf 29139809902597) (lf 123709085524113) (lf 3391845) (lf 29139809902597)) (node (lf 11611185293) (lf 15504023779) (lf 138549069316126) (lf 11611185293))) (node (node (lf 7379454313395251101828) (lf 33539064504349) (lf 974903) (lf 136353804124246)) (node (lf 84628054252200188107194376) (lf 1646665) (lf 3490079) (lf 84628054252200188107194376)) (node (lf 30239321546759) (lf 103367511432038939215151174) (lf 3252619) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 9076870068535266394278) (lf 11274838056) (lf 8781505959783715618958)))) (node (node (node (lf 4630585349) (lf 93089501971846011145191444) (lf 893035) (lf 109963377180726)) (node (lf 1220629) (lf 106115691307167) (lf 139105000063164) (lf 16913358972)) (node (lf 8191210140627843072142) (lf 1925327) (lf 3408183) (lf 8191210140627843072142)) (node (lf 31339370061833) (lf 1843419) (lf 10200834072) (lf 31339370061833))) (node (node (lf 79187223900077411688054791) (lf 93696104730989123407855638) (lf 7584211025) (lf 126456722931776)) (node (lf 30238650343447) (lf 811075) (lf 8389533793) (lf 30238650343447)) (node (lf 106113677893777) (lf 16040714439) (lf 3342667) (lf 106113677893777)) (node (lf 1433773) (lf 6376054863) (lf 10469900316) (lf 1433773))) (node (node (lf 40133852274697) (lf 31339772715033) (lf 2023635) (lf 16643981379)) (node (lf 118209782145159) (lf 56630687899719) (lf 3490055) (lf 118209782145159)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 3539301) (lf 88255274378863047984037892)) (node (lf 4228259887) (lf 107598678076773038304280612) (lf 12885426211) (lf 4228259887))) (node (node (lf 17043571204103) (lf 139101174472891) (lf 16712130791) (lf 15033262176)) (node (lf 720660063086346376) (lf 99135754527523827993837576) (lf 3375401) (lf 720660063086346376)) (node (lf 56628540137479) (lf 103367511432038939215052822) (lf 3416479) (lf 56628540137479)) (node (lf 91882494649641645491191824) (lf 57731273498697) (lf 100067638165556) (lf 91882494649641645491191824)))) (node (node (node (lf 9463472261) (lf 93091568025196665124454420) (lf 1941613) (lf 126456051843126)) (node (lf 29139004465157) (lf 1581121) (lf 14093861976347205419070) (lf 29139004465157)) (node (lf 53328528793629) (lf 7315497029) (lf 3350935) (lf 53328528793629)) (node (lf 89464347826474012186542088) (lf 2072801) (lf 10201096216) (lf 89464347826474012186542088))) (node (node (lf 13355786375) (lf 105015642742935) (lf 958547) (lf 13422362691)) (node (lf 47832447049751) (lf 1859779) (lf 3187075) (lf 47832447049751)) (node (lf 123708011454617) (lf 62128917192777) (lf 3473751) (lf 123708011454617)) (node (lf 128655344124076) (lf 123710025162959) (lf 98966650126366) (lf 128655344124076))) (node (node (lf 92919001325703) (lf 35737953443865) (lf 1728691) (lf 123158724870216)) (node (lf 7896026205551422750854) (lf 118211393167559) (lf 3408153) (lf 7896026205551422750854)) (node (lf 99517413499013) (lf 1728659) (lf 3457383) (lf 99517413499013)) (node (lf 7449468943) (lf 1062977070778040516) (lf 15301640227) (lf 7449468943))) (node (node (lf 113811198713999) (lf 139101174472877) (lf 16577650871) (lf 138553498501216)) (node (lf 87971199090824) (lf 128106595131529) (lf 3522857) (lf 87971199090824)) (node (lf 96218610196615) (lf 999917328870719638) (lf 3473791) (lf 96218610196615)) (node (lf 106114751766673) (lf 57731273269289) (lf 109963242962996) (lf 106114751766673))))) (node (node (node (node (lf 1204357) (lf 3557187603) (lf 136904835915977) (lf 15772057652)) (node (lf 7674638256168252850312) (lf 4228341815) (lf 16712122600) (lf 136354877866086)) (node (lf 981886983818403986) (lf 1044949476249731208) (lf 3178801) (lf 981886983818403986)) (node (lf 819750800968704134) (lf 66526963769431) (lf 105562780467216) (lf 819750800968704134))) (node (node (lf 11074183301) (lf 99517749035156) (lf 1067481769849749676) (lf 138550679928886)) (node (lf 99516071190661) (lf 106115624304800) (lf 991345) (lf 99516071190661)) (node (lf 106113677910173) (lf 13758931085) (lf 3375433) (lf 106113677910173)) (node (lf 128104447385737) (lf 2072733) (lf 15771828248) (lf 128104447385737))) (node (node (lf 13356032135) (lf 1107989974220161174) (lf 1007667) (lf 15301640259)) (node (lf 87421443301511) (lf 15369576645) (lf 3326211) (lf 87421443301511)) (node (lf 811043) (lf 123709085573265) (lf 3318163) (lf 811043)) (node (lf 11879686309) (lf 15101206689) (lf 123155906297886) (lf 11879686309))) (node (node (lf 110511187435657) (lf 4094124083) (lf 2023543) (lf 123159664394326)) (node (lf 84628054252200188107210772) (lf 8486430125394151096454) (lf 3375389) (lf 84628054252200188107210772)) (node (lf 1368103) (lf 1761367) (lf 3359091) (lf 1368103)) (node (lf 11745419407) (lf 108203214782563847118798886) (lf 16912449571) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 136904835670185) (lf 105565330604086)) (node (lf 12013723795) (lf 106115691405471) (lf 8255135803) (lf 16643981419)) (node (lf 86441664369572614550765582) (lf 1925325) (lf 3506485) (lf 86441664369572614550765582)) (node (lf 31338833174565) (lf 12765696389844703002650) (lf 136349106503696) (lf 31338833174565))) (node (node (lf 4764803079) (lf 31339772698647) (lf 7449927759) (lf 117660629778496)) (node (lf 12147925125) (lf 565315) (lf 925761) (lf 12147925125)) (node (lf 106113677910161) (lf 14027448519) (lf 3539273) (lf 106113677910161)) (node (lf 1044931881915957384) (lf 53332690001951) (lf 10469269532) (lf 1044931881915957384))) (node (node (lf 40133315338245) (lf 31339772813337) (lf 111830139851395718072385586) (lf 1925315)) (node (lf 100615985488019) (lf 8412634141899923931268) (lf 3514795) (lf 100615985488019)) (node (lf 55528894308389) (lf 1008921229322190992) (lf 3424613) (lf 55528894308389)) (node (lf 15906218149) (lf 1053968771944571074) (lf 11274616867) (lf 15906218149))) (node (node (lf 24740957888517) (lf 33538661785629) (lf 7986798679) (lf 138552827412566)) (node (lf 84122774184073) (lf 40136939708425) (lf 3522847) (lf 84122774184073)) (node (lf 56628540153895) (lf 103366625961301253300994070) (lf 3449251) (lf 56628540153895)) (node (lf 1450033) (lf 9076843046387410583718) (lf 123156577386536) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 93091568025198314593337380) (lf 909419) (lf 117659958689846)) (node (lf 29139004465171) (lf 105015911309471) (lf 909407) (lf 16643981424)) (node (lf 1318945) (lf 1794243) (lf 3473719) (lf 1318945)) (node (lf 57728186064937) (lf 16980386011) (lf 98966247473176) (lf 57728186064937))) (node (node (lf 9597689991) (lf 93696104703966975552176150) (lf 7584210993) (lf 12885819456)) (node (lf 47830836387863) (lf 1614019) (lf 8389533761) (lf 47830836387863)) (node (lf 123708011454621) (lf 14966972559) (lf 3359063) (lf 123708011454621)) (node (lf 1532077) (lf 6376054815) (lf 136349911810076) (lf 1532077))) (node (node (lf 40134926016521) (lf 66524279136297) (lf 2023603) (lf 16644595832)) (node (lf 7895918115861830975622) (lf 47833655336967) (lf 3326223) (lf 7895918115861830975622)) (node (lf 99517413531813) (lf 6107586579) (lf 3359079) (lf 99517413531813)) (node (lf 3288719375) (lf 107598678058756990325784612) (lf 13422362659) (lf 3288719375))) (node (node (lf 25840603766799) (lf 106115557138605) (lf 16712130775) (lf 15772418144)) (node (lf 87971199107220) (lf 99135754527527676485877768) (lf 3408169) (lf 87971199107220)) (node (lf 88858040197222780681601030) (lf 103367511432038389123694614) (lf 3359103) (lf 88858040197222780681601030)) (node (lf 106114751783081) (lf 57731273498665) (lf 105565196386356) (lf 106114751783081)))) (node (node (node (lf 10000343173) (lf 93091568025198314593222676) (lf 68727060930661) (lf 12214689846)) (node (lf 99516071190675) (lf 35738356260913) (lf 1024121) (lf 99516071190675)) (node (lf 18143888220177) (lf 14027432133) (lf 3547567) (lf 18143888220177)) (node (lf 89464347826477860678582280) (lf 1843357) (lf 109961363914776) (lf 89464347826477860678582280))) (node (node (lf 10134610055) (lf 135802505322647) (lf 958515) (lf 14362001475)) (node (lf 47832446984199) (lf 1613893) (lf 3195139) (lf 47832446984199)) (node (lf 123708011454609) (lf 53331750363153) (lf 3490135) (lf 123708011454609)) (node (lf 1417261) (lf 123710025162911) (lf 100066161770526) (lf 1417261))) (node (node (lf 110511187370119) (lf 66524816023593) (lf 1126035161941164210) (lf 126457259802696)) (node (lf 1253401) (lf 113812943986823) (lf 3424537) (lf 1253401)) (node (lf 125906229502117) (lf 14698602707) (lf 3506535) (lf 125906229502117)) (node (lf 11879702695) (lf 1044961022799544484) (lf 15435874339) (lf 11879702695))) (node (node (lf 26939175854089) (lf 139101174472861) (lf 2039929) (lf 15301738596)) (node (lf 17044376608787) (lf 1044949476249747652) (lf 3162411) (lf 17044376608787)) (node (lf 127005338443943) (lf 1108007568553951382) (lf 83572547584016) (lf 127005338443943)) (node (lf 106114751733905) (lf 62129454227529) (lf 117659824472116) (lf 106114751733905))))) (node (node (node (node (lf 1597573) (lf 3691405331) (lf 136904835915945) (lf 12080513076)) (node (lf 1543675923) (lf 4228309039) (lf 2040040) (lf 138553901154406)) (node (lf 10478020867438799962132) (lf 12175328519692063703106) (lf 3375413) (lf 10478020867438799962132)) (node (lf 1035927981531660455) (lf 53332287348761) (lf 9664225296) (lf 1035927981531660455))) (node (node (lf 13221798021) (lf 103366241058964) (lf 1135037413930401964) (lf 12885450816)) (node (lf 10268876933) (lf 106115624206496) (lf 991329) (lf 10268876933)) (node (lf 88521357598865) (lf 1941709) (lf 3408201) (lf 88521357598865)) (node (lf 128104984289417) (lf 1135030266031079580) (lf 10201464856) (lf 128104984289417))) (node (node (lf 1122313) (lf 1107986125593821334) (lf 811091) (lf 15435874371)) (node (lf 118208171548823) (lf 13490495621) (lf 3350935) (lf 118208171548823)) (node (lf 1351717) (lf 123709085556937) (lf 3514795) (lf 1351717)) (node (lf 15906250925) (lf 123709957996704) (lf 10604118046) (lf 15906250925))) (node (node (lf 110512261243017) (lf 16845889723) (lf 974951) (lf 15772336214)) (node (lf 84628054252196339615170568) (lf 8486466154191170060422) (lf 3440927) (lf 84628054252196339615170568)) (node (lf 30239724216359) (lf 48934106488855) (lf 3391859) (lf 30239724216359)) (node (lf 12819226767) (lf 108203214755541699262988326) (lf 100066832859176) (lf 12819226767)))) (node (node (node (lf 106662426886276) (lf 12550856883) (lf 1117020816129425576) (lf 12214362166)) (node (lf 14161207443) (lf 106115691372719) (lf 1135045110511911098) (lf 16644923512)) (node (lf 7010483411371519295630) (lf 1695939) (lf 3522869) (lf 7010483411371519295630)) (node (lf 31339370061863) (lf 1827035) (lf 138548129792016) (lf 31339370061863))) (node (node (lf 2617434119) (lf 93694038668630720082395158) (lf 7449927727) (lf 123158187999296)) (node (lf 1237015) (lf 581699) (lf 794689) (lf 1237015)) (node (lf 123708011454623) (lf 14966989007) (lf 3244363) (lf 123708011454623)) (node (lf 1044931881915941000) (lf 6376087639) (lf 100066027552796) (lf 1044931881915941000))) (node (node (lf 40133852209157) (lf 35737953558569) (lf 2056439) (lf 917571)) (node (lf 118209782145171) (lf 1630279) (lf 3547567) (lf 118209782145171)) (node (lf 55528894341157) (lf 1728595) (lf 3457381) (lf 55528894341157)) (node (lf 12684992653) (lf 1876069) (lf 12080021539) (lf 12684992653))) (node (node (lf 918828892453707908) (lf 68723570810909) (lf 7986798647) (lf 125359358771296)) (node (lf 88520954929289) (lf 99135754527527676485877828) (lf 3178789) (lf 88520954929289)) (node (lf 56627600613383) (lf 103367511432038939215151126) (lf 3187075) (lf 56627600613383)) (node (lf 62126769446953) (lf 1908841) (lf 11275206696) (lf 62126769446953)))) (node (node (node (lf 4630683653) (lf 93091568025198314593337364) (lf 1941739) (lf 123157516910646)) (node (lf 29139004497941) (lf 105015642808479) (lf 909375) (lf 16912449648)) (node (lf 18144022470681) (lf 1925339) (lf 3506487) (lf 18144022470681)) (node (lf 89464347826477860678582308) (lf 2072795) (lf 100065759117336) (lf 89464347826477860678582308))) (node (node (lf 10134560903) (lf 93696104730989123407757334) (lf 7584194609) (lf 136352327729216)) (node (lf 47832447000599) (lf 1630403) (lf 8121098337) (lf 47832447000599)) (node (lf 106113677861009) (lf 1712209) (lf 3408215) (lf 106113677861009)) (node (lf 1532079) (lf 123710025195735) (lf 138548935098396) (lf 1532079))) (node (node (lf 40134926082057) (lf 31339638497305) (lf 2056371) (lf 16912449603)) (node (lf 7896026205551489900690) (lf 56630687948871) (lf 3522835) (lf 7896026205551489900690)) (node (lf 99517145063557) (lf 1761491) (lf 3408231) (lf 99517145063557)) (node (lf 7449485359) (lf 130307766132901) (lf 14362001443) (lf 7449485359))) (node (node (lf 9961593105863934074886) (lf 106115557138589) (lf 16712130743) (lf 15033303136)) (node (lf 84122707067016) (lf 99135754527527676485861384) (lf 3457321) (lf 84122707067016)) (node (lf 88859811120685952352403462) (lf 118211661586583) (lf 3383707) (lf 88859811120685952352403462)) (node (lf 106114751783057) (lf 62129454243913) (lf 12080144436) (lf 106114751783057)))) (node (node (node (lf 11074084997) (lf 103915996881045) (lf 62129722662989) (lf 15772074038)) (node (lf 10268876947) (lf 106115557105825) (lf 1024113) (lf 10268876947)) (node (lf 53328528777241) (lf 1712333) (lf 3227973) (lf 53328528777241)) (node (lf 92919941079177) (lf 16980385997) (lf 117657945423896) (lf 92919941079177))) (node (node (lf 11208351879) (lf 135801968320663) (lf 974931) (lf 14362894422)) (node (lf 87421443301523) (lf 55530505183301) (lf 3227907) (lf 87421443301523)) (node (lf 303139) (lf 62127843385361) (lf 3539287) (lf 303139)) (node (lf 4094042157) (lf 123710025097375) (lf 105563719991326) (lf 4094042157))) (node (node (lf 84122371432581) (lf 66524279021593) (lf 8389566565) (lf 13422690376)) (node (lf 48932092846089) (lf 118210990497927) (lf 3473689) (lf 48932092846089)) (node (lf 125906229436549) (lf 14430134419) (lf 3539303) (lf 125906229436549)) (node (lf 12819243183) (lf 1062975421309026468) (lf 1925155) (lf 12819243183))) (node (node (lf 7674566190327676371080) (lf 139100905971885) (lf 16712122600) (lf 136354743648356)) (node (lf 32437673631771) (lf 936859236700815496) (lf 3195179) (lf 32437673631771)) (node (lf 100617059360903) (lf 1108003719927611542) (lf 9663963152) (lf 100617059360903)) (node (lf 797232803100295312) (lf 57731139051561) (lf 123157382692916) (lf 797232803100295312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6e169838306d5 0x1a7602c805f001d 0x90612084550491 0x152a124c2090489) (w 0x10fc1b6454b8ae6 0x134429a836d86e6 0x15dc29a437389b2 0xbcc1b68525087f)) (q (w 0x8d234fc2d307f6 0x156c28b83e70892 0x14ec29e84cb099a 0xb4c1fd816d06da) (w 0x15dc28844cb88e2 0xa1c0b38230899b 0x13bc28081530362 0x12e425f84bb0982))) (q (q (w 0x13620a9c46b0002 0xee418c44b9887e 0x112c1b744bb877e 0x29400744ef8882) (w 0x31400746a1813a 0x114c1c046a3817e 0xb1c1b1437b86f6 0x25c10b4381815a)) (q (w 0x18e409785ca8d4b 0x4ac07c46a78cf6 0xa3414981ba8d53 0xa4e09480f8851b) (w 0x19e42e4812f0c6d 0x4ec09485c48d57 0x13442b2844c8d5b 0x11cc202847e8acb)))) (q (q (q (w 0x13fe2b884fe8d5f 0x1ac62ad85630a75 0x121a359c4cd0a0d 0x115411146b5881a) (w 0x1ae60fc81ba8d6f 0x84a35dc5110461 0x17ca109c21d087a 0x2a407b421d8152)) (q (w 0x1af6054860a887b 0x14c235fc0a90c0d 0x6c418385030a8a 0x1b0623a84828a63) (w 0x3a361c4770905 0x103424246c58142 0xc0418e83028d8f 0x1b260e281ba863b))) (q (q (w 0x3a365c5730a11 0x4ec2fa46cd8caa 0xd0c18c46cf8bfe 0xe641c983188da3) (w 0x1b562bb85548da7 0x140c0d846d78a92 0x7e40aa81ae8a07 0x1040fa81ac835f)) (q (w 0x23410580db0376 0x304007408d835e 0x2b436241af8192 0x1b6614182308d8b) (w 0xa860f181dd0541 0x14fa36dc47308fd 0x1b7628c8375099e 0x12fa36fc2c507b9))))) (q (q (q (q (w 0x1b8600085010ad6 0xf6c1ee81cd084d 0x1176247845c884f 0xdaa247c2010429) (w 0x8c2371c4690756 0x5341ea46e58402 0x131626384c48dcf 0x145c263c5470a79)) (q (w 0x1ba60a681968a7b 0x1882107c20f0375 0x8d2375c619083a 0x151c295453d8a7a) (w 0x138e26784e28a57 0x12fe26084bf0001 0xa8a260c4d10d75 0x3a235dc1e303ba))) (q (q (w 0x82411046ed80a2 0x13ee26784fa8ddf 0x143a28cc4cf0a31 0x1b840d844cf899e) (w 0x140628081b08a1f 0x6ea297c52f060d 0x15cc26d46e184e2 0x72411145098a12)) (q (w 0x14a62b185288de3 0x2cc11b46f389be 0x10fc28346f588d6 0x13de2b184f68def) (w 0x179a29ec53d06e1 0x17a22f3c60d04b6 0x179e2f3825104a6 0x8be11b8441045d)))) (q (q (q (w 0x86211bc0b50b79 0x80411a44418a12 0x1be6010800e8bd3 0x8d237dc2cb07b9) (w 0x3a2268c4d10a22 0x15dc27940e98de6 0x14f6238853c8a23 0x412379c06701f5)) (q (w 0x1bf60898111017e 0x85a370c2750dc1 0x13ec0cb46b38d66 0x1c061ab83628dff) (w 0xcdc31286eb0871 0x7c11182ff04f2 0x18840b18025004e 0x9e424f86248873))) (q (q (w 0x4bc14c47038c42 0x6cc0da82a90546 0x88421c81b5838a 0x58a14cc5610e06) (w 0x6d61118025036a 0x117c1e944398e06 0x88413c86250dd6 0x15641f2818d0872)) (q (w 0x10ac14c856d0a9a 0x119430c86210792 0x120c1f7840908aa 0x17cc2f3861b090e) (w 0x63612982570316 0xdb214cc49f0c0d 0x10e61c482d3076a 0x15361b8844707c5)))))) (q (q (q (q (q (w 0x18942b0c49f0c41 0x1b82375c39b0c33 0x1c1615382a503ee 0x115424983d70441) (w 0xf5e2438483089e 0x882383c39b0c49 0x71c2498457038a 0x10e425c80e28e13)) (q (w 0x6d40ae828c8973 0x38a385c221054a 0x15dc1b184d90126 0x10e434f8535057a) (w 0x15c05a8117076a 0x1b0c375469f8712 0x9c1b1470d84a6 0x1c46362870f844a))) (q (q (w 0x3340688453001e 0x195414882410486 0xd2c04040cd8412 0x14403886610b1a) (w 0x38c086804700ae 0x15dc2b684d909ce 0x1a52040c5350a72 0x110c24d85398856)) (q (w 0x16341a582fe8e27 0xf540238051057a 0x15dc26c854901c6 0x198421d87130aea) (w 0x11b4040843906de 0xfd41e483b5016a 0x3fc08085308aeb 0x103c1b082fc8e27)))) (q (q (q (w 0x127c34c47158316 0xaa41e287148e2f 0x19fc2ba83890cc2 0x6ec0e2815d0396) (w 0x1a3c140828b051e 0x24c37781470d0a 0x88c05585b5022e 0x182412986230412)) (q (w 0x1b421e2c25f04ae 0xbfc368c3990726 0xe2425c4715858a 0x58c38a866100ae) (w 0x90401b82a3038a 0x2b42da8117078a 0x88c04980ab0d8a 0x1954347818b0dde))) (q (q (w 0x172405a82090d0a 0x18241298623019a 0xd8a25cc25f04ae 0x1c5416280370d8a) (w 0x103e20783008e33 0x1a6438dc49f0d29 0x12e413c825f0e3b 0x1c3412b86090c6e)) (q (w 0x56c37744b984be 0x1b3437081bb02b7 0x34c067828b051e 0x19ac23d82470486) (w 0x182431182090972 0x95c386868f0c6e 0x1b3225cc25304be 0x91c06980cf02b6))))) (q (q (q (q (w 0x1a3c14781bb0dc2 0x82423c82430516 0x1c362b6857882b7 0xdc368836105fd) (w 0x195406e808b01aa 0x1a3c123815b0522 0x18dc10484790486 0x6c427f84f08da3)) (q (w 0x66407f81db02ee 0x13e4086810b0936 0x151c22184e70af2 0x1374270836f0ada) (w 0x1a3408b80e30102 0x5de1da84690bc6 0xffc0bb80ab0b69 0x198401480570712))) (q (q (w 0x22c368867f01aa 0x72c111815d0126 0x19ac3778147038a 0x1b840dd81bd02b6) (w 0xa44145828f0b92 0x91c12180af0502 0x1824311820908f2 0xf8406e868f0c6e)) (q (w 0x100c1e583ec82b7 0x11cc241417788e6 0x1400180d483b7 0xfb6360861487c3) (w 0x95c25c81db02b5 0x17f20adc25304be 0x9c38043ff8d82 0x78c12280cf0d9a)))) (q (q (q (w 0x89411186e102fe 0x2b423d82090d1e 0xd5c1bf44b98c12 0x1b3227fc47b09f3) (w 0x13fc368c041019e 0x1b0c31b866b0972 0x12e60ad825f04ae 0x19541e281830d89)) (q (w 0x82414885c90446 0x95c30481e30dc2 0x19821e2c25f0d1e 0x58c1ad87150d3e) (w 0x4f41f080d500d2 0x62c1e0812f0d56 0x1954347836501ba 0x1b32034c1c90c6e))) (q (q (w 0x1a415341c986b6 0x16d40ee81810d0a 0x89411182770dc2 0x1a3c12280410d8a) (w 0x1a610486370caa 0x40a27fc6550e21 0xa9a355c1b70726 0x1b3404886ab025e)) (q (w 0x774111827709fe 0x19540c581890d8a 0x1aae09782a489ff 0x10e40cc85110a69) (w 0x1c54330805707f6 0x2d415181c502c6 0x1bbc0a386ab0b92 0xc01c817f0dc2))))))) (q (q (q (q (q (q (w 0x1a3c0b2818b09fe 0x11e434282090caa 0xf140348453047e 0x97c12b86370c12) (w 0x1b821e2c4b902b6 0x18c225cc2790d26 0xf1229ac62b0812 0x102424243c58d86)) (q (w 0x16f4229869e8c57 0x9dc09785af0906 0x78c35d8613054e 0x61c30d818d03ba) (w 0x179c12b85f307da 0x94c12f86230316 0x94c12f862303b6 0x8820adc15b078a))) (q (q (w 0x1a7c2de4187836a 0xf1c09a812f0b5e 0xbac1708331065a 0x186c2298365056e) (w 0x1c0c0c3418d88e6 0x11540c686130812 0xfb424184870316 0x97c12b86230be6)) (q (w 0x1b14111418d84a6 0xa3c02182e18dc2 0x82415b8243048e 0xb860c082e0878b) (w 0x82415b83c5008a 0x91a1f6c6c30d1e 0x9222d7c043008a 0x6240af828f0da2)))) (q (q (q (w 0x16bc34783c5044a 0xddc22e46318412 0xa3c35d824904f2 0x8242d78189036e) (w 0xadc31883cd078a 0xb9c18886c50d1e 0xadc0c583ed05ca 0xbac10485af0d86)) (q (w 0x22c01286cc836f 0x22e10482230dde 0x6de0c6825f036d 0xdde216842f0a61) (w 0x91c14786e10115 0x8242d7868f0486 0xf1612f818d0d86 0xd3c1ab83710cd5))) (q (q (w 0x9c0cc836301be 0x1b14112814702c6 0x13cc29d825f0316 0x156c05785770ac6) (w 0xa3c1f382490aaa 0x119c1e483f50366 0x8240c586850312 0xf3c0b2825f0d86)) (q (w 0x1a3c15b82e081bf 0x7220ccc2090b5e 0xb14112836302be 0x111c1f341c98d8a) (w 0x37c0e4867e85c3 0x16bc15b82cf0332 0x1b0c0db86610412 0x56c1e2825f031a))))) (q (q (q (q (w 0x12242bc849a81bf 0x124c2ac86990ada 0x14e41e483f507c6 0x1bbc0ae81cd0cfe) (w 0xa3c1da81bb0dc2 0x9042e482810516 0x666361868f019a 0x58a0dbc2b70d89)) (q (w 0x8940e48363004e 0x6240d981b70393 0xb3c0c58199008a 0x1b0c3428209056e) (w 0x16d408b80808313 0x24c05581cb038a 0x6ec37082230dde 0xa3c05a83b50872))) (q (q (w 0x9042e482810516 0xb9c1c48045019a 0x82415b81890cc2 0x1b0c33586850d1e) (w 0x6dc13a81c8808b 0x114021808b05ce 0x114c232847908f6 0x82436180df089e)) (q (w 0x63415b825f0316 0x1b0c0c6404582b6 0x95c022860902b6 0x1b0c2f3404584be) (w 0x62c12f80450c6e 0x37e01c80f8808b 0x29407d801f0449 0x62609586a302b7)))) (q (q (q (w 0x14ec11c844b06e9 0x111411c418d8a2a 0x158c2bc85150936 0x6662ac855b0ada) (w 0xf9416983c90a69 0x18d4215819907d2 0x16fc14481b3876a 0xfbc31480af0312)) (q (w 0xa2405d81b2869f 0x2a407a41b387de 0x6cc2df812b078b 0x5b412585f5069e) (w 0x11d423b862d0c1a 0x18cc241845508ca 0x1a82095c0450b32 0x4ac2434035806a))) (q (q (w 0x6ce24f85aa8257 0x4bc14682750e15 0xfa421585a6879b 0xed40c643ed87de) (w 0x169a0c6c2890176 0x1c2c0d9c2790366 0x158c0c68591025e 0x16940c583ed0ab6)) (q (w 0x61a1f6c59702da 0xb4c2ce84090366 0x165c125859507da 0x119423a84770b3e) (w 0x121c0c5848308aa 0x6661da819887db 0x2bc0c485cb0512 0x1a841f2805d01f2)))))) (q (q (q (q (q (w 0x58c34082250792 0xfbc33186590812 0x111622a815b08ca 0x412298c0a90449) (w 0x784089810f0772 0x1112087c2a7013a 0x10ac09d8445893e 0x1bf229ac27904ea)) (q (w 0xa3415381e10976 0x6620f0c1bb0276 0x7842dd82890176 0x9f4139839f072a) (w 0x127c1f2860b04f6 0x17ec20486010792 0xfbc29a85f90c0a 0x10920ccc42b08ca))) (q (q (w 0x182c249839f038e 0x18142fd8409093e 0xf5c22241e1889e 0x78411081b5038a) (w 0x4ec21581990552 0xe320ccc47708aa 0x1afc11241b58202 0x10240c3827502c6)) (q (w 0x56c23b818b0cbe 0x61a0f0c4550276 0x181a0c3c27907ae 0x62c169819903c2) (w 0x61c33641e182da 0x7842fe8669093e 0x11dc23a84550316 0x1141f684870496)))) (q (q (q (w 0x13920f0c4770dd6 0x6d408385410aee 0x1562083c3510202 0x15820dac49b0e1a) (w 0x9f623b870708ee 0x44a222c27907ad 0xf3414980f5006a 0x19640c685cb0312)) (q (w 0x4ec336860b0d26 0x11d422a83c30736 0xfa42ad856308ee 0xd61f784650856) (w 0x17e430284bb0b75 0x6341758411088a 0xfa42ad85630332 0xf0e1f784650856))) (q (q (w 0xe7c1e181870bf9 0xf0e23b847508aa 0xc9c191821f07bd 0x62438584bb01ea) (w 0x63417585cb0822 0x182c34986590332 0xd41e383c30cda 0x10ac1f4855b0ac6)) (q (w 0x1154228813b07de 0xd623b847508ca 0x61e23b8455030d 0x158c2ad41998c0e) (w 0xd40cc8696843f 0x111c36e8238806b 0x158c2ad83e70892 0x2ec1da818d0512))))) (q (q (q (q (w 0x11d423283ef0cd2 0x43c370419982da 0xf3407a827704e2 0x19442e381890e16) (w 0x62c0cc813b0d16 0xa6424f845508ee 0x9f40b6824b006a 0xfb4243818b03c2)) (q (w 0xf1a01ac12b008a 0x14442aa410f877a 0xdd437b821a8333 0x7861a98205012a) (w 0x3f403980750a1d 0x464085810d01fe 0xd601a848280e7 0xe641ec82fb0599))) (q (q (w 0x2a407d822506c6 0x186c125860302b6 0x120c229845508ee 0x168c09d84870c92) (w 0xd6022812b006a 0x1d633683b50b95 0x3d207fc5630a9d 0xd8a00ec0f9003a)) (q (w 0x29c07d812b8042 0x11cc201848484fb 0xd60ed8034877b 0x1a721e1c0a90445) (w 0x4e407c80f5013a 0x7760ee82a6879b 0xf7e13a86e1051a 0xa9415481fb0519)))) (q (q (q (w 0x7dc03c81ea87db 0x9d437083df051a 0xe6c2d5407987da 0x6ea222c49d07bf) (w 0x12742d444bb8516 0x11601a804507be 0x37a1e1c2090785 0xf0c0c280df8082)) (q (w 0xa8609d818b0542 0xae415d831508b9 0xf0e0ad81ae8577 0x82409d81b90576) (w 0x19341e141b9847e 0x9e409d81b90dc2 0x3d20dcc20904e2 0x6e60dc83c38276))) (q (q (w 0x116c10686f906c5 0x7760ee86e087bf 0x4ec12a81b90c3e 0x4ec34781dc8373) (w 0x6e615080a90372 0x3c410480390309 0x1040c240f18446 0x1a4a0c2c1e30476)) (q (w 0x6ec20c84170926 0x12e437782a9038a 0x4ec05480f0838b 0x3e401c86a081e3) (w 0x3c4370864d01ea 0xb4c32f40f18276 0x61407841dd8cd2 0x3c60c581b903c6)))))))) (q (q (q (q (q (q (q (w 0x61634782550c3d 0x89c10581df0d91 0x18920dcc2a90446 0x12440e2420b84f2) (w 0xf120e2c28f0516 0x193415d423b8276 0x71411d81af047a 0x4ec104815b0516)) (q (w 0x8ee0548362838b 0x90c0d78453056a 0x8240ad81c50482 0xd1403f41c58276) (w 0xc64037803d03fe 0x77c0e380ed0d42 0xa940dc839f072a 0x9e41d084930552))) (q (q (w 0xf340ff407f8276 0x1c240dd826700fe 0x6e415480a503be 0x189403fc279054a) (w 0x1a62076c13b0c22 0x3b412a865500fe 0xd40c2813b0316 0xf6411d407f8536)) (q (w 0x6161ab823a81db 0x20dcc20d0449 0xd438d41c7898a 0x1fe03f849d0536) (w 0xa6c01a80f10389 0xad41b1407f80fe 0xf140d780a90572 0x3c6104813b02b6)))) (q (q (q (w 0x1bc18c83450105 0x56c2c683990726 0x1b841ef81f103ce 0xa9c34786550d2a) (w 0x7b4154827504ee 0x6be09d80fb006e 0x8940e2c3d902c5 0x114c22a836302b6)) (q (w 0x62c0d784870906 0x7b409d82a904ea 0xd2c04241af80fe 0x6be05481ae83bf) (w 0x7fe31080bb0b8d 0x6be09d81af0789 0x4ec154849d0415 0x3c40d7825503da))) (q (q (w 0x128c31b407f80fe 0x78c12340f180fe 0x1a620d7c2090492 0x18e2078c0f10736) (w 0xf92105c49d0736 0x1fc10542498792 0x18d2078c0f104ba 0x1bc4112420b894a)) (q (w 0x18340c7834e84cf 0xa8601a862d0c66 0xaee002800301b5 0x89413380ed02c5) (w 0x18440c482bb043a 0x8440c582a1049e 0x114c360848700fe 0x11dc239846508aa))))) (q (q (q (q (w 0x18d2076c0f10906 0xd41e6858503e2 0x3b4078807f0c52 0x93c256862080ff) (w 0x3c4241847700fe 0xb4c1e483e680ff 0x7c42d340ed88da 0x7b415140f18afa)) (q (w 0x1fc12f84448313 0x8743618636843b 0xd3e36185a88543 0x41406a812f0221) (w 0x7241888331011e 0x1a417382e90d8a 0x10411f818103ca 0x19541b282090316))) (q (q (w 0xb140b14069851e 0xf5206ac22506c6 0x92422f83c90dae 0x103c214867f057a) (w 0x10c01b81eb0e32 0x198406a86c5007a 0x17241f086850d3e 0x90c066845308f2)) (q (w 0x16d4370828f00d2 0x82434786550d32 0x9d4138827704f2 0x11a41b2818b069e) (w 0x2b41ab870e8087 0x34c067800f0412 0x1b0c32a80430cd6 0x87415081950322)))) (q (q (q (w 0x1fc02281ed031e 0x163c0f886968087 0x14e40da824880d3 0x163409e81de819b) (w 0x33e0f6869503e2 0xf4c0ea84210e25 0x139c2a8810d0216 0x15b42a382d1088e)) (q (w 0x1374270836d06de 0x19841c480e30102 0x57433f845f019e 0xed40dd81bd0396) (w 0x45c140828b051e 0xdc2da82430b92 0x2ac02080d1007a 0x88c110808b0126))) (q (q (w 0x16a4057820908d2 0x1a642f186530d1a 0xf60f6868f0736 0xf433580d30115) (w 0x10c3618189047a 0x1140ca81910326 0xf6150821d00fe 0x114c23c817f09fd)) (q (w 0x1b8414781af0482 0x1982021c68f0412 0x45c06785750712 0xfc0c185b50d0a) (w 0x1b1405580390b5e 0x24c0e5815d0cfe 0x8240f682230442 0xa442e482810caa)))))) (q (q (q (q (q (w 0x624147828b0376 0x16bc36240398d1e 0x19ac1ab822306fe 0x16a410482470072) (w 0x122406640398caa 0xed433f839b0d32 0x884342866b02ba 0xe4232847908f6)) (q (w 0xa2c14785c90376 0x10c0c482810522 0xa84361868f0412 0x63c0ca8191007a) (w 0xe610e807f008a 0x188a01ec5e70b31 0x35a01fc5a904a6 0xa9a004c0d90012))) (q (q (w 0x3c2021c12f051a 0x7b40d982a9027a 0x62c0c386188103 0xfc04082530906) (w 0x11410e8039007a 0xd3a01cc07f0316 0x1fc127859704ba 0x182a01cc03904b6)) (q (w 0x96401c839b093a 0x9ec13981ba807b 0xf41cd871c807f 0x116229827c807b) (w 0xf203fc4930e2d 0x1474276403d8d86 0x3e404f869c8103 0x9542f9408b81ea)))) (q (q (q (w 0x92c31140ab8c12 0x1b4a055c0ab04b2 0xd2c1e38085066a 0x1a8c045406580ca) (w 0x156c2b1818d0b76 0x1942fd82d307d2 0x11cc02286030856 0x181c0f885810906)) (q (w 0x1b3c30285f908e2 0x63c0ca81ed0782 0x2ac2f9824f006a 0x2ac1ff8039007a) (w 0x1baa01ac039007a 0xd601a824b007a 0xf62ca825f0c11 0xf412c82570b51))) (q (q (w 0x94c36185f2807b 0xe401a803d0b2a 0x92c361859680cb 0xd401e806504ae) (w 0x83406d40358072 0xadc17440398412 0x19615b82e4807b 0xb32045c2b705c5)) (q (w 0x105c21240ab856a 0x33e23a847e819b 0x5d2068c4770901 0xab416140d38282) (w 0x3661f980ec81af 0x1b62076c46d0d35 0x2d421c40f188d6 0x44613f8708820b))))) (q (q (q (q (w 0xfb20aec46b0319 0xec40834175825a 0x5fe20a8376820f 0x54a03cc12d00f1) (w 0x130c0004153827e 0x625e80008303 0xca00cc4c90031 0x135c044403389a6)) (q (w 0x60e27e81b08113 0xe320c3c533060d 0x159c22641898a86 0x63e2b4844c831b) (w 0x6320c4c5730311 0x151c270418d8ae6 0x64e2a384ea8323 0x222019c5470065))) (q (q (w 0x15bc0c140898a3a 0x62b880008307 0x14820cac56b0a3d 0x15140c041af8a8a) (w 0x6c628d84d48303 0x3a0d9c30f001d 0xad400741b58572 0x726155800e837b)) (q (w 0x3a0e5c30b001d 0x196400741d5862a 0x796328800e83bf 0x3a0f5c63f001d) (w 0x3418c400f8c86 0x1e0038318801b 0x232005c00b0631 0x7c0b1408d8412)))) (q (q (q (w 0x6e210ec22504ce 0x55c11241b982b2 0x7dc0fd84ba847b 0xa9a11fc2a9054a) (w 0x7340664243851e 0x11542498221064e 0x5bc28741cd889e 0x7dc0dd416982d2)) (q (w 0x5b41f2416f83f6 0x9220fdc3c90856 0x4fc0cb422182da 0xc9403742478282) (w 0x9660b683e684ab 0x7ea12dc2dd05fd 0x5ac11a41fb88d6 0xf2421583e284bb))) (q (q (w 0x195c20e83d084bf 0x9f615682b30c8a 0x141213fc4b30d31 0x148a0c1c1f30306) (w 0xf9a0f9c0d7038e 0x4fc0cd428f8892 0xc41f342a18282 0x75c0e882488063)) (q (w 0xbe017803083a3 0x6f2018c05705e9 0x540cd41d7804e 0xd8c19183a6802b) (w 0x1c00581ea8557 0x3520f5c667001a 0xe0410680a104ce 0xad6237822081ab))))))) (q (q (q (q (q (q (w 0xbca15bc1990339 0xcac1f342b98582 0x11bc1e483f50442 0x128434c422182da) (w 0x12ac25386948587 0xd8c19180aa859b 0x1600280a105a3 0x13ca171c5190abd)) (q (w 0x64407042e58982 0x7a437042e78a2e 0x4b40ba80790e0a 0x5d6345858b00f3) (w 0x7920f4c46f04b1 0xba6345800d0016 0xc0e181831d0699 0x1a5a183c0a106c5))) (q (q (w 0x2cc2e1430b8942 0xc560e68482861f 0x10841e8431984f2 0x18ea18ec45f057e) (w 0xc9615782ad05de 0x20c042801b00dd 0x1be1a183c68037 0xe6c2f84085877e)) (q (w 0x3ea193c5ef093e 0x8ea195c063014a 0x56c010833588b6 0x111c11683e68043) (w 0x10fc36a836b06da 0xd2e25585ee845b 0x120a193c3270bda 0x17c07d434d88a6)))) (q (q (q (w 0xd3e02e81b480bf 0x16409380c501f1 0x71601381c486d7 0xdde07a803701f5) (w 0x8941bfc26702c5 0x3b617080ec871b 0xdb41cac6b107c5 0xe8635883e6873f)) (q (w 0x15320e2c2670389 0xf4a133c43f0daa 0x8c21e2c3c907e2 0xdc21e6c1410286) (w 0x8340eb43df816e 0x3920ebc2270446 0xe6c32b43e1812e 0x3400381c887db))) (q (q (w 0x88c0eb83348393 0x103e09480f4866b 0x195a20bc4a70c81 0x96220cc39b093a) (w 0x89a12cc2b3055e 0xb141b1442182b2 0x10a6252864e884b 0x1b9a21cc4050c8d)) (q (w 0x154a222c2b3055a 0x133c2a9444d8dfe 0x11e6229836288bb 0xac4157847106e1) (w 0x12ee191836288f7 0x12f623783fb04b1 0x1306322845f04f9 0xe24215839508f5))))) (q (q (q (q (w 0x11cc31e8647016e 0xacc15784830d82 0x1b5c12c439588d6 0xd5c1bc447b84fa) (w 0x131625686268987 0x193c2f5845f08f5 0xfbc204840d0c8a 0x16c0d6447b8cae)) (q (w 0x134e10082168993 0x274106835f0121 0x2c0e440918186 0x6ac0f182a68393) (w 0x72632581c88357 0x7220f1c35b0849 0x18f21afc3bf0772 0x11bc12c43b98d82))) (q (q (w 0x1064241865284b3 0x1064243865289ab 0x4bc1af83c689af 0x5b4313815d0b82) (w 0x13121afc2af095a 0xefc2e044dd8276 0xe3c1ba81c90176 0x166c26e83c70752)) (q (w 0x17ac35a863b072a 0x131c360863d06be 0x10ac1f1855d043e 0xacc15882af08de) (w 0xe6420c86530c1e 0x191a1afc4d707de 0x1064329835f03b6 0x11ec21c435f8c9e)))) (q (q (q (w 0x191c0bb84c0872b 0x1b540ce84bd02ca 0x149c29284fb0a96 0x7c402a82f10a5a) (w 0x193c31d85870802 0x7241a18345065a 0xd419b82ad055e 0x194c1af83930922)) (q (w 0x1561f6860f0832 0x19142fb846304f9 0x3ec20580a90736 0x11c2cd84dd090e) (w 0x14ac19282f10712 0xf8c2ab855d0a96 0xab415782eb07ee 0x11d431e84650566))) (q (q (w 0x193c23986470856 0x17ac26a86b50c76 0xcdc20c865300aa 0x1561af831f06be) (w 0xcec19283830771 0xfbc02a864105d6 0x96432341c98a52 0x18ec20684050bd6)) (q (w 0xfbc307821f0392 0x9f623184448393 0x120c0e682790989 0x155c2a5827d0bee) (w 0x19142378259072a 0x101420485eb0c8e 0x9661f7860f081a 0x1b0431e83830dc5)))))) (q (q (q (q (q (w 0x72429d82590c76 0x15432082b1055e 0x105a0e4c64f090e 0x1560e4865300aa) (w 0xdec02e832f05fd 0x1941bc41c98196 0x12ec1d38311071e 0x9661ae837c80cb)) (q (w 0x1520f1c09f03c5 0x10a4329427d8d86 0x274112427d84fa 0x12d434c42ad82b2) (w 0x8d2157c6950c6e 0x7d435c42b189de 0xd0c1a3800a8567 0x11c4277823285e3))) (q (q (w 0xc9621f84cd016e 0x25c197c3a50b65 0x1a2c00382e886bb 0xf9c0cc824685d3) (w 0x17742f082d303de 0x5140a083ef0806 0xde636085d686bf 0xb4c06c86b106d9)) (q (w 0x101c2ea85dd06fb 0x17821cac141081a 0xb4c1f343b98966 0xfb60a2814108da) (w 0x8f220bc42b07c9 0x12742f1423d815a 0x129c2f144198d86 0x91a21cc6c30853)))) (q (q (q (w 0xe6c2f241f183e2 0x106621c85d90832 0x3c221cc49d0bc9 0x1782078c1430282) (w 0x5140a083e50856 0x116c112444587de 0x12d636d85dc88f7 0xdf225ec0b70469)) (q (w 0x50423985dd0756 0x12041d583948983 0x102c24343958982 0x2dc1ca85db0903) (w 0x17641c584190ba2 0x17521c5c3790736 0x10f21c5c38b0d6a 0x157429582f5008e))) (q (q (w 0x364169833b015e 0x17742f08383072a 0x102c20385d50bb6 0x17640a083ef081a) (w 0x164c36085d70736 0xf9219dc4870716 0x10142ee85e1086a 0x66c12380570baa)) (q (w 0x8d428a84f7043e 0x50c0a08253016e 0xcec2e68145027e 0x1744238848707de) (w 0x1f4086438b8832 0x16e42bf80bb075a 0xa0408a8129026e 0x174413c82a30552))))) (q (q (q (q (w 0x7b41cd85d90832 0x174c0f785e080fb 0x64c0cd824700fa 0x50428a851709ee) (w 0xfbc19d85cd027e 0x1f61c58593090e 0x9e40c9c1290549 0xa042dc80f10ba6)) (q (w 0x1f411a83cd0176 0x174423881430282 0x1f61c585930832 0xaa415281110519) (w 0x44613c85df0252 0x174c08882890b71 0x10642e8807d049e 0xe2c2c9833b0b9a))) (q (q (w 0xc56204831483df 0x17541f681db0bb9 0x8e428a821f062a 0x4442dc80bb03de) (w 0x1f412785d304f2 0x504238838b0b26 0x173420c85d10286 0xde424383ef0676)) (q (w 0xe6c25385d880fb 0x1f603e85e30223 0x10642e8847106f1 0x121c22285dc83df) (w 0x93e36a848308e6 0xf4c1e283ef0969 0x117c20e824f0a92 0x16e2127c145027e)))) (q (q (q (w 0x7c405d857f00f2 0x157c28c84fb046a 0x17742ea803507da 0x102c20184090b9a) (w 0x7bc2ef81430282 0x1b042eb848707de 0x176a03cc4190ba2 0x1f42f28079049e)) (q (w 0x174a03cc5e103de 0x1f42f280790946 0x1f41dc85e480f3 0x105a03cc0790bb2) (w 0x10e20f7c1450282 0x1e603c85e300fa 0x1f609d80a90de5 0x3aa06ac35b01a9))) (q (q (w 0x127c2f0424f823a 0xc8619083da862b 0x7be23981ef0bb9 0x50c0a0824d0979) (w 0x86a19dc0790b9e 0xd7c2ea438b84d2 0xe561d285ac86bf 0xd7e243840906bd)) (q (w 0xe5610c80970729 0xd8c24980930715 0xf541e982bd0836 0x157c2ab84cf0a96) (w 0x113c22981ef08c6 0x102c24185db0bc2 0x4fc0a1824b0b9a 0xfbc03c85cf028a))))))))) (q (q (q (q (q (q (q (q (w 0xaf423c848283df 0x152c10c83d50126 0x3642af8557099e 0x17542ed85dd08c6) (w 0x504206840b080e 0x173c0a2813f0286 0x17440f783ef00f2 0xc542f284870d86)) (q (w 0x3cc09485d28717 0x11c14e80930b72 0x86410a80af0176 0xf3411a82a1048e) (w 0x50428c84fb099e 0x1e42e7813f0286 0x1b0c2e881ef07de 0x173418a85e5090e))) (q (q (w 0x4a415340f38716 0x7b42dc80f10ba6 0x8d412382810176 0x142c26684f7079a) (w 0xd8c04982190a0e 0x154c1ea82bd069a 0x4fc0a1814101e6 0xe2c2e681ef028a)) (q (w 0xc542f286c30ba2 0x173c231848707de 0x1b2c1ca40f180f2 0x3c42c9833b0a26) (w 0x173c09f814308c6 0x1b0c2e881ef00f2 0x1e624383150bca 0x7b42bf8137054d)))) (q (q (q (w 0x91c0f885930502 0x146427d833b079a 0x17542e983ed0abe 0x10241af85e10bba) (w 0x173403c85db0806 0x1b0c2e881ef0716 0xc542f2848707de 0xc5408885e480f3)) (q (w 0x176203cc0790bc6 0x11a403c40f18736 0x1794078842906f2 0xfe40fd4079862a) (w 0x3ce1f8825e81e3 0x6aa088c47107bd 0x11b4133413f83ea 0x50e237822c8283))) (q (q (w 0xab20a2c4710561 0xfd415a41ab841a 0x3ce23380f283df 0x143a002c35b0009) (w 0x74c1318087005e 0x8d40cb8219042a 0x146427d84cf0dca 0x1e40b6846f0402)) (q (w 0x65c0df821483a7 0x80427d84cf03a6 0xb940cb41bf82da 0x11bc1fa81d103b2) (w 0x6020e8c1ef02da 0x8d400b802f010e 0x152c266821907aa 0x118c27a84f30d96))))) (q (q (q (q (w 0xf2411480550402 0x5b41fa814d08de 0x4410c401780f2 0x15410084cf037e) (w 0xc6c06b402f8452 0xf541e9801305da 0x5c0cd802f0aa6 0xf9c2318503035e)) (q (w 0xf24237816d07ea 0x10540a6820103a2 0x63a00bc07903de 0x35a043c48d06aa) (w 0x35e18d852f032a 0x5c06b808703e5 0xf4c176831b0382 0x118c017855307aa))) (q (q (w 0x1054110822900aa 0x66c016819703de 0x11bc0b683f507ce 0x14c2016c0790792) (w 0x114c22a823b038a 0x512017c0a90906 0xdc2043c4cd087e 0xb4c1c483530162)) (q (w 0x11741ea40b188da 0x8c206bc4630432 0x2aa0a2c26304ca 0x12ec0c0c02707b2) (w 0xf8a0c7c0a90476 0x6be1e4819585a6 0x1a5a0dfc0b701cd 0x34a0e2c4a5093a)))) (q (q (q (w 0xb4c1b8402b8056 0x107c1e840d388da 0x746223843b057e 0x2e605c82070469) (w 0x14c202fc0a500bd 0x3ea052c0a906fe 0x5f403241d38276 0xc5c15d81a90dc2)) (q (w 0x3dc1558129053e 0x1154030800301f6 0x89c13b82790412 0x116c1c080a902ae) (w 0x7541d34065847a 0x12dc34b41d98396 0x5ec0d441ef8962 0x3c0d5800482f7))) (q (q (w 0x7c605483770de6 0x19ec0f9c49d0cf1 0x1413c86b503eb 0x2a410681ab0446) (w 0x7ee25286768357 0x63a103c49d0cf5 0x6a424186b508a6 0x63a104c29f035a)) (q (w 0x115422d808d0d8e 0x19e41048223044e 0x3dc065804103f6 0x4a40d5800f00b6) (w 0x194054867503e2 0x33403f8694811b 0x12ec1b180ab0d8e 0x115422b845b02aa)))))) (q (q (q (q (q (w 0x2a42108223044e 0x3ec10482c280ff 0x9e405481a1034a 0x2ae032808d00fe) (w 0x9e403284c903b1 0x68c07d40cd84ee 0x19c0024155853e 0x5540ac81ad019a)) (q (w 0xf418140cd8152 0x30c0be82ab0622 0x1b340dd835b000a 0x4dc02084870d1e) (w 0x3340cf80fb01ee 0x9d405481590156 0x1fc13b827104f2 0x5ec0dd403d80ca))) (q (q (w 0x76418b805b0566 0x89422d820d0556 0x9e41388277007a 0x194054807f04ea) (w 0xf4253808c807b 0xd0419e865e807b 0x2840dc80048083 0xdc01d837a800b)) (q (w 0xa2405d822e806f 0x1ce03c807280cb 0x5fa03fc0790e25 0x1e40b4408d80f2) (w 0x603c80008143 0x12fa055c079038d 0x1e428040cd80f2 0x1e603c8182826f)))) (q (q (q (w 0x55625684af0ced 0x34003800b001d 0x2ac0c341598cea 0x5ee0a6821882d3) (w 0x9041228179041d 0x2dc119417988ee 0x5f61008471049a 0x5fe05483770669)) (q (w 0x1bd20c1c16d0dc9 0x127c345418f82da 0x6862048486833f 0x5620cac4490329) (w 0xc5c189830d0956 0x1a2c0cf86930736 0xa140e1801682b3 0x119c1008183042a))) (q (q (w 0x13cc36a84cd0d96 0x53427a854b07a6 0xf4a0cfc3f50792 0xbc24341a5889a) (w 0x2961c080a48357 0xf20d6c19f032d 0x2dc1b6407d80fa 0x70e01a83268373)) (q (w 0x6b20e3c407090d 0xfd40b6814d08c6 0x3b616980ec835b 0x3b20ecc28f0461) (w 0x922076c43f0daa 0x3d20f8c6e90332 0x118c10a42098146 0xeac0dc420f829a))))) (q (q (q (q (w 0x28605083e68373 0x82210ac2bf05dd 0x4400a42098262 0x8040a48152802b) (w 0x127431c4153829a 0x5b41f442218952 0x5862118160844f 0xa320ddc1590375)) (q (w 0x564213422d82b2 0x8ee0ac86e08463 0xfa021c1590085 0x564382403f82b2) (w 0x1e0ac8006847b 0x5ba11fc159047d 0x564005416f82b2 0x360ac800c8017))) (q (q (w 0xbc2120c1590565 0x5640bc424582b2 0x5e605f81de82b3 0x1ab42d0812f0b21) (w 0x1c00681de848f 0x9261a38343048a 0x49631a81250b65 0xa9a044c0fd0111)) (q (w 0xa2c120425f8482 0x90a131c2a9054a 0x98c139803f0482 0x90e1e483d2807f) (w 0x16f2131c3c907a9 0xa540dd4265825e 0x122c0c441bb852e 0x22610280888313)))) (q (q (q (w 0x99e0fc827b0545 0x44a132c2650c2d 0x7e411641138502 0x64e0c982a903f3) (w 0x442145c2410085 0x31435441118742 0x16c0ef428d80b6 0x127c32f406180c2)) (q (w 0x127c33b428f8cc6 0x65411942958cf6 0x14fc29d8519043e 0x5e20cac47101a6) (w 0xb4c0794179818a 0xecc16b839e81e7 0xb540b4429788d2 0x5660dd8158853b))) (q (q (w 0x186a0ddc40b01a1 0x97a14fc46d08e2 0x64c13d8273045a 0xcf417a41938252) (w 0x6ee0dd867c84bf 0x4bc15481f90549 0x9ee36a802c83f3 0x65c0a9c14b02a5)) (q (w 0xef4337419783da 0x13ec13d42a18ce2 0x5341e985530a92 0x1bb213dc2010792) (w 0x95c19341238246 0xa9c139816e84af 0x4b6148812d047e 0x8620e6c2790399))))))) (q (q (q (q (q (q (w 0x7f42be415382a6 0x48608a8121054e 0x5861ed816107b9 0x86605b80b504c9) (w 0x90a109c5090425 0x80c050423f87ea 0x1abc32f40a1840a 0x81636186208407)) (q (w 0x952121c2bd02c1 0xff40e840238046 0x2e623880b883a3 0x63a0d7c46d035d) (w 0x11bc0c1418f84a6 0x6b612581ac8307 0x6e2113c46f044d 0x25404441b9870e))) (q (q (w 0x5e12580168113 0x67a04ac46d01d9 0x11b41cf40ed8496 0x7c61fa81f0833f) (w 0x48212ac3f504f5 0x5340164121823e 0x6be1f981ae805b 0x3b20c1c24b0305)) (q (w 0x118c12a40ed88c6 0xb6125802c84ab 0xb20dfc057037d 0x89a132c6d509ee) (w 0x144c2ab823506ce 0xd9c1f3427382da 0x11b42898557045e 0xa9617183e684f7)))) (q (q (q (w 0x14f2155c4d109b1 0x2dc23881110892 0x146410f81d88223 0x3920ecc53f0a76) (w 0x11fc34a42ad86e6 0x162409685c48563 0x19e2159c11d022e 0x118c0bd42b58736)) (q (w 0x10ec1a9815282f7 0x1541d5828506de 0x11c411a816b0452 0xc12141538402) (w 0xccc045840105e6 0x5dc15883eb059e 0x11cc33783cb0806 0x340de408b85d6))) (q (q (w 0x5ae16582c90016 0xbdc17a82bf0539 0x8de05b823682ef 0x59e14381670dc9) (w 0x1a5205ec0bd04b9 0xe0c1c284ab0406 0x9cc24b827a8407 0xfd41e4820f0d96)) (q (w 0x1a52107c16d0402 0xd2a121c3850956 0x14640c1425d8d6a 0x5c151855f0502) (w 0x9b413581ed04d2 0x19f42d981ad041e 0x18d412581a1074a 0x11a425582050d06))))) (q (q (q (q (w 0x554121825d0406 0x12ac32f40178782 0x5e1c180170407 0x29622984550149) (w 0xbc107c4ab0c0d 0x12ac2d3402f890e 0xbc35a820284bb 0xe0c00b824304ba)) (q (w 0x10c40d24017870e 0xf240a6846303e2 0x69604f81e4805f 0x392043c16d010d) (w 0x2dc100816d0556 0x5ec04d802c83e3 0x145436584f7043e 0x80e12582010a26))) (q (q (w 0x7c2043c0bb010d 0x6208fc097023e 0x1dc04d82c1009a 0x6c4055806d029e) (w 0x40407e818700fe 0x6419c82148033 0x13605b81228033 0x5ea036c24b064d)) (q (w 0x154c27d84cf002a 0xfd40a68255047e 0x560b6820108c6 0x4dc03c804b0199) (w 0x2f40b381c1050a 0x54372819b0172 0x3b40d683f50406 0x154100847102da)))) (q (q (q (w 0xc92025c14d0452 0x1b2c266843f02a6 0x3aa03bc4db09b2 0x3a417a407f8426) (w 0x5421b802e8137 0x111c152402f82da 0x162a074c53d046a 0x27c0f2804106d6)) (q (w 0x11c07a804505ea 0x7fc29282930252 0x7742658095015e 0x12c33e81a10cbe) (w 0xe9434185b302da 0x120c243847307de 0x1a241d583650b4e 0xcba020c2290c6a))) (q (q (w 0x1dc0df404b823e 0x197c1ae80b70756 0x10402586830d5e 0x17bc344846900da) (w 0xb3400b84ab040a 0x562020c3c102aa 0xca400c404b84ce 0x5cc0b8810b021a)) (q (w 0x204294811b05d2 0x16cc1cb83a306fa 0x19f429f853b087e 0x102c1b683a50512) (w 0x7fc2e3862107de 0x169c0c986c3090e 0x197c344864f0756 0x1a0c1b286b503ba)))))) (q (q (q (q (q (w 0x4841f04019838e 0x5f41d282810b66 0x6e429f851909c6 0x1ad40ee80b7049a) (w 0x3740e3868306ca 0xf040aa86350032 0xb3410780410956 0xa440254077802e)) (q (w 0x12e05780b50b8e 0x42e383530111 0xac2c584f1025a 0x38c024804f00a6) (w 0x138c310864f012e 0x162c029825e8003 0x14a400085b30266 0x67c29f853b085e))) (q (q (w 0xf24025836d06fa 0x3440dd811507de 0x6403b8621007e 0x1ad4341865f03ba) (w 0xeac2558635038e 0x55410780410316 0xb3400b83c106ca 0x44422580e88003)) (q (w 0x120c1eb81cc802f 0x12ac31a801984f2 0x61668001095e 0x19e200bc0b7002d) (w 0x5a015c00103f6 0x82a01fc16d05a6 0xd440b440418952 0x1de359817c8097)))) (q (q (q (w 0x67a015c39b0055 0x20605b817d0932 0xdb2044c6c30c2d 0x87c16981af092a) (w 0x25628b84c70a2a 0x53404b8441037d 0x94c2ff84630402 0x126c221837481a3)) (q (w 0xed405d828901bb 0x87c2e284c70af6 0x3cc16981930aba 0x185c33884110856) (w 0x1b0c2328473090e 0x19dc337865b0906 0x17b400c80d081d3 0x202068c3890cde))) (q (q (w 0xf24169842b012a 0x71c18c86710bfe 0x19bc01580b701a2 0x2241c480010cee) (w 0x16c401580e90b42 0x206000865b074a 0x204044c1550c5d 0x65c15340818002)) (q (w 0x91c04ac281050a 0x57405e81830172 0x157c10f851909f6 0x10ac036820107d2) (w 0xa8430b82d302da 0x190424186c308ca 0x19c205ec5ed0ce6 0x8d40b2816d0116))))) (q (q (q (q (w 0x136426f84cd0a52 0x11c42f6847d06ca 0x1712045c5ff0402 0x16240a0812d016a) (w 0x14a4018833f0866 0xb4c1c484d909be 0x25c15980ea8063 0x2dc04581be816b)) (q (w 0x95c2f680570712 0xc405a408b8bfe 0x25c04586170542 0x15c12b83a50b62) (w 0xac2ff80bd0712 0x19dc04083cf0cb6 0xac00c80010bda 0xac24080010c5e))) (q (q (w 0x19da018c1550102 0x185c2ff806d005e 0x1ad436181ab0bda 0x80c1d285b0805f) (w 0x2dc100816d046a 0x6412985ff08da 0x185c35786710bda 0x168404486b50d86)) (q (w 0x1abc338846d005e 0x401580310cde 0x601580310342 0x41f784870055) (w 0xae10f815c8003 0x34a000c39b0001 0x11c401f402f8896 0x6a018c3fb0712)))) (q (q (q (w 0x69200dc083039e 0x2dc1f0403f814e 0x111c1b483e28103 0x22e00381b48113) (w 0x8ca05ac04f0571 0x226225808905c6 0x1ba05ec4510461 0x12cc33c406f8776)) (q (w 0xb6400b40d18d32 0xa2a00bc47102e6 0x70c0fc827504e2 0x1de100807681d3) (w 0x142a067c409019d 0x3ae100850704ca 0x130a07ec12f021d 0x1294366410b8776))) (q (q (w 0x127c0ef410d8d82 0x6cc08681eb0002 0x1a62086c1d50396 0x4157410f8002) (w 0x46e19082308223 0x29c1b1411f85fa 0xba4003810c8243 0x12ec0c08362800f)) (q (w 0x4b60b685e88247 0xc1a012c02502c1 0xedc12c413786b6 0x486163812082a7) (w 0x76410f82e106e9 0x17c40b683fb02ba 0x2ec1da84690386 0x12b434b40bb85a6)))))))) (q (q (q (q (q (q (q (w 0x18920acc39b02ab 0x56431c41618d86 0x89a0b2c39b0276 0x1a4215819d0332) (w 0x1a1c169816d0d2e 0x121c24183ef08e6 0x1640e185f10cc6 0x27c0ef806100ba)) (q (w 0x3e407a801d008e 0x1a0200ec39b02ca 0x8cc33182030342 0x11ac0e185f10176) (w 0x37202cc2890402 0x157410f84c70af6 0x1a5c16980f30856 0x1ad424086630d02))) (q (q (w 0x172c03a828900b2 0x7434380af018a 0x1b04241866d08e6 0x27c0ef86bd08d6) (w 0xe6c05185b7014e 0x172c02c860a813f 0x48c05f840b044a 0x16dc17d81bd05a2)) (q (w 0xe740e98377015e 0x27c00e83630d0e 0x114229845508e6 0x4ec241866d0c4a) (w 0x18e436086c3090e 0xe9a00ec39b02b2 0x7202cc3090622 0x4305409f893e)))) (q (q (q (w 0x1ad40e140bb87fe 0x37604980e0818b 0x12602780490199 0x17fa027c063069d) (w 0x129c30440638736 0x18e03184910176 0x18e03182990c15 0x6f2053c0a70255)) (q (w 0x792066c3dd0df6 0x3340af80e1821a 0x3ce1a98048819b 0x10602081110cd5) (w 0x1a5207cc1ef040d 0x25c12740d181a2 0x136129804c821b 0xc200ac24b0029))) (q (q (w 0x92c0b3403184a6 0x1361c3804c8223 0xa5a016c2010059 0x11bc0ec4123885a) (w 0x56612981be8257 0x1da040c24d0101 0x118410b4077849a 0x1a920afc201049a)) (q (w 0x3a0b2c46104de 0x35a007c0c30196 0x66c07580130022 0x8040b680ed091e) (w 0x582008c14d0792 0x4e00e85ab016e 0x35e1c4801d0b55 0x44a009c0130cd9))))) (q (q (q (q (w 0x94411c80710d4e 0x12400b81730066 0x7440c3852f0156 0x131c06980b10896) (w 0x1d41da83af0a32 0x67c2af855d0752 0xf240d780b50246 0x1b0c20586250d02)) (q (w 0x11b432b8691090e 0xb4c0a085490a4a 0x1a1c215866d07ee 0x2240ca4017838e) (w 0xce236828304a2 0x1a5c00b86b50cc5 0x17c41e0801d0b56 0x35c33140138026))) (q (q (w 0x19b42f880130d6a 0x14bc02481768027 0x2c41e381d1066e 0xcc26386a701a6) (w 0x157405a83a9075e 0x14942a48123033e 0x4240a083c9035e 0x1894004842b0d02)) (q (w 0x1b0c34b83ef0816 0x742d58389090e 0x71c331868705a6 0xf0432b86910d6a) (w 0x4c057866d0be2 0x1b0433640098d82 0x2400e85ab0062 0x5ec04c802c8027)))) (q (q (q (w 0x87c27b85130d96 0xadc07840178a2a 0x1a434083ef00a2 0x684243858f0d2e) (w 0x1a9c10080bb047a 0x8bc03282350502 0x18e400e85ab006a 0x5b423783c102aa)) (q (w 0x19b400986630012 0x3c4340402d8d82 0x198c00481a10d2e 0xb428a821f0026) (w 0x54c12480fc8013 0x2cc33685cb08ea 0x198c00480af016e 0x18e400e85ab0026))) (q (q (w 0x76c343400982aa 0x19ea004c1610012 0x12a431c401383de 0x19c0028060803b) (w 0xf42578638805b 0x126004867b0067 0x76024801d0d31 0x7401e802d03a5)) (q (w 0xb61e18012803b 0xb4024c1ab0d31 0x7bc024402d803a 0x4ec33d801d00c3) (w 0xd1403d808280cf 0x8c009839302d6 0x77c035813703ee 0x42401c821d02b6)))))) (q (q (q (q (q (w 0xddc00e802d06ca 0x3ec0bf82750972 0x840bc401380ce 0xb407d80130b96) (w 0xddc0ef401380ce 0x122011c0d50656 0x7403380230026 0x6ac25486988027)) (q (w 0x30c0ef401d803a 0x7431c40238196 0x84011866d0026 0xe7405480f501f6) (w 0x4ec11040138cf6 0x19ec00486990026 0xf0401980610027 0x7c23d40138026))) (q (q (w 0x199200ec0a9014e 0x8e336801f8736 0x8a016c23b00c5 0x1992011c4a7093a) (w 0x18a019c39b094e 0x12ac34b404984f2 0x86077802080c3 0x1b92033c1ab00c5)) (q (w 0x4c414085b30406 0x9a40f682a90546 0x118c0b68011035a 0x19f42f7806d0d06) (w 0x68435a83ef080a 0x197c310846b090e 0x1b605f80e080d3 0x83437981a10719)))) (q (q (q (w 0x1afc1bb4071813a 0x18c195807101c2 0x19da038c65f00d2 0x1c409d80758942) (w 0x1a403180190d2e 0x6418540698d86 0x19408b82e68033 0x21417f85c7008e)) (q (w 0x91417483c70662 0x3841b083930126 0xe041cc838d0b66 0x115405b816d073a) (w 0x19a42f780d508a6 0x1b0435a84830342 0x1a0c00c8677018a 0x197c2d386210d5e))) (q (q (w 0x11e03480630d86 0x1b2c0b2839b0011 0x8040b682350a26 0x1abc3414065816e) (w 0x16cc2d3806500e3 0x1a4023820500cb 0x197c35a85ef018a 0x19203dc39d08d2)) (q (w 0xe64174406588e2 0x1ec334806f0726 0x14403c406f8cbe 0x1b7c012811e80f3) (w 0x6e416782c5084a 0x1024315845108a6 0x145c00b84c70cfa 0x17bc108816d046a))))) (q (q (q (q (w 0x2dc238820104ae 0x19a4361862100e2 0x19dc35a85a70d82 0x11c034865f00de) (w 0x4440a28078804b 0x440cd84130382 0x540d680ed002e 0x804233814d07ea)) (q (w 0x1424086401182da 0x3741c6401582ca 0x63c28b83810322 0x114c22a828900a2) (w 0x120c2e3858b0d06 0x4bc09e81a10d5e 0x17bc12980190cee 0x9408a80b70d6a))) (q (q (w 0x5e03485a70cbe 0x81400b86c10cd1 0x93409a8064802f 0x662d386b50bde) (w 0x1b2c0b280010d2d 0x804126808109b6 0x1c2023c5a700c6 0xeb402684d9010e)) (q (w 0x49409985c70b16 0x19dc1c380470b66 0x93408a829b0032 0x1b0c31086b50bde) (w 0x1a42d3801700c6 0x1a0a00cc0250cbe 0x19f423186af0022 0x17bc00c8669019e)))) (q (q (q (w 0x1b0c310824d0d6a 0x197c2d3801700c6 0x19da008c29b00d2 0x1a540e284a70736) (w 0x1c02008c011002f 0x71434a401983ae 0x11e16d810a804b 0x19ea019c0010065)) (q (w 0x433d404d8012 0x1961c4815880a3 0x18a036c06d01e9 0x17c03640198032) (w 0x18a036c12706d6 0x2dc187406f8152 0xd0c122808a80e3 0x2c0034079868e))) (q (q (w 0x12ac3344007801a 0xe5c1d180068017 0x394284815e801b 0x114c242407b849a) (w 0x206162840906c6 0x11a041c27700c5 0x31c207404788ea 0x21e16d81c8810b)) (q (w 0x18a044c46109a5 0x894031408b82fe 0x27611180628133 0x18a054c27100c5) (w 0x2b403140ab84ea 0x2c60ab8062815b 0x18a059c18500c5 0xe403140b5847a))))))) (q (q (q (q (w 0x2ee06a80628073 0x18a061c38100c5 0x75c03140c582ea 0x2460488062818f) (w 0x18a067c53100c5 0x17c031403d807a 0x16002806280bf 0x18a069c1b700c5)) (q (w 0xcac031407d80fa 0x35e35b806281ab 0x18a052c0a500c5 0x4dc03140dd81d2) (w 0x336066806281cb 0x18a009c01300c5 0x84031401d803a 0x18e03680628043))) (q (q (w 0x1992036c0530219 0x127c33640e98956 0x3b61c8810281d7 0x34c06684590849) (w 0x39417e83050076 0x34e09d80d4819b 0x9406ac1c50e2d 0x3960088634804b)) (q (w 0xe6c00380470049 0x17a012c3990726 0x115404c40478272 0x19ac04f866880bf) (w 0x199204fc66901d2 0x8c04f400b8016 0x3be051842481d3 0x35401980010cd5)))) (q (q (q (w 0x10241ab82eb0022 0xb140f1804f060a 0xb1418284090082 0x461ab81e3009e) (w 0xe9a020c00100b1 0x4403c804f863e 0x34202cc1e306b2 0x1e402c80a30102)) (q (w 0x1660f183590022 0x78c1ac807901f1 0x27a008c0590022 0xd5c01980598002) (w 0xb3433c40118022 0x91412d80068067 0x17416283930732 0x4409081e301c2))) (q (q (w 0x341c7804e80f3 0xb7c043837b05fe 0x3e2027c05d0196 0x1e402780230002) (w 0x3bc09081e301c2 0x342011c2c50022 0xcb400680bd0c56 0x8c162807905f2)) (w 0x81863e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(2,109962505379892),(3,14631420108),(4,138555177050236),(5,15034138710),(6,2072782),(7,8265109703064537825376),(8,125908242997401),(9,138548733771828),(10,2535519094830290084594336279961608),(11,2031728),(12,968377283910877236),(13,515044718533180521813973803150),(14,84121834528820),(15,139102582997078),(16,689133765310586932),(17,125907571515513),(18,15101255881),(21,13245154096577637564447),(22,106115557081140),(23,103366958002694579468787734),(24,3800421132487614603289),(25,16644833400),(26,15099961385),(27,122060220211335),(28,7896012694752540540980),(30,1008912430745722932),(31,84122639843440),(32,123159195123799),(33,1013416030843011231),(34,135800424702085),(35,1013394038529761332),(36,139101174472756),(37,2150150844642001512495151921020932),(38,138555176222816),(39,67707778903702216601968775),(40,123153624596567),(42,1491011),(44,139102583464056),(47,135800693096500),(48,16912449633),(49,716156463324733492),(50,84628017435285879810891796),(51,136900473200692),(52,1121502420355907656),(54,693273021061321341265084882961),(55,10268876852),(56,963857185367072791),(57,389300641935207681905832873525591345864708),(58,15033409648),(59,287228385538451353318900047892),(60,125909182521497),(61,2535519096039289704697708442468372),(62,905329639316201524),(63,1785000614852978234564148115701768),(64,1031439227123458201),(65,106115556941876),(66,968380033428299924),(68,93091900066591641499508756),(69,103364831682612),(70,33551491928950896100589612),(72,968358592548855860),(74,1900515981800990661580313696411565985683051305165111050246),(76,97867541938228),(77,17281748995341499459411999600389832712),(78,103366039601204),(79,117658012811350),(80,32702415023542671729326757736682542253991788879876),(82,9113718503639753105460),(83,115458989695109),(84,106115557187636),(85,106115557072948),(86,10000310324),(88,92919806599220),(89,118210654576692),(90,869299192425750580),(92,11437373169657520111635),(93,110512194084916),(97,115462210887732),(98,869282146773532688),(99,887312490618208308),(102,8560320688878599569460),(103,97867541979188),(105,8301940162807540523060),(107,135802303709236),(108,13208332683068834390054),(110,1013416029701218356),(111,91819959591047),(112,9798992004),(114,7516782656),(116,14362550358),(117,138552827322454),(118,102265185861787),(119,1031439776878928025),(121,119989097704059676727123977),(127,3481957),(130,12618036865012607475737),(131,302084875858032722286481743892),(135,136347764326487),(141,9298203974172413665476),(144,115462211051653),(145,31435871780660690543042582),(149,849258302821425414186044153894),(150,767558491468895913001538101270),(159,8560158541147924627616),(161,8376892688969619483514553105850423),(174,15643230826159879274527),(175,93091900066591091609247764),(181,125908712800453),(183,106115355779217),(193,11437445230550093045801),(196,15385147559110341443610),(198,126035018231867610875183154),(200,3514649),(215,13208364209366677250121),(222,108311694327940),(225,15100870713),(226,2064505),(233,1013416029299310728),(237,2040039),(238,963880278937100359),(240,160632552899383761503378287184471839129619),(241,125907571515539),(244,108202698242201285109932073),(249,136354475253856),(250,138555109933152),(253,15033376864),(255,819742001116930071),(260,106113409425558),(268,58337386136381010359820311),(271,3481959),(278,106115691282591),(283,819741999438700567),(288,106115355779241),(305,107598678058758090038738980),(318,67),(319,1135043453593198689),(326,1013402835562471559),(327,16913072200),(330,16913268832),(335,126456051982423),(342,1906764406486890619787100750528532),(346,139104864895072),(358,2031713),(360,1026936177184374916),(389,16912351329),(398,107599010100150317097787465),(403,1376296),(443,87971199090823),(543,3383639),(576,16711983273),(605,14094540948),(614,3383607),(635,3481897),(636,135254360244374),(663,14610298737421724516418),(688,12214837302),(690,124826092412252981700476978),(789,136905708314825),(864,2040023),(865,2039991),(869,3416373),(874,3383655),(889,905316444572688532),(909,16644022392),(910,16913465464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2695053,get4 s2695053 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2695053 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1a5433c800d04fd 0xc042048041001b 0x8c04f805d0102 0x78c0708079009e) (w 0xb1400880ef0242 0x102416e800c8083 0x8c020830505fe 0x78c070805d00f2)) (q (w 0x360088121058a 0x4611b80710c29 0x1c72011c0b700f5 0x7a020c2cd056a) (w 0x13e200fc6690956 0x940de800f05be 0x3405280bb0186 0x361ab80b300fa))) (q (q (w 0x17c241804903e9 0x29c01380c703a6 0xd5c03782d10006 0xe074800d0166) (w 0x20c05480ed0121 0x21405980c7037a 0x1241d3400d80de 0xdc27c838f01ae)) (q (w 0x3dc104813b0076 0xc8c03780cb06ee 0xb2c001400f8166 0x3a4059800f001a) (w 0x1bc00780188007 0x3a425080130092 0x4c00080038006 0x3e24f8074801b)))) (q (q (q (w 0xe404e400d801a 0xc1b2837701ea 0x22a006c00d0276 0x382006c00d0252) (w 0x1bcc1bb80d30176 0xd1400d40198276 0x58c1b184bb02d6 0x79c0238393019e)) (q (w 0x23c016816f016a 0xc1b280db0072 0x3405480ab0106 0x18c09d80f506ee) (w 0x741bb806a8037 0x6400d813b03a6 0x1600280da8037 0x2ac1b281a30086))) (q (q (w 0x9609f802c803b 0x8b400183650009 0x7401281a7054e 0xc1bb80fb01ea) (w 0x6400d813b0156 0x19c0f94003801a 0x12400984a1007a 0xe0018005801a)) (q (w 0x324070802103a5 0x3d400280030182 0xe03780050276 0x162002c0610099) (w 0x36002847d0d82 0x12840064013893e 0x76c00986828033 0xdd422381e88037))))) (q (q (q (q (w 0xa240ae812b043e 0x70c2e3816d076a 0x2bc24080bf064e 0xddc07a82d101c2) (w 0x11f404f845308ce 0xbac00d86c103ba 0x120c09d804500d2 0x1b0c310848707de)) (q (w 0x7600980190cee 0x13dc0c180b90129 0x224283850b099a 0x6c13e803502da) (w 0x1b0404f813b0d12 0x188424383ef08fa 0xe742d9826f0d86 0xc00680190cee))) (q (q (w 0x7401f80290126 0xac06c40218026 0xb040258564804b 0x86c13181e10a0e) (w 0x41c04640278792 0x9042c582610232 0x51c0a781a903fa 0xc740d7842d004e)) (q (w 0x118413e80ff043e 0x77434484670912 0x8041f7806905d6 0xe742d9826f0c42) (w 0xa40498003001a 0x7fc02d813b01be 0xa342e383b50d86 0x1b0404f801d007e)))) (q (q (q (w 0x102c33e83c908fa 0x19dc2438021064e 0x6e00d80130032 0x6a403981fd0b15) (w 0x86c0a38151029e 0xa2400d84e90a16 0x171c0ff867d076a 0xc9c146840b00b6)) (q (w 0x24c01f80df0042 0xe742d9826f003a 0x1b0c04f86210402 0x19dc360813b090e) (w 0x9f400980190d12 0xc006846108fa 0x36000801e8007 0xc9a009c2d30049))) (q (q (w 0x102c193401983fa 0x7605883268037 0x132010c18b0821 0x114408d4025801a) (w 0xb14204862b019a 0xe6c25381fa804f 0xefc0034029838a 0xd24003402b8726)) (q (w 0x12ac1854007868a 0xde1cd8032805b 0x19aa01cc6c10081 0x1b54050403b821e) (w 0x1364224814b0292 0x474036801500fe 0x9bc04b83fb00ae 0x10fc0178216802b)))))) (q (q (q (q (q (w 0x39c26d84d90d96 0xec40808188805f 0xfe01c800c807b 0xb601f802d0529) (w 0x9201fc00100c1 0x7c07540258072 0x7e01c86690072 0xb4012c3c10049)) (q (w 0x19432e40438082 0x14342668191025a 0x11605b815f0a0e 0x1c1e383990055) (w 0x86400885830726 0x15c169802f002a 0x184c30d860d0712 0xe401a80450c3a))) (q (q (w 0xa7c02a80970782 0x118402081db003e 0x642c5400784de 0xa0408a811d054e) (w 0x18d41c480770046 0x1c24f80e50c42 0x25c021846104de 0x104361802d003e)) (q (w 0x460128040800f 0x169a00ac02d093e 0x54001c6350006 0x42003c041000e) (w 0x1c008c02d0946 0xbac24f80e4800f 0x1e0088043000e 0xb41cd849f0b6d)))) (q (q (q (w 0x121a003c0070b66 0xe7401640118036 0x1a62003c029000e 0xa401b80290d82) (w 0xa401d40158d82 0x540068005002a 0xf2006c4a3000b 0xa438d401586a2)) (q (w 0x127c0024019800a 0x4600880188037 0x19a200fc6c10031 0x9a00fc01f0036) (w 0x1c00c80050922 0x6400d80028047 0xc4011828e804b 0x7c01280050922))) (q (q (w 0x1a0a006c00d0022 0x76c002800d093e 0x1600285610032 0x1600286c30031) (w 0x2b2006c0070131 0x1c0624011800e 0x7e00380dc8033 0x1a62003c0070039)) (q (w 0x1c006401d809a 0xa401940078022 0xfc005c00b0d82 0x144005400d8942) (w 0x19f2005c00f001a 0x1b0434a400d800a 0x72007c6690052 0x128c00583c10002))))) (q (q (q (w 0xab2000c00f0052 0x26a008c3b5022e 0x47402983c7066e 0x4bc00c83990056) (w 0xfcc1c480110b8e 0x2dc34182d3001a 0x16cc00186c30c42 0xb44049800f073a)) (q (w 0xbac010800708a6 0x115424381db01ca 0x431a800b0906 0x14ba008c005002e) (w 0x634071831d01e6 0x8ac26c8549002a 0x4c08b81430a6e 0x7c2e383b5020a))) (q (q (w 0x48c16880930022 0x122422f85b3000e 0x8405b845308aa 0x18842418009073a) (w 0xbac1c483f305a6 0xc361839b090e 0x2c000863501ca 0x1a24327800f08d2)) (w 0x5c0ed86830792 0xd8005001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695053 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1239 57),Z2666,Z4042⟩,⟨Z402,Z1553,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4146⟩,⟨Z622,(R Z1868 u108 108),Z3521,Z622⟩,⟨Z980,(R Z2221 u108 108),Z3901,Z980⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1336 u92 92) u122 122),Z2770,(R Z4061 u120 120)⟩,⟨(R u106 Z495 106),(R Z1653 u92 92),(R u64 (R u63 Z3267 63) 64),(R u106 Z495 106)⟩,⟨Z792,(R u101 Z1934 101),Z3639,Z792⟩,⟨Z1019,(R u110 Z2371 110),Z3931,Z1019⟩⟩,⟨⟨(R u65 Z128 65),(R Z1388 u92 92),(R u57 Z2922 57),Z4085⟩,⟨Z541,Z1728,Z3322,Z541⟩,⟨(R u21 (R u1 Z842 1) 21),Z2031,Z3733,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1080 21),Z2435,Z3967,(R u21 Z1080 21)⟩⟩,⟨⟨Z181,Z1447,(R u57 Z2953 57),Z4111⟩,⟨Z586,Z1812,Z3437,Z586⟩,⟨(R Z930 u81 81),(R u110 (R u106 Z2161 106) 110),Z3828,(R Z930 u81 81)⟩,⟨(R u85 Z1158 85),Z2594,(R Z4009 u120 120),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2687,Z4047⟩,⟨Z429,(R u63 Z1572 63),(R u63 (R u57 Z3106 57) 63),(R Z4154 u120 120)⟩,⟨Z724,(R u101 Z1889 101),Z3564,Z724⟩,⟨(R Z985 u81 81),Z2232,Z3909,(R Z985 u81 81)⟩⟩,⟨⟨Z88,Z1341,Z2806,Z4066⟩,⟨(R u106 Z501 106),(R (R Z1658 u92 92) u128 128),(R u64 (R u63 Z3271 63) 64),(R u106 Z501 106)⟩,⟨Z809,Z1958,Z3656,Z809⟩,⟨(R Z1036 u92 92),Z2382,Z3937,(R Z1036 u92 92)⟩⟩,⟨⟨Z150,(R Z1392 u92 92),(R u57 Z2927 57),Z4090⟩,⟨Z546,(R u106 Z1755 106),Z3329,Z546⟩,⟨Z894,Z2052,Z3775,Z894⟩,⟨(R u85 Z1107 85),(R u57 Z2490 57),Z3978,(R u85 Z1107 85)⟩⟩,⟨⟨Z188,Z1500,(R u63 (R u57 Z3011 57) 63),(R Z4129 u120 120)⟩,⟨Z590,Z1817,Z3464,Z590⟩,⟨Z943,Z2181,Z3841,Z943⟩,⟨(R u85 Z1170 85),Z2619,Z4019,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,(R Z2696 u120 120),Z4052⟩,⟨Z455,Z1585,Z3158,Z4158⟩,⟨Z774,(R u101 Z1895 101),Z3572,Z774⟩,⟨Z1000,(R u110 (R u101 Z2311 101) 110),Z3919,Z1000⟩⟩,⟨⟨(R u1 Z103 1),Z1363,(R u64 Z2861 64),Z4071⟩,⟨Z516,(R u37 (R u1 Z1677 1) 37),(R u64 Z3276 64),Z516⟩,⟨Z815,(R u101 Z1995 101),Z3668,Z815⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2395,Z3952,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z158,Z1400,(R u121 Z2936 121),(R Z4096 u120 120)⟩,⟨Z555,Z1770,Z3341,Z555⟩,⟨Z903,(R u57 Z2076 57),Z3782,Z903⟩,⟨(R u21 Z1130 21),Z2562,Z3985,(R u21 Z1130 21)⟩⟩,⟨⟨Z300,Z1527,(R u57 Z3015 57),Z4134⟩,⟨(R Z612 u92 92),Z1841,Z3500,(R Z612 u92 92)⟩,⟨Z954,Z2194,Z3868,Z954⟩,⟨Z1201,Z2648,Z4032,Z1201⟩⟩⟩,⟨⟨⟨Z61,Z1312,(R u101 (R u85 Z2746 85) 101),Z4057⟩,⟨Z473,(R Z1605 u127 127),(R u64 (R u63 Z3221 63) 64),Z4165⟩,⟨Z779,(R u101 (R Z1904 u69 69) 101),Z3579,Z779⟩,⟨Z1012,(R u110 (R u106 Z2366 106) 110),Z3925,Z1012⟩⟩,⟨⟨(R u65 Z117 65),Z1367,Z2882,Z4077⟩,⟨Z528,(R u101 (R u65 Z1703 65) 101),Z3317,Z528⟩,⟨Z821,Z2022,Z3719,Z821⟩,⟨(R u85 Z1068 85),Z2412,Z3961,(R u85 Z1068 85)⟩⟩,⟨⟨Z172,Z1409,(R u121 Z2942 121),Z4100⟩,⟨Z563,Z1785,Z3432,Z563⟩,⟨Z924,(R u121 (R u106 Z2096 106) 121),Z3787,Z924⟩,⟨(R u21 Z1144 21),Z2583,Z3999,(R u21 Z1144 21)⟩⟩,⟨⟨Z334,Z1539,(R u121 Z3040 121),Z4138⟩,⟨(R (R Z616 u92 92) u108 108),Z1850,Z3514,(R (R Z616 u92 92) u108 108)⟩,⟨Z967,(R Z2217 u108 108),Z3883,Z967⟩,⟨Z1219,Z2654,Z4037,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),Z2675,Z4043⟩,⟨Z403,(R u63 Z1560 63),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),(R Z4150 u120 120)⟩,⟨(R Z668 u69 69),(R Z1869 u108 108),Z3524,(R Z668 u69 69)⟩,⟨Z982,Z2228,Z3902,Z982⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1337 u92 92) u122 122),Z2797,Z4062⟩,⟨(R u106 Z498 106),(R (R Z1654 u92 92) u128 128),(R u64 (R u63 Z3268 63) 64),(R u106 Z498 106)⟩,⟨Z795,(R u110 (R u101 Z1936 101) 110),Z3641,Z795⟩,⟨Z1027,(R u110 (R u106 Z2372 106) 110),Z3933,Z1027⟩⟩,⟨⟨(R u65 Z129 65),(R Z1389 u92 92),(R u57 Z2924 57),Z4086⟩,⟨Z542,(R Z1734 u42 42),Z3325,Z542⟩,⟨(R u21 (R u1 Z847 1) 21),Z2042,Z3735,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1085 21),(R u110 Z2463 110),Z3971,(R u21 Z1085 21)⟩⟩,⟨⟨Z182,(R u21 Z1449 21),(R u57 Z2955 57),Z4112⟩,⟨Z587,Z1813,Z3439,Z587⟩,⟨(R Z932 u81 81),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3830,(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),Z2615,Z4011,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1268 121),Z2688,Z4048⟩,⟨(R u65 Z434 65),Z1580,(R u57 Z3111 57),(R Z4155 u120 120)⟩,⟨Z747,(R u101 Z1890 101),Z3568,Z747⟩,⟨Z989,Z2241,(R Z3914 u120 120),Z989⟩⟩,⟨⟨(R u1 Z91 1),Z1343,(R u63 Z2811 63),Z4067⟩,⟨(R u106 Z504 106),Z1659,(R u64 (R u63 Z3272 63) 64),(R u106 Z504 106)⟩,⟨Z810,(R u37 Z1970 37),Z3658,Z810⟩,⟨(R Z1037 u92 92),(R u63 Z2388 63),Z3938,(R Z1037 u92 92)⟩⟩,⟨⟨Z153,Z1396,(R u57 Z2928 57),Z4092⟩,⟨Z547,(R u106 Z1758 106),Z3335,Z547⟩,⟨Z897,Z2055,Z3776,Z897⟩,⟨(R u85 Z1108 85),(R u121 Z2516 121),Z3979,(R u85 Z1108 85)⟩⟩,⟨⟨Z190,Z1506,(R u63 (R u57 Z3012 57) 63),Z4130⟩,⟨Z591,Z1818,Z3465,Z591⟩,⟨Z944,Z2191,Z3854,Z944⟩,⟨Z1180,Z2642,Z4020,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1309,(R u37 (R u21 Z2710 21) 37),Z4053⟩,⟨Z459,Z1587,(R (R Z3206 u122 122) u128 128),Z4159⟩,⟨Z775,(R u101 Z1896 101),Z3574,Z775⟩,⟨Z1006,(R u110 (R u106 Z2356 106) 110),Z3920,Z1006⟩⟩,⟨⟨Z113,Z1364,(R u64 Z2867 64),Z4072⟩,⟨Z518,(R u37 (R u1 Z1678 1) 37),(R u64 Z3278 64),Z518⟩,⟨Z817,(R u101 Z1996 101),Z3670,Z817⟩,⟨(R u85 Z1060 85),(R u63 Z2399 63),(R Z3957 u120 120),(R u85 Z1060 85)⟩⟩,⟨⟨Z159,Z1402,(R u121 Z2937 121),Z4097⟩,⟨Z558,Z1773,Z3347,Z558⟩,⟨Z906,(R u57 Z2080 57),Z3783,Z906⟩,⟨(R u21 Z1131 21),Z2563,Z3987,(R u21 Z1131 21)⟩⟩,⟨⟨Z305,Z1530,(R u121 Z3027 121),Z4135⟩,⟨(R Z613 u108 108),Z1842,Z3508,(R Z613 u108 108)⟩,⟨Z956,Z2195,Z3875,Z956⟩,⟨Z1206,Z2650,Z4034,Z1206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1313,Z2753,Z4058⟩,⟨Z476,Z1606,(R u63 Z3237 63),Z476⟩,⟨Z781,(R u37 Z1911 37),Z3613,Z781⟩,⟨Z1013,(R u110 (R u106 Z2367 106) 110),Z3926,Z1013⟩⟩,⟨⟨(R u65 Z118 65),Z1384,(R u57 Z2917 57),Z4079⟩,⟨Z531,(R u101 (R u65 Z1704 65) 101),Z3318,Z531⟩,⟨Z822,Z2028,Z3721,Z822⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2413,Z3964,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z175,Z1411,(R u121 Z2944 121),Z4105⟩,⟨Z564,Z1796,Z3433,Z564⟩,⟨Z926,(R u121 (R u106 Z2100 106) 121),Z3789,Z926⟩,⟨(R u21 Z1145 21),(R Z2588 u122 122),Z4001,(R u21 Z1145 21)⟩⟩,⟨⟨Z336,Z1541,(R u121 Z3041 121),Z4139⟩,⟨(R (R Z617 u92 92) u108 108),Z1860,Z3515,(R (R Z617 u92 92) u108 108)⟩,⟨Z968,(R Z2218 u108 108),Z3884,Z968⟩,⟨Z1222,Z2657,Z4038,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),Z2681,Z4045⟩,⟨Z404,(R u63 Z1566 63),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4151⟩,⟨(R Z669 u69 69),(R Z1870 u108 108),Z3545,(R Z669 u69 69)⟩,⟨(R Z983 u81 81),Z2229,Z3903,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u92 92) u122 122),(R Z2802 u120 120),Z4063⟩,⟨Z499,(R (R Z1655 u92 92) u128 128),(R u64 (R u63 Z3269 63) 64),Z499⟩,⟨Z806,(R u101 Z1938 101),Z3652,Z806⟩,⟨Z1031,(R u110 (R u106 Z2374 106) 110),Z3935,Z1031⟩⟩,⟨⟨(R u65 Z130 65),(R Z1390 u92 92),(R u57 Z2925 57),Z4087⟩,⟨Z543,(R u106 Z1752 106),Z3327,Z543⟩,⟨(R u21 (R u1 Z849 1) 21),Z2046,Z3756,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1103 85),(R u110 Z2476 110),Z3972,(R u85 Z1103 85)⟩⟩,⟨⟨Z185,(R u21 Z1452 21),Z2999,Z4124⟩,⟨Z588,Z1814,Z3451,Z588⟩,⟨Z936,Z2170,Z3833,Z936⟩,⟨(R u85 Z1167 85),Z2616,Z4013,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),Z2693,Z4050⟩,⟨(R u65 Z446 65),Z1582,(R u57 Z3124 57),Z4156⟩,⟨Z749,(R u101 Z1892 101),Z3569,Z749⟩,⟨Z991,(R Z2299 u46 46),Z3915,Z991⟩⟩,⟨⟨(R u1 Z92 1),Z1349,(R u63 Z2823 63),Z4069⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1666 1) 37),(R u64 (R u63 Z3273 63) 64),(R u106 Z505 106)⟩,⟨Z811,(R u101 Z1985 101),Z3660,Z811⟩,⟨(R Z1040 u92 92),Z2389,Z3941,(R Z1040 u92 92)⟩⟩,⟨⟨Z154,Z1397,(R u57 Z2929 57),Z4094⟩,⟨Z550,Z1761,Z3337,Z550⟩,⟨Z898,(R Z2061 u120 120),Z3778,Z898⟩,⟨(R u85 Z1109 85),(R Z2537 u81 81),Z3981,(R u85 Z1109 85)⟩⟩,⟨⟨Z264,Z1517,(R u57 Z3013 57),Z4131⟩,⟨Z593,Z1822,Z3467,Z593⟩,⟨Z945,Z2192,Z3861,Z945⟩,⟨Z1182,Z2644,Z4025,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1310,(R u37 (R u21 Z2716 21) 37),Z4055⟩,⟨Z465,Z1591,(R u64 (R u63 Z3219 63) 64),(R Z4162 u120 120)⟩,⟨Z777,(R u101 Z1898 101),Z3577,Z777⟩,⟨Z1007,(R u110 Z2358 110),Z3923,Z1007⟩⟩,⟨⟨(R u65 Z115 65),Z1365,(R u64 Z2868 64),(R Z4075 u120 120)⟩,⟨Z519,(R u101 (R u65 Z1692 65) 101),(R u64 Z3279 64),Z519⟩,⟨Z819,(R u101 Z1999 101),Z3716,Z819⟩,⟨(R u85 Z1062 85),(R u63 Z2401 63),Z3958,(R u85 Z1062 85)⟩⟩,⟨⟨Z160,Z1403,(R u121 Z2938 121),Z4098⟩,⟨Z560,Z1774,Z3390,Z560⟩,⟨Z920,(R u57 Z2083 57),Z3784,Z920⟩,⟨(R u21 Z1132 21),Z2565,Z3993,(R u21 Z1132 21)⟩⟩,⟨⟨Z308,Z1537,(R u121 Z3028 121),Z4136⟩,⟨(R (R Z614 u92 92) u108 108),Z1843,Z3509,(R (R Z614 u92 92) u108 108)⟩,⟨Z957,Z2196,Z3880,Z957⟩,⟨Z1213,Z2651,Z4035,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1314,Z2764,Z4059⟩,⟨Z488,Z1608,(R u64 (R u63 Z3265 63) 64),Z488⟩,⟨Z788,(R u101 Z1932 101),Z3620,Z788⟩,⟨Z1014,(R u110 (R u106 Z2368 106) 110),Z3928,Z1014⟩⟩,⟨⟨(R u65 Z125 65),Z1386,(R u57 Z2918 57),Z4083⟩,⟨Z532,Z1712,Z3319,Z532⟩,⟨Z823,Z2029,Z3722,Z823⟩,⟨Z1076,Z2415,Z3965,Z1076⟩⟩,⟨⟨Z176,Z1412,(R (R u121 Z2945 121) u122 122),Z4107⟩,⟨Z565,Z1798,Z3434,Z565⟩,⟨Z927,(R u121 Z2102 121),Z3791,Z927⟩,⟨(R u85 Z1156 85),(R Z2591 u122 122),Z4003,(R u85 Z1156 85)⟩⟩,⟨⟨Z359,Z1542,Z3052,(R Z4144 u120 120)⟩,⟨Z619,(R Z1865 u108 108),Z3517,Z619⟩,⟨Z969,(R Z2219 u108 108),Z3895,Z969⟩,⟨Z1225,Z2659,Z4040,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1251 57),Z2682,(R Z4046 u120 120)⟩,⟨(R u1 Z408 1),(R u63 Z1571 63),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z4152⟩,⟨(R Z694 u46 46),(R u37 (R Z1888 u5 5) 37),Z3563,(R Z694 u46 46)⟩,⟨(R Z984 u81 81),Z2230,Z3904,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1340 u92 92) u122 122),(R Z2803 u120 120),Z4065⟩,⟨(R u106 Z500 106),(R (R Z1657 u92 92) u128 128),(R u64 (R u63 Z3270 63) 64),(R u106 Z500 106)⟩,⟨Z808,(R u110 (R u101 Z1939 101) 110),Z3653,Z808⟩,⟨Z1034,(R u110 Z2379 110),(R Z3936 u120 120),Z1034⟩⟩,⟨⟨Z141,(R Z1391 u92 92),(R u57 Z2926 57),Z4089⟩,⟨Z545,(R u106 Z1753 106),Z3328,Z545⟩,⟨Z883,Z2048,Z3763,Z883⟩,⟨(R u85 Z1106 85),(R (R Z2486 u108 108) u128 128),(R Z3977 u120 120),(R u85 Z1106 85)⟩⟩,⟨⟨Z187,(R u85 Z1488 85),(R u63 (R u57 Z3010 57) 63),Z4128⟩,⟨Z589,Z1815,Z3463,Z589⟩,⟨Z941,Z2179,Z3835,Z941⟩,⟨(R u85 Z1169 85),Z2618,Z4018,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u121 Z1274 121),(R Z2695 u120 120),Z4051⟩,⟨(R u65 Z447 65),Z1584,(R Z3155 u127 127),Z4157⟩,⟨Z771,(R u101 Z1894 101),Z3570,Z771⟩,⟨Z994,(R u110 (R u101 Z2304 101) 110),Z3916,Z994⟩⟩,⟨⟨(R u1 Z102 1),Z1362,(R u63 Z2824 63),Z4070⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u64 (R u63 Z3274 63) 64),Z512⟩,⟨Z813,(R u101 Z1986 101),Z3665,Z813⟩,⟨(R Z1041 u92 92),(R u63 Z2394 63),Z3945,(R Z1041 u92 92)⟩⟩,⟨⟨Z156,Z1399,(R u121 Z2935 121),(R Z4095 u120 120)⟩,⟨Z554,Z1765,Z3339,Z554⟩,⟨Z901,Z2064,Z3780,Z901⟩,⟨(R u85 Z1110 85),Z2541,Z3983,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1519,(R u57 Z3014 57),Z4133⟩,⟨Z596,Z1839,Z3488,Z596⟩,⟨Z946,Z2193,Z3866,Z946⟩,⟨Z1200,Z2647,(R Z4030 u120 120),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1311,(R u101 (R u85 Z2736 85) 101),Z4056⟩,⟨Z471,Z1596,(R u64 (R u63 Z3220 63) 64),(R Z4163 u120 120)⟩,⟨Z778,(R u101 Z1901 101),Z3578,Z778⟩,⟨Z1011,(R u110 (R u106 Z2361 106) 110),Z3924,Z1011⟩⟩,⟨⟨(R u65 Z116 65),Z1366,(R u64 Z2874 64),Z4076⟩,⟨Z522,(R u101 (R u65 Z1698 65) 101),(R u64 Z3281 64),Z522⟩,⟨Z820,Z2011,Z3718,Z820⟩,⟨(R u85 Z1066 85),Z2409,Z3959,(R u85 Z1066 85)⟩⟩,⟨⟨Z161,Z1408,(R u121 Z2941 121),Z4099⟩,⟨Z561,Z1782,Z3410,Z561⟩,⟨Z923,(R u121 (R u106 Z2093 106) 121),Z3786,Z923⟩,⟨(R u21 Z1133 21),Z2580,Z3997,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1538,(R u121 Z3029 121),(R Z4137 u120 120)⟩,⟨(R (R Z615 u92 92) u108 108),Z1844,Z3512,(R (R Z615 u92 92) u108 108)⟩,⟨Z962,Z2211,Z3881,Z962⟩,⟨Z1216,Z2653,Z4036,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1331,Z2765,Z4060⟩,⟨(R u106 Z489 106),Z1646,(R u64 (R u63 Z3266 63) 64),(R u106 Z489 106)⟩,⟨Z790,(R u110 (R u101 Z1933 101) 110),Z3635,Z790⟩,⟨Z1018,(R u110 Z2369 110),Z3930,Z1018⟩⟩,⟨⟨(R u65 Z126 65),Z1387,(R u57 Z2921 57),Z4084⟩,⟨Z539,Z1724,Z3321,Z539⟩,⟨(R u21 (R u1 Z836 1) 21),Z2030,Z3724,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1078 21),Z2417,Z3966,(R u21 Z1078 21)⟩⟩,⟨⟨Z178,Z1414,(R u57 Z2951 57),(R Z4110 u120 120)⟩,⟨Z585,Z1800,Z3436,Z585⟩,⟨Z929,(R u121 Z2106 121),Z3792,Z929⟩,⟨(R u85 Z1157 85),(R Z2592 u122 122),Z4006,(R u85 Z1157 85)⟩⟩,⟨⟨Z401,Z1544,(R (R (R Z3099 u108 108) u122 122) u128 128),Z4145⟩,⟨Z621,(R Z1866 u108 108),Z3519,Z621⟩,⟨Z979,(R Z2220 u108 108),Z3898,Z979⟩,⟨(R Z1231 u120 120),Z2663,Z4041,(R Z1231 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
