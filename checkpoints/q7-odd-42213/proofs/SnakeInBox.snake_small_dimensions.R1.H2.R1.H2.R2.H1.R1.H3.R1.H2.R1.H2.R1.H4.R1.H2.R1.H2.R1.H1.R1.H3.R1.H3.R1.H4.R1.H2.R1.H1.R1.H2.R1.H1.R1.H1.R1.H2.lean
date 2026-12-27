import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2732398 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 3288703013) (lf 16577650839) (lf 3522847)) (node (lf 6493974569610265067656) (lf 103915996995749) (lf 107598678058756990325784612) (lf 3539297)) (node (lf 120407194837147) (lf 106115557187741) (lf 1080994217999302828) (lf 1294366)) (node (lf 95119098552453) (lf 1794253) (lf 16577650871) (lf 95119098552453))) (node (node (lf 13221798021) (lf 3288719375) (lf 14967070875) (lf 3211569)) (node (lf 15944596496403) (lf 11437512784544503480342) (lf 127008828350631) (lf 3211631)) (node (lf 86441664234464075638292494) (lf 9298010295745849426076) (lf 132507057856689) (lf 123158187999296)) (node (lf 30239321546759) (lf 5436465223) (lf 139105000063164) (lf 30239321546759))) (node (node (lf 13355901063) (lf 91882494649641645491191824) (lf 139103322218701) (lf 3277119)) (node (lf 30238247673875) (lf 136901614297257) (lf 66527500754985) (lf 3391869)) (node (lf 18144022437905) (lf 1613893) (lf 811091) (lf 131956831289446)) (node (lf 127005875298439) (lf 1712209) (lf 3187075) (lf 127005875298439))) (node (node (lf 9887797121270329483268) (lf 3691421747) (lf 1008928926708973774) (lf 3359063)) (node (lf 118209782210711) (lf 12685107355) (lf 136905372803301) (lf 1245208)) (node (lf 106113677893785) (lf 127007486173319) (lf 8121131061) (lf 106113677893785)) (node (lf 128104447385737) (lf 1794259) (lf 3244303) (lf 128104447385737)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 1761433) (lf 3326247)) (node (lf 7674638256168252833928) (lf 846777897163571364) (lf 130307497435301) (lf 3506533)) (node (lf 1286173) (lf 139100906021021) (lf 62129856897103) (lf 125355600674856)) (node (lf 125905424130181) (lf 6241755205) (lf 16712016057) (lf 125905424130181))) (node (node (lf 4764803079) (lf 7449600047) (lf 1810525) (lf 3391797)) (node (lf 29138736029701) (lf 1107986675685277862) (lf 8781695141208057757862) (lf 3342703)) (node (lf 88521357615247) (lf 11732417495893935505438) (lf 1085498367919390896) (lf 136352327729216)) (node (lf 56628540137479) (lf 6375989319) (lf 8389599345) (lf 56628540137479))) (node (node (lf 22541666164743) (lf 132504104607919) (lf 14832738461) (lf 3293509)) (node (lf 47830836387863) (lf 136901614280873) (lf 66527500738601) (lf 85771570872336)) (node (lf 35736342732825) (lf 1459221259950268420) (lf 2023651) (lf 2031736)) (node (lf 1384489) (lf 6510223377) (lf 3260675) (lf 1384489))) (node (node (lf 17043571204103) (lf 3691405331) (lf 6510338129) (lf 3359067)) (node (lf 13745439023113) (lf 1548349) (lf 1080992019110461608) (lf 105563585773596)) (node (lf 106113677861009) (lf 4765294601) (lf 2023543) (lf 106113677861009)) (node (lf 8560118005452542083208) (lf 1810629) (lf 3391763) (lf 8560118005452542083208)))) (node (node (node (lf 4630683653) (lf 11611185293) (lf 136354475983000) (lf 3506473)) (node (lf 5570207763) (lf 846777897163456660) (lf 1062975421309026468) (lf 3539303)) (node (lf 121508719730843) (lf 106115557073053) (lf 132507192058031) (lf 1376296)) (node (lf 810742502202318980) (lf 15906513101) (lf 16846119099) (lf 810742502202318980))) (node (node (lf 79187223900077411688054791) (lf 16040452239) (lf 12839492372788972978204) (lf 3359031)) (node (lf 12147925139) (lf 1107986125593821334) (lf 1908841) (lf 3408249)) (node (lf 122606218076311) (lf 106115557171377) (lf 958547) (lf 1753174)) (node (lf 100617059377319) (lf 14027448519) (lf 8389533761) (lf 100617059377319))) (node (node (lf 1677795333) (lf 106114751766673) (lf 53332690034775) (lf 3408201)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 7584161833) (lf 138548129792016)) (node (lf 53330676293657) (lf 1630279) (lf 2056403) (lf 53330676293657)) (node (lf 10920940892388331929636) (lf 132506252353741) (lf 3350935) (lf 10920940892388331929636))) (node (node (lf 113809185431687) (lf 12550856883) (lf 1859683) (lf 3211615)) (node (lf 1261025489527685128) (lf 35738221977629) (lf 13429788193594314162220) (lf 136349911810076)) (node (lf 1351717) (lf 1477237857080344584) (lf 7986798679) (lf 1351717)) (node (lf 483373) (lf 120960373522580) (lf 3408153) (lf 483373)))) (node (node (node (lf 13221568645) (lf 15906218125) (lf 6376087579) (lf 3260715)) (node (lf 12013723795) (lf 11437260579116744491030) (lf 108203214782563847118798886) (lf 3260781)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 131407076245678) (lf 105565330604086)) (node (lf 1026919682631049348) (lf 15906611405) (lf 139105067180253) (lf 1026919682631049348))) (node (node (lf 13355786375) (lf 26941189333009) (lf 14832853149) (lf 3244349)) (node (lf 12147990677) (lf 136901614297269) (lf 57731273498665) (lf 3506553)) (node (lf 999886538786652302) (lf 106115490054304) (lf 974931) (lf 1835104)) (node (lf 127005875314855) (lf 14966972615) (lf 8120967233) (lf 127005875314855))) (node (node (lf 2751668233) (lf 132503030800529) (lf 12913148743045081579550) (lf 3162443)) (node (lf 118208171532435) (lf 4228358203) (lf 128108608659625) (lf 100065759117336)) (node (lf 106113677910169) (lf 5839052807) (lf 1728691) (lf 106113677910169)) (node (lf 92919941079177) (lf 1728595) (lf 3358983) (lf 92919941079177))) (node (node (lf 113811198828687) (lf 11363716799950764785700) (lf 1876069) (lf 3408225)) (node (lf 50031738740763) (lf 68723570810909) (lf 139104396091597) (lf 105563719991326)) (node (lf 55528088969221) (lf 745549) (lf 16712130775) (lf 55528088969221)) (node (lf 1532077) (lf 12618104422856248672278) (lf 3244315) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 4094042157) (lf 9076798001593970114710) (lf 3162407)) (node (lf 7674638247921714299016) (lf 103916265447589) (lf 107598678076773038304034852) (lf 3375461)) (node (lf 981871590655615122) (lf 139101174472891) (lf 1135039063399170220) (lf 100066832859176)) (node (lf 125905692598437) (lf 14631420108) (lf 2039929) (lf 125905692598437))) (node (node (lf 1105927) (lf 7449485359) (lf 14698569883) (lf 3244337)) (node (lf 29138736029715) (lf 101717107957927) (lf 131407143297191) (lf 3244399)) (node (lf 86441664369572614550798358) (lf 35738356244535) (lf 1085498367919587536) (lf 125357211287616)) (node (lf 56628540153895) (lf 6376005711) (lf 139104999932092) (lf 56628540153895))) (node (node (lf 13356032135) (lf 106114751783081) (lf 123709890863261) (lf 3350935)) (node (lf 47830433718291) (lf 106115288703145) (lf 7047274537) (lf 3416479)) (node (lf 35736342749209) (lf 6778626117) (lf 811059) (lf 136354877866086)) (node (lf 819750800968704134) (lf 6510223439) (lf 3195139) (lf 819750800968704134))) (node (node (lf 112710479093893) (lf 3959857203) (lf 1008928926708908190) (lf 3473751)) (node (lf 118209782145159) (lf 12550824091) (lf 132506789388457) (lf 86871887822876)) (node (lf 106113677893777) (lf 127008023044231) (lf 8389566565) (lf 106113677893777)) (node (lf 6789194545579406164104) (lf 1728659) (lf 3260687) (lf 6789194545579406164104)))) (node (node (node (lf 1409359877) (lf 11879686309) (lf 2040033) (lf 3375401)) (node (lf 1204243) (lf 846777897163571348) (lf 1062977070778040516) (lf 3539301)) (node (lf 51129237020685) (lf 106115557138605) (lf 62129856897071) (lf 126455112319016)) (node (lf 125906229502117) (lf 7315497029) (lf 136905708339384) (lf 125906229502117))) (node (node (lf 2617434119) (lf 11879702695) (lf 53332555816989) (lf 3473717)) (node (lf 10182728842672787832836) (lf 1107986675685277846) (lf 9076843046387410583718) (lf 3482023)) (node (lf 122606352326807) (lf 1581121) (lf 1085498367650955440) (lf 138551351017536)) (node (lf 10846928735012546469894) (lf 7449731143) (lf 8389599329) (lf 10846928735012546469894))) (node (node (lf 1677795335) (lf 132503030849681) (lf 16980353181) (lf 3342661)) (node (lf 30238247673863) (lf 106115288604825) (lf 7047258153) (lf 92368640737296)) (node (lf 53328528777241) (lf 15369609413) (lf 2023635) (lf 2064508)) (node (lf 26940786663461) (lf 7583965201) (lf 3285391) (lf 26940786663461))) (node (node (lf 9961593105863934074886) (lf 12282405043) (lf 6510338081) (lf 3539291)) (node (lf 10330320810210796666888) (lf 33539064504349) (lf 1941613) (lf 123155772080156)) (node (lf 123708011454617) (lf 5436399625) (lf 8121147495) (lf 123708011454617)) (node (lf 8560118009301034123400) (lf 1810581) (lf 3178773) (lf 8560118009301034123400)))) (node (node (node (lf 4630814725) (lf 15906218149) (lf 8255152219) (lf 3522857)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 1062977070777794724) (lf 3178861)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 132507191861423) (lf 105565196386356)) (node (lf 1026919682631073957) (lf 14832738501) (lf 138555311210682) (lf 1026919682631073957))) (node (node (lf 9597689991) (lf 1071953480082833550) (lf 15101305051) (lf 3506487)) (node (lf 12147957909) (lf 106115288719541) (lf 62129454243941) (lf 3424633)) (node (lf 720663361889681550) (lf 106115557105825) (lf 958515) (lf 125359358771296)) (node (lf 96218610196615) (lf 14966989007) (lf 8389402689) (lf 96218610196615))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 53332690001999) (lf 3457353)) (node (lf 47832447049751) (lf 9150449853405433594008) (lf 8121032745) (lf 1179664)) (node (lf 88521357631633) (lf 5839118407) (lf 2056371) (lf 88521357631633)) (node (lf 10920940888539839889416) (lf 132505178579089) (lf 3482023) (lf 10920940888539839889416))) (node (node (lf 96217938927759) (lf 12282388627) (lf 6913040483) (lf 3244383)) (node (lf 1261025489527668744) (lf 68723839311925) (lf 139104396091621) (lf 138548935098396)) (node (lf 29140078370853) (lf 1477237857751449608) (lf 7986798647) (lf 29140078370853)) (node (lf 483375) (lf 1761367) (lf 3473689) (lf 483375)))) (node (node (node (lf 11074117765) (lf 1433647) (lf 104576584825608357357961242) (lf 3309867)) (node (lf 14161240211) (lf 11437512784544503578662) (lf 108203214755541699262988326) (lf 3309933)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1974385) (lf 125356540198966)) (node (lf 1368103) (lf 14832738445) (lf 139105067180221) (lf 1368103))) (node (node (lf 10134610055) (lf 26941055115281) (lf 139103053766813) (lf 3326269)) (node (lf 12147925125) (lf 106115288719529) (lf 7584161895) (lf 3539321)) (node (lf 1318945) (lf 106115489988768) (lf 974899) (lf 126459138850916)) (node (lf 127004935774343) (lf 16040714439) (lf 7584096321) (lf 127004935774343))) (node (node (lf 92918464454791) (lf 132504104607889) (lf 123710025195679) (lf 3195211)) (node (lf 118209782145171) (lf 4228341787) (lf 136905372803303) (lf 126454038577176)) (node (lf 106113677910161) (lf 56630687883271) (lf 1126035161941164210) (lf 106113677910161)) (node (lf 101716705222823) (lf 6107619411) (lf 3383707) (lf 101716705222823))) (node (node (lf 927837191354310790) (lf 11363716799950764785684) (lf 59930162274341) (lf 3440993)) (node (lf 10404369013426501148690) (lf 95509714830349899919687724) (lf 139104396091565) (lf 125354929586206)) (node (lf 55528894341157) (lf 745551) (lf 16712130743) (lf 55528894341157)) (node (lf 1532079) (lf 12618104419007622332438) (lf 3391773) (lf 1532079))))) (node (node (node (node (lf 1204357) (lf 3288702989) (lf 1843415) (lf 3211559)) (node (lf 7674638256168252850316) (lf 101716973625493) (lf 130307766132901) (lf 3391845)) (node (lf 981886983818403986) (lf 103916399665309) (lf 1135037413527748780) (lf 105564391079976)) (node (lf 99517145063557) (lf 5436448837) (lf 1693419988264583272) (lf 99517145063557))) (node (node (lf 1543577607) (lf 4228243495) (lf 16846119067) (lf 3260721)) (node (lf 15944596496389) (lf 101717107859607) (lf 9076870068535266394310) (lf 3285391)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 1085498367919587504) (lf 126456722931776)) (node (lf 56627600613383) (lf 7449747535) (lf 1139548160517701820) (lf 56627600613383))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 139103322218653) (lf 3547567)) (node (lf 17044108140551) (lf 106115288703129) (lf 66528037642341) (lf 3383707)) (node (lf 53328528793625) (lf 6778560517) (lf 679987) (lf 1884262)) (node (lf 1035923583082487942) (lf 6510223437) (lf 3227907) (lf 1035923583082487942))) (node (node (lf 918828891648401540) (lf 3557187603) (lf 1843297) (lf 3490135)) (node (lf 7895918115861830975622) (lf 16845856923) (lf 136904835899561) (lf 92369446043676)) (node (lf 123705863938193) (lf 117661570228358) (lf 8389566517) (lf 123705863938193)) (node (lf 8560118009301034123428) (lf 1810643) (lf 3326223) (lf 8560118009301034123428)))) (node (node (node (lf 4630585349) (lf 15906250925) (lf 1843353) (lf 3408169)) (node (lf 1543675923) (lf 828761849185206420) (lf 1062977070778040484) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 1648379043718479918) (lf 131952670539816)) (node (lf 125905692565637) (lf 7315628109) (lf 16980599003) (lf 125905692565637))) (node (node (lf 4764917767) (lf 11745419407) (lf 53332555702301) (lf 3506485)) (node (lf 10182836931262867980292) (lf 9076626847213796245654) (lf 9076870068535266164902) (lf 3252619)) (node (lf 122606352326799) (lf 4362592317) (lf 1085497268139327664) (lf 1572928)) (node (lf 10847144907794660253702) (lf 5302181903) (lf 8389599297) (lf 10847144907794660253702))) (node (node (lf 2751537159) (lf 106114751766697) (lf 139103053652125) (lf 3342663)) (node (lf 47830433718279) (lf 136902151184553) (lf 8121098345) (lf 105562780467216)) (node (lf 35736342700049) (lf 15369543813) (lf 2023603) (lf 35736342700049)) (node (lf 26940786663433) (lf 132506252353743) (lf 3293443) (lf 26940786663433))) (node (node (lf 9961593105864873598982) (lf 12550840499) (lf 12986944728738600452128) (lf 3277149)) (node (lf 1261025489527685140) (lf 68723570860085) (lf 68726792429645) (lf 125354795368476)) (node (lf 123708011454609) (lf 7047012361) (lf 8121147479) (lf 123708011454609)) (node (lf 8560118009301034107016) (lf 1613973) (lf 3277077) (lf 8560118009301034107016)))) (node (node (node (lf 9463472261) (lf 12684992653) (lf 6241869851) (lf 3162411)) (node (lf 10134659219) (lf 30239992635415) (lf 1892455) (lf 3195245)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 131407143362735) (lf 125356405981236)) (node (lf 1026915284316102788) (lf 15906480325) (lf 2072701) (lf 1026915284316102788))) (node (node (lf 10134560903) (lf 1450033) (lf 123709890977949) (lf 3522871)) (node (lf 99516339626117) (lf 101717107974313) (lf 66527500755045) (lf 3449251)) (node (lf 999887088878043286) (lf 869298094524989600) (lf 1007735) (lf 126458870415456)) (node (lf 127005338443943) (lf 16040730831) (lf 8121098337) (lf 127005338443943))) (node (node (lf 1677860873) (lf 106114751733905) (lf 53332690001951) (lf 3490121)) (node (lf 47832446984199) (lf 9150418326558640242840) (lf 132506789404901) (lf 86871619387416)) (node (lf 106113677910173) (lf 6912860231) (lf 1859795) (lf 106113677910173)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 3514795) (lf 10920940892388331929608))) (node (node (lf 113810124972175) (lf 1482805) (lf 15504023779) (lf 3277151)) (node (lf 10805780631) (lf 33538661785629) (lf 132507057823949) (lf 1277980)) (node (lf 29139809902597) (lf 1477237857751433224) (lf 7986667575) (lf 29139809902597)) (node (lf 163831125229612) (lf 12618104422856248672326) (lf 3490073) (lf 163831125229612)))) (node (node (node (lf 13221601413) (lf 3288719399) (lf 14967087323) (lf 3326251)) (node (lf 7748434236364146507923) (lf 11437512784544503578646) (lf 108203214782563847118569510) (lf 3342701)) (node (lf 1302559) (lf 139100905906333) (lf 7584194609) (lf 126456051843126)) (node (lf 30239724216359) (lf 15906480269) (lf 139104127525053) (lf 30239724216359))) (node (node (lf 13355835527) (lf 62126769446953) (lf 16980386013) (lf 3162431)) (node (lf 1237015) (lf 106115288719513) (lf 62129454243881) (lf 3187075)) (node (lf 18144022470681) (lf 106115221553312) (lf 1007715) (lf 131956697071716)) (node (lf 127005875364007) (lf 13893165199) (lf 1729450434148171840) (lf 127005875364007))) (node (node (lf 684626317392527492) (lf 8855301943827497320616) (lf 123710025097375) (lf 3244363)) (node (lf 100615985488007) (lf 94905178124558541550665754) (lf 132506789404841) (lf 131951596797976)) (node (lf 123705863954577) (lf 12027736550504854511622) (lf 8389599349) (lf 123705863954577)) (node (lf 128104984289445) (lf 5839151123) (lf 3244301) (lf 128104984289445))) (node (node (lf 1187857) (lf 11363716796102272647188) (lf 107598678076773038304280644) (lf 3490145)) (node (lf 87421711769747) (lf 95509714830349899516968988) (lf 139104127590605) (lf 126454441230366)) (node (lf 55528894275589) (lf 181425459019852) (lf 16577781975) (lf 55528894275589)) (node (lf 12483674284) (lf 12618104422856248573974) (lf 3522845) (lf 12483674284))))) (node (node (node (node (lf 9798992004) (lf 7315267629) (lf 2040023) (lf 3309863)) (node (lf 7674638256168252850312) (lf 103915996881045) (lf 128108474179749) (lf 3457381)) (node (lf 981886983952621714) (lf 139100906021045) (lf 1957999) (lf 117659019165736)) (node (lf 125906229469349) (lf 7315529805) (lf 16712130793) (lf 125906229469349))) (node (node (lf 2617319431) (lf 7449468967) (lf 9224371956933029675162) (lf 3375413)) (node (lf 29139004497941) (lf 828762948696850582) (lf 9076870068535266394278) (lf 3309935)) (node (lf 88521357615255) (lf 11732417495893935570990) (lf 8892402629997261095088) (lf 131954281152576)) (node (lf 56628540203047) (lf 5436465167) (lf 139104060407996) (lf 56628540203047))) (node (node (lf 1122313) (lf 106114751783057) (lf 16980353229) (lf 3178821)) (node (lf 30238650343447) (lf 136902151184565) (lf 8121032805) (lf 3178881)) (node (lf 18143888220177) (lf 55530505150469) (lf 2056439) (lf 1966192)) (node (lf 1035927981531652230) (lf 7584096337) (lf 3252619) (lf 1035927981531652230))) (node (node (lf 918828892453707908) (lf 3959873587) (lf 6510338141) (lf 3539287)) (node (lf 1253401) (lf 1126003273486450842) (lf 136905372803241) (lf 100066027552796)) (node (lf 123708011454621) (lf 5436399685) (lf 7852564533) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 1728709) (lf 3522833) (lf 8560081976655523119240)))) (node (node (node (lf 1409392645) (lf 12684992677) (lf 2039961) (lf 3457321)) (node (lf 1812111379) (lf 846776247694688404) (lf 1044961022799544484) (lf 3457383)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 132507192058063) (lf 136350717116456)) (node (lf 125906229436549) (lf 14027432133) (lf 16980598971) (lf 125906229436549))) (node (node (lf 4765048839) (lf 16040452263) (lf 68725987057693) (lf 3522869)) (node (lf 10537312403) (lf 1107986675685179542) (lf 9076870067985174806694) (lf 3375481)) (node (lf 87421577519247) (lf 4362592305) (lf 974965) (lf 131955757547606)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 8389533793) (lf 10847144912193109417990))) (node (node (lf 22541666164741) (lf 132503030833321) (lf 1826911) (lf 3375433)) (node (lf 47832447000599) (lf 136902151184537) (lf 66528037642281) (lf 125353990062096)) (node (lf 53328528744465) (lf 125358017388676) (lf 2056419) (lf 53328528744465)) (node (lf 26940786647049) (lf 132505178595473) (lf 3326211) (lf 26940786647049))) (node (node (lf 87420906365063) (lf 12148170899) (lf 1013431976714698912) (lf 3162463)) (node (lf 1261021641035644936) (lf 35738221977645) (lf 13429734148748914294828) (lf 126454307012636)) (node (lf 8264866511433774596240) (lf 1477237857751449668) (lf 8121147447) (lf 8264866511433774596240)) (node (lf 385069) (lf 14832672917) (lf 3375385) (lf 385069)))) (node (node (node (lf 11074084997) (lf 15906349229) (lf 6376087635) (lf 3244331)) (node (lf 10403111059) (lf 34638307581975) (lf 108203214782563847118798918) (lf 3244397)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 131957436039342) (lf 1474612)) (node (lf 1026919682362613892) (lf 13758931085) (lf 114852565098911132447113276) (lf 1026919682362613892))) (node (node (lf 11208302727) (lf 35737416622121) (lf 16980353243) (lf 3440955)) (node (lf 10537312389) (lf 101717107974297) (lf 7047274597) (lf 3473785)) (node (lf 999887088878010510) (lf 106115490054320) (lf 974947) (lf 138553498501216)) (node (lf 100616656707719) (lf 14027448463) (lf 8121098305) (lf 100616656707719))) (node (node (lf 2751602697) (lf 132504104607913) (lf 12913153249393756454942) (lf 3539273)) (node (lf 100615985488019) (lf 9150449853405433495704) (lf 136904835916005) (lf 92369177608216)) (node (lf 123705863954589) (lf 6912925767) (lf 1859763) (lf 123705863954589)) (node (lf 10920940892388331913224) (lf 1008921229322190992) (lf 3547567) (lf 10920940892388331913224))) (node (node (lf 96217938911367) (lf 11363464594523139899412) (lf 15436906723) (lf 3318163)) (node (lf 32437673615379) (lf 68723570810925) (lf 132507057823917) (lf 100066161770526)) (node (lf 55528894308389) (lf 647245) (lf 16712130791) (lf 55528894308389)) (node (lf 1433773) (lf 12617996332616565440534) (lf 3522841) (lf 1433773)))) (node (node (node (lf 11074183301) (lf 4228259887) (lf 14832853147) (lf 3178801)) (node (lf 1220629) (lf 11437512780695877238806) (lf 128108608413863) (lf 3162479)) (node (lf 52231030448159) (lf 7084401006900703232156) (lf 132507192107185) (lf 1490998)) (node (lf 56628003282983) (lf 1695823) (lf 139105000063196) (lf 56628003282983))) (node (node (lf 11208417415) (lf 62125695639569) (lf 15101304989) (lf 3244351)) (node (lf 17044108140563) (lf 136902151184567) (lf 8121032807) (lf 3219847)) (node (lf 53328528793629) (lf 869298094524989600) (lf 1007667) (lf 1867876)) (node (lf 127005338427527) (lf 16040845519) (lf 3162371) (lf 127005338427527))) (node (node (lf 756688309476966532) (lf 1466419) (lf 122609976598687) (lf 3342667)) (node (lf 118208171532423) (lf 12685107379) (lf 136904835915945) (lf 136349643374616)) (node (lf 123708011454623) (lf 127008023109831) (lf 8121131109) (lf 123708011454623)) (node (lf 101716168319113) (lf 1761491) (lf 3162383) (lf 101716168319113))) (node (node (lf 82209907356971112272592904) (lf 11363716799950764670996) (lf 107598678076773038304280612) (lf 3514795)) (node (lf 102815008792731) (lf 106115557187765) (lf 139104127590573) (lf 131951999451166)) (node (lf 99517413531813) (lf 1695949) (lf 16577781943) (lf 99517413531813)) (node (lf 1417261) (lf 14430036119) (lf 3359007) (lf 1417261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaba3a6c35707e9 0xaaa153c2a70a9a 0x61414842af84d6 0x84408940b5816a) (w 0x1b0c342474f841e 0xff429c83f68d0b 0x17bc2ed866107ef 0x1d4622a83fd81e2)) (q (w 0xfda3a9c39700c9 0x1b14330475588aa 0x1d5e1fb864f0cc3 0x18cc24d8543053d) (w 0x19942e985d50d1e 0x130c0d183f70cc6 0x18c22e9c57506ae 0x1d662f785d58d8a))) (q (q (w 0x20a360c6c30d81 0x1c61c1806700e2 0xfe43adc6610bdd 0x1d7e02a80f10ebb) (w 0x1d8629d854507f1 0xbc43b1c0a704f5 0x1d523b2c5450a62 0x151c2cf47558192)) (q (w 0x1da623984968ecf 0x196a2fdc6c30bf5 0x1a9434c476b8d7e 0x1aac331466d8cda) (w 0x19fc33e46998d1e 0x1db62c082aa8cfb 0x1122e5c5cb0bc5 0x5fc0fe40458376)))) (q (q (q (w 0x1dbe12681fc8bc7 0xa6a3b8c257067d 0x98413e47738c62 0x9fc29982768eeb) (w 0x9fe2bc873084ef 0x169a299c4f30b4d 0xa2a2bcc717061e 0x1a3bbc0b104de)) (q (w 0x95c19b47798162 0x1df60bf82908ef7 0x18723bfc30f0b45 0x1ac230ec1f50ba2) (w 0xa9a3c0c6290d86 0xc3c19b4783836e 0x1e1e2a184808f0b 0x7f23c4c31b0b45))) (q (q (w 0x1b0c314478b8b1e 0x113427c85a68f1b 0x1e4633f862c8f1f 0x169a3c9c1b1054d) (w 0x1ad4359479589d6 0x1ad6362868c8d67 0xcfa30dc61b03e9 0x1de20b0c161062a)) (q (w 0x108423047798176 0x108609b81330772 0x185c230c6ad0b89 0x84c28146ad8002) (w 0x7f23cbc48b091e 0x19723ccc3070632 0x11861be800108c2 0xa323cdc26104f1))))) (q (q (q (q (w 0x98414d479d84d6 0xc2418e81fc8f3f 0x173e2e885ce863b 0x156a2e8c26f0139) (w 0x19fc33247a184e2 0x5dc0e846658c66 0x1e9613881fc8f47 0x1e9e295820d0a45)) (q (w 0x70a3d4c5230a0a 0xa7a3d5c22b03b6 0x9841fb86658cca 0x14ac3a347ad819e) (w 0x16bc3d7c3650762 0xafc0e1822b0f63 0x108437c47b38086 0x1086232813b028a))) (q (q (w 0x19523a8c0c90ea1 0xdcc30886558cfe 0x8f426883c703aa 0x18462d9872c847b) (w 0x1ece24f84a30f66 0x10c3d981db0f61 0x17da3d8c49f0946 0x101c3d845f78bae)) (q (w 0x1ece0aa833c8f63 0x162a3dac0bd01e1 0x1ec624f85770f62 0x17162e385c50001) (w 0xcda2e3c5db0ee5 0x8ac19d47738456 0x14ac1c885048f6f 0x16411e47b98a4a)))) (q (q (q (w 0x1eee2658370847b 0x3c23dec3c10a55 0x1643dd47bf80a6 0x6f43d282aa8f77) (w 0x1f0e13582888f83 0x18d2309c5d70c25 0x6d40fe46358bae 0xf1c26883728f8b)) (q (w 0x18ba3e4c0590f8f 0x95419a45d78bae 0x1ab635681f48c5f 0x7d23cec2b90f39) (w 0x1641b846178c2e 0x197632e837c8f97 0x7f23e6c2ff03f9 0xc5e3748317060a))) (q (q (w 0x7f40e1858f0f41 0x14ac3d3822b03b6 0x1e9e08084268f43 0x18a631486c30be1) (w 0x184c0e947cf81e6 0x16426887c70cae 0xa2a3e8c7050e4e 0x5c02f47d3803e)) (q (w 0x1f56107828a80bf 0x194a3ebc2cd0b15 0x1f662f986538d56 0xaba3edc2b90f85) (w 0x13fc24647dd8572 0x1d663ac80f08fbf 0x16fe2e085bf0001 0x17cc2e0c6ab0c1d)))))) (q (q (q (q (q (w 0x199633283fa8c1f 0x1d423f0c15b0669 0x9c417347e3828a 0xa8429d82988fcb) (w 0x1c1c11e872e8533 0xd441d8835f0a56 0xa862038364847b 0x128c021819b047a)) (q (w 0x1d1a11ec6e1093e 0xec429587078b76 0x1cb411e83f306ca 0x128c021822b036a) (w 0x85c18f423d893e 0x168c2cf831d05c2 0x1eba1f2c55b07ca 0x127c02187e787e6))) (q (q (w 0x18a413e47e98946 0x1fb602880f28fd7 0x1fa639685bb0fd1 0x1c4c39181770fa1) (w 0x82c3ef85bb0e0a 0x66c1a8851b04ba 0x70c15c86e10942 0x127c2c58043047a)) (q (w 0x1c0212ec7e90aee 0xf9409c80590ea2 0xa943a387a10aa2 0x1c440a881c30546) (w 0xd941de83b10772 0x128402183f306a2 0x8f40e182b90dc2 0x128c24f858b0086)))) (q (q (q (w 0x4e2389c25d0aee 0x1d442a886f907ca 0xec41dc84210f42 0x1c9c02c8365077a) (w 0xa8c12e87130e0a 0xd440e182b9054a 0x1b8425084a30086 0x8f424f85770b16)) (q (w 0x16ec396423d87e6 0x10c11e81db0fce 0x127c2bb858b0946 0x8f6203873083b7) (w 0x98414f41db83b6 0x1c5c067857504bb 0x193c2ed86310e3e 0x1c441a880590f8e))) (q (q (w 0x1eac20387af0e62 0x76c3eb82c7057e 0x10c0cd85770b16 0x10e37084a3093e) (w 0x123a0edc5750f59 0xae42c542a3869a 0x5dc26581d2854b 0x176c318829e869b)) (q (w 0x17d43c8827a8773 0x3c21f2c52f077b 0x27c1f844218fb2 0x128602c834c893f) (w 0x14be1f182730ab5 0x27605780fd0139 0x10e02187b10e95 0x199207ec6c50c15))))) (q (q (q (q (w 0xb8c2ad45db8aea 0x1dac33842e385ca 0x1f32318c45906fa 0x103c021430b8616) (w 0x199620587368087 0x10c37cc40b0e71 0x9f42a1847e8e0b 0x14ac1c885248e27)) (q (w 0x134402c81d48723 0xfec2a084968e47 0xce4123830a8e4f 0x82c1444737867a) (w 0x1d4610685a10aa6 0x1dae2bb84db0b15 0x396002800301c9 0x1e4613587d30fb5))) (q (q (w 0x7f2082c3e10209 0x126a3d0c3010622 0x1e8419c47ab8a82 0x1ebe19e87ad8492) (w 0x1a223d8c0b30519 0x1aac34747c78cfe 0x3f607e868c8d1f 0xcf2343c6ab0d0d)) (q (w 0x154c145468d8456 0x66c1a884aa8d57 0x1f460de82a88f9b 0x1aba3e9c7ab07f5) (w 0x169a3ebc3f70cc2 0x3fc08b47d9887a 0x1fa627985a08fcf 0xa323f7c5570511)))) (q (q (q (w 0x173c00047f18aae 0x1fce02b83748b9f 0xaa23fac2490615 0x132439e468d8d1a) (w 0x8fc36947f7899e 0x63c146423f8e8e 0x1fee2a382ae8ff3 0x1f423fec4730931)) (q (w 0x1f5414647d18afe 0x1ffe239849a8fab 0x17d2400c57106ae 0x57c19e47c78f8e) (w 0x201601f82a89007 0x201e189830303f9 0x1802404c4750949 0x15b43a446018c8a))) (q (q (w 0x16de2db87469017 0x203619e87f50671 0x203e2cf854f0921 0x1d2a408c30f0671) (w 0x8440ca45a98b52 0x743a948138036 0x1f762bd87dc8ea7 0x1dd2152c57b0549)) (q (w 0x3743c147758ac2 0x1e4615c87908f07 0x1d32400c4b71001 0xc643a8474d8ae2) (w 0x1f062bf87c08ea3 0x240ac15b0671 0x170c00045cd8b9a 0x62e480008b87))))))) (q (q (q (q (q (q (w 0x24a018c5d90061 0x18540fa40938bd2 0x7d630c81f48b93 0xdf216ec63705b9) (w 0x196c1be45d98cb2 0xdf632f837c8bd3 0x106a30ac6690835 0x1b142ff441b8cd6)) (q (w 0xc636280308bff 0x24a30ac6c50c29 0x19fc2fa40938d86 0x17f632285fc8beb) (w 0x18f22f3c6450bcd 0x1af42ef46198d7a 0x180e35e86028bbf 0x1a7a31bc6bd0cdd))) (q (q (w 0x1af42e4463d8d7a 0x176635e85d88b93 0x170a322c6bf0d29 0x1afc2f445c38d7e) (w 0x189635286248bd3 0x7d2000c6a50001 0x19dc32441f58d4a 0x173633b85cc8c93)) (q (w 0x18222f2c6430bc9 0x190c31d46098c86 0x190e15d87828c77 0x1c232cc7c1054d) (w 0x5dc38940718006 0x197e0bb84828cb7 0x19a60bb878704f1 0x19ae13282630d59)))) (q (q (q (w 0x19be13b827b02ea 0x159c3c686850cd1 0x19de342847e8cd3 0x19fe19280d30539) (w 0x6e434ac57f0955 0x140410b85a28d3f 0x1af63c0827a8d4b 0xfdc1ee83590b89)) (q (w 0x61414646bf87f2 0x1b16263873e8d87 0x167a2d6c5ad0e95 0x158438a46a58d4a) (w 0x1a1c23f47138abe 0x91c19e47158c56 0xfc23c0c339100e 0x7c14447838682))) (q (q (w 0x205e1e383748f83 0xe6440cc2130a01 0x15342d085a30512 0x8343c5481b8a8e) (w 0x1ab23c5c5a70b46 0x65240ec19f034a 0xa24145801f0426 0x207e2d385a30aa6)) (q (w 0x946128824703f9 0x1ff2410c0c10b89 0x30423048238346 0x304134829c904b) (w 0xacc07082aa904f 0x1ada414c58104d6 0xacc3e1482b8b82 0x20be2c785a2905b))))) (q (q (q (q (w 0x1ba2418c0010bd9 0xd3a366c6cd02a6 0x154c1ca828f0042 0x2e42d185a707e2) (w 0x126a419c3df0896 0x2842e648358346 0x20e62da8748906f 0x3c241dc2b30555)) (q (w 0x208241ec049018a 0x16407848218196 0x2106063829c907f 0x210e040812f0225) (w 0xb6419481f50c81 0xe5c00e834e908b 0x211e05c811b07e2 0x74a424c09f01e5))) (q (q (w 0x17dc02480f10056 0x1914310484b8c26 0xe1c426c24109e2 0x1a4c278484f840e) (w 0x13c0e948518bb2 0x2146103885090a7 0x172612085c90c3d 0x13c242ac0110905)) (q (w 0xacc1454857840e 0x73414f485984d6 0x216e2fb863501e2 0x120c42ec01101e5) (w 0x32c2e18179009e 0x36c003485f8182 0x87414c40db81c6 0x87c14d40e3843e)))) (q (q (q (w 0x218e0ad833a90c3 0x2fc06281790b89 0x197402c80f103a6 0x20c641880ac90cb) (w 0x126a414c8290e01 0x20a4396402d805a 0x8743fe48298e3e 0x32c42d42238446)) (q (w 0x172431082670b86 0x1a1c35b48678482 0x11cc2c2847f10d3 0xa42435c55f0ad6) (w 0x21aa436c2b30616 0xde43fe88570396 0x1ad411184590a1a 0x15ac2af85850d5e))) (q (q (w 0xea41d7849690df 0x18dc31e886f10e3 0x904310861f0c8a 0x161435786b50446) (w 0x18de2af856b08e6 0x17140bc83470901 0x150c22c86730c62 0x209c14c829b0196)) (q (w 0x1894120821f043a 0x1aec31a84590cea 0x217a1a3c6b10d0a 0x99c322885b10ae) (w 0x17dc12085c90c42 0xd741b9462586f2 0x5e42e7864d06bb 0x1640e94631839e)))))) (q (q (q (q (q (w 0xa64065863110bf 0x18d410f821d104e 0x1ae432a86bb0c26 0x18942af856f0b0a) (w 0x1a1435d8637068e 0x157c2b785850d62 0x170c0278372868f 0x99c42d80cb0182)) (q (w 0x99e12085c90c42 0x1ae432a81cf06e5 0xea4133821d10be 0x1ae43098655068e) (w 0x20a42b785850d76 0x16407942678abe 0x2172312c831068f 0x4343124631809e))) (q (q (w 0x10663188419021b 0x17e420c80fb0219 0x216c06086310b8a 0x1a1423f84830a86) (w 0x1ac42fb85fd1096 0x20a42b785850d76 0x81c10282010406 0x157c13a826703e2)) (q (w 0x3c404685ce81f7 0x4360e7817901e6 0x816187830d0de5 0x15e2133c30f10b1) (w 0x7c0ca821307d6 0x1d2c18782670512 0x9d438f826b0566 0x20fa20cc1c90e5a)))) (q (q (q (w 0x17e635d85798bee 0x15bc06385fd8b0a 0x11ac2af80fb0832 0x20e42dc85ab08d2) (w 0xb6015802c81f7 0x172c007806d00fd 0x18de33886750b86 0x1a8c326886f06b9)) (q (w 0x19542e285cf0d2e 0x1aec2f386370d72 0x8e42af856f0b0a 0x1b42f2869c86bb) (w 0x3c241807f09e2 0xde41ae81790022 0x8e411d863708b2 0x1ac434286bb0bce))) (q (q (w 0x3e2af856f0b0a 0x30400783a906e5 0x195407880f30196 0x161435d86b90bee) (w 0x14c2af88290ade 0x1b62fb86ba801f 0x31c11dc58501e2 0x3c20c835d8ade)) (q (w 0x11ac23480fb00a6 0x16ac2dc855f1072 0x3ee41986f4801f 0x4ec39682050675) (w 0x11fa1d4c2350296 0x38c0e78543109e 0x17dc31a80f110b6 0xe1e1c3885681c7))))) (q (q (q (q (w 0x1c0220cc5ab0e95 0xc3c22cc6d310c6 0x8d4396846b8e96 0x11f22f2c5b90b56) (w 0xf242f2463788e6 0x1ae433e83a908da 0x157c414856f0b0a 0x217a2f2c5ab0b72)) (q (w 0x804435864d835e 0x170c31186050482 0x2152338c84f0b8a 0x1854432467582f2) (w 0x11fc241853d070a 0x4840e781cd074e 0x24404780bf01e2 0xd1c33a883d0ce2))) (q (q (w 0x214a048c55f109e 0x1a4c34e85bf021a 0x1cac3cc828e8a7b 0x1c7c30ac26b10da) (w 0x3a40e981710ce3 0x8840928347013e 0x24410d821f043a 0x1804342867d08da)) (q (w 0x1abc35c85f70c26 0x157c2c286bb0d62 0x2fc2e14091828a 0x5e4413c0f101d3) (w 0x215c1c58481039e 0x81c12086210c8a 0x17dc41e86790d0a 0x3a431048538d02)))) (q (q (q (w 0x73c0bc824101e2 0x1a14429847f0402 0x1a042fb883d0cf2 0x3cc04f867081d3) (w 0xe2c2408171039e 0x1a1434085f710ae 0x212430a46718cf2 0x11fc0b881cf1093)) (q (w 0x49405f853d0ce2 0x86c10f821d0442 0x1a14300861301d2 0x1a042fb883d0cf2) (w 0x19c641e882681d3 0xf0c193806b0249 0x1aa049c09301ee 0x24c04781210786))) (q (q (w 0x24e0a285c3017e 0x3de159830f0f85 0x17242ec80f90835 0xc207cc2410c3e) (w 0x31407c83a1074e 0x17bc2fb85ff0126 0x18642ef86710be2 0xe1412086210c3e)) (q (w 0x8040e781cb02f2 0x514427847f08fa 0x24e41e810c8063 0x3e605f80c50b89) (w 0x24c2f785ff024a 0x24e34b869d02f2 0x18c42df80bf107d 0x13c2e2410d907a)))))))) (q (q (q (q (q (q (q (w 0x4940e980bf018a 0x17bc2f985ff0b82 0x1a5c0498481021a 0x1d2a049c3870d26) (w 0xc5c419410d81ee 0x43c086872b0dd2 0x177431c806105f6 0x31430a85c5013e)) (q (w 0x17ec2ff8125017e 0xe1442485f10bde 0x11f40b881cf02f2 0x874110809308fe) (w 0x86c0f981ef043e 0x3a423682750062 0x18841204031828a 0x5e442486710436))) (q (q (w 0x1860b88201039e 0xc9c09283a700d5 0x1784311824103e2 0x7c419340938c7e) (w 0x172c30f86410482 0x4841d3806b0bbe 0x24c2e2808f0246 0x20f407880ed009e)) (q (w 0x1734303864c80d7 0xacc396408f817e 0x13c0e9819b055a 0x9ac03580bd011e) (w 0x217a035c83d0e3e 0x1c7c030806b043a 0x1a2c2fb86130c02 0x514074846d0062)))) (q (q (q (w 0x14dc29c856b0e3e 0x2442b4853b0a6a 0x43439640318abe 0x1ae2e6860680c3) (w 0x12040e98631035e 0x15ac38f806102e2 0x3c42c280bf0a6e 0x184c34286b3107a)) (q (w 0x1a0433c867b0bee 0x1904193408f8abe 0x49409082db03ea 0x23c1e4846c8123) (w 0xc411c8053028a 0x23e15983368063 0x3c4236805301c5 0x1ae42fb86850cfa))) (q (q (w 0x31c2c286bb0d62 0x17940a280310ade 0x20e42dc85ab001e 0xe34241400f8abe) (w 0x81c42640318712 0x18c4412885a8127 0x214423f84830a86 0x38e2fb884b0062)) (q (w 0x3a614785530b45 0x187434e410d861e 0x10ac056410f90ae 0x186030871e815b) (w 0x48610f82210249 0x2b41be842d1061 0x32c2e780010bda 0x17dc07880f30182))))) (q (q (q (q (w 0x2b62b785850d76 0x27c396810d0e95 0x161435d85f701e6 0x5c40e780610ade) (w 0x74a030c4290abe 0x180c0298069035e 0x48434980910126 0x11fc414820710ae)) (q (w 0xc42c285370ad6 0x1a142ff85c10d72 0x17c42f785f30bea 0x1cb2034c83f0abe) (w 0x2f413585811076 0x119c030871f00d2 0xb7431d82fc80d3 0x81c42b810f0d3a))) (q (q (w 0x19d405284150826 0xc435980ad01c6 0xa5c10e85f701e6 0x15e430981d3052a) (w 0x161435d86b10d0a 0x11aa048c55f0ade 0xdcc08583ad00fe 0x8d413a86250786)) (q (w 0x31c060884b0bce 0x1fe2fb80f30af2 0x29442b866d0861 0x2441bd807f0cea) (w 0x19542fb827501e6 0x1a1439680310d72 0x157c2c286bb0d62 0x7c4433407f8ade)))) (q (q (q (w 0x150c14d821f0652 0x14f4320885708fe 0x13c02981cd0002 0x15e406080c700fe) (w 0x184c42586850062 0x1aec35886350bee 0x184034856f0b0a 0x20e4007855f0752)) (q (w 0x3e1ef83f08003 0x1ffa018c47108fd 0x16e400040618ad6 0x1a602c83728003) (w 0xdca03fc26b1075 0x8400340918786 0x2b61e483748127 0xac2000c5ab0001))) (q (q (w 0x439f40c1837a 0x32e2e081d48003 0x1cac374831b1065 0x42e30781d681c7) (w 0x27c0b8810f81e6 0x120429b85848243 0x18342e086850d6e 0x554083412383ae)) (q (w 0x48e2af8122824b 0x1cb2071c5ab01c5 0x5c424141798b72 0x5c4074874a8397) (w 0x27c00783410246 0x20b438f412381e6 0x75c2c281710ade 0x17cc2fa85c10d72)))))) (q (q (q (q (q (w 0x1d2a091c55f0246 0x1642d58123061e 0x38a091c00102f2 0x211a071c14b02a2) (w 0x81407d86f307be 0x52c09d80e30b56 0x96c3a340e38246 0x31c14f41238da6)) (q (w 0x73e12d8336839b 0x1d1421b835f0705 0x117c1c141ef8806 0xe640f7841d0e02) (w 0x15342a985590b42 0x68c3a5830f051e 0x75405e809f02e2 0x184c07880f303ae))) (q (q (w 0x15bc2c286bb0bee 0x7be02c855f1052 0x1d2c07b812104cd 0x4841ae871e8243) (w 0x16ac02c817903de 0x38c2af80010b72 0x161434786b68003 0x40a8872c81c7)) (q (w 0x81407d874a8243 0x484000814b0b56 0x1b2422586d08003 0x6000873e81f7) (w 0x600084c90e7d 0x48628881bd094d 0x63a480010e61 0xdd20f7c5731045)))) (q (q (q (w 0x21620f8c5f30ca6 0x74a0f9c30d0172 0x1d6414c41f58346 0x81612d88628403) (w 0x12e441183ab0935 0x81e0d1857308e6 0x7f2110c42908d9 0x163c25584a5045e)) (q (w 0x169c2d184fb0a9e 0x9062c785a08473 0x3ca000c4070001 0x144425642958f8e) (w 0xa6630781d2852f 0x182a14dc6350d21 0x1f243a342db8b8e 0xbee0ad873685bb))) (q (q (w 0x94e129824903f9 0x70a17ec5731069 0x70e25584a5045e 0x21218bc7c10515) (w 0x1ed2125c24b00e6 0x66c14c43278bee 0x600087308533 0xa3a194c5af0e5d)) (q (w 0xa3a1aec8130ab2 0x154056437b87de 0xd0c276847c815b 0xc9414e43878ac6) (w 0xe541a74389818e 0xe66324869a871b 0x173441081a9053d 0x125a1d3c61b0c2e))))) (q (q (q (q (w 0x14321d2c3a50742 0x15cc1d343a98d42 0xeae38284a6874f 0x12241f843ad894a) (w 0x21c00a806687df 0x2f41534015810a 0xec03d40678336 0x1ee279859e8077)) (q (w 0xce418182530679 0x1c24262870c8827 0x14241aa8496882b 0x106e25f870a86ab) (w 0x107601084870329 0x10b614687d50329 0x1d32218c3e107e1 0x15dc2c5445f8f56))) (q (q (w 0x129402184a688cf 0x11ae23a848c8087 0x122a241c4e10b15 0x1f72262c4d708ea) (w 0x13b6135857b100a 0xfda284c3c10a51 0xfc0e2453586ae 0x14f60cd82a68a73)) (q (w 0x158e18082510f65 0x15dc26b84750085 0x15dc26b858a8af3 0x148629083368b8f) (w 0x172e06180cd0b9d 0xdf632e837d0d7e 0x17761fb8699092d 0x177e27987670905)))) (q (q (q (w 0x167a128c251067d 0x1a6424d45e18aa6 0x158e2b188148bcb 0x202128c15b04a1) (w 0x1ad439345e78036 0x4c408a45ed8cc2 0x33c1fd41158256 0x4c616187708257)) (q (w 0x24a2fdc5d50d5d 0x24e148828b04de 0x3b22ffc0a701d9 0x24c1f8460182a2) (w 0x180e1ea846e8127 0x183e2c288690901 0x168a30ac3150b4d 0xb0c1484619862a))) (q (q (w 0xfbc3ec461d830e 0x59c19d461f887a 0x188e2eb868a8c43 0x18963aa875b01d9) (w 0x2102318c2c70515 0x194c1b8463984c2 0x18fe0b3846e8c77 0x3c2320c4f30919)) (q (w 0x159413d464980aa 0x134c2c2464d84c2 0x56416288108cdb 0x19d6130827a8ce3) (w 0x14b233cc43f08dd 0x13242c2467b84ae 0x90627982408d1f 0x140a347c56f0d1d))))))) (q (q (q (q (q (q (w 0xb1c2c54503842e 0x14b41da85248d27 0x1a7628985248d2f 0x1432359c5810561) (w 0x66c24d46b7844e 0xab60dc82ac8da3 0x642374c0b304cd 0xfb424746f38422)) (q (w 0x1c263b0829e8e0b 0x1161b1806f0089 0x1be0c3826d0511 0x1492386c2430edd) (w 0x169c18e8511048a 0x6d412281ea8e4f 0x1cde2bf82a88e5f 0x129c254857d06c9))) (q (q (w 0x1d9e01081908eb3 0x12343b7c48b041e 0x14cc2cf854f0ee3 0x89c0d547ab89e6) (w 0xd520d5c4970936 0x2c42e843558976 0x15842c245d187c6 0x17fe09e85fe8f6b)) (q (w 0x1612335c66b04f5 0xfda3e0c0ed00da 0x1a661ab88010d32 0x1f5602c83570fc5) (w 0x3ca361c0bb0d85 0x9ac36147dd80da 0x14c07946c3856a 0x17ee2fd829e8fff)))) (q (q (q (w 0x1104411c5010b41 0x20960c587de8883 0x112413c53107f1 0x139c2c5404580b6) (w 0x20a60b5833c80b7 0x1d6214bc1b5052d 0x1ba3acc4a90762 0x3ca037c2c305fe)) (q (w 0x15bc2c242ff828e 0x129c1dd8364905b 0x1e0c24048318d3e 0x20d609d833a9067) (w 0x14023cac2e90f29 0x131241cc39d0432 0x15441f8483b87d2 0x14b41da8518907b))) (q (q (w 0xf4429645198a4a 0xc543c7484989f2 0x13b615c84ec8f1f 0x10a030c4b500c1) (w 0x157c34740438aee 0x11606f80448d1f 0xa5a397c4dd0e5d 0x15d433f429789ba)) (q (w 0x197e2b3865e8cff 0x2032095c5750255 0x15c42f6480d8566 0x196e2b3865a8bdb) (w 0x1c9a384c5750e11 0x1524256472789ba 0x12e40f744a98952 0x12b627087aa83df))))) (q (q (q (q (w 0x11cc0bb85670901 0xbb417b85c88f57 0x20de05288369097 0x169c074855107dd) (w 0x2e418d844b0b46 0xfc4010838c87df 0x1e2407485a70aa2 0x1e2622580b90636)) (q (w 0x46a20dc4d30835 0x1af43da48399072 0xb435646bd8ac2 0x9e410f82d9011a) (w 0x1e7c14f81d104fa 0x98431a86130bae 0x9e210fc1a30ae6 0x175c10f81d10406))) (q (q (w 0x87e0d182610c26 0x88c11482db03a1 0x7bc0d185730972 0xb404685cc8447) (w 0x9f4240829f0022 0x182c3c686850baa 0x11cc13085670c1a 0x68c25c81770ae6)) (q (w 0x87c005827c8023 0x1202016c2610bae 0x159c016868b06d2 0x68c25c849b03a6) (w 0x9f2016c4730ae6 0xb042c5408d82fa 0x143c021421f8af6 0xb6e1ca85a685b3)))) (q (q (q (w 0xe5622384370705 0x144428787990472 0x1984384460b8952 0x1d6c09546ad8baa) (w 0xf7406183fa8e13 0x87a3adc57106ae 0x188c240484d89ce 0x125a311c56704fa)) (q (w 0x214e239884f86ae 0x1d1a42ac0cf01dd 0xc642d345a98b52 0x1324388431989f6) (w 0x216e2da874690b3 0x21762b8835707f5 0x15d4400829b053d 0x344134829e90bf))) (q (q (w 0x218e05e869884d3 0x219638084550e61 0x1cf2433c56f0e3d 0xa9a263c4cd098e) (w 0x11ba39ec1b101ea 0xa9a434c3d10886 0x1a1432d486b8576 0x21be2aa83f090db)) (q (w 0x21ce064814301e1 0x1b7243ac3c10a59 0x181c0d646dd881e 0xe2c27841ad8b9a) (w 0x87c38f44f188fe 0x181e2bb8744843f 0xcea383c7070e71 0xe4c16d487782c6)))))) (q (q (q (q (q (w 0xe4e0bb827c85b7 0x5e0f5801703c9 0x1af443cc56b0e89 0x86410b811a90f7) (w 0x26e04d810490fb 0x41610b820d0675 0x8360fb81fb063d 0x15f40dd83630955)) (q (w 0x114c228865c842f 0xaac0d887a48cbb 0x1e96160857b054e 0xa72156c57f0559) (w 0xa761308575019e 0x75243fc17703ad 0x1e7a0eac5851056 0x14e4155479f8346))) (q (q (w 0x1ad440045398552 0x20ae0d1868f0d5e 0x220631685f50bfd 0x9da441c05903ad) (w 0x33c3564885814e 0xa7c2a2812a910f 0x12343b3848a9113 0x34606883f89117)) (q (w 0xade13582b70f61 0x20723d8c26b0551 0x117a446c26304ca 0x3543e9445f86ae) (w 0x34c2e947d386b6 0x22462a68288911f 0x117e33086b508bd 0x9da449c06b0355)))) (q (q (q (w 0x159c13c489582e2 0x28c1d3489782ee 0x172413182789133 0x35c04e484b9096) (w 0xdd204ec3e304e6 0x6842e243e380b2 0xaec19e489b8c2e 0xa40138888913b)) (q (w 0x97c43d4027819e 0x111622286149113 0x19fa44fc3d50a51 0x115622a80d30ec2) (w 0x2ae2df85eb0155 0x3ba2dfc1a90fa5 0xfea024c049019a 0x17ae2e585cf06b6))) (q (q (w 0x74c0eb821d035d 0x87601781d2835f 0x1bd233fc30f103d 0x9da3e9c5330636) (w 0xac2450c2ef02f6 0xcec2a3878b0f6e 0xc3c19f47b78b46 0x229615e82aa9147)) (q (w 0x169c07484eb0395 0x72e30281ae81d3 0x5ae162816b1021 0x1c62302c511095d) (w 0x185a38cc6e7062a 0x99c38f4811833a 0xb1414842678e2e 0x99e133874a914f))))) (q (q (q (q (w 0x14cc1748895101d 0x16341c1489589e6 0x876014821c9153 0xfec015802503a5) (w 0x6c3794025843a 0x5cc17a8276843b 0xd6402683708de7 0x12760d1849c809b)) (q (w 0x122a455c54f0915 0x340e948ad89aa 0x3613485cf0026 0x14e2134c4751159) (w 0x554364468d8d1a 0x2272364c6cd02b6 0x141c29546cd84ae 0x22be18686f4915b))) (q (q (w 0xdde1bb837908ad 0x1c321bcc70d0669 0x1c3419e44578606 0x22ce19c83031163) (w 0x110245ac30f0ef5 0x1c343c5806f0b1e 0x228c09882430ea2 0x11cc23f406f861e)) (q (w 0xce418088b08263 0x91412781fc8603 0x110606485fe849f 0x15b4064813d0f81) (w 0x115e22b889c9147 0x9e244ec313066d 0x22720bdc2ef02f6 0x155c34f424d849a)))) (q (q (q (w 0x13ac23f42ef855a 0xde607f8378913b 0x9540324117822e 0x45c08983350736) (w 0x115c19c411786f2 0xc3c355877e866b 0xe6e02381e286f3 0x11ba19ac15f0669)) (q (w 0x13741774457879a 0x1aae27988aa85df 0xcea455c07b09c6 0x90c3d048b184a6) (w 0x37406b8006916f 0x22e60b3830081bb 0x1f7a26fc4df08cd 0x1df408b47df8306))) (q (q (w 0x129a05ac30d016a 0x179409544a78a22 0x13cc271848c8bcb 0x22ee27f81fc8efb) (w 0x178a45ec21b03f9 0x178e145829104da 0x22fe3bf85470b15 0x126628581a70931)) (q (w 0xdca0f8c1f101e1 0x19dc2f8450b8ca6 0x23062d9874a8cef 0x1182461c05506e5) (w 0x152424748c586b2 0x23260cd829e918f 0x18ea465c2251089 0xaec45c463b86ae))))))))) (q (q (q (q (q (q (q (q (w 0x50e0a180ec9173 0x1c722d8c5b10e8d 0x162a466c5710aea 0x4ec19c48cf89ca) (w 0x234e0ac88b291a3 0x1e2a1b2c365095d 0x93c34e48d58486 0x1a5a184c309063a)) (q (w 0x13cc1848241049e 0x129c0fe430989c6 0x15fc158855704e2 0x1dee15d877a8d2f) (w 0xa5e14b831d0471 0xe0a0a1c0c90285 0x1ec184843b089a 0x11360aa83388877))) (q (q (w 0x176a016c6b50059 0x1fca0d0c1a106b2 0x184c01647f38792 0x5dc23f868b0d06) (w 0x53c3df402d88e6 0x1efe0a787fe8d07 0x1b3c37d85630dd9 0x1e060ad87808fff)) (q (w 0x14e2085c10b01dd 0x19ba29cc2a90ee6 0xc3c318466f8de6 0x196a3b9c5530e2e) (w 0x213a32dc2770f2a 0x18a407747958ae2 0x235e1898198909f 0x1234189830f0ecd)))) (q (q (q (w 0xc3c3f448d98916 0x2376107819091b7 0x105246fc03f0955 0x1c340f544158fee) (w 0x216642c873e8fef 0x133e38884cf0e8d 0x132429284f30e7d 0x94c40387110a22)) (q (w 0xcd2470c3030962 0x235419d43358576 0x238e15d833691ab 0x94a472c62904ed) (w 0x13e429648e78482 0xb662a782d891d3 0x10c475c51103f9 0x23b627d854f0b1e))) (q (q (w 0x7f2477c50f0705 0x4842d388f189f6 0x23ce2d1854f0b1e 0xe0a47ac22b0a49) (w 0x12e409848f789f2 0x23d611788f48263 0x151c2a487710fd1 0x12323b8c4e109e6)) (q (w 0x11aa445c88b0416 0x1c5413c446b89aa 0x22ea47cc2e909d6 0xc742d185a70b1e) (w 0x5ce0b982789177 0x682060c57f0181 0x8c41b240d581aa 0x1eaa0d0c07900ee))))) (q (q (q (q (w 0x158441643658972 0x20b616188b48f57 0x19d245ac2c7117d 0x15fc09046758ac2) (w 0x2362b3808c8243 0x19b2429c57110a5 0x15cc3cf48bf8ac2 0x23ee2b683f48f3f)) (q (w 0x5ea24ec5730939 0xaec19c417b8ace 0x1be161806e91fb 0xc023d7c1670f5d) (w 0x15cc24c43018576 0x15ce16588d28933 0x23b2459c2bb1165 0x15c422f48d389b6))) (q (q (w 0x16fe2ba85be88bf 0x68205ac2c30169 0x15c42ee41a1845a 0x9e2ba8026845b) (w 0xb22eec0a71145 0x15c42f5402d8972 0x45e0aa81168bd7 0xe3214bc4dd052d)) (q (w 0xfc424480930006 0xa2c2a985a50ab2 0xc6c05c82910896 0xc6e1f787888127) (w 0x2d21f7c4b710a5 0x159c01640b582aa 0x169602c8854805b 0x87a3c4c4850b4d)))) (q (q (q (w 0x163c478421f89ce 0xc74429c5a30b4e 0x1df60c3877c863b 0x53442ac05501e5) (w 0x151c2a982b09147 0x23c61a3870e91db 0x17ba14dc29b0935 0x5d413e43b98772)) (q (w 0x240615e841291ff 0x15d42f285430bb5 0x14541d645e5819e 0x151c25343ad8706) (w 0x11d43b7846a9207 0x1cfc25a87448edf 0x1e6441781fc920b 0x241e2a785a2905f))) (q (q (w 0x50e0a180c90eb9 0x196a3aec40b0e91 0x196e0bb878d0d0a 0x228413b817d0cd5) (w 0x1e34436466b8ace 0x13cc41d84ac90db 0x13cc3b785329077 0xd1403548a189aa)) (q (w 0x3bc40b81af0186 0x17c430686510092 0x102c390406b80b2 0x1c862258614835f) (w 0x14aa40bc1630679 0x91c3c549098a22 0x92419d478b8676 0x21b2485c315063a)))))) (q (q (q (q (q (w 0x1d409b490d8992 0xecc043490f88ba 0x124203ac075026e 0x662043c4fd0696) (w 0x4de0f280170426 0x20c2488c8d30b45 0x17ca418c1b90afe 0xb3426f450b8a16)) (q (w 0x9641ea89089227 0xd143c34909863a 0xe4a046c17d011a 0x594301417d8ace) (w 0xe4e1a5838282cb 0x2312301c1bd0639 0x1e1e1ba83730686 0x1d4a0e5c5c30395))) (q (q (w 0xc5408d887d0f16 0x59c22285a3107a 0x1e9a222c44b062a 0x1d4e225858d07c2) (w 0xec41a780030541 0x13e4279852b10de 0x1852150c245094e 0x6d415044a79222)) (q (w 0x136c2bb8727052e 0xa86225831d0a22 0x129e2258315094d 0x2422139c273000d) (w 0x15438886d309ba 0xf74068472780b2 0x1e9e04f878281a3 0x22c2334c65b0cd2)))) (q (q (q (w 0x1cb243ec5a30b1e 0x1d22167c6e1059e 0x1f5c3d548b190b6 0x231617a88448faf) (w 0x1ad413d829d0932 0x17c42f7878d0baa 0x29c067826101da 0x126623984b30ace)) (q (w 0x3b2259c1a30d59 0x33c13081a30772 0xa7c17a88ca8773 0x1e342ea8675053a) (w 0x98407685f10bde 0x232e053856d019e 0x50c2f8878d0ec9 0x19d20a1c0a70882))) (q (q (w 0x17ec3da47658c52 0x130613084c10346 0x10a42ce850908d9 0x95c16583368a13) (w 0x1984413827a8b3b 0x3b42f885ef0f1a 0x984067814b014e 0x1d84298827a8bf7)) (q (w 0x17bc3c6866107f2 0x1d32413c0ed0be2 0x1e34330866f0a62 0x16407985f10bde) (w 0x2402484c14b014e 0x13543b7491182b2 0x10ac3c3476f89e6 0xdcc236834506a6))))) (q (q (q (q (w 0x132c02b83c90fe6 0x112c0aa887c8857 0x5660ac833a8fe7 0x32448ac0a7104d) (w 0x16762ce86e0922f 0x12fc38085610bba 0x12ce06984b29233 0xb2c29284f3026d)) (q (w 0x1ef248dc4dd0f8a 0x10dc223846d11de 0x151c11c47bd8852 0x1d541a887bd0b46) (w 0x17bc2fb86610d02 0x95c2ce813f0882 0x6d4481423989ba 0x112c18e85a3120e))) (q (q (w 0x8e626e82390dea 0x11fc1b3854111f5 0x13ac39f81770cbe 0x15843de852909aa) (w 0xf04223843711de 0x48a1b3c42908da 0x10a423683670792 0x4fc37a43678a36)) (q (w 0x5a1b3c44b06ce 0x35c3e080070962 0x190c0d88793017a 0x52c465871f0576) (w 0xc5440386f5014e 0x11fe08e85610656 0x52c46588e30e3d 0x1b8423f87f30dea)))) (q (q (q (w 0x474195857304ae 0x29c066866e88ff 0x167644b873e8ae7 0x175c05385730f81) (w 0x190e2b085850d76 0x29c3df82050da5 0x232e0bc87488f7b 0xee6053814b0771)) (q (w 0xaf407a853d08bd 0x12cc38f841b1202 0x21943a287110e02 0x58c3c540f587e6) (w 0x1bd4369844b062a 0x1b8406484410d06 0x1aec35785f701ea 0x1584388841b0b0a))) (q (q (w 0x34c3eb40f58e02 0x1c7c39e88b2857b 0xd5c48c8807057a 0xb2c0b086f5097e) (w 0x95c38083f310ca 0x11941f980f50822 0x1aa207ac7451016 0x114c1b7850d001a)) (q (w 0x16fc22f822908d2 0xd5c0d1849d0f3e 0x198428d89110e3e 0x52c321400d8d6a) (w 0xc5440386f50436 0x1ef437a416185d2 0x3437081610fe6 0x18d42fb86130caa))))))) (q (q (q (q (q (q (w 0x161435d86af0d72 0x3d423f87110836 0x1584458880b0e8a 0x2f42a588a4801b) (w 0x9843b086690e3e 0x4fc44b850904be 0x1bd4129873f0a22 0xc54181876f100e)) (q (w 0xfcc432827505d2 0xd9a07ac7110e02 0x1c4438083f310ca 0x21b43d3865e8453) (w 0x168c275873f0aa2 0x3d411485a70a66 0x175c34286610cfa 0x1aec35886af0d72))) (q (q (w 0x3d638884d3117e 0x58638888e102c1 0x11941f980f50821 0x3d600688b11016) (w 0x4fc48d89170dc1 0xc0c40386f50a22 0x8e417483150626 0x219438080f504ae)) (q (w 0x22c4405827507e6 0x1dbc2ce40f5801a 0x1cfa114c27505d2 0x48c473805710fe) (w 0x175c1148159046a 0x22fc13086bb0c26 0x146c488871f09a6 0x1b43de41598e22)))) (q (q (q (w 0x1fcc26986f50b0a 0x1c440ac86e102c2 0x158400680f508fe 0x20ca006c8b11016) (w 0x17c2036c3d90a82 0x343a440f58cb6 0x27c3e0400d9196 0x95c161833682b3)) (q (w 0x20bc2a3860482c3 0xc3c3bf8319120e 0x223c0b087108453 0x5a419d4239861e) (w 0x3c409186d30dc2 0x10a4236836b0856 0x3440cd83510452 0x1ab432a867d07ee))) (q (q (w 0x1abc35c85f70cc2 0xc3c2b6868f0d76 0x34638b831b0dea 0x904292882511d5) (w 0x13cc23a84d511ce 0x20b438880d10e7e 0xc3c06982390e8a 0x1c5c18d86f5027e)) (q (w 0x1ba40e7816e81a3 0x34438f82b3101a 0x2194380831b061e 0x11941f987171162) (w 0x34646585b5001a 0xc3c0b0882b0e21 0x17dc341413f8e2e 0x1b841b980cf0cae))))) (q (q (q (q (w 0x1b4c16283c900ae 0x124202bc205066e 0x15c388416986f6 0x239c1ab854f0efa) (w 0x12fc09f873f0fd2 0x20fa02bc717061e 0x19c437080cf0296 0x1c4434786bb0bee)) (q (w 0x10dc22388ee827f 0x135429988e70a4a 0x1d1409f873f09e6 0xc6c37a830f00ae) (w 0x65202bc717105a 0x23c05d875111ce 0x1c7c13382b301ee 0x22c4187882d00ae))) (q (q (w 0x34400685950e2e 0x198422a400d9196 0x17bc41f40578baa 0x360068748811f) (w 0xe32068c627112d 0x17ec36b413f800a 0x17ec36a416f8dca 0x17ec36d41cf8dc6)) (q (w 0x34c2e982298dde 0x2452069c16f039e 0x1b6437380c9028a 0x34e46680d30dee) (w 0xf920e7c40f0019 0x8e641380ed0a76 0xaf62f786610ea9 0x33c37686ad01a1)))) (q (q (q (w 0x9840b785fb0346 0x5be29085a081a3 0xc5411480d10dc1 0x3461f9886505d2) (w 0x1c44114c02d0e7d 0x3442d084eb0c0e 0x3462bb85690a8e 0xba438c80a70471)) (q (w 0x4c43e385fe8473 0x168422584eb0dce 0x159c0bb82390b46 0x1c7438180c9028a) (w 0x34437b86d90e36 0xcac2a3857b0aee 0x1bd2068c3f310ca 0x5f211cc5750772))) (q (q (w 0x29c2ff82c58c52 0x33c13086f50607 0x52c16280f086cf 0x1b8c1b5c059014e) (w 0x1cfc067826106ce 0x1d121b3c7110dc2 0x185427587110452 0x8a61b3844b094e)) (q (w 0xaa4155819b10c5 0xc0c330876086cf 0xc0e22080c90bde 0xfcc43286f50e02) (w 0xdec3ea86fa86f7 0x1daa1bdc7110dc2 0x1b6436d83b9857e 0x1bdc18186e687b3)))))) (q (q (q (q (q (w 0x1bf418186ee87cb 0xc0e1f282bf0ed6 0xc0c38d83b90e75 0x2194388837b07b2) (w 0x14e2181c22907e6 0xee6381837b857e 0x1bda1ecc37b0db1 0xf641bd871d0faa)) (q (w 0xc542d185530772 0x8a4181844b094e 0x153c3f440d181a2 0xfa4069848b05d2) (w 0x120c22582bf1076 0x12b427984e10ee2 0x103c1f9886501a2 0x1a1c275803081a3))) (q (q (w 0x144431585250086 0xba4403833104f2 0xc626d876b0ace 0x34e39d836b0ddd) (w 0x10c34184710ced 0xe54102850f01f6 0x165427588d30b46 0xe52021c4cb09b6)) (q (w 0x10c2d385a105b2 0x5dc1b584cb0062 0x34c39f84db0ace 0x1c4437080cf0472) (w 0x554485403184c2 0xc601880438896 0xd5c069c50b01e5 0x1c2c25880550792)))) (q (q (q (w 0x1e043b5858b0d96 0x29c0a5857b057e 0x3ee37287030dae 0xd1a102c57b0e3d) (w 0xba413b862d0bea 0x14e2114c14b014e 0xafc2c5816f0aa6 0x5dc24a82290e3e)) (q (w 0x5be07d82050dea 0xf243df83570a15 0x162c36780590962 0x29c2bd82bf0f02) (w 0x1b840b786ed0e36 0x1d1207dc03101f6 0x3ec38f82bf0ed6 0xe0a018c0430062))) (q (q (w 0xcc42968525076a 0xfa4245854f0fd2 0x1dc42418437088e 0x3ee25684f309c2) (w 0x3ec207803101a1 0x225a018c00d0e2e 0x18d42eb879f065a 0x215c3d140d184c2)) (q (w 0x1a8435386450022 0x81c111838b0a1a 0x1a2c348836503de 0x68c130872d01a2) (w 0x4601684b902ee 0x4439f87710905 0xa4c168876b0e8a 0x1c4428d800d0b2a))))) (q (q (q (q (w 0x1b82008c1cf0062 0x43a016c7010faa 0xbc40538909046e 0xff406684b902ee) (w 0x33602c815106ae 0x97c2f088f90b45 0x3462b382b111da 0x3ee40080fd0699)) (q (w 0x2f437a844b01a1 0x11cc0bb83fd019a 0x66c1ab81510972 0x2142066c05901f6) (w 0x75c1b281310686 0x195c32886130d0a 0x11a4229845100d2 0x1b841ab8059019a))) (q (q (w 0x159c28d85950e5a 0x342bd84b902ee 0x29c47280f0819b 0x1b8437a815100b2) (w 0x71415880bd0e5a 0x83410781910006 0x155c0b887e905d2 0xfa424584930a9e)) (q (w 0x12b427984e10896 0x1c4424a80cd0e7e 0x34008871f0af6 0x3ca001c031039e) (w 0xbc405380cd91ca 0x19a42f880f081a3 0x1a5c1748555017a 0x180c47981f70242)))) (q (q (q (w 0x34437a844b063a 0x1b840a884cb00b2 0x20ec39f81770e5a 0x15ec001874509b6) (w 0x340e780110e3e 0xe38b80310e22 0x79400b88d70b41 0x33c42f4011826e)) (q (w 0xc638f86e104c2 0xc207ec44b0c31 0x1cfc0cd840f109a 0x151c27382570022) (w 0x122a008c2cd00b6 0x4c627985df07d2 0x4c448980110e89 0xb34273805b0a92))) (q (q (w 0xc8c44c40118e2e 0x175c14e860102f6 0x199c02886350bee 0x54413083f707fa) (w 0x180209bc357019e 0xbc4053866b0c52 0x5ee210837282df 0x6640a980730bcd)) (q (w 0x11c02a81e70da6 0xc740fb824502f6 0x21940b786f50896 0x6a40d3813708d2) (w 0xc425b83570336 0x54439f84e707e6 0x103c37080cf0e5a 0xc42680110e3e)))))))) (q (q (q (q (q (q (q (w 0xef43004031801a 0x4de13082f1014e 0xf4c1da88a90875 0x29c292852d0dea) (w 0x17dc369860104b2 0xfdc1fe866700aa 0x54e067815109e6 0x18040b7c5310e11)) (q (w 0x69e06780a7026e 0xc243a983931155 0x21940d386f50896 0xfcc1ab8153089e) (w 0xe4a0a9c72d0dc2 0x69e03d88ab0b1a 0x1c7c27381530061 0xc207884d0022))) (q (q (w 0xe40f34031801a 0x9140da80070332 0xa5c05b80af03ee 0x1bd422582a1063a) (w 0x139c39f8567026e 0x1cb42bb884d0e3e 0x1ea01cc40f0dc2 0x143c1f483930b1a)) (q (w 0x2be2798579098a 0x1c7c37080cf0071 0x1d14057840f109a 0x3400180110062) (w 0x150414d40038e2e 0x1b82008c5db053e 0xe60068031881e 0x12f40d183570021)))) (q (q (q (w 0x4de06782610aea 0x7c207ac0f50b49 0x20e41f8813b0682 0x3f42a880f5013e) (w 0x1bd422583150e42 0x33c130873f06d6 0x1d1c1e3805909a2 0x175446484aa81eb)) (q (w 0x16940bd85ef06a2 0x9842ba80a70296 0xeb20a9c059019e 0x22ec07e84fd0b1a) (w 0x54c37a844b0e42 0xf1c07a847509ae 0x4dc3a2860709a2 0x1c1c3968747001a))) (q (q (w 0x21b207ac4650006 0x52c035810f0a3a 0x1ae0bb8059014e 0x170406485f30d05) (w 0x1c04369823f03ae 0xc5419c815502c6 0x5dc24a806b0dea 0x12c43a3873f09d2)) (q (w 0x1cb415f80590b16 0x15ec23280030e0e 0x1c4400680f50e3e 0x19c391406b8072) (w 0x195c0a7861302f6 0x1e043e486d3047e 0x135c3a2802d06ae 0x12c402c83c700d6))))) (q (q (q (q (w 0x1c7c2bd82bf0b16 0x1c4401c80e701ea 0x1c1c00687470e5a 0x126201cc4650006) (w 0x29c0a580ed057a 0x154369406b819e 0xce438081630fc6 0x1ac37a8315089a)) (q (w 0x1b4a035c72d06ae 0x15407ac1eb04aa 0x1bd40a5817b008e 0x1394467854701fa) (w 0x1ac008873f0336 0x1b842b88261019e 0xd5c1e384bb081e 0x1cb44898745059a))) (q (q (w 0x1e0443283f680d7 0x1542f786d30cc2 0x4de1f9817b01da 0xb3405e824d0f49) (w 0x95440b41538e3e 0x15405386d30dea 0x4ec0a9817b026e 0x1b84035871f1166)) (q (w 0xd5c1e384bb081e 0x1cb44898745059a 0x1194383800d0e8e 0xe00187170072) (w 0x174c01cc46902f5 0x1ae067835700b2 0x8042f9832f0195 0x151400840cb81e2)))) (q (q (q (w 0x130c03540118bca 0xc18d86f50296 0xd4401c83f6826f 0x17bc0cd86610c16) (w 0x16426580f10196 0x2bc349873f0e5a 0x4dc3a2860709b6 0x1bd40a5800d019e)) (q (w 0xff2057c0030636 0x2f415740398072 0xc6c37a814b0072 0x1d141ab84b10572) (w 0x16400182a509b6 0x34057871f0af6 0x2be00680310e22 0x1dcc14888190b41))) (q (q (w 0x9d440f844707d6 0x1e22065c30f058e 0x99c15280f707d6 0x171c3a2806b0e3e) (w 0xb1c18784d10196 0x1c1c3a3814b0e5a 0x2bc37087110dea 0xc6c13a84650b2a)) (q (w 0x1ae0068003081e 0x9640f5819b0021 0xe402380550da6 0x33c1ab814b096e) (w 0x1d1437a86e10e7e 0x152409884e7043e 0x2134207805b119a 0xb2426f831b09ce)))))) (q (q (q (q (q (w 0xe6006806b0006 0x1dfc2c7870d066d 0x208a057c30f0592 0xfac2f1877303ee) (w 0xb2413a80af088e 0xfac45a40af861e 0xc3c057861d09ca 0x4c6383872c8197)) (q (w 0x3403584650196 0x1bd2001c0390006 0x3604f80a7088a 0x177438040398cb6) (w 0x124337406b8dea 0x12635d85f70bae 0x197a065c40d0dc1 0x154427583f10682))) (q (q (w 0x150c44e859e826f 0x10f433488970aa2 0x168a0a9c1770d0a 0x54c17487d9026e) (w 0x1a1421e865b013e 0x54e11a8336826f 0x1aec35885d7026d 0x27c44a41378b0a)) (q (w 0xefc294419987e2 0x73e0018738838b 0x15b438881370e7d 0x1c5c0e788590e26) (w 0x16406541378e92 0x19540cc834106e2 0x161435d86b90bae 0x1c443a2856106ae)))) (q (q (q (w 0x1544450841b0e2e 0x202c3a4843d00f6 0x65209bc1cf026e 0x9ac07b82b3062e) (w 0x4ec43e4195861e 0x1aec2fb805901e2 0x1b842af80cf0b0a 0x1c4439f88590e3e)) (q (w 0x6561878319032a 0x3a20acc13b02b1 0x1dfc2a8830f0f06 0x202c0b5819481d3) (w 0x1d240e78137087a 0x65606581ce82d7 0x1bd40a485f90d1d 0x33c388872d0e7e))) (q (q (w 0x3043a241998636 0x1eec0788357017a 0x10f41f8834100b2 0x1e422e81388183) (w 0x2f4064870111ee 0xf8404d859f107e 0x26e0fd843d0aa2 0x26c060809f068d)) (q (w 0x1aec35c85f70caa 0x524417858504d6 0x1c4442c86f50e3e 0x66439f855f0e5a) (w 0x15b421e83190636 0x5ac09b81cf032a 0x1b6298806c8137 0x195a04dc09b0e91))))) (q (q (q (q (w 0xb5c1b888ed064e 0x1d14060c28d06ae 0x148c11584d5083a 0xe4c1e685130a52) (w 0x103437083f10682 0xd0431d41398aa2 0x11ac40785f30e8a 0x4e404f828701e6)) (q (w 0x20bc0a484d300b2 0x1f4c39687110dc2 0x163427985e10632 0x1ec2068533061e) (w 0x73c09b809b087a 0x107406087428273 0x148c11584b109aa 0xe4c1e685130a52))) (q (q (w 0x1c3c02c83f10682 0x3062a8840d0dbe 0x1d0c1a084b10c75 0x11ac407848d0be6) (w 0x30404f828711e2 0x1b7c417814900b2 0x4e438787290de2 0x153c2c6830f081a)) (q (w 0x13cc03d85330bc2 0x73c21e83190136 0x214a04dc1370636 0x20d43e040c1900e) (w 0x7f209bc56d019e 0x163c3ef824f0d3a 0x4e627184f30a9e 0x5ae12b869d100d)))) (q (q (q (w 0x1bd417480a70d79 0x21ea0cac0fd0b46 0x137405385dd118a 0xe0c3c788490dea) (w 0x18d414e81950b1a 0xcac21e85850d76 0x1034370856d04ae 0x22e4035419984c2)) (q (w 0x86c0cc871f066a 0x1034370843d0182 0x1f642c688f680d7 0x1ac38b830f0efe) (w 0x10f439f855f0d8a 0x157c07183ee80d7 0x12c426e873f0e8a 0xf34289850d0a56))) (q (q (w 0x1b1c31e806b073e 0x146c00185950b7a 0x86c2b682570656 0x1922001c43d0182) (w 0x29c33a406b828e 0xf601e823281c7 0x1d2404d8003039d 0x66602a88728007)) (q (w 0xfdc39383570e89 0x3240f7c8730dea 0x113c22d87010bba 0x1abc33086bb0bee) (w 0x1b4a100c56d0b0a 0x4040b287010332 0x80421382e1063e 0xf842cf85a309f6))))))) (q (q (q (q (q (q (w 0x1c5c396843d0b1a 0x15b42c286bb0bee 0x141c1f787448333 0x806424852909ba) (w 0xf442cf858f049e 0x1ad40cc838309f2 0x1cfc36285850d5e 0x32c389856d087a)) (q (w 0x11cc0d6829e8333 0xfc41a0847d0a86 0x27c05280a1004e 0x18d406787c101e2) (w 0x1ac434286bb0bee 0x15b42c286af0cc2 0xe6c07942058abe 0xd3c1f8809f050e))) (q (q (w 0x1c7c36182b50362 0x167c2d184eb040a 0x7241c0858d07c2 0x1bd4122821b087a) (w 0x161435d85f70636 0x1cfc2af856d0d8a 0x13e41e88200840b 0x1abc35a82050706)) (q (w 0x103437081490b0a 0x1cb436286f50abe 0x91418d856d0e7e 0x66421e8319105e) (w 0x3240a181ee8333 0x50e227845d0e02 0x1bd402a81650da5 0x1aec2fb85dd10e6)))) (q (q (q (w 0x228a0f7c56d0b0a 0x57437a86d3014e 0x115c0f7870102ae 0x1abc2fb86610286) (w 0x1b1438b85850d76 0x1c4c2b6843d0e5a 0x1afa0a1c40d0dc2 0x17a42e585eb082e)) (q (w 0x143435086a90d46 0x1d6c3b483450686 0x1a1433086b508fa 0xd5c2c286b10d5e) (w 0x1b843a2855f08e6 0x13ac25884dd0e7e 0x91428985290a56 0x15b428d882f0436))) (q (q (w 0x103418c83cd073e 0x1d240cc843d0286 0xe001809b039e 0xc03d8139034d) (w 0xe04d81cf087a 0x68c008c0cf0021 0x68c1ab80108137 0x50e45486a48273)) (q (w 0xe6370843d0071 0xacc04f85a50e3d 0xe438b867f01d2 0x1aec35885f70d0a) (w 0x1cfc370855f0b0a 0x15b421e80398e22 0xc0e7840d082a 0x6662db872c81d3))))) (q (q (q (q (w 0x29c2b080490f69 0x201c37a87170436 0x168c07e877f05d2 0x2372024c56d087a) (w 0x21c00f87d9050e 0xe4c1c183f109fa 0x1242a785510b1a 0x103438884cf0dc2)) (q (w 0x10f4001819901d2 0x103401c4087839e 0x10f400184150332 0x1eda01cc1cf0ada) (w 0x3cc077813b017a 0x154430f810c81d3 0x12ba086c43d0b46 0x7be28a81bf06c2))) (q (q (w 0x3ba100c2b30a71 0x1aec2fb85d70ae6 0x86c05385610f6a 0xc3c40386f50e2e) (w 0x8162b682e9062a 0x33c16a88d101e1 0x3407442078526 0x1aec2fb82070e3e)) (q (w 0x154c2b687170f6a 0x10f40248059040a 0x1c7a006c7110dc2 0x1d141ab809b0402) (w 0x2ec058800703de 0x13fc0fe800d021a 0x163c02c82050fb2 0x1242a3854f0aa6)))) (q (q (q (w 0x103438884cf0dc2 0xc04380390332 0x1182006c56d039e 0x21743ad835507b6) (w 0x1af405386f48073 0x4da024c2e9062a 0x1c3402482db093e 0x50c0ca85510b1e)) (q (w 0x10f413085610ada 0x73c006840d0dc2 0x5641bc40878006 0x1c5c2af82c300de) (w 0x33c043806f8e7e 0x1034370856d087a 0x1bd2043c1cf001a 0xcd445c87010882))) (q (q (w 0x1ed435d85f70e3e 0x201400340e98ada 0x1b0c3fd80b11036 0xc3c161877f04d6) (w 0x165438b871f04ce 0x1b8421e808701d2 0xc0e7800d081a 0xe0a043c003098e)) (q (w 0x1242c687d909fa 0x43621e8261032a 0x1dfc0c385530511 0x3a20a1c30f0586) (w 0x1b842b68717021a 0x340438143081a 0x1d1a043c1cf087a 0xc043810d899a)))))) (q (q (w 0x5660b386f4810f 0x4dc28080a7020a 0x1bc13080490fb2 0x157c2b6843d019e) (w 0xad43c2406f8e7e 0x1bc074871f0e2e 0x163c386840d0dc2 0x21c1bf843d0d4a)) (q (w 0x1be0068003039e 0x4dc46a80a702b1 0x654024858f0e1a 0x1c5c2b080e904c2) (w 0x50c20686e10ada 0x73c21e800d00de 0xc0cc8003021a 0x7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,139104864903255),(7,120960709066900),(8,292185285143080856073082814489),(10,515044718053547161499015979150),(11,8560118009301034123397),(18,6937316980619277223369842771656711),(19,103374594950219900188172295),(22,5829855731066937729065),(24,2039832),(28,3992298916423334491310903216800734733527990276),(29,927837191354376335),(30,8781546492180361953415),(33,1139543209829195933),(34,8523364128893101547655),(38,12101532534548031938567),(43,15237447501881062907935),(45,1121531563320213673),(47,756695457309204614),(48,13208413748962578186278),(51,101167350997015),(52,12101532530699875459097),(53,1261023840260243473),(54,107602515179684354985713700),(56,4422080338314117699579800034803847),(58,62568405139634367174418568),(61,1139548160853319900),(63,1107991623487627414),(70,881506399539414137165385465861),(71,1855505588612702230),(72,12101532540046328512520),(73,139100570427549),(77,292185285143080856073082839065),(78,100615985537171),(85,1033125766064871882756),(86,12101532540045589946385),(87,76473745650163270504849577),(90,7121258456903845126292),(96,1139543211641413806),(101,1843224),(102,18135842811238431282331656),(104,19647000085756718019190792),(105,31435023104301719850483720),(106,3210102794234831904775),(109,118209782145156),(110,100615985488004),(113,93091752492638501932867609),(114,963857191877664901),(122,70124818809616195329785872),(123,1139516820879220900),(124,1787946096174227460),(125,31133566489221897969254408),(126,139104999710877),(133,257506036793989630105254789128),(134,16107118697),(135,257506036793989633953746812936),(138,67405731727066671241920652),(139,3914970574576477838235238428475524),(144,8892375605650314944687),(145,106114751266832),(146,65893578449967793822720146),(149,12617964804669589348377),(152,16107962560),(156,35667149065317486306861081),(159,130307430326419),(169,106115490054193),(176,1085473625686319273),(178,8892344075504718160017),(180,584376917884796147473245946020),(181,626470506366942352223598256297),(183,10367597138414624235545),(185,93091568025196665124528169),(188,12885893217),(189,31435023104301719850500104),(190,11363649242107862130708),(204,16107700345),(208,74357461319992923332534415),(211,9335137994716076425385),(213,59488916131983744046680402108340305926),(214,30829305680793252013326340),(215,136902083346496),(225,609136625549358428175966994566),(226,8892393615649570152624),(229,49183545467196757096742478844696510468),(230,93696104699460626340372505),(231,16980377687),(234,299617157098853683939135242248),(237,28412966809694825110355993),(248,31435023095294520595759112),(249,106115154485405),(250,89464348038150891455676424),(267,8560329705974398263431),(270,98967322140813),(272,12987503176741796053024),(278,272378244514564324466885181462),(285,299617157098853675141968347144),(286,2039894),(287,131951059410985),(288,1139543212245352635),(293,72845455265533977341075596),(296,7121289991448763293841),(297,132504104681649),(302,11437512780696078565398),(307,869276100264902708),(308,1085497268072390852),(313,100617327526020),(315,1387141674136010772),(319,16712130646),(330,1607802660835196936),(332,10367822327739895283720),(334,11437373172956055117849),(337,1044961022799282309),(339,101167352037526),(342,8523224525002509721750),(343,1107986675685302422),(347,100617461989529),(354,10367525062127546343444),(359,136901613322264),(366,12102145029595046682649),(369,1108009767241474203),(375,72846303919357355160314006),(381,869295895300268177),(382,108202698242201285109932073),(383,10330307299411780313096),(384,869295344739156125),(389,106115557138606),(404,1080981566702493782),(430,68916557090809215412502669),(434,13134545706772720951337),(435,609122116668419396535401037911),(437,250093206342352544623625445398),(443,1576312652513779742),(446,6936876266711220201467943093215236),(451,13134644787616005505101),(452,93696104744499372198453273),(454,130307430326404),(456,1085498367650930864),(460,2990405),(466,108203214755541699263078479),(467,51509674068472335329081600336944316420),(468,1765472634030112814),(469,75264709141079201391853767),(478,10367592619970448998420),(497,12101532530699741241369),(503,1612349146651205719),(507,1540282755446259734),(510,28412966809682178847457288),(521,1139543209829400736),(524,16912425057),(525,126455112474729),(534,68915560935102388437680260),(536,120960977502356),(544,10330568523584068886553),(550,869298094524850333),(556,869298093986922512),(563,136904768807096),(565,1085497268072390820),(577,1121531563320582328),(592,10920927384338228887577),(596,1071984270166769830),(608,36574359938844929735073814),(610,1121526065091354820),(615,131952670613609),(623,136904701313193),(630,136901480063111),(632,495510279398004858354699315522464291061796),(641,1135039063399170237),(652,8892393620598848618670),(663,1126035161940942995),(665,1139543212245614780),(666,1540287703718486038),(668,609136019684324926777099436200),(689,869295893823856785),(700,1121527164602982497),(722,10330568524684251570196),(724,16913399929),(726,16912425025),(728,16107151425),(735,108211478896886720403791879),(736,3481897),(737,216055242866692),(738,218254266122244),(740,33852284393686771224117264),(742,222652312633348),(743,224851335888900),(744,99516138307731),(746,3383607),(747,3547445),(748,213861052039244),(750,299616552193145460409961259033),(753,6936804533563708219540),(756,216060075294796),(757,1012738319093439253095324467204),(758,124825649627337670324174870),(762,3514649),(763,3547417),(766,299617157098853680090240458774),(767,10330415389101976133654),(768,10330613566177009647636),(771,16712130662),(772,3350823),(775,299617157098853713080018829348),(776,12885925985),(777,3547433),(779,217707194990636),(781,222105241501740),(784,1013416031648350365),(785,257522057164172478927826354196),(786,240186664340628694066501173268),(788,2531609),(791,7121289990348245041297),(792,9187347846801680384148),(794,3547447),(795,107598678076773038438522948),(796,93696104730988573517668377),(799,8302034753246813757597),(800,9335137996365948010660),(806,11363757332347545362452),(809,3481929),(810,3514697),(812,1040432681274671254),(814,1783478785128718412),(816,3383639),(818,138555176222816),(822,1693419988264583209),(828,1013431975908999325),(829,8892393620597372362921),(830,3514721),(833,10330613552982870114321),(834,3416421),(835,3481957),(838,609136019684306911828498514080),(841,1121531562716307637),(842,8560329705973257527462),(844,3800484194429417340950),(847,8560329705973257527465),(853,9335183037310225391812),(857,968374537145335958),(858,3383655),(859,1648379043718479911),(862,36574359943351278141587476),(864,3416445),(866,15301812329),(868,725166955476254736),(870,1085473625350676640),(872,108205022599511867673821254),(878,136905304703000),(889,11363433064927097757716),(892,2039904),(898,1044961022799282325),(906,93393799696301145501483044),(912,139104060186781),(919,8892371076208741654664),(923,1040432681274720422),(934,1540287703718486098),(935,6383316631413488566420),(938,12618009843414641926169),(939,1481735960290443286),(940,71939646596776409890603142),(941,1540287703248216083),(942,1843320),(943,292182262238213470250569220113),(944,1540282755446104086),(945,93091568025196665124397081),(946,10367615137968720093204),(947,887308094182588581),(948,108203214782563847118823494),(949,136905372786872),(950,968375087236792470),(954,11363739315200122454036),(955,103366442524819),(956,12147925126),(957,1085473625686335657),(959,1139548159443738805),(963,54500457447871422539462124349494984708),(966,3416373),(967,1139543210634780829),(968,1121499673590669445),(969,828762948495548566),(970,13208364209916567371863),(971,76171182117838041390874820),(972,139100905971886),(973,11363716799950899028004),(974,1121496924677243028),(976,106115557081245),(978,1121496924073304214),(980,76171219038349435975893196),(981,1693419987324559413),(982,8892199939423035719837),(983,1085491218207932573),(984,1107986675685302438),(985,869295894964723869),(986,1693419988264484917),(988,76171219038349435975631020),(992,299617157098853675141968347156),(993,846777897297813668),(994,1040433780048076967),(997,12101532525202183102489),(998,9076843046387409543207),(999,1391629878721413128),(1000,1040432681274720431),(1002,3800466176179530096665),(1005,1121499673590669476),(1006,1697874653382606856),(1008,7121289990348714795153),(1009,3579060201952221798408),(1010,1126003273486491802),(1011,66497856896837421320347796),(1012,1139548160853319868),(1013,10367592616121956859924),(1014,1261025489527668741),(1015,1022420481855627428),(1016,1022418282630906004),(1018,1085473625753428145),(1019,70124818818631641123307656),(1020,8449437547608159715461),(1022,108203214782563847118823462),(1023,68915892989963623876231184),(1024,1612345298226176038),(1025,1013416031379914911),(1027,139101174472878),(1028,9076870068535266418886),(1029,16643973207),(1030,1085473625350774944),(1032,14610082545395875258407),(1033,125355601207437),(1034,869298094524850321),(1038,31131979875570177766735876),(1040,1787959290313760772),(1044,1013416031379914905),(1046,1139543209829376169),(1048,70126220951341721758015622),(1050,106115489988641),(1051,1823973793681547270),(1054,138003474841748),(1056,93696104730988573316341785),(1057,31240428001224638872843214172353298568),(1058,2361467001749538963486),(1059,68916889231285583149793437),(1061,419248647587067158234554022108267339350032),(1062,136905372393641),(1063,1391626030229389320),(1066,1261025489527668753),(1068,125355600846953),(1069,16107118689),(1070,1540287703248683030),(1072,93696104699460627078701094),(1074,117658348167263),(1075,12214804599),(1076,8892344075503711551645),(1077,869295344739205270),(1079,124809335308436),(1080,108203214755541699263193167),(1082,1085497268139065425),(1083,869298093987963025),(1084,15436030071),(1087,89464348029142593159110664),(1088,11400326545377130127382),(1089,10920940892388331913241),(1090,11363464594522200317977),(1091,15237433991081509568537),(1092,69519839107212299108524052),(1093,71335183677961894102442152),(1094,31131795439656287464644612),(1096,1112492474403037348),(1097,487303957653347351237809649368680003321860),(1099,11363649245956354228265),(1101,143617668984422448746939432964),(1103,8892402629996791070865),(1107,7121289988698641997972),(1110,1085495067505197167),(1111,106115557138460),(1112,16644964449),(1115,869298643810984093),(1116,1013416031312748701),(1117,1139536614571491485),(1118,12483657775),(1119,1693419988264067113),(1120,16912228417),(1121,12101532530699875328017),(1123,1112516666678870180),(1125,16644571233),(1126,126456051982423),(1128,106115490054177),(1132,626468995062080380993931813032),(1133,9335178533710396399797),(1135,74357498236005667501695111),(1139,9335137994714264338609),(1140,9335137996364538552496),(1143,1085498917339742412),(1146,1085497268139057319),(1150,869298094457823392),(1151,93091567993669817861308421),(1154,126459139006569),(1158,126034981293335217824931860),(1159,8301967166263765680273),(1161,136904701386921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732398,get4 s2732398 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732398 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e2006c54b07e1 0xc3a440498aea 0x1be09281188007 0x26a043c7eb0b49) (w 0x95419e409b8ae2 0x102c0e740e982b6 0x151442e40038006 0x4de12c81ea820b)) (q (w 0x1ff209cc4c30091 0x85400a4143915a 0x153c46c4015810a 0x1ee279807b0a66) (w 0x46a0acc1c10e6d 0xcf20cac84706ba 0x23bc29541c18276 0x17a411383a8839f))) (q (q (w 0x2d20f7c3ef1002 0x1cb437a87170172 0x12fc3a240b58e02 0x8161ab87ca8403) (w 0x224a103c0a70f81 0x3c2106c3570eb6 0x1f8210ac0c9027a 0x1fb42e6421f84aa)) (q (w 0x15fc3d84223906e 0x832114c1b9056a 0x1fe2106c6610d6a 0x1f742c2422b8176) (w 0x8e62878808846f 0x94a126c0a90b89 0x226a127c33705ce 0xe2c2774297833a)))) (q (q (q (w 0xe8c2a083f48537 0x208414f42a1874a 0x98405180a9052e 0xce43fa8802854b) (w 0xb4606387c0857b 0x177216bc4050e61 0xc16b42d98ac2 0x5c02e81ea85b7)) (q (w 0xb861dd8528802f 0x14ec29b871502f9 0xb9e48686b10f6a 0x3b2071c2f901c5) (w 0x42005c0f10016 0x6a62ba81a906b6 0x15dc23a84d70949 0x5ce17b817285e3))) (q (q (w 0xa8e0c787f10545 0x94a181c4d7091d 0x105c0f7430984e2 0x198435a838710ba) (w 0x17c42f783a30d0a 0x11cc1fe80f102f6 0x1b3218bc357096e 0xc2c2f1431982be)) (q (w 0x13cc235431b8586 0xc7e21f811a863b 0x12ac252822f0a2d 0x198435a80388647) (w 0x28c2e140398ae2 0x181c024871e864f 0xfe2024c57b04fe 0x2ac2e280cf0cba))))) (q (q (q (q (w 0xcb6001874a8157 0x1cb402a82fb0da5 0x33c2fa860101d6 0xe40f7432f8296) (w 0x12041a183450073 0xf6c432832f0d12 0x4ac1fb83af0a62 0x11cc33086b50bda)) (q (w 0x1cc40678357096e 0xcd62d7874a865f 0x1ce42738747015e 0x87c43240af8816) (w 0x66c0d986990616 0x1b4c12a80af03d6 0x3ac396804700aa 0x8c19785ef0c02))) (q (q (w 0x1cc4067873f0592 0x102c39c814b080e 0x5c17d8864843f 0x1ee4283822f045a) (w 0x90c3a585af0e8e 0xb24057831b061e 0xd5c39f84b708e6 0x102c39c84070e62)) (q (w 0x6a419785ee802f 0xa2c00b872d0c02 0x87c00380b104de 0x12dc20587390592) (w 0x1cc437080cf0e7e 0x5143124017880e 0x1bd404988c1016a 0x1ce438b82c9002e)))) (q (q (q (w 0x1b8406783570816 0x8b200bc4070e62 0x14ac17d850710ca 0xf243a386d309ce) (w 0xd5c16483c1078e 0x2bc3fb41a98e62 0xb2402380110336 0xd5c2b8873f096e)) (q (w 0xc6c0fd84070e62 0xd0c01c40af813e 0xf6c05a8481014a 0x1d542df88710a62) (w 0x198435a812b07ee 0xdcc328864f0d0a 0xc6c12181a9015e 0x102c39c87170e5a))) (q (q (w 0x15c439f84b708e6 0x101c39880cf06ae 0x1ad40f74039813e 0xf0c1e285ef08a2) (w 0x5ec07883fd078e 0x4da052c357096e 0x154369813109ce 0x440cd80a5008e)) (q (w 0x5c01c832b02a2 0x1c5c16486e1019e 0x1cfc25b840b0e72 0x101c39883570ae2) (w 0x12c2b8820c802f 0x3743d2403980a2 0x2bc4328366815f 0x5c38f857b04d6)))))) (q (q (q (q (q (w 0x1ce439f87170592 0x5e20387310816 0x5fc00b84df0e89 0x5c41648187030a) (w 0x5e3a4840f0e2e 0x1d2c057c5af0e8d 0x1ce400184db016b 0x101c205858b0e62)) (q (w 0x4de3a482830aee 0x5440a588af0e59 0x29439f41a98df2 0x2f402c80dd0ff2) (w 0xd5c04d871f055e 0xb72052c7450986 0x10b433184830ca6 0x29438080e50eaa))) (q (q (w 0x12404d871f055e 0x101c39884c306ae 0x1d140d4840b0e72 0xa0c1438281026e) (w 0x12638886e10e92 0x1cb4052c0031181 0x1ddc2768006826f 0x26c38f82b90f22)) (q (w 0x101c39884c306ae 0x1dac3a3409b8e22 0x1ce4001874b0b5e 0x101c398840b050a) (w 0x1cb412088c08353 0x14440fe826d0c62 0x1cfc3a3818b0af2 0x102c39c84cb09a2)))) (q (q (q (w 0x119c163813683df 0x1cc4205873909b6 0x9443964137880e 0x17040eb85bb047e) (w 0x1c7c06780f10be6 0x164145826d04d6 0xb1c09841fb8e8e 0x5c40f7813703f6)) (q (w 0x101c398840b0e72 0x26c3a281a90e22 0xb1c40a41378dc2 0x5440a7872d0da6) (w 0x1b842058739026e 0x1bd40498334826f 0x1a0411083f08127 0x8540f885f70682))) (q (q (w 0x51402c86310ab2 0x6a61e384d10192 0x1a04236842f0659 0x6a404f80eb0bee) (w 0x3240a280590126 0x1d1c09883c70e22 0x24e3a2876b0e72 0x1cb438f80570bdd)) (q (w 0x24c16382b901e2 0x1c0443281450192 0x1cc402c809b026e 0x1b8420584070e72) (w 0x84c28c40578e22 0xcd2049c1f70416 0x12402b409b8006 0x1d2438b840f002e))))) (q (q (q (q (w 0x842438196802f 0x15e0a480d08093 0x1c7c06781a304b9 0x15a42bd827f0c0e) (w 0x21e130808681a3 0x3ae0a882f30199 0x1d2a09bc2bf066d 0x15c07586f51176)) (q (w 0x4e438f81370e5a 0x84c10784c50e8a 0x65c0c881f70416 0x27c00f83eb07da) (w 0x102c39c827502e2 0x1b8402c84070e62 0x16cc39c40578e22 0x102c09bc32d01d7))) (q (q (w 0x1cb40a4c4070e62 0x2241db80808353 0x23bc29241ef82c6 0x24e109820b0126) (w 0x136c3d9802d0e89 0x16bc3a380930b12 0x101c39884390892 0xbe406640938416)) (q (w 0x24c37a80a70296 0x5c400181930e96 0x1cc4205873904ea 0x1c443708059080e) (w 0xbe419640938352 0x3cc2f8878d04ee 0x1b8402c80a70296 0xa94408829e83f7)))) (q (q (q (w 0x9842ba80cf010e 0x1d1c24182bf0e3e 0x17bc2ea80d10b5e 0x34617682f70aca) (w 0x1c7c38082bf0899 0x34407880cf0192 0x3463a5805905d2 0x33c3cd862901e1)) (q (w 0x15ec15f8482841b 0x1d1c106871f0427 0x159402c80d10b5e 0xafc2b140d18e96) (w 0x11d44778796843f 0x1c7a110c57909ae 0x8843a28139043e 0x5140a787010da6))) (q (q (w 0x112c21c844901a2 0xfa404981fb0dea 0x1cc4205873902e2 0x6a438886e1080e) (w 0x55415f868c8127 0x1d1409c802d0e3e 0x152c2ac83e10442 0x1cc4370871107e2)) (q (w 0xf5c29640d1880e 0xd4426887470472 0x1f8c3a2860703e2 0x1c0401683c90192) (w 0x4ec0b181550da6 0x82c10782110236 0xd043b380490912 0x101c398873901a2))))))) (q (q (q (q (q (q (w 0xb638886e100b2 0x2bc27084f50915 0x1ce4016834b10de 0x108c092402d8e96) (w 0x8408c811b07e2 0x65c0fc820f000a 0x1bd401688130326 0x1c4413a817103f6)) (q (w 0x101c398840b0e72 0xc04981a900ae 0x103c3a484070e62 0x103c3a4402d8e92) (w 0x3c40b7820c8093 0xb342b14057819e 0x53c39686f50da6 0x24e37c81510296))) (q (q (w 0x3463a385af0e71 0x15c38f884d0816 0xbe407486d300aa 0x1cc41ab80030e96) (w 0xb3448984070e8a 0x1b840d4809302e2 0x1ecc45b844c80af 0x1bd40a4872d059a)) (q (w 0x28c0d6405780ae 0x3b414f800b004e 0x9840678575041a 0x36406f80068127) (w 0xb402b874881b3 0x1cc202bc0170092 0x1d2420380df8006 0x102c27380d081d3)))) (q (q (q (w 0x66c07a40d18b16 0x1f8c0ed804700aa 0x1c04205873910ca 0xb34489874506ae) (w 0x15ec38f85870e62 0xb34370840701a2 0x3a437c874b0c22 0x15c024802d0e92)) (q (w 0xba43bd4017802e 0x1dd40638880805b 0xba419b4049814e 0x17fc2f8878d04ee) (w 0x12438f82bb014e 0x13c4311405782e2 0x161429d85370b56 0x7fc0c1873f0d8a))) (q (q (w 0x2222068c56102e2 0x34432c82ab0402 0x17d435882230d36 0x18ac316878d0d0e) (w 0x1cc42c0802d04ee 0x2f406480bf018a 0x12438f82bb00ae 0x5c442d851b04ae)) (q (w 0x1cc2016c701014e 0x17fc22080bd0eda 0x9d419b832105be 0x95c16d82bb0212) (w 0x5b442a86d280af 0x95c02b820f067e 0x18b42fa82bb0e02 0xb6c3a582f904ee))))) (q (q (q (q (w 0x5c4053802d0e72 0xb439c82db0b52 0xb4024871e805b 0x1c42016c1710e02) (w 0x8042698475042e 0x62400340498962 0x12626980490e22 0x15e4688153021d)) (q (w 0x16b4299843d0e71 0x15c39681991196 0xa1c388804900b2 0x5c40c380b1050a) (w 0x12600b809f0b06 0x16ac45885330e95 0x101439c40578b06 0x3161f58057017f))) (q (q (w 0x13cc0d384e302d5 0x232c2d588b10e96 0xfac2c184050e72 0x7c062820f0322) (w 0x102400b86e10092 0x3162d587388093 0x69a068c05903e9 0x22c402b807b02d6)) (q (w 0x1bd202bc5831196 0xc3c18a8717110a 0x220c388407b85d2 0x1d2a07ac23504b2) (w 0x12241f485ab00ae 0x15e2028739002e 0x9a4084c4f30831 0x1ce2086c201021a)))) (q (q (q (w 0x42600b84050212 0x96c1c181df00e9 0x1b4c3968439022e 0x53c0a886f50e02) (w 0x1d609d814b028a 0x11b446583c10cf5 0xe0c03c8132822f 0x1cb421c87a10222)) (q (w 0x54403a86f50e02 0x1d609d814b028a 0x12e025802b01e1 0x6ac3ba80a30499) (w 0x1aa435186090096 0x126c24b82270a1a 0x113c438840306a2 0x1ad433e8075022e))) (q (q (w 0x1abc35c85f70bae 0x60c38b87b50d76 0x5c40e481870312 0x146c21483df0b06) (w 0x68c359871e80eb 0x155c0b881d30336 0x21e403a871100b2 0x152423882690e8a)) (q (w 0x3c08681090916 0x124202873900ae 0x1d620486e1002e 0x16ac3a5807b0fd1) (w 0x5c4306878d1196 0x5c20486e10b06 0x153c03a84050e72 0x1d602b81090916)))))) (q (q (q (q (q (w 0x1d4084c4470831 0x1ce402b8049001e 0x160c4588017080a 0x15e2028739002e) (w 0x1d637a844b0831 0x5c20486e10296 0x121c00784050e72 0x22c2086c04900ae)) (q (w 0x184c068871109c6 0x1d2a088c4b10d76 0x16ac458871711b6 0x1c7c08887b51196) (w 0x15a42be85810e8a 0x1b842c181710a8e 0x101439c80170812 0x100a08bc0570962))) (q (q (w 0x144c29483b30762 0x239c120838303fa 0x1d2c0c58437061e 0x232c2d588b10e2e) (w 0x5c1ef85830f6a 0x121425884050e72 0x12402b8487001e 0x29c11b4117822e)) (q (w 0x1c44092c6f500b2 0x99c271844b0ac2 0x232c2d588b10e96 0x45c08884b10b06) (w 0x1b842c181710ad6 0x101439c80170812 0x12402b8487001e 0x1354458410d821a)))) (q (q (q (w 0x42408641118b06 0x121c00781110e8a 0x1ce400b804900ae 0x13043884057880a) (w 0x63c0c4871f0e2e 0x15ac05e80d901c2 0x34413388ca8213 0x17cc2ae85610b82)) (q (w 0x5c402c80f10476 0x15ac05e80490b06 0x4243808145097e 0x101439c801700ae) (w 0x21da024c4090dc2 0xc94174872d04aa 0x36c38f86390f36 0x15431a85d70da6))) (q (q (w 0x81c11d86bb0dea 0x62438b85610f6a 0x5140248711030e 0x15ac25f81090e02) (w 0x5c20486e102e2 0x15c05e84050e72 0x156c2c784188093 0x12ac00387c50132)) (q (w 0x6240c184d9042e 0x101439c801707be 0x11d402b83ff0802 0x70a04cc0490e8a) (w 0x11d439c811111be 0x3c414c84aa81a3 0x38438081450222 0x1c44269805901a2))))) (q (q (q (q (w 0x1243a284750132 0x15c05e840107fe 0x102437084050e72 0x1b82024c01702e2) (w 0x65c02bc0010812 0x266024871107e6 0xb1202bc3f300ad 0x52c11b80f30a76)) (q (w 0x1d2c22586f5014e 0x1b8402c800f0b56 0x7c02b87170812 0x1cfc2af80990042) (w 0x5c02488590e22 0x26602c823680af 0x1ce202bc057017d 0x8c428b40bf8832))) (q (q (w 0x12ac12a84dd0106 0x1d140cd872d095e 0x11c423981cd0712 0x15424086d30a86) (w 0x8ec31a8685008e 0x16140a286bb0d62 0xffc38f88670e02 0x2f406d80d90802)) (q (w 0x1a068c3410abe 0x8941b181ad0116 0x2104201800b0096 0x118c0a280c7039a) (w 0x1d142be87390e02 0x7ac2e882d28117 0x224251812902b6 0x137407a85270106)))) (q (q (q (w 0xdbc02383c70e8e 0x2b4369835106e2 0x4b404440d98dc2 0x96419140838106) (w 0x76425540f183ba 0x100c078808303c2 0x22c022800701b2 0x11cc36987450afa)) (q (w 0x1204056854308e2 0x17dc30986850caa 0x1aec35886b90c6a 0x5c4149856f0b0a) (w 0x7242af83df0b06 0x1ce437080210682 0x21e4239860e808b 0x232a041c55f0e8a))) (q (q (w 0x5c404181b910d6 0x1c7c1a0873f0b06 0xe5c1c780d1008a 0xe3439c837f0702) (w 0x101437086c5069e 0x8439f81710812 0x1cfc48280828043 0x1240108016808b)) (q (w 0x16b4396402180ae 0xab41b182728107 0x21e4045c85b05de 0x60432c40ad90ce) (w 0x21e40bc82bb015a 0x137445840ad90ce 0xaec39b85570d3e 0x6e405683ff02f2)))))))) (q (q (q (q (q (q (q (w 0x1ce42c1886710f2 0x14541c140ad880a 0x112421c84af03fa 0x1bd42ab8271001e) (w 0x1c0438b85ff0e6e 0x3840c2801f0302 0x1b8405e83ff01b6 0x6e415d85810812)) (q (w 0x19640c0808a81a3 0xaec202873901a2 0x29c03a800e8117 0x9ac38b827d013e) (w 0x161435d85d704be 0x1604155800f8abe 0x1b1439f81710576 0xaa41b486d080eb))) (q (q (w 0x1c040a2800f0476 0x11cc03a80bd01c2 0xaec0458745008a 0x1ce420486e102e2) (w 0x1ad435d85f7080a 0x157c05685850d5e 0x232c2c086c50e7e 0x8420287390b06)) (q (w 0x3e00b804900ae 0xb0c3bb8071000d 0xf3c38b817f030a 0x111c37a8383014e) (w 0x1b4c1f8844b086e 0x3b40238055013e 0x95c2fb88350476 0x161435d85d700f6)))) (q (q (q (w 0x29c3ba407582e2 0x10c41686f50e2e 0x1d2c03a80c70e02 0x1c7c2d588b11196) (w 0x161435d85d7001e 0x10143708739015a 0xf7c2c181710812 0x84362873f0abe)) (q (w 0x3e00b804900ae 0x863bb81b7000d 0x161411d80390d5d 0x1d14482813d08e6) (w 0x1cfc06e82290e02 0x15b40e48187030a 0xa4c001874b0aba 0xe60f986f5017a))) (q (q (w 0x16a42fe813b1019 0x15b401c8711017a 0x1cc4001874b0aba 0x1a024c017001e) (w 0x4840ac830b0eee 0x133c20d818f08ea 0xe402484b110b2 0x3c398826b0566)) (q (w 0x20c43884039802e 0x12c410084d308ea 0x80423a86948093 0x124258803f0082) (w 0x1b24421403f8d8a 0x81c02986f50da6 0x1b4a020c0bd0476 0x4bc39c80810d06))))) (q (q (q (q (w 0x1bd408d8113087e 0x4ec02c80ef014e 0x1c440c9820b0082 0x1aec2fb80bd0aba) (w 0x44a020c7170f6a 0x9da024c095012e 0x10202bc0a705f2 0x86c0fe818d0302)) (q (w 0x1734089861b01fe 0x2400d801f01ca 0x4ec02b86f501ce 0xbdc13182650f82) (w 0xfec014804704ee 0x1d2c2ae827d0a8a 0x19840b885d70006 0x17dc05e80ef0d5e))) (q (q (w 0x15b438b87b50d76 0x7bc01d40298e62 0x7dc10582110102 0x64415d862e8077) (w 0x1c040a086d30076 0x4ec023802901ba 0xcac2ae87c101de 0x15c37a85f7017a)) (q (w 0xfc3da86bb0bae 0xc3a587170ada 0x312014c1710e62 0x644180803b82ce) (w 0x1aec2eb80570dea 0x1ed40b880030e96 0x41a020c56d0e2e 0x1d3c024811b083e)))) (q (q (q (w 0x1040fc82110076 0x175c02b86f501ba 0x15b401f87b50d76 0x5c439880030e96) (w 0xee38b8029013e 0x55408d843f0189 0x27c01d801b01ca 0x175c02b86f50052)) (q (w 0x5c401f87b50d76 0x39c001874b0ada 0x1bd200dc7170e62 0x1aec2eb80570602) (w 0xa60b8856d0f6a 0x19e41a483c107c5 0x192c2d5873906ee 0x11e42e285cf0ce6))) (q (q (w 0xa43888193004a 0x9943b08155089e 0x15c13c86f50a8a 0x184c2eb86610caa) (w 0x1ed435d86af0d72 0x1d2c2ae856d02e2 0x1c5c05e87310006 0xe400d820f05d2)) (q (w 0x39408e8009002e 0x1c42012c0e7001e 0x1ce418c802989a6 0x943a585ab0b52) (w 0x1cc4073800301ca 0xb2012c017001e 0xcf4016c6f50276 0x1ce412b803b9172)))))) (q (q (q (q (q (w 0x64415d85ab0b52 0x6c107802501ba 0xc3a580390e2e 0x6e00b800f0e62) (w 0xaec12b83190075 0x10fc00682b0804b 0x9e437a819b04be 0x184c2eb81d300ae)) (q (w 0x16426988bf0d76 0x1c440c88767003e 0x5c4174820f004a 0x22fa006c7170aba) (w 0x5c402b878d0d62 0x1c44001874b0ada 0x644105833a804b 0x10fc0b3811b003e))) (q (q (w 0x1c5c10e80250dea 0x22e401688fc803f 0x1ce4006801f0632 0x1d2c2b685ab0b52) (w 0x3639887170006 0x1cc4001880d0b51 0x62c32c401f801a 0x96159841b10b2)) (q (w 0x14c369816d0189 0x184c153819b03a6 0x7c01285850d76 0x15742b681710e22) (w 0xacc39880030e96 0xc2c010401f801a 0x7c0c28793054e 0x5c00d800d0566)))) (q (q (q (w 0x5842d4400d801e 0x5c00787310006 0xfdc1d7850c8037 0x11423983690f2a) (w 0x170c39786a10e8a 0x2c0508047004e 0x33c0b887c10476 0x17dc31a821b0e7e)) (q (w 0x1abc35a86610d76 0x1d2c2ae856d0b0a 0x5c00787310006 0xb0c2d481c10a36) (w 0xc2c121830d0dea 0x3438f81870036 0x5c00787310006 0x2e00b81870d8a))) (q (q (w 0xe9c0d688350095 0x2a417482f705da 0x1dd43cd82250146 0x17dc2eb829d053e) (w 0x1d2c2ae856d0c6a 0x9840e480cf0006 0x188437a401b84ae 0x14aa00fc2e905f2)) (q (w 0x8c28880218eb2 0x2a437a81ad0f42 0x8e0cd80a70146 0xdb40d683dd0255) (w 0x8c077802700a2 0x894049813b0676 0x17542fa829d053e 0x7c3cd86270c5a))))) (q (q (q (q (w 0x15b410084bf08ea 0x33c001874b0aba 0x16ac39c84b104c2 0x5c412b801b0cce) (w 0x16a40e480030e96 0x6e38b80030d8a 0xbc11d811f07ed 0x21141d381ad004e)) (q (w 0x28c05482f705da 0xa7c3ba879b044a 0x18d42eb8661053a 0x6c3da86bb0d5e) (w 0x724005871704c2 0x1d2c2ae856d02e2 0x1cc4067832b0006 0x5c006871f001e))) (q (q (w 0x2a417682968017 0x1dd43cd81730146 0x157431a85d7053e 0x1aec45f401b84c2) (w 0x15b40b887170036 0x1c4406780030e96 0x7e21984308037 0x1d2c2ae856d0cd9)) (q (w 0x652011c7110006 0x1bd439c830d087e 0x96388806b0d06 0x224013c3d50821) (w 0xcc0138084805b 0x1b4c016881300be 0x960738813004a 0xd04244887507c5)))) (q (q (q (w 0xc05f402789aa 0x73a017c731005b 0x1b4c017801f07aa 0x7e13484f509aa) (w 0x1bd439c830d063d 0x1f4035868300ca 0x9c13484f5003e 0x4ec012818b031e)) (q (w 0x1d1411d8235013e 0x4e402c88830b4a 0x15742b6858302e2 0x1c4406780030e96) (w 0x195435d86130bee 0xa400d80230d72 0x1c7c00585a90e62 0x3c3988003001a))) (q (q (w 0x134c441400b802e 0xc0058082801b 0x2e00b800f0e62 0x1cc400b840d0059) (w 0x2e00586e1001e 0xc0a007c3850691 0xeac178401788ea 0xfda00dc4750c0e)) (q (w 0x33c33088870f9a 0x8e1e988e8803f 0xcda012c7a10675 0x14443dc40278612) (w 0x1eb2014c7a10622 0x164a016c7b302aa 0xbe171855b084a 0x91c0ad80730029))))))) (q (q (q (q (q (q (w 0xce12d889e802b 0xa8201cc0a9064d 0x202c398403b8742 0xa6c1cc800e807f) (w 0x4e009820908f6 0x6a020c0a705fd 0x1adc3b4401b89ae 0xfa022c56b00c2)) (q (w 0x125400d403f8b06 0x1260ae890e8037 0x5ca025c0bb0545 0x130c10240538aca) (w 0xee2b8803a80bf 0x42030c5670119 0x158410340118ae2 0x1ce2af82e680cb))) (q (q (w 0x74203ac2b30551 0xbe43b1407b90c2 0x3c1b8407d8aca 0x132c43f400f86e6) (w 0x40421a84268103 0x2260a58064810b 0x13540df803d0951 0x8641ce8504807b)) (q (w 0x2361a980908117 0x1a2048c3cb02f5 0xdc0e3406989a6 0x1540a0823a8127) (w 0x18d4309807a812b 0xc2c38b407b833a 0x2b641e80fc8143 0xa42062c30f0e2d)))) (q (q (q (w 0x212a068c7ef0e0a 0x175c34181d700a6 0xa2029c5f70c26 0x147c44540298662) (w 0x1f4314804081b3 0x21622d808481b7 0x14e206ec2b30e2d 0x203438b4027804e)) (q (w 0xdc01a82a681c3 0xfc409f806e806b 0x4642a8842505ca 0x94c3d087e680df) (w 0x40a072c1550492 0x1f3c0be4097812e 0x6000871681e3 0x2bc07ac32d0e61))) (q (q (w 0x452057c6f9080e 0xe0c434844300c6 0x3d2031c08502ae 0x184437c4085880e) (w 0x1c7c057876b057e 0x26c39c4085810a 0x1ee2057c7470816 0x136c0fb85110af2)) (q (w 0x98403d805281ff 0xf1405540538aca 0x1a2c026837500da 0x2a402986570cce) (w 0x5dc1b580870146 0x16413085750996 0x23a026c565019e 0x113c19d801f0276))))) (q (q (q (q (w 0xb8c2ad842705be 0x15dc07f81fd0b22 0x36404280cf09b6 0x12341a584f711de) (w 0x13439f84750036 0x1ce41f683e70e22 0x102c48986e10e96 0x1a4c20787170006)) (q (w 0x15dc057851b09b6 0xcac1a0800b010a 0x6e1f4823d0352 0x101c39c809b0e61) (w 0x354055401f8816 0xdac026806d0686 0x2a4051809f04c2 0x1a2c3338567010e))) (q (q (w 0x1640bb84cb00a6 0x1d7a026c0cf0aea 0x1b4c22883db029e 0x1ea41e083cf0f0e) (w 0x10e4224838311de 0x14c32b808d009a 0x1d2c37a80a30152 0x15d4001836b010e)) (q (w 0x33c130856702ee 0x1c5c398873900b2 0x1a4c203840b059e 0x7c3a384db0ed6) (w 0xcac48987110996 0x5c39f80850aee 0x5e0d4800b0036 0x23200dc0b30e2d)))) (q (q (q (w 0x7e22983530eae 0x3ba026c0b90e2d 0x3c2029c6330bea 0x18a4326406d80b2) (w 0x213c03e407b81da 0xb2438b4085814e 0x2361868716810f 0x23e02880a901dd)) (q (w 0x25204dc56f05a1 0x1c5a055c56f018e 0x5fc38b40af84de 0x2e614487168167) (w 0x1c5a063c28d0e2d 0xa3c38b40d58572 0x3fe148871681b3 0x1c5a058c0b10e2d))) (q (q (w 0xb0c38b40bb8176 0x41e15a87168203 0x1c5a084c26b0e2d 0xc1438b410d84da) (w 0x44e18387168223 0xb5208ac1870e2d 0x1f0c38b411784ea 0x47e3ed87168233)) (q (w 0x1c5a094c79d0e2d 0x1fc438b412b8f32 0x1fe03f8716825b 0x1c5a07bc0f70e2d) (w 0x1dfc38b412f89da 0x4fe34987168267 0x1c5a0a0c8910e2d 0x12c38b415182d2)))))) (q (q (q (q (q (w 0x54e15e87168097 0x1c5a0aac8a70e2d 0x1d438b41578456 0x56615b871680eb) (w 0x1c5a068c0d10e2d 0x154020415b8ef2 0x138435587e88083 0x14e029829e82bb)) (q (w 0x3620b0c0a911fd 0x282088c10d0222 0x4b42474015802a 0x5a62a680c682c7) (w 0x54a076c3bd01d9 0xf841c1415382be 0x29c067807a82d7 0x1c4203dc14b05f2))) (q (q (w 0x13c066416f8596 0xfac2d1404f8152 0x5e6204873082e7 0x1c420bdc1ed0e21) (w 0x2bc0634115822a 0x5e6001817882ff 0x1d220aac00b02a9 0x1ce420781818b56)) (q (w 0x10340aa80c50e96 0x84c399401b8036 0x60e2a082fc82ab 0x9a0c2c1e90e21) (w 0x9e060877b0fa2 0xaac1278127012d 0x2b204bc4130b32 0xb3402d40ad8896)))) (q (q (q (w 0x15bc12e405b8e22 0x1d60848074824f 0x5201ec5110079 0x12d40224015811a) (w 0x1be037811a808b 0x1c4208dc4e70e21 0x95c38840b38166 0x6262728710830f)) (q (w 0x1c420c5c4e30e21 0xb04388418d89ba 0x6461668710831f 0x1c420c9c2bb0e21) (w 0x96438841018202 0x65e1228710832b 0x1c42083c1070e21 0x6cc38841998362))) (q (q (w 0x68e0da8710833b 0x1c420d3c1bb0e21 0x6dc38841a98372 0x21e04387108357) (w 0x1c420d6c1e50e21 0x7ac38841b183c6 0x6d60f387108367 0x123a08bc1c9022d)) (q (w 0x61c0d941b7822a 0x6e60d484aa8367 0x6e20dbc18b036d 0x64c0d941b98afe) (w 0x4d622d81348367 0x6ee27a834b0925 0x72a0dfc16d0679 0x3bc132888d0056))))) (q (q (q (q (w 0x17dc0bb817d00c2 0x16435886850bae 0xae35d86130942 0xb820bec11b0b15) (w 0x71420141c38762 0x2840cc8074838b 0x7f4059817a838f 0x2fa059c19d006e)) (q (w 0xc7439f417982f2 0x26429d887901e2 0x3c602c84d30ac2 0x13cc1c6801d00dd) (w 0xc54390844b015a 0x27c05386f501fa 0x1bd40218700803b 0x1ca021c14b028a))) (q (q (w 0x1cfc2648177003a 0x1cb439084eb09e6 0x5e437080bf0b72 0x29c078406f8e72) (w 0x10c005806f0dea 0x1cb405f81790dc2 0x542037c7390b72 0x13cc299854f0aa6)) (q (w 0x1bc06280010fd2 0x2fc00185b90e5a 0x1ce400581790dc2 0x2e42a981728007) (w 0x1be062810101fe 0x219c43c818d0371 0x1ce05e83ff00ca 0x219c43c81930cb1)))) (q (q (q (w 0x185c3f288bc815b 0x26c07c81030e3e 0xbac17a8459023a 0x22411b86bd00aa) (w 0x243628073015a 0x29c2b08187000a 0x14bc00340058dea 0xf3c04d80710e3e)) (q (w 0x11c02a86d308b2 0x1b1403980ad046e 0x1bd40538561030e 0x97c2ab80050706) (w 0x25a002c6e10a9a 0x262b488670326 0x1c7c04d804108b1 0x1c605385610b02))) (q (q (w 0xd7c29583b30805 0x156c23b818d11de 0x2f435d85f700e2 0x2436280650b0a) (w 0x13e421b8383000a 0x1fa42d085a309f6 0x15840c3804307be 0x5e437080fd0dea)) (q (w 0x37c005800300de 0x1ce42dc872d017e 0x1c7c0c9876c800b 0x19412f8261017a) (w 0x3b2004c0a70d7a 0x158429d80ad017a 0x68c279890480cb 0x3ca038c4b111ea))))))))) (q (q (q (q (q (q (q (w 0x64c023871f0eca 0x12c403881ad036a 0x201c18980650012 0x1bd4053800505d2) (w 0x1bc0c3804301fa 0x2fc06f800b0006 0x5e437085b90e5a 0x190436240058e72)) (q (w 0x1292032c54f0962 0x1c61c188ef06be 0x111c1c885110181 0x104369407180e2) (w 0x8e3c780230dea 0x1b4c0cd83cf0285 0x8dc0238055036a 0x1abc35a8187003a))) (q (q (w 0x8c1c185610b0a 0x21e42c286bb0bee 0x190439f80710e8a 0x1bc2b081870086) (w 0x151c0bc86e10006 0x14032858d0a9e 0x16e439680df0016 0x712011c739017e)) (q (w 0x1a8c02240718386 0x18dc22c836901f2 0xf3c03884eb0b36 0x2f40288547073e) (w 0x22022c0550da6 0x1e3c2d386f505d2 0x1141c184f9088e 0x1ac435786850d6a)))) (q (q (q (w 0x742c282370f82 0x63439f874510f2 0x163403280230316 0x61c0378561000a) (w 0x2c1ef80430006 0x16e439680df0b6a 0x1ce40bc86e1017e 0xe39c85b50e8e)) (q (w 0x26041800585b6 0x20a2011c0050b51 0x59c012404382de 0x11605981ac804b) (w 0x1d2a028c08d0675 0x38c37a4065800a 0x175c032871f0dc2 0x8042b085850d76))) (q (q (w 0xd5c461406f90f2 0x1cc43a286e10da6 0x18fc0b284050782 0x1ae432a806f087e) (w 0x8c00480030b0a 0x1be2b0820110f2 0x1c7c3a280cf0a69 0x113c33084050e62)) (q (w 0x1b843da806f0d5e 0x80443c80030086 0x10e0048023030e 0x1be001840d00dd) (w 0x1d141ab81830e99 0x1eac35786610d6a 0xc02182d70402 0x10e037844f0e3e))))) (q (q (q (q (w 0x157438080ab0da5 0xcf40af816d00ca 0x8c00181870202 0x1be004801b0dc2) (w 0xc3a2813905ad 0x24021801b0dc2 0x1c7c021806f0e3e 0x32c00140438402)) (q (w 0x1040df86d280df 0x61c0c987af0dea 0x10c01180090006 0x8043da86bb0bee) (w 0xdf2038c87900de 0x1d342a283db02c2 0x14fc009859680e7 0x1bd417c807d00ae))) (q (q (w 0x113c23786790852 0xe141e0803b00e6 0x1cc41ab805f00d2 0x8c28d8003080a) (w 0x175c03287450ac2 0x198435886c10d76 0x1ae432a86af0d6a 0x21e403782010f6a)) (q (w 0x59c092401380e2 0x1bc03880130276 0x21e400480030ac2 0xd40d840138402) (w 0x2c404c80070332 0xccc050809f0176 0x4ec00580b9018e 0x1b84032855d01c2)))) (q (q (q (w 0x4c00d80dd0212 0x2443c82010086 0xf401040138046 0x11d40c685110346) (w 0x11d409080248043 0x2dc031403b89aa 0x155c2aa80070562 0x68403c80770a9e)) (q (w 0x9428881bd0466 0xa201ec57f013a 0xcf419d80250042 0x6342eb807d0dea) (w 0x49a014c261030e 0x11c2ea81b50336 0x98407180850c4e 0x61c01080248087))) (q (q (w 0x1ed436280430dea 0x1cc406780290d76 0x1400184050016 0x4c0c6806500de) (w 0x219c0048023030e 0x15406d40218e3e 0x59c0b686f50da6 0xc38f82610042)) (q (w 0x86032806f0012 0x29c380813d0199 0x1bd40b8880305f2 0x6cc3d781ad008e) (w 0x61c01081930352 0x8c0048003031a 0x86032806f0026 0x1c0405581230679)))))) (q (q (q (q (q (w 0x1f437a8167005a 0x22fc13086bb0bae 0x160c433871f022e 0x8c28d80090006) (w 0x19403780e70ac2 0x1cfa012c02109a6 0xd640e581770076 0x1b4c0b2844f07ee)) (q (w 0x23c07780950146 0xf421f87010192 0x158400984950012 0x94149805909a6) (w 0x1aec30985f70e62 0xfc45f86af0cc2 0x1bc0018023080a 0xbc09a40298042))) (q (q (w 0x11d40dd816b0706 0x1cfc05e804909aa 0x3bc38086d304be 0x10403e86f30056) (w 0xa437a80a705b2 0x22fc35d85f70bae 0x10140058731007e 0x19401180050006)) (q (w 0x1bc010805909a6 0x4c012857f0526 0x27c07287008053 0x1bd40778095087e) (w 0x17dc1588041017a 0x22fc0ea86bb0336 0x48c1388405007e 0xc014823504a6)))) (q (q (q (w 0x1584011851b0012 0x1bc010805909a6 0x9600980250afe 0x29c06d853b046d) (w 0x59c0b686f50da6 0x134c02c80250276 0x158403780650042 0xcf2010c0090006)) (q (w 0x172012c101030e 0x5ec0d68019034e 0x63423a8115036e 0x15fc0d480748033) (w 0x6436280ab0e3e 0x1c04012816d0da6 0x404032855d02a6 0x4c0118003030e))) (q (q (w 0x24010801b0dc2 0x8402886f48033 0x5422c40258012 0x1b4c38084d50376) (w 0x92c0458032802b 0x5419d80a10a22 0x1ac38086d307aa 0x101439880cf042a)) (q (w 0x4c00280250016 0x1aec2fb871f00b2 0x8c07088670b0a 0x6426980650aba) (w 0x8400d86e10006 0x13408840058012 0x8d4006817104a6 0x219c2c286bb0c26))))) (q (q (q (q (w 0x64269801b0dc2 0x1401080e10aba 0x5603280090046 0x51c04c809f01b1) (w 0x4340b880150dea 0x94c091800d0142 0x184c00282350492 0x38443385850d76)) (q (w 0x6426980230a36 0x24010801b0dc2 0x462002c0650aba 0x4243e880a10016) (w 0x1b4c055871f01ba 0x140af816d0e02 0x6426980650aba 0x4c010801b0dc2))) (q (q (w 0x162a001c0090006 0xafc01340058312 0x2618a85a30aa6 0x361b280590529) (w 0x1bb2009c4070e91 0x5ea00ac6fb005a 0x128200cc1ad0126 0x80c2f9888d0b82)) (q (w 0x43c079806d068a 0x1640bb800d019a 0xf240a780d2801b 0x1984082827a8043) (w 0x3bc2f885ef0f1a 0x3a405a87388047 0x9e0ba804e804b 0x1caa012c75d0049)))) (q (q (q (w 0x4e43a2402981d2 0x4e00987308057 0xbe2bd818f0b15 0x14a016c1910059) (w 0x98406780470336 0x1c7c00e817b035a 0x61c0c8874b0016 0x4c46680250236)) (q (w 0xbc0148749002e 0xa63a480250236 0x1bd43f1802d0e01 0xd5c0bd807b008e) (w 0x181c39c800b0e3e 0x46c0c3819100b6 0x1cb40098749004a 0x1d24012811b005e))) (q (q (w 0xa63a4840b0052 0x1d7401481370025 0xb620587348053 0xbe3a480170e89) (w 0x4c01781390e3d 0x5c01640338052 0x1bac2258008805b 0x1ccc09d800d014e)) (q (w 0xb6c15f82130826 0xa426180330af6 0x17aa004c0250e92 0x191c32585d907b6) (w 0x1984329875b001e 0x17bc2f983c50786 0x3401380f301a6 0x130c02c80a70296))))))) (q (q (q (q (q (q (w 0x84c3ff400f86ae 0x19c0114027857e 0x84013856701f6 0xd5c2618059004a) (w 0xa43ea8749057e 0x189a011c0330026 0x7c44b850d0bda 0xe405e825f0d42)) (q (w 0x67c0d282a70552 0x8c39f80fb0336 0x3c39682bf0426 0x164019857b0a36) (w 0xa401783570986 0x3e3a480250026 0x1cfc109815d0e55 0x17cc329805f0682))) (q (q (w 0x943a4800d01e6 0x130c02c80330026 0xafc19c400d8052 0x1d2a00fc13b0e5a) (w 0x7c006872d003a 0x94019800f05d2 0x52006c02f0e92 0x5639682bf0426)) (q (w 0x9c418b82530381 0xafc15382a9017a 0x1d2200ec57b0a36 0x7e0198025002a) (w 0x1e3434280611039 0x204085860d0186 0x5dc07d819f0b92 0x9428d8021003e)))) (q (q (q (w 0x1f541ab84c300b2 0x7e0098029005e 0x28c00a881d01f5 0xbb417b801f0152) (w 0x164006800f05f2 0x1f543a480250066 0x360098029005e 0x3e0d7840b02a9)) (q (w 0x94004801d0cc9 0x3ec0cd87490066 0x6bc009802900b2 0x94006802d001e) (w 0x4c05287490066 0x1d22004c7490df2 0x6b2004c0090062 0x360cd86d3032a))) (q (q (w 0x1a004c0030011 0x5ec01b815b02fe 0x62c0c3804b035a 0xc3a4400f822a) (w 0x1200ac4070027 0x3d2002c009010e 0x2c4063401d802a 0x16cc00e401f815e)) (q (w 0x7e004801e8043 0x6ac08380350309 0x2400740238012 0xd2c281848c801f) (w 0x742ca8163025a 0x5439840258012 0x9e075801c802b 0x12014c1490025))))) (q (q (q (q (w 0x1601283ed118e 0x1b72012c0310025 0x3c396402d8b5e 0x240098029010e) (w 0x1c94303813e801f 0x5c270800f0272 0x5401280290026 0x14068400f8012)) (q (w 0x4c08a80870312 0x92002c009001e 0x1600280150272 0x3c00285af0e81) (w 0x160098017003a 0x1c7c00286f90025 0x7c0118006800b 0x3540848157022a))) (q (q (w 0x120a007c0090026 0x14009857b01aa 0x62400740158012 0x101c194400f8026) (w 0x7e0098015003a 0x8e3a087d50dfd 0xa6009802d0039 0x1c06b85af0045)) (q (w 0xa4396807f025e 0x7400a801f0042 0x4240ab857b002e 0x14007801301aa) (w 0x1600986f90012 0x31a007c0090171 0x2406e40158012 0x7e00480fe803b)))) (q (q (q (w 0x2ea010c0090161 0x2408440238012 0xb600481128053 0x47a017c0090189) (w 0x2409440318012 0xd6004812a8067 0x201bc00901ed 0x2409740018012)) (q (w 0xee00481328073 0x56201ec0090281 0x240b4403f8012 0x10e00480868083) (w 0x11200dc0090035 0x240e340458012 0x8401180068013 0xc5a010c039000f))) (q (q (w 0x12dc0a680550122 0x65c022402386ae 0xf40038035005a 0x10c08d817d0082) (w 0xcac3a5840b0262 0x8c006402d8026 0x33c25b83570022 0x10c08d84070e62)) (q (w 0x1cfc00980170e8a 0x2c01680250e3e 0x2c01685b1000a 0x2c0108032801b) (w 0x363968013001a 0x640d6819d000d 0x46c02d81870082 0x340098043002e)))))) (q (q (q (w 0xfac2a9803a8023 0x1d2c017801f001e 0x2c00680130086 0x2c00887470b5e) (w 0x15ec0048030801f 0x34009800b001e 0x26009840b0e72 0x4a006c0a50001)) (q (w 0x1b84000802b002e 0x1c7c013872d0036 0x600480050e72 0x1401f800d0dc1) (w 0xe40c040058012 0xdc00a874b000e 0xa4002872d003a 0x600587390002))) (w 0x80030eb9 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h63 h64 h81 h95 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2732398 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1077 21),(R u108 Z2206 108),Z3467⟩,⟨Z400,Z1319,Z2565,Z3764⟩,⟨Z648,Z1529,(R Z2802 u117 117),(R (R Z3980 u63 63) u127 127)⟩,⟨Z921,(R u101 Z1891 101),(R u121 Z3041 121),Z921⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1132 21),(R u101 Z2317 101),Z3546⟩,⟨Z460,(R Z1366 u28 28),Z2636,Z3820⟩,⟨Z746,Z1551,Z2898,Z4070⟩,⟨Z944,(R u37 Z1959 37),(R (R Z3206 u122 122) u128 128),Z944⟩⟩,⟨⟨(R u65 Z129 65),Z1206,Z2369,Z3610⟩,⟨Z515,Z1429,Z2656,Z3874⟩,⟨Z782,Z1712,(R u57 Z2926 57),Z4150⟩,⟨Z982,Z2011,Z3318,Z982⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1239 57),(R Z2429 u127 127),Z3716⟩,⟨Z557,(R u85 Z1481 85),Z2684,(R (R Z3939 u63 63) u127 127)⟩,⟨Z815,Z1810,(R u57 Z2950 57),Z815⟩,⟨Z1031,(R u121 (R u106 Z2096 106) 121),Z3385,Z1031⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u108 (R u106 Z2253 106) 108),Z3506⟩,⟨Z405,(R Z1336 u122 122),Z2586,Z3782⟩,⟨Z671,Z1536,Z2812,Z4026⟩,⟨Z925,(R u37 Z1910 37),(R u108 Z3098 108),Z925⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1144 21),Z2329,Z3564⟩,⟨Z473,(R Z1389 u95 95),Z2643,Z3825⟩,⟨Z752,(R Z1577 u63 63),(R Z2909 u128 128),Z4076⟩,⟨Z956,(R u37 Z1969 37),(R u64 Z3275 64),Z956⟩⟩,⟨⟨Z149,Z1217,(R u106 Z2373 106),Z3639⟩,⟨Z519,Z1435,Z2662,Z3896⟩,⟨Z789,(R (R Z1737 u33 33) u42 42),(R u121 Z2936 121),(R (R Z4166 u63 63) u127 127)⟩,⟨Z989,(R u36 Z2029 36),Z3323,Z989⟩⟩,⟨⟨Z305,(R u57 Z1251 57),(R u64 Z2443 64),Z3733⟩,⟨Z567,Z1500,(R Z2696 u100 100),Z3946⟩,⟨Z820,(R u36 Z1822 36),Z2999,Z820⟩,⟨Z1039,(R u108 (R u106 Z2154 106) 108),Z3403,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1108 85),(R u108 (R Z2274 u100 100) 108),Z3514⟩,⟨(R u1 Z415 1),(R Z1340 u122 122),(R Z2592 u122 122),Z3792⟩,⟨Z707,Z1540,Z2839,(R (R Z4033 u63 63) u127 127)⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),(R u121 Z3150 121),(R Z930 u81 81)⟩⟩,⟨⟨Z113,(R u85 Z1171 85),(R Z2354 u42 42),Z3572⟩,⟨(R u106 Z495 106),(R Z1393 u95 95),Z2647,Z3859⟩,⟨Z763,Z1643,(R u57 Z2917 57),(R (R Z4132 u63 63) u127 127)⟩,⟨Z967,(R u101 Z1985 101),(R u64 Z3279 64),Z967⟩⟩,⟨⟨(R u36 Z156 36),Z1222,Z2383,Z3653⟩,⟨Z528,Z1441,(R u36 Z2666 36),Z3916⟩,⟨Z796,Z1765,(R u121 Z2940 121),Z796⟩,⟨(R Z1011 u28 28),Z2051,Z3328,(R Z1011 u28 28)⟩⟩,⟨⟨Z333,(R u121 Z1274 121),Z2488,Z3752⟩,⟨(R (R Z590 u28 28) u44 44),Z1512,(R Z2777 u53 53),Z3958⟩,⟨Z883,(R (R u36 Z1842 36) u44 44),(R u57 Z3013 57),Z883⟩,⟨(R u21 Z1046 21),(R (R u106 Z2168 106) u122 122),Z3433,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1112 85),(R u37 Z2291 37),Z3522⟩,⟨(R u65 Z446 65),(R Z1362 u28 28),Z2616,Z3814⟩,⟨Z722,Z1544,(R (R Z2858 u117 117) u127 127),Z4050⟩,⟨(R Z934 u81 81),(R u101 Z1939 101),Z3192,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),Z1188,(R u106 Z2362 106),Z3601⟩,⟨(R u106 Z504 106),Z1424,Z2651,Z3863⟩,⟨(R Z776 u95 95),(R (R Z1655 u95 95) u128 128),(R u57 Z2921 57),(R (R Z4140 u63 63) u127 127)⟩,⟨Z971,(R u101 Z1995 101),(R u64 Z3283 64),Z971⟩⟩,⟨⟨(R u36 Z161 36),Z1227,(R Z2408 u63 63),Z3661⟩,⟨Z551,(R u21 Z1449 21),Z2677,Z3924⟩,⟨Z809,(R u36 Z1774 36),(R u121 Z2944 121),Z809⟩,⟨Z1018,Z2064,Z3340,Z1018⟩⟩,⟨⟨Z346,(R Z1310 u28 28),Z2541,Z3759⟩,⟨Z634,Z1519,Z2793,Z3966⟩,⟨Z899,(R u37 Z1875 37),(R u121 Z3028 121),Z899⟩,⟨(R u85 Z1062 85),(R Z2193 u44 44),Z3445,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1078 21),Z2222,Z3498⟩,⟨Z402,Z1325,Z2567,Z3775⟩,⟨(R Z666 u69 69),Z1530,(R Z2803 u117 117),Z4018⟩,⟨Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3052,Z922⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R u101 Z2320 101),Z3547⟩,⟨Z462,Z1369,Z2639,Z3821⟩,⟨Z747,Z1554,(R Z2906 u128 128),Z4071⟩,⟨Z945,(R u37 Z1960 37),(R (R Z3207 u122 122) u128 128),Z945⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2370,Z3613⟩,⟨Z516,Z1431,(R u36 Z2657 36),Z3875⟩,⟨Z783,(R u36 Z1724 36),(R u57 Z2927 57),Z4151⟩,⟨(R Z983 u81 81),(R u36 Z2016 36),Z3319,(R Z983 u81 81)⟩⟩,⟨⟨Z291,(R u57 Z1242 57),(R Z2432 u127 127),Z3721⟩,⟨Z558,(R u85 Z1490 85),Z2686,Z3940⟩,⟨Z817,Z1811,(R u57 Z2951 57),Z817⟩,⟨Z1036,(R u121 (R u106 Z2100 106) 121),Z3386,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1103 85),(R u108 (R u106 Z2261 106) 108),Z3508⟩,⟨Z406,(R Z1337 u122 122),(R Z2588 u122 122),Z3783⟩,⟨Z689,Z1537,Z2813,Z4027⟩,⟨Z927,(R u37 Z1911 37),(R (R Z3100 u122 122) u128 128),Z927⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),Z2333,Z3568⟩,⟨(R Z481 u42 42),(R Z1390 u95 95),Z2644,Z3830⟩,⟨Z757,Z1606,(R Z2910 u128 128),Z4077⟩,⟨(R Z957 u17 17),(R u37 Z1970 37),(R u64 Z3276 64),(R Z957 u17 17)⟩⟩,⟨⟨(R u36 Z150 36),Z1218,(R u106 Z2374 106),Z3641⟩,⟨Z520,Z1437,(R u36 Z2663 36),Z3900⟩,⟨Z790,(R u106 Z1755 106),(R u121 Z2937 121),(R (R Z4167 u63 63) u127 127)⟩,⟨Z990,(R u36 Z2030 36),Z3324,Z990⟩⟩,⟨⟨(R Z323 u5 5),(R u121 Z1265 121),(R u64 Z2445 64),Z3741⟩,⟨(R Z587 u44 44),Z1506,Z2753,Z3952⟩,⟨Z822,(R u36 Z1825 36),(R u57 Z3001 57),Z822⟩,⟨Z1040,(R u108 (R u106 Z2156 106) 108),Z3412,Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R u37 Z2284 37),Z3515⟩,⟨Z429,Z1341,(R Z2593 u122 122),Z3810⟩,⟨Z718,Z1541,Z2842,Z4035⟩,⟨(R Z931 u81 81),(R u101 Z1936 101),(R (R Z3155 u117 117) u127 127),(R Z931 u81 81)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1180 u95 95),(R u106 Z2356 106),Z3578⟩,⟨(R u106 Z501 106),Z1421,Z2648,Z3860⟩,⟨(R Z771 u95 95),Z1646,(R u57 Z2918 57),Z4133⟩,⟨Z968,(R u101 Z1986 101),(R u64 Z3280 64),Z968⟩⟩,⟨⟨Z158,Z1223,Z2387,Z3656⟩,⟨Z531,Z1443,(R u36 Z2667 36),(R (R Z3917 u63 63) u127 127)⟩,⟨Z805,(R u36 Z1770 36),(R u121 Z2941 121),Z805⟩,⟨(R Z1013 u28 28),Z2053,Z3335,(R Z1013 u28 28)⟩⟩,⟨⟨Z334,(R u121 Z1277 121),(R u57 Z2490 57),Z3753⟩,⟨(R (R Z591 u28 28) u44 44),Z1513,Z2790,Z3959⟩,⟨Z894,(R (R u36 Z1843 36) u44 44),(R u57 Z3014 57),Z894⟩,⟨(R u21 Z1050 21),Z2170,Z3436,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1129,Z2299,Z3524⟩,⟨(R u65 Z450 65),(R Z1363 u28 28),Z2618,Z3816⟩,⟨Z723,Z1545,Z2859,Z4057⟩,⟨Z936,(R u101 Z1940 101),Z3193,Z936⟩⟩,⟨⟨(R u65 Z125 65),Z1194,Z2365,Z3604⟩,⟨(R u106 Z505 106),Z1425,(R u36 Z2653 36),Z3864⟩,⟨Z777,(R (R Z1656 u95 95) u128 128),(R u57 Z2922 57),Z4141⟩,⟨Z972,(R u101 Z1996 101),(R u64 Z3284 64),Z972⟩⟩,⟨⟨Z173,Z1228,Z2412,Z3663⟩,⟨Z554,(R u21 Z1461 21),Z2678,Z3933⟩,⟨Z811,Z1785,(R (R u121 Z2945 121) u122 122),Z811⟩,⟨Z1020,(R u57 Z2076 57),Z3341,Z1020⟩⟩,⟨⟨(R Z352 u69 69),(R Z1311 u28 28),Z2560,Z3760⟩,⟨(R Z644 u5 5),Z1522,Z2794,Z3973⟩,⟨Z901,(R u37 Z1879 37),(R u121 Z3029 121),Z901⟩,⟨(R u85 Z1066 85),(R Z2194 u44 44),Z3452,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1079 21),(R u108 (R u106 Z2250 106) 108),Z3500⟩,⟨Z403,Z1328,Z2580,Z3776⟩,⟨(R Z669 u69 69),Z1532,(R Z2804 u117 117),Z4019⟩,⟨Z923,(R u37 Z1906 37),(R (R Z3076 u28 28) u44 44),Z923⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),(R u101 Z2322 101),Z3548⟩,⟨Z470,Z1375,Z2641,Z3823⟩,⟨Z749,Z1559,(R Z2907 u128 128),Z4072⟩,⟨Z946,(R u37 Z1961 37),(R Z3209 u122 122),Z946⟩⟩,⟨⟨Z139,Z1215,Z2371,Z3620⟩,⟨Z517,Z1432,Z2658,Z3881⟩,⟨Z784,(R u36 Z1728 36),(R u57 Z2928 57),(R (R Z4153 u63 63) u127 127)⟩,⟨(R Z985 u81 81),(R u36 Z2022 36),Z3321,(R Z985 u81 81)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1245 57),Z2435,Z3722⟩,⟨Z560,(R u85 Z1493 85),Z2688,Z3943⟩,⟨Z818,(R (R Z1813 u97 97) u100 100),(R u57 Z2953 57),Z818⟩,⟨Z1037,(R u108 (R u106 Z2144 106) 108),Z3390,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1106 85),(R u108 (R u106 Z2262 106) 108),Z3509⟩,⟨(R u1 Z408 1),(R Z1338 u122 122),(R Z2589 u122 122),Z3784⟩,⟨Z695,Z1538,(R (R Z2830 u53 53) u63 63),Z4030⟩,⟨Z928,(R u37 Z1913 37),(R u121 Z3137 121),Z928⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1167 85),Z2344,Z3569⟩,⟨(R Z484 u42 42),Z1391,Z2645,Z3854⟩,⟨Z759,(R u64 Z1610 64),(R Z2911 u128 128),(R (R Z4078 u63 63) u127 127)⟩,⟨(R Z959 u17 17),(R u37 Z1971 37),(R u64 Z3277 64),(R Z959 u17 17)⟩⟩,⟨⟨(R u36 Z151 36),Z1219,Z2375,Z3651⟩,⟨Z521,Z1438,(R u36 Z2664 36),Z3903⟩,⟨Z794,(R u106 Z1758 106),(R u121 Z2938 121),Z794⟩,⟨Z995,Z2045,Z3325,Z995⟩⟩,⟨⟨(R Z326 u5 5),(R u121 Z1268 121),(R Z2457 u44 44),Z3746⟩,⟨(R (R Z588 u28 28) u44 44),Z1507,Z2770,Z3953⟩,⟨Z823,(R u36 Z1828 36),(R u57 Z3002 57),Z823⟩,⟨Z1041,(R u108 (R u106 Z2158 106) 108),Z3417,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1110 85),(R u37 Z2285 37),Z3517⟩,⟨(R u65 Z434 65),Z1355,Z2594,Z3811⟩,⟨Z719,Z1542,Z2851,Z4042⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),Z3158,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),Z1182,Z2359,Z3579⟩,⟨Z502,Z1422,Z2649,Z3861⟩,⟨(R Z773 u95 95),(R Z1653 u95 95),(R u57 Z2919 57),Z4134⟩,⟨Z969,(R u101 Z1987 101),(R u64 Z3281 64),Z969⟩⟩,⟨⟨(R u36 Z159 36),Z1225,Z2389,Z3658⟩,⟨Z532,Z1444,Z2674,Z3919⟩,⟨Z806,(R u36 Z1771 36),(R u121 Z2942 121),Z806⟩,⟨(R Z1014 u28 28),Z2057,Z3337,(R Z1014 u28 28)⟩⟩,⟨⟨Z335,Z1288,(R u121 Z2516 121),Z3754⟩,⟨(R u108 Z598 108),Z1517,Z2791,(R (R Z3960 u63 63) u127 127)⟩,⟨Z897,(R (R u36 Z1844 36) u44 44),(R u57 Z3015 57),Z897⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2191 u44 44),Z3437,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u21 Z1130 21),(R u101 Z2304 101),Z3525⟩,⟨Z455,(R Z1364 u28 28),Z2619,Z3817⟩,⟨Z724,Z1546,(R u64 Z2874 64),Z4058⟩,⟨Z941,(R u101 Z1941 101),Z3204,Z941⟩⟩,⟨⟨(R u65 Z127 65),Z1200,(R u106 Z2367 106),Z3606⟩,⟨Z512,Z1426,Z2654,Z3866⟩,⟨Z778,(R (R Z1657 u95 95) u128 128),(R u57 Z2923 57),Z4144⟩,⟨Z980,(R u101 Z1997 101),(R u64 (R Z3288 u63 63) 64),Z980⟩⟩,⟨⟨(R Z189 u100 100),Z1230,Z2417,Z3665⟩,⟨Z555,Z1470,Z2680,Z3936⟩,⟨Z812,(R Z1791 u33 33),(R u57 Z2947 57),Z812⟩,⟨Z1028,(R u57 Z2080 57),Z3375,Z1028⟩⟩,⟨⟨Z353,(R Z1312 u28 28),Z2562,Z3762⟩,⟨Z645,Z1526,Z2796,Z3974⟩,⟨Z903,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3039 121),Z903⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2195 u44 44),Z3458,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1080 21),(R u108 (R u106 Z2252 106) 108),Z3505⟩,⟨Z404,Z1331,Z2583,Z3780⟩,⟨(R Z670 u69 69),Z1533,Z2806,Z4024⟩,⟨Z924,(R u37 Z1908 37),(R u108 Z3086 108),Z924⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),Z2325,Z3563⟩,⟨Z471,(R Z1388 u95 95),Z2642,Z3824⟩,⟨Z751,(R Z1575 u63 63),Z2908,Z4075⟩,⟨Z954,(R u37 Z1962 37),(R (R Z3210 u122 122) u128 128),Z954⟩⟩,⟨⟨Z141,Z1216,(R u106 Z2372 106),Z3632⟩,⟨Z518,Z1433,(R u36 Z2661 36),Z3887⟩,⟨Z788,Z1731,(R u121 Z2935 121),(R (R Z4164 u63 63) u127 127)⟩,⟨(R Z988 u81 81),(R u36 Z2028 36),Z3322,(R Z988 u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1248 57),(R u64 Z2438 64),Z3724⟩,⟨Z565,(R Z1496 u95 95),Z2691,Z3945⟩,⟨Z819,(R u36 Z1819 36),(R u57 Z2955 57),Z819⟩,⟨Z1038,(R u108 (R u106 Z2145 106) 108),Z3399,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1107 85),(R u108 (R u106 Z2265 106) 108),Z3512⟩,⟨(R u1 Z411 1),(R Z1339 u122 122),(R Z2591 u122 122),Z3789⟩,⟨Z697,Z1539,Z2838,Z4031⟩,⟨Z929,(R u101 Z1932 101),(R u121 Z3138 121),Z929⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1168 85),Z2345,Z3570⟩,⟨(R u106 Z492 106),(R Z1392 u95 95),Z2646,Z3858⟩,⟨Z761,(R u64 Z1615 64),(R u57 Z2914 57),Z4129⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),(R u64 Z3278 64),(R Z962 u17 17)⟩⟩,⟨⟨Z155,Z1221,Z2382,Z3652⟩,⟨Z522,Z1439,Z2665,Z3910⟩,⟨Z795,(R (R Z1761 u97 97) u100 100),(R u121 Z2939 121),Z795⟩,⟨Z1001,Z2047,Z3327,Z1001⟩⟩,⟨⟨Z331,(R u121 Z1271 121),(R Z2485 u128 128),Z3750⟩,⟨(R (R Z589 u28 28) u44 44),Z1511,(R Z2776 u53 53),Z3954⟩,⟨Z825,(R (R u36 Z1839 36) u44 44),(R u57 Z3003 57),Z825⟩,⟨(R u21 Z1044 21),(R u106 Z2161 106),Z3432,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R u37 Z2287 37),Z3521⟩,⟨(R u65 Z443 65),Z1358,Z2615,Z3813⟩,⟨Z720,Z1543,(R (R Z2856 u117 117) u127 127),(R (R Z4049 u63 63) u127 127)⟩,⟨(R Z933 u81 81),(R u101 Z1938 101),Z3183,(R Z933 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u106 Z2361 106),Z3593⟩,⟨(R u106 Z503 106),Z1423,(R u36 Z2650 36),Z3862⟩,⟨(R Z775 u95 95),(R (R Z1654 u95 95) u128 128),(R u57 Z2920 57),Z4139⟩,⟨Z970,(R u101 Z1988 101),(R u64 Z3282 64),Z970⟩⟩,⟨⟨(R u36 Z160 36),Z1226,(R Z2406 u63 63),Z3660⟩,⟨Z550,Z1445,Z2675,Z3922⟩,⟨Z807,(R u36 Z1773 36),(R u121 Z2943 121),Z807⟩,⟨(R Z1015 u28 28),(R Z2059 u100 100),Z3339,(R Z1015 u28 28)⟩⟩,⟨⟨Z343,(R Z1309 u28 28),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3756⟩,⟨Z630,Z1518,Z2792,Z3965⟩,⟨Z898,(R u37 Z1873 37),(R u121 Z3027 121),Z898⟩,⟨(R u85 Z1060 85),(R Z2192 u44 44),Z3439,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1131 21),(R u101 Z2311 101),Z3545⟩,⟨Z459,(R Z1365 u28 28),Z2630,Z3818⟩,⟨Z734,Z1547,Z2889,(R (R Z4064 u63 63) u127 127)⟩,⟨Z943,Z1958,(R (R Z3205 u122 122) u128 128),Z943⟩⟩,⟨⟨(R u65 Z128 65),Z1201,(R u106 Z2368 106),Z3609⟩,⟨Z513,Z1427,(R u36 Z2655 36),Z3868⟩,⟨Z781,(R Z1658 u128 128),(R u57 Z2925 57),(R (R Z4147 u63 63) u127 127)⟩,⟨Z981,(R u101 Z1998 101),Z3317,Z981⟩⟩,⟨⟨(R Z191 u100 100),Z1235,Z2426,Z3670⟩,⟨Z556,(R u85 Z1478 85),Z2682,Z3937⟩,⟨Z813,Z1808,(R u57 Z2948 57),Z813⟩,⟨Z1029,(R u121 (R u106 Z2093 106) 121),Z3382,Z1029⟩⟩,⟨⟨Z375,(R Z1314 u28 28),Z2563,Z3763⟩,⟨Z647,Z1527,Z2797,Z3977⟩,⟨Z920,(R u101 Z1889 101),(R u121 Z3040 121),Z920⟩,⟨Z1076,(R u108 Z2205 108),Z3460,Z1076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
