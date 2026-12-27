import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1884165 : Store4 := (node (node (node (node (node (lf 57349) (lf 186922681532436) (lf 3490121) (lf 57349)) (node (lf 86440483642843358226989070) (lf 15101321435) (lf 116558702215196) (lf 86440483642843358226989070)) (node (lf 12617973941) (lf 1958119) (lf 12617973941) (lf 12617973941)) (node (lf 125908377247941) (lf 3326211) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 9887797121271134789636) (lf 119311441764505) (lf 3539285) (lf 9887797121271134789636)) (node (lf 106113677910173) (lf 8302034753247350751392) (lf 1638472) (lf 106113677910173)) (node (lf 16711688377) (lf 140754200363192) (lf 16711688377) (lf 16711688377)) (node (lf 12101532530700077006856) (lf 3277079) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 46732801155093) (lf 6376087579) (lf 3342701) (lf 46732801155093)) (node (lf 10920940888539839889416) (lf 15973810407) (lf 116561118134336) (lf 10920940888539839889416)) (node (lf 68723839311901) (lf 1153060609606779068) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315628109) (lf 3457321) (lf 7315628109) (lf 7315628109))) (node (node (lf 117658348617879) (lf 139103053766869) (lf 3506557) (lf 117658348617879)) (node (lf 4228243495) (lf 15638257865) (lf 126458870415456) (lf 4228243495)) (node (lf 12953575583) (lf 17249050873) (lf 12953575583) (lf 12953575583)) (node (lf 53331750363153) (lf 3195197) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 78582687194285503361908741) (lf 990910679573217428) (lf 3244363) (lf 78582687194285503361908741)) (node (lf 86441664369572614550765582) (lf 15101321375) (lf 1294366) (lf 86441664369572614550765582)) (node (lf 103366442524820) (lf 1071986469257216176) (lf 103366442524820) (lf 103366442524820)) (node (lf 1630279) (lf 3547567) (lf 1630279) (lf 1630279))) (node (node (lf 82209907356971112272592904) (lf 136903762043081) (lf 3162463) (lf 82209907356971112272592904)) (node (lf 123708011454621) (lf 9445746396616225063072) (lf 1867876) (lf 123708011454621)) (node (lf 136901614280873) (lf 2072827) (lf 136901614280873) (lf 136901614280873)) (node (lf 647245) (lf 3473689) (lf 647245) (lf 647245))) (node (node (lf 117110136316053) (lf 68725987057755) (lf 3408249) (lf 117110136316053)) (node (lf 1044936280432255112) (lf 1908841) (lf 116561655005256) (lf 1044936280432255112)) (node (lf 95509714816837451367415836) (lf 140754267521214) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13758931085) (lf 3244331) (lf 13758931085) (lf 13758931085))) (node (node (lf 1261025489527685128) (lf 123709890928797) (lf 138548129792016) (lf 1261025489527685128)) (node (lf 35737416572945) (lf 15638241481) (lf 136354877866086) (lf 35737416572945)) (node (lf 1441187619047604256) (lf 17249018081) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709085556881) (lf 3244351) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 22541666164743) (lf 122610110882003) (lf 3178833) (lf 22541666164743)) (node (lf 53328528793625) (lf 1843297) (lf 116558836432926) (lf 53328528793625)) (node (lf 12752191638) (lf 2056403) (lf 12752191638) (lf 12752191638)) (node (lf 127008023109831) (lf 3244303) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1220629) (lf 136904298930389) (lf 3490145) (lf 1220629)) (node (lf 55528088969221) (lf 1603340847951945764) (lf 98967321215016) (lf 55528088969221)) (node (lf 4094124059) (lf 68726792364093) (lf 4094124059) (lf 4094124059)) (node (lf 1695949) (lf 3277083) (lf 1695949) (lf 1695949))) (node (node (lf 1237015) (lf 53332555767837) (lf 3506553) (lf 1237015)) (node (lf 163831125229612) (lf 66527500755017) (lf 136352864600136) (lf 163831125229612)) (node (lf 139100905971869) (lf 2105597) (lf 139100905971869) (lf 139100905971869)) (node (lf 6375989319) (lf 3211569) (lf 6375989319) (lf 6375989319))) (node (node (lf 1286173) (lf 139103053717661) (lf 109961363914776) (lf 1286173)) (node (lf 12953460881) (lf 15638012073) (lf 12953460881) (lf 12953460881)) (node (lf 9445602264933595480224) (lf 3187075) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14430150867) (lf 3440961) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 22541666230281) (lf 999917328870719638) (lf 3391829) (lf 22541666230281)) (node (lf 53328528777241) (lf 1585320401457348640) (lf 138549069316126) (lf 53328528777241)) (node (lf 12416622745) (lf 843863) (lf 12416622745) (lf 12416622745)) (node (lf 1646665) (lf 3195157) (lf 1646665) (lf 1646665))) (node (node (lf 29139004497941) (lf 136904298930329) (lf 3539301) (lf 29139004497941)) (node (lf 1324114368627269638) (lf 15839592677) (lf 138549740404776) (lf 1324114368627269638)) (node (lf 68723570860085) (lf 1711436585126035516) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241787981) (lf 3162407) (lf 6241787981) (lf 6241787981))) (node (node (lf 10256777031044682629126) (lf 68725718556749) (lf 3391869) (lf 10256777031044682629126)) (node (lf 7315365933) (lf 57731139051561) (lf 123159664394326) (lf 7315365933)) (node (lf 1432179870104240174) (lf 17249018049) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 14966972615) (lf 3424565) (lf 14966972615) (lf 14966972615))) (node (node (lf 51131384569869) (lf 53332690034719) (lf 86871887822876) (lf 51131384569869)) (node (lf 169328817643556) (lf 1639378441399271468) (lf 169328817643556) (lf 169328817643556)) (node (lf 55531042021381) (lf 3260675) (lf 55531042021381) (lf 55531042021381)) (node (lf 1744981) (lf 3195205) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 141838207991812) (lf 1531274456545656852) (lf 3539273) (lf 141838207991812)) (node (lf 86441664234464075638292494) (lf 123710025162959) (lf 117658213859356) (lf 86441664234464075638292494)) (node (lf 103366442524820) (lf 16040911055) (lf 103366442524820) (lf 103366442524820)) (node (lf 125358017413317) (lf 3350935) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 17043571204103) (lf 123709622509769) (lf 3244381) (lf 17043571204103)) (node (lf 123705863954577) (lf 9445746397716005191840) (lf 1736788) (lf 123705863954577)) (node (lf 16711622825) (lf 140754200232120) (lf 16711622825) (lf 16711622825)) (node (lf 8560262142083443769540) (lf 3293463) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 83418980840616371454885892) (lf 14832853203) (lf 3285391) (lf 83418980840616371454885892)) (node (lf 10920940892388331929608) (lf 15571148998) (lf 125357211287616) (lf 10920940892388331929608)) (node (lf 68723570810925) (lf 1153060608667254972) (lf 68723570810925) (lf 68723570810925)) (node (lf 14027432133) (lf 3522857) (lf 14027432133) (lf 14027432133))) (node (node (lf 1253401) (lf 139103053766813) (lf 3539325) (lf 1253401)) (node (lf 1450033) (lf 15638257833) (lf 136354475212896) (lf 1450033)) (node (lf 1564831) (lf 141304224751841) (lf 1564831) (lf 1564831)) (node (lf 12396576851988690042896) (lf 3277117) (lf 12396576851988690042896) (lf 12396576851988690042896)))) (node (node (node (lf 2617434119) (lf 972894631594852500) (lf 3260747) (lf 2617434119)) (node (lf 1318945) (lf 14967070935) (lf 92369580261406) (lf 1318945)) (node (lf 1556664) (lf 1153052362329948336) (lf 1556664) (lf 1556664)) (node (lf 56630687899719) (lf 3195149) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 97317584773257) (lf 119311441666201) (lf 3211615) (lf 97317584773257)) (node (lf 123708011454617) (lf 1876069) (lf 1884262) (lf 123708011454617)) (node (lf 136902151184553) (lf 16980599003) (lf 136902151184553) (lf 136902151184553)) (node (lf 745549) (lf 3490073) (lf 745549) (lf 745549))) (node (node (lf 117110136348821) (lf 53332555816989) (lf 3424633) (lf 117110136348821)) (node (lf 385069) (lf 66527500755045) (lf 117661166649416) (lf 385069)) (node (lf 106115557138589) (lf 140754267390142) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906611405) (lf 3260715) (lf 15906611405) (lf 15906611405))) (node (node (lf 1261025489527668744) (lf 123709890863261) (lf 86871619387416) (lf 1261025489527668744)) (node (lf 11215908654132681342992) (lf 15638241449) (lf 138553901154406) (lf 11215908654132681342992)) (node (lf 1441187618913386528) (lf 17249018049) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101206729) (lf 3277119) (lf 15101206729) (lf 15101206729)))) (node (node (node (lf 40133852209159) (lf 122610110881943) (lf 3211601) (lf 40133852209159)) (node (lf 35736342749201) (lf 53332690051153) (lf 123155906297886) (lf 35736342749201)) (node (lf 1556630) (lf 2048210) (lf 1556630) (lf 1556630)) (node (lf 117661570236615) (lf 3260687) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 15944596496403) (lf 123709622493337) (lf 3514795) (lf 15944596496403)) (node (lf 55528894275589) (lf 1603338648727093284) (lf 123156577386536) (lf 55528894275589)) (node (lf 4228341787) (lf 208915598770268) (lf 4228341787) (lf 4228341787)) (node (lf 1794253) (lf 3522845) (lf 1794253) (lf 1794253))) (node (node (lf 17044108140563) (lf 68725987057741) (lf 3539321) (lf 17044108140563)) (node (lf 3288703013) (lf 57731273269289) (lf 138551887888456) (lf 3288703013)) (node (lf 1564735) (lf 17249050849) (lf 1564735) (lf 1564735)) (node (lf 6375989263) (lf 3244337) (lf 6375989263) (lf 6375989263))) (node (node (lf 51131384569883) (lf 139103053652125) (lf 117657945423896) (lf 51131384569883)) (node (lf 105564995911824) (lf 1941613) (lf 105564995911824) (lf 105564995911824)) (node (lf 1613893) (lf 3195139) (lf 1613893) (lf 1613893)) (node (lf 14698586323) (lf 3522881) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 40133852274697) (lf 123709622509781) (lf 3424597) (lf 40133852274697)) (node (lf 35736342700049) (lf 1585320401457250336) (lf 1376296) (lf 35736342700049)) (node (lf 16711622837) (lf 2039929) (lf 16711622837) (lf 16711622837)) (node (lf 12101532530700077023300) (lf 3277077) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 46731190542357) (lf 136903761928345) (lf 3178861) (lf 46731190542357)) (node (lf 26940786663433) (lf 15571132612) (lf 116560312827956) (lf 26940786663433)) (node (lf 68723570860061) (lf 139104127525053) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315529805) (lf 3211559) (lf 7315529805) (lf 7315529805))) (node (node (lf 118208171548823) (lf 105181121517887267174711324) (lf 3416479) (lf 118208171548823)) (node (lf 3288719399) (lf 66527500509225) (lf 125358687682646) (lf 3288719399)) (node (lf 1432179320012783646) (lf 2105569) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1712209) (lf 3506485) (lf 1712209) (lf 1712209))) (node (node (lf 85835946946058649289785356) (lf 53332689936415) (lf 1277980) (lf 85835946946058649289785356)) (node (lf 169328817643540) (lf 16980484325) (lf 169328817643540) (lf 169328817643540)) (node (lf 11953868503918762827780) (lf 3285391) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 51132995510293) (lf 3227973) (lf 51132995510293) (lf 51132995510293))))) (node (node (node (node (lf 1409392645) (lf 121510599237829) (lf 3162443) (lf 1409392645)) (node (lf 86441664369572614550798358) (lf 15101321431) (lf 126454307012636) (lf 86441664369572614550798358)) (node (lf 12349513876) (lf 1958095) (lf 12349513876) (lf 12349513876)) (node (lf 125358554284229) (lf 3416479) (lf 125358554284229) (lf 125358554284229))) (node (node (lf 9961593105863934074886) (lf 136904298930391) (lf 3277149) (lf 9961593105863934074886)) (node (lf 123708011454623) (lf 9445746397716005126304) (lf 1753174) (lf 123708011454623)) (node (lf 16711622809) (lf 136904768684216) (lf 16711622809) (lf 16711622809)) (node (lf 8560226109437932765320) (lf 3375385) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 99516339658901) (lf 1810525) (lf 3482023) (lf 99516339658901)) (node (lf 10920940892388331913224) (lf 130857454854342) (lf 136352327729216) (lf 10920940892388331913224)) (node (lf 68723570810909) (lf 16846151871) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832738501) (lf 3162411) (lf 14832738501) (lf 14832738501))) (node (node (lf 18143619751945) (lf 123709890928845) (lf 3383707) (lf 18143619751945)) (node (lf 35737416622121) (lf 136904835915977) (lf 126459138850916) (lf 35737416622121)) (node (lf 1581121) (lf 17249050849) (lf 1581121) (lf 1581121)) (node (lf 15101206735) (lf 3309885) (lf 15101206735) (lf 15101206735)))) (node (node (node (lf 4764917767) (lf 990909030104334484) (lf 3293515) (lf 4764917767)) (node (lf 35736342749213) (lf 14967038159) (lf 105563719991326) (lf 35736342749213)) (node (lf 12752191638) (lf 1153052362061512880) (lf 12752191638) (lf 12752191638)) (node (lf 118211393167559) (lf 3326221) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1543675923) (lf 136903762043033) (lf 3318163) (lf 1543675923)) (node (lf 55528357437477) (lf 59930162274341) (lf 2031736) (lf 55528357437477)) (node (lf 136902151184537) (lf 2056411) (lf 136902151184537) (lf 136902151184537)) (node (lf 745551) (lf 3522841) (lf 745551) (lf 745551))) (node (node (lf 98966516727957) (lf 53332555767885) (lf 3449251) (lf 98966516727957)) (node (lf 483373) (lf 57731273498697) (lf 123158724870216) (lf 483373)) (node (lf 139101174472885) (lf 140753462083774) (lf 139101174472885) (lf 139101174472885)) (node (lf 6376005711) (lf 3309867) (lf 6376005711) (lf 6376005711))) (node (node (lf 119307280507029) (lf 139103322218653) (lf 1245208) (lf 119307280507029)) (node (lf 12953460905) (lf 16712016073) (lf 12953460905) (lf 12953460905)) (node (lf 106115691323553) (lf 17248821441) (lf 106115691323553) (lf 106115691323553)) (node (lf 14027399313) (lf 3350935) (lf 14027399313) (lf 14027399313)))) (node (node (node (lf 22541666164741) (lf 999917878962176198) (lf 3260753) (lf 22541666164741)) (node (lf 53330676293663) (lf 53332690051105) (lf 125354929586206) (lf 53330676293663)) (node (lf 12953526453) (lf 991335) (lf 12953526453) (lf 12953526453)) (node (lf 126457663258823) (lf 3522833) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 29138736029715) (lf 136904298930377) (lf 3391845) (lf 29138736029715)) (node (lf 56628003282983) (lf 13134568226422339960868) (lf 125355600674856) (lf 56628003282983)) (node (lf 1548349) (lf 208915598770236) (lf 1548349) (lf 1548349)) (node (lf 14631420108) (lf 3359007) (lf 14631420108) (lf 14631420108))) (node (node (lf 17044108140551) (lf 53332555702301) (lf 3187075) (lf 17044108140551)) (node (lf 4094042157) (lf 66527500738633) (lf 136353669906516) (lf 4094042157)) (node (lf 35738356244511) (lf 17249050817) (lf 35738356244511) (lf 35738356244511)) (node (lf 14027448519) (lf 3309873) (lf 14027448519) (lf 14027448519))) (node (node (lf 51129237020685) (lf 8265136760400524181660) (lf 123155503644696) (lf 51129237020685)) (node (lf 1482805) (lf 68726792429645) (lf 1482805) (lf 1482805)) (node (lf 55531042054213) (lf 3227907) (lf 55531042054213) (lf 55531042054213)) (node (lf 14698602707) (lf 3547567) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 40134926082057) (lf 119311441764553) (lf 3473749) (lf 40134926082057)) (node (lf 53328528744465) (lf 1585320401323032608) (lf 1474612) (lf 53328528744465)) (node (lf 12953526441) (lf 25233924200) (lf 12953526441) (lf 12953526441)) (node (lf 12101532526851584983048) (lf 3293461) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 29138736029701) (lf 8265118743802991411352) (lf 3195245) (lf 29138736029701)) (node (lf 26940786647049) (lf 15839568068) (lf 126455917625396) (lf 26940786647049)) (node (lf 68723839311925) (lf 1153060609606910172) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241755205) (lf 3260711) (lf 6241755205) (lf 6241755205))) (node (node (lf 14429659287) (lf 123709890978005) (lf 3441021) (lf 14429659287)) (node (lf 4228259887) (lf 15638257893) (lf 136353804124246) (lf 4228259887)) (node (lf 12953575583) (lf 2105537) (lf 12953575583) (lf 12953575583)) (node (lf 53331750412361) (lf 3522869) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 85837127537679366701088780) (lf 12913148743045081579550) (lf 98966515908636) (lf 85837127537679366701088780)) (node (lf 169328347742228) (lf 16980484301) (lf 169328347742228) (lf 169328347742228)) (node (lf 117111747322053) (lf 3293443) (lf 117111747322053) (lf 117111747322053)) (node (lf 186923151433796) (lf 3342661) (lf 186923151433796) (lf 186923151433796))))) (node (node (node (node (lf 4630683653) (lf 990910679573217476) (lf 3195211) (lf 4630683653)) (node (lf 86441664369572614550798350) (lf 15101321423) (lf 138548935098396) (lf 86441664369572614550798350)) (node (lf 12617949332) (lf 16040960233) (lf 12617949332) (lf 12617949332)) (node (lf 125358554316997) (lf 3457285) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 44533509398541) (lf 123709622509721) (lf 3293533) (lf 44533509398541)) (node (lf 123705863938201) (lf 9445746397715736690848) (lf 1835104) (lf 123705863938201)) (node (lf 136902151184565) (lf 1153058409375531192) (lf 136902151184565) (lf 136902151184565)) (node (lf 8560262142083443769480) (lf 3408153) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 117108525703317) (lf 53332555817045) (lf 3252619) (lf 117108525703317)) (node (lf 127555161366664) (lf 15973802182) (lf 138551351017536) (lf 127555161366664)) (node (lf 95507501207548606221221916) (lf 140754267521246) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906480325) (lf 3195179) (lf 15906480325) (lf 15906480325))) (node (node (lf 1261025489527685140) (lf 139103322218709) (lf 1179664) (lf 1261025489527685140)) (node (lf 35737416605737) (lf 16712016101) (lf 138553766936676) (lf 35737416605737)) (node (lf 1441187619047702560) (lf 141304224555201) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101206733) (lf 3211583) (lf 15101206733) (lf 15101206733)))) (node (node (node (lf 1122313) (lf 1761367) (lf 3342667) (lf 1122313)) (node (lf 35736342749209) (lf 14967038111) (lf 109961766567966) (lf 35736342749209)) (node (lf 1507478) (lf 1153051262549885104) (lf 1507478) (lf 1507478)) (node (lf 127008023060679) (lf 3162383) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1812111379) (lf 123709622493385) (lf 3408225) (lf 1812111379)) (node (lf 55528894308389) (lf 1603340847951945796) (lf 2064508) (lf 55528894308389)) (node (lf 4228358203) (lf 2072701) (lf 4228358203) (lf 4228358203)) (node (lf 181425459019852) (lf 3244315) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 116560313385109) (lf 68725987057749) (lf 3473785) (lf 116560313385109)) (node (lf 483375) (lf 57731273498665) (lf 126457259802696) (lf 483375)) (node (lf 139101174472861) (lf 17249050873) (lf 139101174472861) (lf 139101174472861)) (node (lf 5436465167) (lf 3178801) (lf 5436465167) (lf 5436465167))) (node (node (lf 10404369013426366930962) (lf 139103053717709) (lf 92369177608216) (lf 10404369013426366930962)) (node (lf 11879653521) (lf 16712016041) (lf 11879653521) (lf 11879653521)) (node (lf 7121298999747529801888) (lf 3162371) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101206673) (lf 3408193) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 40133852209157) (lf 999917878962176150) (lf 3293521) (lf 40133852209157)) (node (lf 35736342732825) (lf 53332555735073) (lf 126454441230366) (lf 35736342732825)) (node (lf 12416622761) (lf 991319) (lf 12416622761) (lf 12416622761)) (node (lf 126458200178887) (lf 3178773) (lf 126458200178887) (lf 126458200178887))) (node (node (lf 46730922074131) (lf 123709622395033) (lf 3457381) (lf 46730922074131)) (node (lf 56627600613383) (lf 130307766132933) (lf 126455112319016) (lf 56627600613383)) (node (lf 68723839311931) (lf 208915598639164) (lf 68723839311931) (lf 68723839311931)) (node (lf 5436448837) (lf 3522847) (lf 5436448837) (lf 5436448837))) (node (node (lf 47830836387863) (lf 68725987057693) (lf 3219847) (lf 47830836387863)) (node (lf 7315267629) (lf 66527500738601) (lf 138552693194836) (lf 7315267629)) (node (lf 35738356146207) (lf 2105593) (lf 35738356146207) (lf 35738356146207)) (node (lf 14966989007) (lf 3391797) (lf 14966989007) (lf 14966989007))) (node (node (lf 51131384569877) (lf 1826911) (lf 136349643374616) (lf 51131384569877)) (node (lf 33538661720085) (lf 68726792429613) (lf 33538661720085) (lf 33538661720085)) (node (lf 55531042086981) (lf 3252619) (lf 55531042086981) (lf 55531042086981)) (node (lf 119861130461395) (lf 3178821) (lf 119861130461395) (lf 119861130461395)))) (node (node (node (lf 9887797121270329483268) (lf 136903762043093) (lf 3490133) (lf 9887797121270329483268)) (node (lf 53330676293657) (lf 9445746397716005191888) (lf 1572928) (lf 53330676293657)) (node (lf 12953526425) (lf 140754200363224) (lf 12953526425) (lf 12953526425)) (node (lf 12101532530700077023240) (lf 3162391) (lf 12101532530700077023240) (lf 12101532530700077023240))) (node (node (lf 46730922074117) (lf 6376104027) (lf 3309933) (lf 46730922074117)) (node (lf 10920940892388331929636) (lf 1892455) (lf 109964048269376) (lf 10920940892388331929636)) (node (lf 68723839311917) (lf 1153060609606910140) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315497029) (lf 3326247) (lf 7315497029) (lf 7315497029))) (node (node (lf 14429708439) (lf 123709890977949) (lf 3473789) (lf 14429708439)) (node (lf 3288719375) (lf 16712016103) (lf 125359358771296) (lf 3288719375)) (node (lf 1581247) (lf 17248821441) (lf 1581247) (lf 1581247)) (node (lf 53331750395977) (lf 3178813) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 8117414157133615890572) (lf 123710025195735) (lf 105563585773596) (lf 8117414157133615890572)) (node (lf 1387141674136010772) (lf 138554371768524) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 125908377215173) (lf 3318163) (lf 125908377215173) (lf 125908377215173)) (node (lf 186923151433748) (lf 3408201) (lf 186923151433748) (lf 186923151433748))))))
set_option maxRecDepth 65536 in
private def p1884165 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d2276c35f0551 0x116c22c443588b6 0x60a217c42f09df 0xcac19e820705f6) (w 0xca419e44f183e6 0x13d602d821689e7 0x13ca1dec4430779 0x8e426644f7869e)) (q (w 0x8dc26844cd8476 0x11d2266c4cd09c6 0x133423b8471046a 0xca41aa834088e3) (w 0x13e622b8406899b 0xf6227dc14d0999 0xc041a443d9889a 0x125c24c832902be))) (q (q (w 0x13f622d8418892f 0x3f2218c4330861 0x113420d44ff87ae 0x1406194833e8837) (w 0x12021bdc37b0725 0xaa2024c47d0092 0xdfc1d1439383d6 0xf34216840c86ff)) (q (w 0xd021d1c0d1035e 0x1f403d8245026a 0x11f60a8834080f7 0x12ea240c28f09e9) (w 0x1160248045008e 0xd0a023c45b07ad 0xf6a024c27305fa 0x3f4139c41f0866)))) (q (q (q (w 0x8ec26e44bb8402 0x8b4265422b8456 0x11f2115c22b09a2 0x10cc20f44cb8652) (w 0xfc4226844a883f 0xf361e680d087e3 0x1222225c26d08f9 0x117202dc4a500b6)) (q (w 0x51419b80fb07b2 0x5aa0a2c03904ae 0xaea1ecc0e30116 0x254235417f82fe) (w 0x11ae1ab831e889b 0xdd223ec329068d 0xc1e484dd888e 0xc26e840889eb))) (q (q (w 0xbcc19a44dd835e 0xe1422c83368a07 0x10be217833688b3 0xe02282c3570641) (w 0x10640fe43818706 0xcac1894383870a 0x130c0ba84be8833 0x10be21782988987)) (q (w 0x1002283c21f063d 0xe241d644018866 0x14260ba81fc875b 0xccc101841b08b9) (w 0xae415d82f302e6 0x118420f81fe8837 0x104127813d066e 0xddc1ba8002883f))))) (q (q (q (q (w 0xdde08d832086eb 0x3f21e1c3890785 0xe241ee445d8082 0x1176210845d0713) (w 0x412230c4f501a1 0xf2406844f58236 0x142e00e819c8793 0x41a204c409035d)) (q (w 0xbec15c450d82a2 0x116e22d83a68a1f 0x46c086451187ae 0x27c04c847e8a27) (w 0x145e27e83a68a2b 0xdbe1b8836f0005 0x2bc035845b09fd 0xf0622283c086e3))) (q (q (w 0xd2222dc2510531 0x91410443498652 0x7403444ff8062 0x146e01e806a8a33) (w 0x147605782d90181 0xe161c283d701f5 0x85a1ebc01d0a39 0x13e4215451f83e2)) (q (w 0x3f2215c27d035e 0xc921eec3f507ba 0xbb419244f9843e 0xda411283228a43) (w 0x14960ba82008a47 0x149e0af82850695 0xc8a1fcc45707f1 0x174087452986d2)))) (q (q (q (w 0x79414182a68a57 0x10de22284368a5b 0x149a297c15f0215 0xc041a3452786be) (w 0xe061c08002868f 0xfca298c2fb0579 0x57c08643f387ea 0x14d613382088a67)) (q (w 0x139a1dbc3f5076d 0x14ca273c4d302ea 0xdf40014533822a 0xdce1b9800286fb) (w 0x22001c3790005 0xf140684009870e 0xe1e1e380d086f3 0x6ba068c3cb01a1))) (q (q (w 0x101c0d743c5880a 0xf2e20581ae878f 0x6ba202c40d035d 0x11941da41af881e) (w 0x262228008876b 0xeca1d5c4330755 0xfd41ca43b387ea 0xe3e22a838e872b)) (q (w 0xee21cfc455073d 0x115421443b988aa 0xde622a837887eb 0xe2a1e2c4550789) (w 0x115c1cc438b88ae 0xf8622b83e08733 0xdca203c4570879 0x115c1c3437388ae)))))) (q (q (q (q (q (w 0xf1e22b83c6870f 0x10521fdc44707f5 0x110c001440b8886 0x34622180d08007) (w 0xe721e5c4430795 0x10b420b439d885a 0x103e2168426881b 0x10121bec42d06f9)) (q (w 0xfb41df4405885a 0xe361f6838c877f 0x3f20d9c1b309e1 0x2bc07c43ed815e) (w 0xac220bc047082b 0xfc40b34427886a 0x35c0df83a28853 0xa7a0dfc2b10566))) (q (q (w 0xb02216c28703ca 0x5cc10644338602 0x110e10e820a887b 0x111603585170405) (w 0xc8a223c2510076 0x2dc2304455843e 0xca41a540b5816a 0x115e13c8298816f)) (q (w 0xe8602c80030741 0x30c01f80370016 0xf0c1d6806b00d2 0x94401d81fe88cb) (w 0x14de08a810089e3 0x45402f815d0219 0x115e1238456821b 0x41a29cc05300cd)))) (q (q (q (w 0x3441f1453b8062 0x14ec035453d8292 0xa3c0b080b68a7f 0xc1cd454186aa) (w 0xac4058817a8737 0xcc03e4543855e 0x1516025810680fb 0x2da2a3c1cb0681)) (q (w 0x5840b8454986aa 0x5ba2a5c35502e3 0x43428a416f822a 0x153e29b848c8a9b) (w 0x222a8c15d02dd 0x2c400a803f02f2 0x4402a80688013 0x2442a68478807f))) (q (q (w 0xc5427541798132 0x7240c1454d831e 0x1fe025807f041a 0x12c0e4c21d0411) (w 0x7c423f84bf0413 0xad400a817a8aa7 0x4ec19b4555818a 0x153e2a8854e8277)) (q (w 0x152a1aac3550a01 0x244045848902a2 0x152e0bc809f093e 0x104a26ec05509b9) (w 0x2c0604551878e 0xf0c1d6801100d2 0x54429d81fe8aaf 0x156618e844909fa))))) (q (q (q (q (w 0x152613b815f0a91 0x11fa2adc55103c5 0x64074806b0076 0x156e22983ad0ab6) (w 0xd442aec163016d 0x115c27884790abf 0x7342ac85490ab6 0x152c14e829904ee)) (q (w 0x13f4228843101c6 0x11241c181770332 0x43424c454b863a 0x152e2a584ae8ab3) (w 0x3ac17c840707a1 0x5d42a0848e8ab7 0x24418e84490706 0x150426183828a83))) (q (q (w 0x150604f831d0892 0x13f42a084e703f9 0xbe22a0c31d0892 0xa622b0c3c50876) (w 0xc7422884310a92 0x115c2af848e8a93 0x130c07481e30aa2 0x7340bb82770a92)) (q (w 0xe0c0ba829d0532 0xc7422484510862 0x152c2a0838309ce 0x302261c31d0892) (w 0x5342a744e7802a 0x5342a284908a83 0x27c04585408a8b 0x9c42a945498122)))) (q (q (q (w 0x27c04c84c10a2a 0x152625781990a92 0x2440bc810d0a89 0x9c40a8807e8a8b) (w 0x1514260851503e2 0x158203fc09f0116 0xd740b8454581ae 0x3ac1bc83ce82e3)) (q (w 0x153e00382b48a97 0x152403f8559098d 0x130c071809f0122 0x104c1fc854280ff) (w 0x63c10a454983c6 0xbe606b82f88aa3 0x78c20984070a92 0x112421a8199039a))) (q (q (w 0x6dc0dd82ae8a93 0xc7422484350a92 0x5ec1c083fc836f 0x4540814549800e) (w 0x6403580310abf 0x114c1d6814d036e 0x1144218829d0532 0x87410b4563863a)) (q (w 0xd4423e456583e2 0x1e003806a8acf 0x1a426080510ac9 0x158c0db801901d2) (w 0xa742618453075a 0x10c403f829904ee 0x14da0dbc31d08a2 0x78425f4563829a))))))) (q (q (q (q (q (q (w 0xca4189456981d2 0x1326264856b83e2 0x44a2b6c56b0981 0x4d42b7c16702a6) (w 0x15b42b9c1070ae3 0x1ac034803100a2 0xeb41f984c9003a 0x6dc2b1831d08a6)) (q (w 0x10aa03fc07f0986 0x1fc25741b789ba 0x57c0a5816e80ff 0x27c0458179093e) (w 0x78a261c0e302df 0x103419982f50a12 0x13260e680eb07aa 0xce617b80d50671))) (q (q (w 0xf8c0ba840b03c5 0xcdc278814703fa 0x10c414e81cd09de 0xc7422484fd08a2) (w 0x5de0bb838289bb 0x13f426480cf09b9 0x10c414e84ef0672 0xc74224817708a2)) (q (w 0x5d420681e28993 0xcdc09b81fd079a 0x4dc19b44dd839a 0x39426e829c89e3) (w 0x13bc19c84fd0992 0x11240bb84510862 0x155c1d044c9863a 0xccc22b81fd055a)))) (q (q (q (w 0x1a40048037036e 0x132400c802700d6 0x114c1d6844f02ee 0x73422484ef09fa) (w 0xc742288431053a 0x600080588013 0xf1c016804304f2 0x78c00e806b00d2)) (q (w 0xe7c206833305ea 0xf3c1ea813b0732 0xeb4075854b07a2 0x1124277833908a6) (w 0x1144218829d039a 0xeb429f4027863a 0x1f40a3405988a6 0xe2c1f08373003e))) (q (q (w 0x5400881e30826 0x90409a8059003a 0xecc07a842b066e 0xc7422484ef08a6) (w 0x2c41ba401f839a 0x1a4060805300aa 0x102420881e3003a 0xeb400f8279078a)) (q (w 0xa740e684530786 0x7e18e84510862 0x7a02cc2f50665 0x3d401380cf01b6) (w 0x13bc26180590672 0x10a00fc31d0892 0x9e419b81410002 0x1ac03483a3005a))))) (q (q (q (q (w 0xdfc20681e3003a 0x114c1d683cd073a 0x10c414e8059039a 0x112427784f108a2) (w 0x3d400f80e5063a 0x112427784c30672 0xe6c0214001863a 0x9e0508170803f)) (q (w 0x3a426085650ad1 0x6403480510a66 0x130c14e80090002 0x114c1d680f504ee) (w 0xc7403f84510862 0x2602f81128003 0x10c4000816f0531 0x6071831d08a2))) (q (q (w 0x123202cc10d092d 0x1f602c84c70aba 0xe02003c015000d 0x2c40358069005a) (w 0x52c243407f817a 0x5342af40a1829a 0x51e1d684528277 0xca40b1828f0695)) (q (w 0x12620b8c4c7091a 0x1bc0434177851e 0x7f6058854e839b 0x11041b7807f09cd) (w 0x14cc24f407f8876 0x1a4147c0510483 0x2240e7802485eb 0xf4c07580cd02b2)))) (q (q (q (w 0x56219cc3e90722 0xf3c1f580eb019a 0x73c012838f06f6 0xdd401780850106) (w 0x1a403380150672 0x6ac0f14025807e 0xfac0ac41ab835a 0x224041813301a2)) (q (w 0x3340e0856081a3 0xad2099c1bf0562 0x96a0dfc1bd0382 0x109419cc0370066) (w 0xdee20483cb06ea 0x12321bfc0d70ab5 0x44c085805f022a 0x7260f881c88717))) (q (q (w 0xaba010c0750041 0x151203ac54303f6 0x84014438f8382 0xdfc22081d3071a) (w 0x8fc0e082f90a8a 0xa5405e82f48043 0x70618e8453075a 0x8fc1c781fd036d)) (q (w 0x1401441b7805a 0x1522002c02106fe 0x35c002402183f6 0x74c0cf8021056a) (w 0x1ac01681b703a2 0xe02002c1bf00d2 0x10ac0d7837b0a72 0xd442574029847e)))))) (q (q (q (q (q (w 0xdfc158407d80fa 0xeb414980050032 0x155c2288401072a 0x7040df8453052a) (w 0x1618e8449086a 0xa413d831500f9 0x1406d80c1002a 0x9dc0e08557037e)) (q (w 0x114c1e183ad052a 0x1618e8449086a 0xa61a8835d098d 0x42203ec5530981) (w 0x5c2084c1150142 0x22202cc02900b2 0xc72044c0dd01be 0x1440348147828e))) (q (q (w 0xc041a641b78482 0x6da0bbc4eb02ee 0x42403e41b7817a 0x914123824b0213) (w 0x93412a81088383 0x4401881c106f6 0x1a4033801d002a 0x2e40604109848a)) (q (w 0xdfc1dc80190046 0xbe4044843b01a2 0xc54158805901ae 0x10d41da83c1037e) (w 0x8e1d383a50752 0x1660b8813b0ab1 0xcc1fd842304b5 0x860fd802102f6)))) (q (q (q (w 0x3340ac806f0109 0xfa41d783d301d6 0x224128803706ea 0x134c0e484d680df) (w 0x13040e484be810b 0xedc03780850276 0x16401082b30872 0x6401881a9035a)) (q (w 0x42400e80150022 0x914011806900ce 0x14cc03e40238052 0x6dc147802280b3) (w 0x1600084c3000a 0xc0417081ed0611 0x8e23484eb09a6 0x1262037c15108f5))) (q (q (w 0x1d2042c17702c6 0x104c1fc840705f2 0x1442b9407583c6 0x1a4035803107e6) (w 0xc7422983ad017a 0x4c40434089813e 0xdd41e4815502ce 0x2240024087807e)) (q (w 0x33611f81328113 0x10c406680750535 0x112421a81bf08a2 0xeb4034801d00ce) (w 0xce203ac31d08a6 0xbe421f807f081e 0x1d40d68021056a 0x19c00e80150176))))) (q (q (q (q (w 0x155c1e183ad00d2 0x112421a81bf08a6 0xbe41584021863a 0x6fc0f18413080e) (w 0x1fe18a80b880eb 0x1ac01683730776 0x1d414d40bb8182 0xbcc1584075819a)) (q (w 0x8e07183510046 0xd040a9813502cd 0x8c0428329016e 0x91413b827b062a) (w 0x112421a845307e6 0x21c1d040b7863a 0xca42b88340819b 0x3340298023010a))) (q (q (w 0x2dc14d81cf062a 0x91405d801d00ea 0xf0c1d683f301ce 0x155c2288431076e) (w 0xc74224843508a6 0x3a4072802100a2 0x1c1594021813e 0x40448021000f)) (q (w 0x10d422983ad013e 0x16002831d0892 0x3ac0bd82f70569 0xcd2010c3cf07ee) (w 0x822011c2f701aa 0x12c21e407583e2 0x91402c408583e2 0x1640ee819e80b3)))) (q (q (q (w 0x7c1cb800d078a 0x1ac028802d0086 0x94c07a84c300d2 0x100422983ad0492) (w 0x93c12b831d08a2 0x15ba006c0b1017a 0xe5c1bc8059826e 0x1ac028802d0086)) (q (w 0x3404f80e500d2 0x3d406980bd0162 0xc7422983ad07e6 0x7a006c24f04ae) (w 0x73c14d4043805a 0xe840d7827b010e 0xad2043c09f0702 0x56c0bd81670662))) (q (q (w 0xe1c1bc83e707ee 0x124403a84788113 0x1640444075891e 0x924129808700a6) (w 0x10c41db83ad07e6 0x112421a824f08a2 0xc74229809f0aae 0x74035408780a2)) (q (w 0x3d40038043010e 0x95c2248435075a 0x114c04f8557049e 0x17c02c4087863a) (w 0x95c129808900ea 0x59a02cc245049e 0x20a044c13702aa 0xe8c13d829b039e)))))))) (q (q (q (q (q (q (q (w 0x7c01780590112 0x1a4033801d002a 0x92412980f5010e 0x10c41db83ad07e6) (w 0x10d4127825708a2 0x114c04f85570892 0x3407280e7063a 0x1d202cc001000a)) (q (w 0x37c0e64083821a 0x8413d80cf01ba 0xe041b783b1035e 0x1f404180530006) (w 0x3d4021806b003a 0x1c00f4003800e 0xc00c806b005a 0x9414d400381ea))) (q (q (w 0x7401083c504f6 0x1e0348019002a 0x1c06e80df0101 0x1f400f8083005e) (w 0x1a4033801d002a 0x3d40b785570006 0xe1db83ad01c6 0xa003c1e10341)) (q (w 0x10d4218800d00b2 0xc74229844908a2 0x93c129824904ae 0x12a40008245000a) (w 0x54c02881128003 0xc7422983f302d2 0xde41fb85428007 0x1618e8449086a)))) (q (q (q (w 0x140ab800900e9 0xeb40018069003a 0x4fc0b4812f02a6 0xc7422983f302d6) (w 0x91412982570662 0xc7422983f302d6 0x2fc2ab807e8007 0xfac1c383bd015a)) (q (w 0x4bc0ad83c307ce 0x114c1f9816902d6 0xefc1fe4005863a 0x312004c5550172) (w 0x14e2006c0b1002a 0xf7c1be81490066 0x2200fc379079a 0x3140df8315003a))) (q (q (w 0x7c05680d9017e 0x10d41d68005007e 0x5ac0b4812f0892 0x114c1e1800d07e6) (w 0x6ac14d4005863a 0x9f414d4009847e 0x2412d81a90372 0xf941fa840b081e)) (q (w 0x260a483df07c6 0x12bc194835100f5 0x2403c807700e6 0x384061801d0032) (w 0xf0c07a80cb02ae 0x4bc22884310766 0x114c1f9816b02d2 0x3d40018005063a))))) (q (q (q (q (w 0x2b406c82b08007 0x4bc22484350a7a 0x3d4128824f063a 0x7b417081a4800b) (w 0x134c23484eb0a9a 0xca41a883408013 0xdc10081730012 0x74008801906de)) (q (w 0x119418a83df001e 0x1406581570292 0x112427e824501ea 0x5ac0b4812f026a) (w 0x114c1e1800d07e6 0xc128824f063a 0x2c02140038002 0x16061806900d6))) (q (q (w 0x260af81150215 0x34002801d00fa 0xc7422983ad0786 0x1612280f504ae) (w 0x14da006c14700cd 0x100422840118142 0x14dc0a684ae8033 0x4002849f003f)) (q (w 0xc0416240058006 0x131c01484ca8043 0x944127824508fe 0x94412780030022) (w 0x3c42334003800a 0x7404281a0800b 0x26428a807d0982 0x52c29b4011813e)))) (q (q (q (w 0x1004008802582f2 0xc74122829708a2 0x27c24f40118006 0x22c00285408053) (w 0x24404e84af013e 0xc008824f0052 0x1629d80668007 0x460b583f10639)) (q (w 0xd2a016c1890431 0x144002402f86ba 0x5a409a81530226 0x114c1d683f30022) (w 0x6000849f063a 0x13bc19b81350a6d 0xba002c31d0892 0x1400f401182c2))) (q (q (w 0xe2a000c0030002 0x27c048848d02c6 0x9400040038002 0xcca000c4a90006) (w 0xb5c25440038376 0x39c1e640018002 0x4252400581ca 0x58c0894001895a)) (q (w 0x860c78020803f 0x9610e81f10aa1 0xfba017c01d0941 0x40c09a81670706) (w 0xce12784450062 0x11f4183806f0a01 0x11542514037895e 0xca01fc3570236)))))) (q (q (q (q (q (w 0x111c085803702a6 0xfc0ba835706ee 0x43a019c4a90236 0xcc250403780be) (w 0xbe24f8001005e 0xc4a019c3570645 0x8441098513068a 0xbc08d83570646)) (q (w 0xb7c219402f8002 0x10e1ab8506807f 0x1661b081510091 0x14ba037c34f0a01) (w 0xbe000802f024e 0x11ea016c0510059 0x52c0bc404b8096 0xbc01481270202))) (q (q (w 0x46c00040298002 0x401482290a42 0xa62a3806e8003 0x13ca017c2ed063d) (w 0x1292039c2fd04de 0x6c00340018002 0x6e0e8829a800f 0xa6a03ac1dd0336)) (q (w 0x4f419a407784f6 0x1ee218845080f3 0x1f6176836b064d 0xc4a03fc3630645) (w 0x8e403f408183ee 0x2161ad82a28107 0xc8a043c3590645 0x9c4266408986c2)))) (q (q (q (w 0x7ac18740a1829e 0x2c60ba8202815b 0x120205bc1ef0549 0x67205cc1f10442) (w 0xa1c1a640bb8032 0xbf419e40bd860a 0xd8c22540bf848a 0x32e176846a8187)) (q (w 0xaca066c0950531 0x31a067c0af059e 0xc7a063c00f01de 0x110a068c22506d2) (w 0xa2415240d383e2 0x35e142829e81ab 0x85a017c361005d 0xca429340dd83ea))) (q (q (w 0x38616f850481bf 0x81a019c22d0065 0xc6427240e384ce 0x27c22640e589b6) (w 0x1fe118807e81cf 0xc92074c3010691 0x8d418f40eb8246 0x3c611b839281df)) (q (w 0x832041c1250105 0x75c15441018622 0x2b41ec82a88207 0x4260918320815b) (w 0xc82075c2ef01d5 0x4361b582ef0256 0x10b2074c35101d1 0x9840d9411586b6))))) (q (q (q (q (w 0xd3c1948028824f 0x4be173850e8053 0x3f2001c2590005 0xd4c23e41318166) (w 0x2de1ad80b68267 0x4d40ff827301fd 0x4de19e833f048a 0x42209dc1c70685)) (q (w 0xc64274410985de 0x8bc14f413f862e 0xc64242414983d6 0xc5c271414b8906) (w 0x40c151415189b2 0x5561a7847c8207 0x55e0f3826b0549 0x1572071c21b01c5))) (q (q (w 0x76c187415986a6 0x5861b0810882b7 0x4ea0b5c2e902fd 0x17428f413b838a) (w 0x33612780cc82df 0xb020b8c3dd08a5 0x2bc062417785ba 0x38e0f880e282f3)) (q (w 0xe120bdc01d0189 0x4f420a417f8082 0x69601184608337 0x77c0d081bd0539) (w 0x6ae214831c8353 0x2da0acc28902b1 0xd6c1a640b78512 0x6b6180828902c6)))) (q (q (q (w 0x68a08cc119021d 0x12520d1c2e103d6 0x127a0d7c4df02b2 0x3e20d9c11302be) (w 0xd7c06a40f98272 0x5de180817681ab 0x14ba0dbc15f0695 0x5dc25541b9823e)) (q (w 0x18408741bb8952 0x12e40ac848a837b 0x127427a84ac82b3 0x70618c84bc837f) (w 0x12b20e4c3190955 0xda408441cd862e 0xbec17582b88213 0x7460478066839f))) (q (q (w 0x56a0e9c319099d 0xc64270415b85e6 0x15e02b81d083af 0x74605781750975) (w 0x76e172823b063d 0x3ba0a6c14d0939 0xc6425b40ef85ca 0x127c090852e83c3)) (q (w 0x13a40af80e883c7 0x12a20f6c1e3062e 0xb2424d82d70a1e 0x7b618c81ec83df) (w 0x3fa0fbc15d0215 0xc5c26241fb8a22 0x11b20f1c1ed03c6 0x6d20f6c4ad03b6))))))) (q (q (q (q (q (q (w 0xbf419582c10606 0x10422e81fe83fb 0xd0424e8245015e 0x7b4256806f03fa) (w 0xb84268406f8942 0x1bc25441ed85be 0x7c244406f83da 0x15c033805103db)) (q (w 0x10407f83db0756 0x12740f1809f015e 0x11b40778135094e 0x1bc25484ad03b6) (w 0x202033c3510942 0xd84194834104c6 0x9d4121831280df 0xca41a0806f0052))) (q (q (w 0xa441b0820f03f2 0x1be17684a08053 0xe2402b83ed035d 0x9140ff8421075a) (w 0x11c402083290682 0x1bc01481e3063e 0x11b2014c49d06c2 0xcec09b80818082)) (q (w 0xe2404080fe81df 0x12ac16782b10872 0x206057813505e6 0x20419480ef0679) (w 0xc8409280e5015e 0x19c0378361041e 0x4fc03381c10052 0x126c256812f00ce)))) (q (q (q (w 0xc7c092823c8053 0xb7c0e440678642 0x6641b0829100ce 0x1be01481f9041e) (w 0x1042368083094d 0x1bc01484a903a2 0x782037c12f093a 0x7e4148806705be)) (q (w 0x19e1b08199041e 0x10841d6805702b1 0x104100832f03c6 0x12cc041846f02ea) (w 0x12d202bc4b100ce 0xa40378057025e 0x8840b74029895a 0x19e05180b680af))) (q (q (w 0x6fc087806d0379 0x3d4044810b02c6 0x584014820f0236 0xec23d4029895a) (w 0xc5c014406d88da 0x12a416584aa8053 0x20600e837080df 0x1aa03fc12100fd)) (q (w 0x7416d8089828e 0x2de0e181828147 0x6aa072c1f70379 0xfc0e640ef813e) (w 0x49c0f381b48217 0x99c07882a90206 0x1ba078c3650466 0x64a093c1ef039e))))) (q (q (q (q (w 0x10cc16382e103b2 0x6d40f98312825f 0x51e1c48414826f 0x1ce0398329026d) (w 0x554107812f0391 0x100a039c073060a 0x36c2a5412f828e 0x51e0fd806a826f)) (q (w 0x3c20aac03f0955 0x2ac27640f18156 0x5428d40ab8466 0x1ee03d831c802b) (w 0x12820acc18b0a15 0x4fa0b7c4a905aa 0xd84274407380e6 0x42c03983170632))) (q (q (w 0x21e090808680e7 0x44a017c229005d 0x17406e410b80ba 0x1a4016819e81bb) (w 0x114c22883ad0802 0x4fe14081b6805b 0x12920c5c3670656 0x3c426a4193862e)) (q (w 0xa425140f188ee 0x1fc25641af894a 0x85203fc4a3062e 0x13429a418d831a) (w 0x6d20dbc1f10436 0x53c054813b0206 0x86c07181b704ce 0x2a61b384a50946)))) (q (q (q (w 0x7428e80db0189 0x158c05440db815e 0xaba03fc07f0316 0x37c25240a982ea) (w 0x63203fc07f0052 0x74206fc2830446 0x14ac25240e38082 0x47c29581ae8207)) (q (w 0xc5c081413b80fe 0x18c09d81f901e2 0x1fe03f811f0106 0xca041c1d50329) (w 0x842524033824a 0x3c612f81b48043 0x40e0ab852d0546 0x55401983190949))) (q (q (w 0x4962368033895a 0x12aa078c26b01e1 0x114083413b8866 0x4d409e8141093a) (w 0x53e171849a808b 0x15a002c405000a 0x6aa02bc4a7050a 0x11402b8157812a)) (q (w 0x2e4244856b095e 0x42a022c4a3093e 0x116022805782a6 0x7a02bc0570325) (w 0x64c244820f00b6 0x2e6142813280b7 0xd1c024828b0369 0x129c0ab813506a2)))))) (q (q (q (q (q (w 0xb1c0c883290172 0x29c07880848093 0x129c1428227010b 0xc742288431019a) (w 0x6441648049095e 0x5040d54049858e 0x129c03d845a814f 0x23405384af0172)) (q (w 0x126164804908f6 0x5a414e80030009 0x25413c827b09e2 0x21423d4003849e) (w 0x3740da4005814e 0x119c07882a103d2 0x22c046809308f6 0xc2538227000a))) (q (q (w 0x11441f984ef0862 0x12bc18e84530892 0x16c02482770ace 0xb1c0c8804500ae) (w 0xb24255849f0326 0xe25583010276 0xa002c2e10041 0x1162368125062a)) (q (w 0x12602281b908d9 0x14aa02bc3150959 0x12c083405b823e 0x143424e404b893a) (w 0x18c018804100da 0x1ee01084aa80db 0x4d409e81410095 0x99412e81b48097)))) (q (q (q (w 0x23610d820a810b 0x81a049c21f0415 0x8c4294409584d2 0x2e628b8524814f) (w 0x3360ef82530539 0x37604f813d028d 0x3aa049c1f10125 0x13fc07f410b843e)) (q (w 0x47e16d817a81ff 0xdd2092c18f0345 0x159a009c0170026 0x1da00bc305051a) (w 0xb6c18e407783ba 0x14c02a83748267 0xb6c05d813280a7 0x7d420c4055803a))) (q (q (w 0x4ee17084328177 0x7fa077c04b01dd 0x129405d81b5017e 0xc5425540bf8052) (w 0x2fa09dc13b0283 0x10cc093406d80da 0x13f4224831d0592 0x15ac00b84a300da)) (q (w 0xca418b8351094a 0xb5416881ba80db 0x62402a849a817f 0xc04163817505c6) (w 0xc5425581bb0866 0x40c23d41278942 0x25c10d835b050a 0x3bc0b384a70116))))) (q (q (q (q (w 0x54c09384a30096 0x2fc18e845307e6 0x64c250806d095e 0x22e022849f0276) (w 0x4fa001c0030065 0x8c404a4033865a 0x2fe1118124812b 0x562046c1f10119)) (q (w 0x8fc19b40ef85a6 0x34617380d08207 0x5e2070c0e103a5 0xadc17f412585b2) (w 0x1aa093c30b061a 0x1ae00e80970172 0x8aa05cc35b0291 0x4b418d823b01c2))) (q (q (w 0x8a407240e1810e 0xc640dd407d80fa 0x384090807c81cb 0xc5c239407d8942) (w 0x486020817081c3 0x83c03dc31500f5 0x4b41708140825b 0x4ee0028140825b)) (q (w 0x109a004c0090939 0x424e413f815e 0x91417980ac8003 0xfbc231833700f2) (w 0x4f40f580470712 0xee01d806a808f 0x1272023c369008d 0x7c406f406b8252)))) (q (q (q (w 0x2b6124842e80f3 0x1272027c269009d 0x46c24e40df820a 0x41e083849c820b) (w 0x1272026c0f50099 0xddc24e4117822e 0x4a6299849c8237 0x127202cc0590939)) (q (w 0x30c24e413d89f6 0x46608c849c8187 0x2e2027c0f5009d 0x1e40da40f5850a) (w 0x1e607a825d04ca 0x2014c029095d 0x50425640f582ee 0x2f61ad80bc828f))) (q (q (w 0x1e18e8019000d 0xc4410a8083053d 0x20e01881068033 0x2a2083c3310405) (w 0x32424d40a9859a 0x4f40e583548193 0x3b424d413d829a 0x526031804881db)) (q (w 0xcda0a6c2ef0935 0x59402240ff81fe 0x29e08280a682af 0x7b2070c0e108ed) (w 0x13620acc157011e 0x59e249805f03ae 0x119c05e80f100cd 0x23c0ac816702c6))))))))) (q (q (q (q (q (q (q (w 0x12240ab809b013e 0x52a033c157011e 0x564033847900be 0x19e0ab808f012e) (w 0x23c0224097835a 0x25e04b848902ca 0x39c249808f08e9 0x17602e805f0137)) (q (w 0x17401f809f02a1 0xfc0708067012e 0xc04b805d00ce 0xe03382bf02ca) (w 0x19c0d6808f0911 0x7c04d405d88da 0xc08c800300ba 0x9fc14181b48007))) (q (q (w 0x12b41b480d6803f 0x1e40c381c5025a 0x15a02ec1eb0446 0x14255805d01a2) (w 0x3440a3405d841e 0xd6c06b405f82ee 0x60c05b821b04ca 0x17602e805f030a)) (q (w 0x3ba02fc1610959 0x3ac0aa849b025e 0x12c02280a70462 0x12bc0b981cd093e) (w 0x12840c084a900e6 0x19e02e84a502fa 0x6cc03080a501a9 0x19c0b280ab00c3)))) (q (q (q (w 0x19e02e81c50386 0x2ac02e816500c1 0xa9c0b6812680c3 0x21414380bd060a) (w 0xdb40338061040a 0xcc0da406180fe 0xdb4033806103ca 0x2f404584ac8067)) (q (w 0x8bc01980850196 0x45414081b48067 0x8bc03380330172 0x392019c0670306) (w 0x129401980618556 0x184252403380ba 0xac0d3406180ba 0xc3c0cb82a901e6))) (q (q (w 0x7140e3807d0212 0x7ac11a82ed0362 0x1840c281870332 0xc5c256803f06d2) (w 0xae02e84a50066 0x13dc257841f0235 0x124176802b094e 0xd5c0cc807d093e)) (q (w 0x71c0e281850946 0x4ec0c24033830e 0x73202ec033095a 0x15ac019c05d0066) (w 0x1ba02ec4af094a 0x86164816f0042 0x100424d80c70339 0x624228846700aa))))) (q (q (q (q (w 0x5cc161831d000e 0x152a02ac02b094e 0x3e406d819b01b2 0x10d420b811f056a) (w 0x112405783c30712 0x4cc000800708a6 0x128402a82e30936 0x1742548173000a)) (q (w 0x1e010802b094e 0x50202ac1030159 0x12c07f4007800e 0x21c1c4845f093e) (w 0x33c0578439086e 0x5cc085849b0002 0x87c254802b094e 0xcc0f8803f0956))) (q (q (w 0x1e2528007095a 0xcc003856b095d 0x16c0224007894a 0x1e252800708da) (w 0xfc0e44033862e 0xcc02dc4ad0097 0x41406f4007800e 0x12420d80310082)) (q (w 0xac25384a3049e 0xae003850f095e 0x1292019c3150375 0xb9c021804b8096) (w 0x1c173802b000e 0x17609a80828057 0xac019c0330959 0x1292003c0070556)))) (q (q (q (w 0x112015c56b00e6 0x7c00c406180da 0x11ec13680c300b2 0x12b401f82250076) (w 0x4253836500c2 0x14c425484a101c6 0x1294022849f000e 0x1401781468033)) (q (w 0x128c01484a50032 0x16257849b0056 0x17c022806d095d 0x202002c005095e) (w 0x1cc000849b0072 0x126c00385310952 0x6603f84a70132 0x6402680d30941))) (q (q (w 0x14c418b81930002 0x126c03f84a7000e 0x1f200fc06300e2 0x6600f84ad0032) (w 0x7e0af80e90281 0x126c0da80e30279 0x12b403e810d0176 0x1c29884a9003e)) (q (w 0x12401484a5002e 0x6200bc4af000a 0x64c23d84ad021a 0x5c251856b0142) (w 0x1625780050092 0x129a00bc2f10935 0xb6406d40018002 0x7e175849a8033)))))) (q (q (q (q (q (w 0x126a014c1230935 0x47424d402b8256 0xe608b849a805f 0x81a01dc06b0935) (w 0x23410d804d009e 0x12a40b584a0808b 0xaf2024c2d705b6 0xaea027c4ef0a06)) (q (w 0x11c253401f803e 0xbb4114849f083e 0x524236800500fa 0x38c1f680570942) (w 0x11e0a4846d0082 0x15c02cc2e70575 0x11e00380470952 0x2bc16b81210639))) (q (q (w 0x11c255803f095a 0x11c0dd814908da 0x11c003801e808f 0x86107802080af) (w 0x12ac02fc14f0865 0x18e0238061862a 0x5d4054810702fd 0x19e21a84fd0082)) (q (w 0x3c054815b0341 0xffc20e80c9086e 0xb340ba80670162 0x3b403e802b06d6) (w 0x1420f824f093e 0x5340a4846d0082 0xc9a007c03f0956 0x129c1b482250052)))) (q (q (q (w 0x53402b84a9001e 0x3e03184ad008e 0x128c0a6802909f1 0x10c2514029801e) (w 0x21c24f402b801e 0xbb4250801d01ba 0x16425480af0056 0x13404a84a70052)) (q (w 0x1410f80930062 0x7c40a4846d000e 0x692014c00f0946 0x6409280f90016) (w 0x2e00e80af07ae 0xb7406080b50955 0xaec0a1813901ee 0xd400584a9009e))) (q (q (w 0x1c00e80a30a32 0x112427783890786 0xc7422983ad002a 0x1400784a30092) (w 0x5242368029095a 0x9dc01281408017 0x105c09f83310532 0x2c250816b0952)) (q (w 0xc7422484510862 0x1400784a30092 0x1ea005c029095a 0x12b410784a1002e) (w 0x44200ac00b0052 0x14c244815d005e 0x1440a4846d0812 0x77400d819e802f))))) (q (q (q (q (w 0x6a407b8055002e 0xeb4005808900d2 0x100422484ef08a6 0xb5418e84510862) (w 0xa42568005002a 0x66059814908da 0x91413b81010021 0x1dc14e829b0912)) (q (w 0x4c02a840903ba 0x1c018803501ee 0x3c251814908da 0x11242778015000a) (w 0x9a00dc4510862 0x12241568335026a 0x51423d807700ea 0x1124277800b01da))) (q (q (w 0xc7422884310802 0x12b4002801505aa 0x960a4846d0052 0x9e13c80270911) (w 0x5a015c0ed002e 0x4d401582990492 0x3418e84510862 0xb540a4846d000a)) (q (w 0x6c01280fb001b 0xe24005814508f6 0x5416a831d08a6 0x11b401484ad000a) (w 0x6600c80b30292 0x102403b80110911 0xd4080802d0026 0x92413b80fd0062)))) (q (q (q (w 0x1c14e829b048a 0xe2400784a303e2 0x10c4066801908a6 0x11b416a831d08a2) (w 0xa425680150292 0x5c0344011800a 0x4e01e80350026 0x2c12480fd0812)) (q (w 0x642298389075a 0xc742288431019a 0x12b40a4846d05aa 0x440ee80050052) (w 0x4c2364017802a 0x32009c4090292 0x4d401380130262 0x77400b829908b2))) (q (q (w 0xe2421880cd0022 0x114c2248451075a 0x51423d82d5063a 0x11b401484ad000a) (w 0x5400580ed0292 0x3400f84a8801b 0xca006c0070016 0x8c09b40118052)) (q (w 0xfb2009c0c50182 0x13bc07c801300ca 0x114c22483c30712 0x128c02480af063a) (w 0xa42568005001e 0x524236800d013a 0xda002c49f0022 0x340488489005e))))))) (q (q (q (q (w 0x524236849f000a 0x27c0058060800b 0x11b401484ad000a 0x1c02240058292) (w 0x14253814903e2 0x12c002c00f0946 0x1600284a5039a 0x140a6803b0a09)) (q (w 0x1c02c400b895a 0x148c000400d895a 0x52423684a5020a 0x34005805b000a) (w 0x2fc0a04001895a 0x3600080070017 0xb6c051805d0355 0x4a401c8153093e))) (q (q (w 0x524236810f0226 0x3425080050002 0x4cc00f8020801f 0x460008007063a) (w 0xeb40348051001d 0x34250801108a6 0x2006c14908da 0x11b4006801d00c2)) (q (w 0x2c250400d8292 0x1e0008007001a 0x127a004c0050011 0x1c00280090006) (w 0x12ac07a805e8007 0x14000820f062a 0xc253814908da 0x129418b80008007)))) (w 0x6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1884165 : (runProg 5 (evenMask 217) (s1884165,get4 s1884165 0) p1884165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h91 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1884165 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3658,(R u1 Z3 1)⟩,⟨Z745,(R u127 Z2411 127),Z3950,Z745⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R u127 (R u120 Z2837 120) 127),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨Z1755,Z3327,Z1755,Z1755⟩⟩,⟨⟨(R Z272 u5 5),Z2253,Z3715,(R Z272 u5 5)⟩,⟨Z806,Z2483,(R u81 Z3994 81),Z806⟩,⟨(R u91 Z1427 91),(R (R Z3100 u122 122) u123 123),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z1844 u44 44),Z3427,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z475,(R u37 Z2291 37),Z3817,Z475⟩,⟨(R Z1013 u28 28),(R (R (R Z2642 u83 83) u113 113) u123 123),Z4068,(R Z1013 u28 28)⟩,⟨Z1516,(R Z3207 u122 122),Z1516,Z1516⟩,⟨(R u37 Z1913 37),Z3512,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2361,Z3878,(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 Z1140 21),(R u120 Z2679 120),Z4134,(R u21 Z1140 21)⟩,⟨(R u127 Z1589 127),(R u120 Z3301 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2029,Z3599,Z2029,Z2029⟩⟩⟩,⟨⟨⟨Z61,(R Z2166 u122 122),Z3665,Z61⟩,⟨Z749,(R u127 Z2418 127),(R u81 Z3962 81),Z749⟩,⟨(R (R Z1340 u82 82) u122 122),(R u120 Z2908 120),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨Z1765,Z3339,Z1765,Z1765⟩⟩,⟨⟨Z375,Z2257,Z3750,Z375⟩,⟨Z819,Z2487,(R u81 Z4002 81),Z819⟩,⟨Z1435,(R u127 (R u121 Z3132 121) 127),Z1435,Z1435⟩,⟨(R u37 Z1873 37),Z3436,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z501,Z2332,Z3859,Z501⟩,⟨(R Z1041 u82 82),Z2647,Z4103,(R Z1041 u82 82)⟩,⟨Z1525,(R u127 (R Z3259 u123 123) 127),Z1525,Z1525⟩,⟨(R u101 Z1938 101),Z3521,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2368,Z3916,(R (R Z590 u28 28) u44 44)⟩,⟨Z1199,(R u120 Z2685 120),Z4151,Z1199⟩,⟨(R (R Z1631 u28 28) u64 64),(R u120 Z3307 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2052,Z3609,Z2052,Z2052⟩⟩⟩,⟨⟨⟨Z149,Z2197,Z3689,Z149⟩,⟨Z784,Z2435,Z3970,Z784⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R u121 Z2940 121),(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨Z1808,Z3385,Z1808,Z1808⟩⟩,⟨⟨Z459,Z2261,Z3762,Z459⟩,⟨Z899,(R (R Z2563 u49 49) u58 58),Z4017,Z899⟩,⟨(R u21 Z1455 21),Z3178,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z1889 101),Z3446,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z512,Z2342,Z3863,Z512⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2655,Z4111,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1545,(R u127 (R u120 Z3292 120) 127),Z1545,Z1545⟩,⟨(R u37 Z1969 37),Z3546,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z671,Z2374,Z3928,Z671⟩,⟨(R u120 Z1228 120),(R u120 Z2692 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1656,Z3318,Z1656,Z1656⟩,⟨(R u121 Z2093 121),Z3616,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨Z158,(R Z2222 u123 123),Z3708,Z158⟩,⟨Z790,(R (R Z2458 u44 44) u64 64),Z3979,Z790⟩,⟨(R u91 Z1423 91),(R u59 (R u57 Z3013 57) 59),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z1818,Z3413,Z1818,Z1818⟩⟩,⟨⟨Z471,Z2268,Z3783,Z471⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2589 u82 82) u113 113) u122 122),Z4032,(R (R Z962 u17 17) u27 27)⟩,⟨Z1507,(R (R Z3184 u58 58) u64 64),Z1507,Z1507⟩,⟨(R u37 Z1907 37),Z3498,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R Z538 u27 27),Z2346,Z3874,(R Z538 u27 27)⟩,⟨(R u21 Z1085 21),Z2663,Z4124,(R u21 Z1085 21)⟩,⟨(R (R Z1575 u27 27) u63 63),(R u127 Z3297 127),(R (R Z1575 u27 27) u63 63),(R (R Z1575 u27 27) u63 63)⟩,⟨(R u101 Z1995 101),Z3566,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z691,Z2386,Z3940,Z691⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2777 u53 53) u56 56),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1732,Z3323,Z1732,Z1732⟩,⟨Z2117,Z3633,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z2143 u44 44) u58 58),Z3660,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z746,Z2413,Z3951,Z746⟩,⟨(R (R Z1337 u89 89) u122 122),(R u120 Z2838 120),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3328,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨Z305,Z2254,Z3745,Z305⟩,⟨Z812,Z2484,(R u81 Z3996 81),Z812⟩,⟨(R u91 Z1429 91),(R (R Z3101 u122 122) u123 123),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z1865,Z3428,Z1865,Z1865⟩⟩,⟨⟨Z484,(R u101 Z2307 101),Z3823,Z484⟩,⟨(R Z1014 u28 28),(R (R (R Z2644 u83 83) u113 113) u123 123),Z4071,(R Z1014 u28 28)⟩,⟨Z1518,(R Z3210 u122 122),Z1518,Z1518⟩,⟨(R u101 Z1932 101),Z3515,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z565,Z2365,Z3879,Z565⟩,⟨Z1182,(R u120 Z2680 120),Z4138,Z1182⟩,⟨(R u127 (R u91 Z1598 91) 127),Z3302,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2034 u56 56),Z3602,(R Z2034 u56 56),(R Z2034 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z2167 u122 122),Z3666,(R u1 Z102 1)⟩,⟨Z777,(R u127 Z2420 127),Z3963,Z777⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R u120 Z2909 120),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨Z1773,Z3373,Z1773,Z1773⟩⟩,⟨⟨Z396,Z2258,Z3752,Z396⟩,⟨Z822,Z2541,(R u81 Z4004 81),Z822⟩,⟨Z1438,(R u121 Z3137 121),Z1438,Z1438⟩,⟨(R u37 Z1875 37),Z3437,(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩,⟨⟨Z504,Z2333,Z3860,Z504⟩,⟨(R u21 Z1044 21),Z2649,Z4104,(R u21 Z1044 21)⟩,⟨Z1538,(R u127 (R Z3260 u123 123) 127),Z1538,Z1538⟩,⟨(R u101 Z1939 101),Z3522,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2370,Z3919,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1206 u56 56),(R u120 Z2686 120),Z4152,(R Z1206 u56 56)⟩,⟨(R (R Z1632 u28 28) u64 64),(R u120 Z3308 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u120 Z2054 120),Z3610,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩⟩,⟨⟨⟨Z150,Z2203,Z3690,Z150⟩,⟨Z785,Z2437,Z3972,Z785⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3386,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨Z460,Z2262,Z3763,Z460⟩,⟨Z903,(R (R Z2565 u49 49) u58 58),Z4025,Z903⟩,⟨(R u21 Z1461 21),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z1891 101),Z3458,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z513,Z2343,Z3864,Z513⟩,⟨(R u21 Z1077 21),Z2657,Z4112,(R u21 Z1077 21)⟩,⟨Z1553,(R u127 Z3293 127),Z1553,Z1553⟩,⟨(R u37 Z1973 37),Z3547,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨Z681,Z2375,Z3930,Z681⟩,⟨(R (R Z1229 u86 86) u87 87),Z2753,(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,⟨Z1712,Z3319,Z1712,Z1712⟩,⟨(R u121 Z2096 121),Z3619,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨Z159,Z2250,Z3710,Z159⟩,⟨Z794,(R (R Z2460 u44 44) u64 64),(R u81 Z3982 81),Z794⟩,⟨(R u91 Z1424 91),Z3052,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z1839 u44 44),Z3417,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨Z472,Z2269,Z3810,Z472⟩,⟨Z995,(R (R (R Z2591 u82 82) u113 113) u122 122),Z4039,Z995⟩,⟨Z1510,Z3204,Z1510,Z1510⟩,⟨(R u37 Z1908 37),Z3500,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z545,Z2354,Z3875,Z545⟩,⟨(R u21 Z1130 21),Z2667,Z4125,(R u21 Z1130 21)⟩,⟨(R (R Z1579 u27 27) u63 63),(R u127 (R u120 Z3298 120) 127),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2011,Z3569,Z2011,Z2011⟩⟩,⟨⟨Z692,Z2391,(R u81 Z3942 81),Z692⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u120 Z2790 120),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R Z1734 u33 33),Z3324,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2135,Z3635,Z2135,Z2135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2154,Z3661,(R u1 Z40 1)⟩,⟨Z747,(R u127 Z2414 127),Z3954,Z747⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u127 (R u120 Z2840 120) 127),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3331,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨(R Z323 u5 5),Z2255,Z3746,(R Z323 u5 5)⟩,⟨Z813,Z2485,(R u81 Z3998 81),Z813⟩,⟨(R u91 Z1430 91),(R (R Z3102 u122 122) u123 123),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z1867,Z3432,Z1867,Z1867⟩⟩,⟨⟨Z497,Z2329,Z3830,Z497⟩,⟨(R Z1015 u28 28),(R (R Z2645 u83 83) u123 123),Z4076,(R Z1015 u28 28)⟩,⟨Z1519,(R u127 Z3253 127),Z1519,Z1519⟩,⟨(R u101 Z1936 101),Z3517,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z576,Z2366,Z3881,Z576⟩,⟨Z1187,Z2681,Z4141,Z1187⟩,⟨Z1606,(R u120 Z3304 120),Z1606,Z1606⟩,⟨(R u120 Z2045 120),Z3603,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z2168 u122 122),Z3668,(R u1 Z103 1)⟩,⟨Z780,(R u127 Z2425 127),Z3966,Z780⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u120 Z2910 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z1796,Z3380,Z1796,Z1796⟩⟩,⟨⟨(R u1 Z408 1),Z2259,Z3756,(R u1 Z408 1)⟩,⟨Z896,Z2560,(R u81 Z4012 81),Z896⟩,⟨Z1439,(R u127 (R u121 Z3143 121) 127),Z1439,Z1439⟩,⟨(R u37 Z1879 37),Z3439,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2340,Z3861,(R (R Z506 u66 66) u73 73)⟩,⟨(R u21 Z1046 21),Z2650,Z4105,(R u21 Z1046 21)⟩,⟨Z1539,(R u127 (R Z3262 u123 123) 127),Z1539,Z1539⟩,⟨(R u37 Z1960 37),Z3524,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z595,Z2371,(R u81 Z3921 81),Z595⟩,⟨(R u120 Z1226 120),(R u120 Z2690 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1640,(R u120 Z3310 120),Z1640,Z1640⟩,⟨(R u120 Z2056 120),Z3613,(R u120 Z2056 120),(R u120 Z2056 120)⟩⟩⟩,⟨⟨⟨Z155,(R Z2217 u123 123),Z3692,Z155⟩,⟨Z787,Z2439,Z3973,Z787⟩,⟨(R u91 Z1421 91),(R u59 (R u57 Z3001 57) 59),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3399,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨Z462,Z2266,Z3776,Z462⟩,⟨Z943,(R Z2567 u58 58),Z4026,Z943⟩,⟨Z1500,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1500,Z1500⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3460,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z517,Z2344,Z3866,Z517⟩,⟨(R u21 Z1078 21),Z2661,Z4121,(R u21 Z1078 21)⟩,⟨Z1556,(R u127 Z3294 127),Z1556,Z1556⟩,⟨(R u101 Z1985 101),Z3550,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z689,Z2377,Z3931,Z689⟩,⟨Z1288,Z2770,Z1288,Z1288⟩,⟨Z1726,Z3321,Z1726,Z1726⟩,⟨(R u121 Z2102 121),Z3620,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨Z161,Z2251,Z3712,Z161⟩,⟨Z795,(R (R Z2461 u44 44) u64 64),(R u81 Z3984 81),Z795⟩,⟨(R u91 Z1425 91),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z1842 u44 44),Z3418,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨Z473,Z2271,Z3811,Z473⟩,⟨Z1001,(R (R (R Z2592 u82 82) u113 113) u122 122),Z4043,Z1001⟩,⟨Z1513,(R Z3205 u122 122),Z1513,Z1513⟩,⟨(R u37 Z1910 37),Z3503,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u91 Z548 91),Z2356,Z3876,(R u91 Z548 91)⟩,⟨(R u21 Z1131 21),(R u120 Z2674 120),Z4130,(R u21 Z1131 21)⟩,⟨(R u91 Z1585 91),(R u127 (R u120 Z3299 120) 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2016,Z3570,Z2016,Z2016⟩⟩,⟨⟨Z693,(R Z2408 u63 63),Z3944,Z693⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u120 Z2793 120),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1749,Z3325,Z1749,Z1749⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),Z3641,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z2164 u122 122),Z3663,(R u1 Z44 1)⟩,⟨Z748,(R u127 Z2416 127),Z3959,Z748⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u120 Z2886 120),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3334,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨Z369,Z2256,Z3747,Z369⟩,⟨Z816,Z2486,(R u81 Z4000 81),Z816⟩,⟨Z1433,(R Z3103 u123 123),Z1433,Z1433⟩,⟨Z1869,Z3433,Z1869,Z1869⟩⟩,⟨⟨Z498,Z2330,Z3854,Z498⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R (R Z2646 u83 83) u113 113) u123 123),Z4077,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1521,(R u127 (R Z3258 u123 123) 127),Z1521,Z1521⟩,⟨(R u101 Z1937 101),Z3519,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2367,(R u81 Z3899 81),(R (R Z588 u28 28) u44 44)⟩,⟨Z1193,(R u120 Z2684 120),Z4146,Z1193⟩,⟨(R (R Z1629 u28 28) u64 64),Z3306,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u120 Z2051 120),Z3608,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩⟩,⟨⟨⟨Z141,Z2170,Z3670,Z141⟩,⟨Z783,(R u127 Z2427 127),Z3969,Z783⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R u120 Z2911 120),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨Z1799,Z3382,Z1799,Z1799⟩⟩,⟨⟨(R u1 Z411 1),Z2260,Z3759,(R u1 Z411 1)⟩,⟨Z898,(R (R Z2562 u49 49) u58 58),(R u81 Z4014 81),Z898⟩,⟨(R u21 Z1449 21),Z3158,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3445,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2341,Z3862,(R (R Z509 u66 66) u73 73)⟩,⟨(R u21 Z1050 21),Z2651,Z4107,(R u21 Z1050 21)⟩,⟨Z1542,(R u127 Z3291 127),Z1542,Z1542⟩,⟨(R u37 Z1962 37),Z3545,(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩,⟨⟨(R Z643 u5 5),Z2372,Z3922,(R Z643 u5 5)⟩,⟨(R u120 Z1227 120),(R u120 Z2691 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1653,Z3317,Z1653,Z1653⟩,⟨(R u120 Z2057 120),Z3615,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩⟩,⟨⟨⟨Z156,(R Z2219 u123 123),Z3694,Z156⟩,⟨Z789,Z2450,Z3974,Z789⟩,⟨(R u91 Z1422 91),(R u59 (R u57 Z3002 57) 59),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3412,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z463,Z2267,Z3780,Z463⟩,⟨Z946,Z2579,Z4027,Z946⟩,⟨Z1504,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1504,Z1504⟩,⟨(R u37 Z1906 37),Z3467,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z519,Z2345,Z3868,Z519⟩,⟨(R u21 Z1080 21),Z2662,Z4122,(R u21 Z1080 21)⟩,⟨Z1561,(R u127 (R u120 Z3295 120) 127),Z1561,Z1561⟩,⟨(R u101 Z1986 101),Z3564,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z690,Z2382,Z3937,Z690⟩,⟨Z1305,Z2771,Z1305,Z1305⟩,⟨Z1729,Z3322,Z1729,Z1729⟩,⟨(R (R Z2112 u73 73) u97 97),Z3632,(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2252,Z3713,(R Z270 u5 5)⟩,⟨Z796,Z2482,(R u81 Z3988 81),Z796⟩,⟨(R u91 Z1426 91),(R (R Z3099 u122 122) u123 123),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z1843 u44 44),Z3422,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩,⟨⟨Z474,(R u37 Z2278 37),Z3816,Z474⟩,⟨(R Z1011 u28 28),Z2594,Z4067,(R Z1011 u28 28)⟩,⟨Z1515,(R Z3206 u122 122),Z1515,Z1515⟩,⟨(R u37 Z1911 37),Z3506,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u91 Z557 91),Z2359,Z3877,(R u91 Z557 91)⟩,⟨(R u21 Z1132 21),(R u120 Z2678 120),Z4133,(R u21 Z1132 21)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R u127 Z3300 127),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2022,Z3598,Z2022,Z2022⟩⟩,⟨⟨Z723,Z2409,Z3946,Z723⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2804 u86 86) u117 117),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1752,Z3326,Z1752,Z1752⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z3653,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1884165 ok1884165)
