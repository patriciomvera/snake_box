import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 106115691405495) (lf 108203214782563847118798918)) (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307602444) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 10671546515) (lf 12080930868) (lf 10671546515) (lf 10671546515)) (lf 12282388627) (lf 15101206673) (lf 8523800631)) (node (node (lf 122606352326807) (lf 126456722931776) (lf 122606352326807) (lf 122606352326807)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (lf 100616656707719) (lf 9371810785588751548590) (lf 197919140249640)) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 1925327) (lf 1071986469257216176)) (node (node (lf 10805764245) (lf 16912449571) (lf 10805764245) (lf 10805764245)) (lf 9002857885867424759956) (lf 1761367) (lf 1121531563521933496)) (node (node (lf 35736342732817) (lf 2031811) (lf 35736342732817) (lf 35736342732817)) (lf 35738221977629) (lf 140202833862863) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3539287) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 869299194036617376) (lf 15638241449)) (node (node (lf 3422740499) (lf 10469269532) (lf 3422740499) (lf 3422740499)) (lf 35737416622097) (lf 14832738445) (lf 2023669)) (node (node (lf 32437673631771) (lf 138549740404776) (lf 32437673631771) (lf 32437673631771)) (lf 105015642742935) (lf 6376087579) (lf 17114816699)) (node (node (lf 123705863938193) (lf 16644833376) (lf 123705863938193) (lf 123705863938193)) (lf 106115557138605) (lf 106390194929471084095471648) (lf 3490077))) (node (node (node (lf 9731907719) (lf 3408231) (lf 9731907719) (lf 9731907719)) (lf 1532077) (lf 13758931077) (lf 68726792429613)) (node (node (lf 3556941829) (lf 10940039198) (lf 3556941829) (lf 3556941829)) (lf 12953460909) (lf 16040714383) (lf 2007157)) (node (node (lf 51129505521685) (lf 12214362166) (lf 51129505521685) (lf 51129505521685)) (lf 136901614297257) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 29140078370853) (lf 17047576702) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 59930162520133) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 106115691372703) (lf 131407277777063)) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 15637995657) (lf 17114718415)) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (lf 11363716799950764785700) (lf 712787) (lf 17114800375)) (node (node (lf 7010483411371519295630) (lf 138551351017536) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16845873339) (lf 69825498701903) (lf 70927023611969))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 11806208975238779502624) (lf 128108608659625)) (node (node (lf 927837191354318991) (lf 85771570872336) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702671) (lf 7315529805) (lf 974965)) (node (node (lf 10805747849) (lf 98967321215016) (lf 10805747849) (lf 10805747849)) (lf 1499191) (lf 103367511432038389123694614) (lf 136905574121656)) (node (node (lf 10805829789) (lf 17047249022) (lf 10805829789) (lf 10805829789)) (lf 68723839311901) (lf 122610245099679) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (lf 128105521160359) (lf 581699) (lf 16712016041)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 7449747535) (lf 2007219)) (node (node (lf 102815008792731) (lf 12080144436) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925142) (lf 14832853147) (lf 68727732019261)) (node (node (lf 15101075617) (lf 15772450916) (lf 15101075617) (lf 15101075617)) (lf 139101174472877) (lf 123709890896033) (lf 3522847))) (node (node (node (lf 9731907717) (lf 3539303) (lf 9731907717) (lf 9731907717)) (lf 1925295) (lf 1630279) (lf 15906676941)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (lf 12953460881) (lf 1513254010252525584) (lf 958565)) (node (node (lf 103914654638235) (lf 125356540198966) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184565) (lf 139103322218715) (lf 115457138711704186634747998)) (node (lf 55528088969221) (lf 69823350956087) (lf 107598678058756990325784612) (lf 3326251)))) (node (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (lf 30239321546759) (lf 140200686117023) (lf 9076870068535266394278)) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906349229) (lf 127557309087880) (lf 140203773452463)) (node (node (lf 14429905047) (lf 15033172003) (lf 14429905047) (lf 14429905047)) (lf 11363716799950764670996) (lf 14430134419) (lf 17114783975)) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16845856923) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (lf 8486322021408760414342) (lf 11806492703664705503264) (lf 16712016103)) (node (node (lf 6493974569610265067656) (lf 100065222246416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452263) (lf 7315628109) (lf 974931)) (node (node (lf 828750302433935496) (lf 13087604776) (lf 828750302433935496) (lf 828750302433935496)) (lf 11437512780695877238806) (lf 999917328870719638) (lf 8389615675)) (node (node (lf 10805829777) (lf 14362173526) (lf 10805829777) (lf 10805829777)) (lf 95509714830349899919622172) (lf 140202699579551) (lf 3358995))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 1630403) (lf 876643)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702697) (lf 14027448519) (lf 2023603)) (node (node (lf 120407194820755) (lf 125356405981236) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 16846119067) (lf 114852675792889672121417788)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 139100905971869) (lf 1013431976714698912) (lf 3211559))) (node (node (node (lf 11342585993) (lf 3178861) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 15503843527) (lf 15906480301)) (node (node (lf 810733704834072708) (lf 123155906297886) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959857203) (lf 15101206735) (lf 16712114405)) (node (node (lf 8117414157133615939732) (lf 16644489270) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953526441) (lf 123709890863261) (lf 115457138711701987074490430)) (node (lf 99517413531813) (lf 34638576148511) (lf 9003074085041039229092) (lf 3375413)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 105015642808479) (lf 1908841)) (node (node (lf 25840603766799) (lf 3539325) (lf 25840603766799) (lf 25840603766799)) (lf 4228259887) (lf 1679555) (lf 16040927409)) (node (node (lf 118208171532423) (lf 15435874339) (lf 118208171532423) (lf 118208171532423)) (lf 103915996881045) (lf 761925) (lf 16577781943)) (node (node (lf 53328528793629) (lf 15435874371) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026781) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3539285) (lf 4764803079) (lf 4764803079)) (lf 57727649128485) (lf 106115557105825) (lf 1908965)) (node (node (lf 7674638256168252850312) (lf 16644177936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8781505959783715618958) (lf 14027432077) (lf 1007667)) (node (node (lf 101165808402568) (lf 126455112319016) (lf 101165808402568) (lf 101165808402568)) (lf 105015777091735) (lf 9076798001593970114710) (lf 17114833147)) (node (node (lf 123708011454623) (lf 139652339056726) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 6510338141) (lf 3277083))) (node (node (node (lf 22541129293831) (lf 3457381) (lf 22541129293831) (lf 22541129293831)) (lf 385069) (lf 6778626117) (lf 1925347)) (node (node (lf 3556941843) (lf 16644276252) (lf 3556941843) (lf 3556941843)) (lf 106114751766697) (lf 16040714439) (lf 1859795)) (node (node (lf 981886983952629915) (lf 16644472884) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 8389369947) (lf 139104127525053)) (node (node (lf 1368227) (lf 2031723) (lf 1368227) (lf 1368227)) (lf 9298023808194401632412) (lf 106993846205060452603936802) (lf 3424553))) (node (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (lf 4094009381) (lf 15503777927) (lf 1957999)) (node (node (lf 30238650327047) (lf 138549069316126) (lf 30238650327047) (lf 30238650327047)) (lf 12282405043) (lf 14027432081) (lf 16443547829)) (node (node (lf 34636696870935) (lf 13087801408) (lf 34636696870935) (lf 34636696870935)) (lf 1531963) (lf 1135030266232520860) (lf 1148555360443678942)) (node (lf 125906229469349) (lf 69823216672815) (lf 9003074085041038983332) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 106115691405471) (lf 108203214782563847118798886)) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 14027382981) (lf 17114718439)) (node (node (lf 12282159251) (lf 12214255651) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 1712273) (lf 7986798679)) (node (node (lf 122608365609119) (lf 12885778496) (lf 122608365609119) (lf 122608365609119)) (lf 12819341499) (lf 53332690034719) (lf 9408965512754617893054))) (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 9371810785588751483038) (lf 15638257893)) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (lf 7449468943) (lf 1794243) (lf 130857723101360)) (node (node (lf 10805764233) (lf 16912769148) (lf 10805764233) (lf 10805764233)) (lf 9002839869819446395028) (lf 6376054855) (lf 136905708437688)) (node (node (lf 53328528777233) (lf 16912449603) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311925) (lf 123710025097375) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 869298094524989600) (lf 2040041)) (node (node (lf 82814444134824463330082835) (lf 10940022812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 15906480269) (lf 2056437)) (node (node (lf 50029859676187) (lf 139649252048936) (lf 50029859676187) (lf 50029859676187)) (lf 135801968320663) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 123708011454621) (lf 138553498501216) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 123710025212113) (lf 3522845))) (node (node (node (lf 11342520455) (lf 3424615) (lf 11342520455) (lf 11342520455)) (lf 1925293) (lf 15369543813) (lf 13429720636300764741676)) (node (node (lf 10182836931262867980292) (lf 92369580261406) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686289) (lf 1712209) (lf 8389566565)) (node (node (lf 85837127663781805736280084) (lf 13087719478) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16711622839) (lf 8389369933) (lf 9335178535360133824700)) (node (node (lf 55528357437477) (lf 16913465468) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 59930162274341) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 140200686117047) (lf 128108608413863)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 127557309087940) (lf 17114718383)) (node (node (lf 14429708439) (lf 1335363) (lf 14429708439) (lf 14429708439)) (lf 11363716799950764785684) (lf 745555) (lf 16712130791)) (node (node (lf 8191075032088930599054) (lf 139650862661696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819325083) (lf 69825498701855) (lf 70926889394241))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 11806492703664705601584) (lf 16712016103)) (node (node (lf 927837191354310790) (lf 86871082516496) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 5436448781) (lf 1007733)) (node (node (lf 12416458901) (lf 100066832859176) (lf 12416458901) (lf 12416458901)) (lf 11437260579116744491030) (lf 122609976631447) (lf 2056315)) (node (node (lf 88521357631633) (lf 123159664394326) (lf 88521357631633) (lf 88521357631633)) (lf 68723570810925) (lf 140202699612319) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (lf 128104447385737) (lf 680003) (lf 1925227)) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (lf 11215841098488869093392) (lf 7449731143) (lf 2056439)) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 14967070931) (lf 114852675792889672658419804)) (node (node (lf 123708011454609) (lf 16644866148) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472861) (lf 123709958095056) (lf 3178789))) (node (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (lf 1532067) (lf 56630687948871) (lf 15906676909)) (node (node (lf 10537312389) (lf 10603749406) (lf 10537312389) (lf 10537312389)) (lf 7084346957107568115856) (lf 15101206735) (lf 7852564533)) (node (node (lf 103914386186381) (lf 126456051843126) (lf 103914386186381) (lf 103914386186381)) (lf 12416622761) (lf 123709890977949) (lf 115457138711704186634747966)) (node (lf 55528894341157) (lf 35738356146207) (lf 107598678076771388835266596) (lf 3457325)))) (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 105015911309471) (lf 8781695141208057757862)) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 127557309071496) (lf 9372022478413690945710)) (node (node (lf 100615985488019) (lf 15033720928) (lf 100615985488019) (lf 100615985488019)) (lf 103915996995749) (lf 14698569875) (lf 17114783959)) (node (node (lf 1318945) (lf 15033983072) (lf 1318945) (lf 1318945)) (lf 9224227824150620029082) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 11806492703664571285536) (lf 136904835915945)) (node (node (lf 7674566190327676371080) (lf 9664225296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226767) (lf 14027432133) (lf 974899)) (node (node (lf 87970997764232) (lf 117659019165736) (lf 87970997764232) (lf 87970997764232)) (lf 11437512784544503480342) (lf 1108007568553951382) (lf 8523833435)) (node (node (lf 12953329823) (lf 15772336214) (lf 12953329823) (lf 12953329823)) (lf 95509714816837451367415836) (lf 9371954918371161129118) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3375461) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 1728707) (lf 1007723)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 14966989007) (lf 2056419)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 9224371956933029675162) (lf 114852565098911132447113276)) (node (node (lf 417827) (lf 16644882534) (lf 417827) (lf 417827)) (lf 139100905906333) (lf 123709957996704) (lf 3309863))) (node (node (node (lf 1187977) (lf 3309933) (lf 1187977) (lf 1187977)) (lf 4094042157) (lf 13893165191) (lf 139104127590605)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 14027448465) (lf 16712114357)) (node (node (lf 8117414155484147122316) (lf 138550679928886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16711688377) (lf 139103322218653) (lf 115457101795695841518534718)) (node (lf 95119098552453) (lf 69823216705591) (lf 8707908163813707907236) (lf 3391797)))) (node (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 140200551833775) (lf 57731273498665)) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (lf 7449485359) (lf 1794253) (lf 16040730801)) (node (node (lf 118209782210711) (lf 15436374118) (lf 118209782210711) (lf 118209782210711)) (lf 134702859460773) (lf 761877) (lf 16577650871)) (node (node (lf 35736342749201) (lf 15436636262) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311931) (lf 123710025162959) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1543626759) (lf 1543626759)) (lf 10920688686960707141640) (lf 869299194305118384) (lf 15638241449)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 14832738501) (lf 811059)) (node (node (lf 101165808386184) (lf 11275165736) (lf 101165808386184) (lf 101165808386184)) (lf 101717107859607) (lf 794711) (lf 16980599003)) (node (node (lf 10805813393) (lf 125359358771296) (lf 10805813393) (lf 10805813393)) (lf 103916399665309) (lf 6510338081) (lf 3326235))) (node (node (node (lf 22541129293829) (lf 3506533) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318609442) (lf 6778560517) (lf 2056427)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 97318390276241) (lf 13893165199) (lf 1859763)) (node (node (lf 981886983952621714) (lf 138550545711156) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526455) (lf 6510321741) (lf 1139548161054703836)) (node (node (lf 1466531) (lf 2031851) (lf 1466531) (lf 1466531)) (lf 9298010295745849426076) (lf 15504023779) (lf 3457321))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 127008023109831) (lf 69826438291535)) (node (node (lf 47832447049751) (lf 139648580960286) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 15101206733) (lf 2023543)) (node (node (lf 86441664369572614550798358) (lf 117660629778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228358203) (lf 1135028616763637916) (lf 1148555360443678910)) (node (lf 125905424130181) (lf 69823216672799) (lf 1892455) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 140200686117051) (lf 108203214755541699262988326)) (node (node (lf 112710479126669) (lf 3539315) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 13356277897) (lf 16040911055)) (node (node (lf 14429642899) (lf 12215148598) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 15101206673) (lf 7986798647)) (node (node (lf 122606218076311) (lf 15772155968) (lf 122606218076311) (lf 122606218076311)) (lf 12685107379) (lf 69825498701911) (lf 70927023841377))) (node (node (node (lf 11074084997) (lf 3162443) (lf 11074084997) (lf 11074084997)) (lf 127004935774343) (lf 9371806279240076607646) (lf 136904835916005)) (node (node (lf 927828394321764486) (lf 3539327) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702695) (lf 1053962173398220994) (lf 130857454665904)) (node (node (lf 12416458903) (lf 17046683683) (lf 12416458903) (lf 12416458903)) (lf 9002857884217955877012) (lf 6376054807) (lf 1121531563521933496)) (node (node (lf 53330676293661) (lf 16913031292) (lf 53330676293661) (lf 53330676293661)) (lf 35738221912093) (lf 140202833862815) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (lf 101716705222823) (lf 1597507) (lf 16712016041)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 8707854109071898083468) (lf 2007267)) (node (node (lf 10404369013426366930962) (lf 100067638165556) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7010591510958326464662) (lf 14967087323) (lf 9372081034554964132026)) (node (node (lf 12953329809) (lf 139653010145376) (lf 12953329809) (lf 12953329809)) (lf 139101174472885) (lf 123710025212065) (lf 3359007))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 1433763) (lf 125907840311429) (lf 13429788191944845393964)) (node (node (lf 10537312403) (lf 98966650126366) (lf 10537312403) (lf 10537312403)) (lf 12953460905) (lf 53331750412305) (lf 1024117)) (node (node (lf 85837127663781805736230924) (lf 117659958689846) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288703145) (lf 6241755165) (lf 1139544861982818492)) (node (node (lf 29139809902597) (lf 17047683198) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211759) (lf 107598678076773038304280644) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 106115691307167) (lf 131407143297191)) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (lf 15906218149) (lf 114362498449544) (lf 16040714415)) (node (node (lf 12282159239) (lf 14362001443) (lf 12282159239) (lf 12282159239)) (lf 11363716796102272647188) (lf 679955) (lf 16712130775)) (node (node (lf 8191210140627843104918) (lf 14362001475) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16845889723) (lf 69825364451415) (lf 1729453183866994784))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (lf 8486322024707362447522) (lf 11806492703664705601568) (lf 1908967)) (node (node (lf 26940249612297) (lf 92368640737296) (lf 26940249612297) (lf 26940249612297)) (lf 12819226791) (lf 7315497029) (lf 958515)) (node (node (lf 12416360585) (lf 105564391079976) (lf 12416360585) (lf 12416360585)) (lf 11437512784544503578662) (lf 122609976533143) (lf 8523849851)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810909) (lf 140202699579599) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (lf 6789194545579406164104) (lf 811075) (lf 893035)) (node (node (lf 14161207443) (lf 10469531676) (lf 14161207443) (lf 14161207443)) (lf 11215908654132681342992) (lf 7449862223) (lf 2023651)) (node (node (lf 102814874558611) (lf 117659824472116) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651826838) (lf 14967070875) (lf 114852675792889672658419772)) (node (node (lf 8265006124671624773776) (lf 138553766936676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103915996946589) (lf 1013431976714698912) (lf 3260709))) (node (node (node (lf 11342520453) (lf 3309929) (lf 11342520453) (lf 11342520453)) (lf 1053944579064430754) (lf 12027736546106338197510) (lf 16980484301)) (node (node (lf 12147990677) (lf 13087522846) (lf 12147990677) (lf 12147990677)) (lf 1466419) (lf 1712335) (lf 958517)) (node (node (lf 6936696433977169445004) (lf 12214689846) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136901614280873) (lf 139103053766813) (lf 115457138711704186634616894)) (node (lf 55528894275589) (lf 69823350956079) (lf 128108474179749) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 140200551866551) (lf 9076843046387410583718)) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 12175328519692063703106) (lf 16040960209)) (node (node (lf 118208171532435) (lf 15301640227) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 981902380672499858) (lf 17114783927)) (node (node (lf 18144022470673) (lf 15301640259) (lf 18144022470673) (lf 18144022470673)) (lf 1548349) (lf 123710025195735) (lf 3227907))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 106115691421857) (lf 15638257833)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040583343) (lf 14832771277) (lf 1007715)) (node (node (lf 101165808402580) (lf 123156577386536) (lf 101165808402580) (lf 101165808402580)) (lf 93696104730988573316399126) (lf 1108003719927611542) (lf 8523833403)) (node (node (lf 15100813471) (lf 16644751446) (lf 15100813471) (lf 15100813471)) (lf 106115557187765) (lf 9371950412022486253726) (lf 3211543))) (node (node (node (lf 7305658333200028598407) (lf 3391845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 1859779) (lf 1941739)) (node (node (lf 29139004465171) (lf 125354795368476) (lf 29139004465171) (lf 29139004465171)) (lf 12953460911) (lf 16040730831) (lf 2056403)) (node (node (lf 837756402579759250) (lf 12080472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639157) (lf 1810525) (lf 114852675792886373586534460)) (node (node (lf 811043) (lf 138553901154406) (lf 811043) (lf 811043)) (lf 7084401006900703232156) (lf 123709823778976) (lf 3375401))) (node (node (node (lf 11342585993) (lf 3342701) (lf 11342585993) (lf 11342585993)) (lf 3288702989) (lf 15503909063) (lf 139104127590573)) (node (node (lf 30238650327059) (lf 126454441230366) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 15101206733) (lf 16980549861)) (node (node (lf 8117414157133615890572) (lf 139650191573046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16711622825) (lf 139103053652125) (lf 140204578824415)) (node (lf 125905692598437) (lf 69823216705567) (lf 9003056068993060733092) (lf 3424565)))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (lf 100617059377319) (lf 140200551833759) (lf 197919140266084)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 4228243495) (lf 1695939) (lf 130857723298000)) (node (node (lf 118209782145159) (lf 2031651) (lf 118209782145159) (lf 118209782145159)) (lf 6936804533563976614036) (lf 565269) (lf 136905641238713)) (node (node (lf 53328528793617) (lf 1925187) (lf 53328528793617) (lf 53328528793617)) (lf 68723570860085) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929636) (lf 869299194305118368) (lf 16712016101)) (node (node (lf 1543675923) (lf 139647641436176) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 15906480325) (lf 679987)) (node (node (lf 1269787) (lf 15771959336) (lf 1269787) (lf 1269787)) (lf 105015642841255) (lf 1794139) (lf 16980598971)) (node (node (lf 12953329821) (lf 126458870415456) (lf 12953329821) (lf 12953329821)) (lf 139100906021045) (lf 8657838173) (lf 3391773))) (node (node (node (lf 1188959098322862084) (lf 3539301) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1433773) (lf 11953940561512599404548) (lf 1941613)) (node (node (lf 1946329093) (lf 139648446742556) (lf 1946329093) (lf 1946329093)) (lf 11879686313) (lf 16040845519) (lf 1728691)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 8389402717) (lf 1139548161054703804)) (node (node (lf 1859747) (lf 16912449643) (lf 1859747) (lf 1859747)) (lf 1564735) (lf 8634112179769926238370) (lf 3522857))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (lf 7315365933) (lf 118211393151111) (lf 69826438291503)) (node (node (lf 47832446984199) (lf 11275624488) (lf 47832446984199) (lf 47832446984199)) (lf 12148170899) (lf 14027432081) (lf 8523800679)) (node (node (lf 86441664369572614550798350) (lf 123158187999296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 4094124083) (lf 1135030266232406172) (lf 1148555360443547838)) (node (lf 99517413499013) (lf 69823216607263) (lf 61029942616163) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 106115691372719) (lf 108203214782563847118569510)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 15906250925) (lf 15638077639) (lf 16040911023)) (node (node (lf 10671546503) (lf 12885426211) (lf 10671546503) (lf 10671546503)) (lf 11363464594523139899412) (lf 1728595) (lf 7986667575)) (node (node (lf 122606218076303) (lf 16644571200) (lf 122606218076303) (lf 122606218076303)) (lf 12685107355) (lf 53332690001951) (lf 70927023841345))) (node (node (node (lf 13221568645) (lf 3195211) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1581121) (lf 15638257893)) (node (node (lf 927837190414786694) (lf 3178881) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 1679437) (lf 129757943038128)) (node (node (lf 12416376969) (lf 17046986878) (lf 12416376969) (lf 12416376969)) (lf 9002857885867424645268) (lf 5839052823) (lf 136905708339384)) (node (node (lf 53330676293649) (lf 17046683715) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311917) (lf 140202699612375) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (lf 101716168335497) (lf 565315) (lf 1908905)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 1695823) (lf 2007251)) (node (node (lf 87421711769747) (lf 105565196386356) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 16846135515) (lf 2072701)) (node (node (lf 15100813457) (lf 126459138850916) (lf 15100813457) (lf 15100813457)) (lf 106115557073053) (lf 123710025113761) (lf 3490079))) (node (node (node (lf 11342520455) (lf 3506535) (lf 11342520455) (lf 11342520455)) (lf 1532079) (lf 1026932878448541828) (lf 16980484325)) (node (node (lf 12147925139) (lf 100066161770526) (lf 12147925139) (lf 12147925139)) (lf 11879653521) (lf 53331750395921) (lf 8389566517)) (node (node (lf 88521223397525) (lf 123157516910646) (lf 88521223397525) (lf 88521223397525)) (lf 12953526453) (lf 8389369885) (lf 2089087)) (node (node (lf 55528894308389) (lf 139654889193596) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 107598678076773038304280612) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 140200686117039) (lf 9076870068535266394310)) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992653) (lf 127556637982856) (lf 140203773452495)) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (lf 93091568025196665124454420) (lf 14698602707) (lf 16712130743)) (node (node (lf 8191210140627843072142) (lf 14362894422) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12550824091) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 96718788228421268288176160) (lf 15638257833)) (node (node (lf 44533509398537) (lf 98965710602256) (lf 44533509398537) (lf 44533509398537)) (lf 11745419407) (lf 5167947789) (lf 1007735)) (node (node (lf 12416458889) (lf 11274838056) (lf 12416458889) (lf 12416458889)) (lf 11437512784544503578646) (lf 1108007568553951430) (lf 8389615707)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 68723570745373) (lf 122609976598687) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 1614019) (lf 909419)) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 7449731087) (lf 2023635)) (node (node (lf 120409073885339) (lf 123157382692916) (lf 120409073885339) (lf 120409073885339)) (lf 9076653868811560468630) (lf 14698569883) (lf 114852675792889672658288700)) (node (node (lf 303139) (lf 139653278580836) (lf 303139) (lf 303139)) (lf 139100905971885) (lf 123709958095008) (lf 3309861))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 14430101703) (lf 16980484269)) (node (node (lf 12147925125) (lf 117658348077086) (lf 12147925125) (lf 12147925125)) (lf 3691421747) (lf 14027448465) (lf 16980582645)) (node (node (lf 8117288054694580748428) (lf 15772074038) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711622837) (lf 139103322218701) (lf 115457138711704186097745982)) (node (lf 88255274378863047984037892) (lf 69823350956063) (lf 9003074085041039229124) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 140200551866527) (lf 9076870068535266164902)) (node (node (lf 17043571204103) (lf 3506557) (lf 17043571204103) (lf 17043571204103)) (lf 3288719399) (lf 1695949) (lf 16040927441)) (node (node (lf 118209782145171) (lf 15302156388) (lf 118209782145171) (lf 118209782145171)) (lf 101716973625493) (lf 679957) (lf 16577781975)) (node (node (lf 35736342749213) (lf 15302418532) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026805) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (lf 26940786663461) (lf 106115557171377) (lf 16712016101)) (node (node (lf 7674638256168252850316) (lf 123154966773776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040452239) (lf 15906513101) (lf 1007699)) (node (node (lf 101165137297544) (lf 125355600674856) (lf 101165137297544) (lf 101165137297544)) (lf 105015777091751) (lf 1108007568553853078) (lf 8255135803)) (node (node (lf 123705863954577) (lf 138552827412566) (lf 123705863954577) (lf 123705863954577)) (lf 106115557187741) (lf 1843297) (lf 3277079))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 1613893) (lf 1958123)) (node (node (lf 1946329107) (lf 126454307012636) (lf 1946329107) (lf 1946329107)) (lf 11879702673) (lf 14966972615) (lf 2056371)) (node (node (lf 981871590655615122) (lf 15772057652) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 6510321755) (lf 139104664395965)) (node (node (lf 1351843) (lf 139653412798566) (lf 1351843) (lf 1351843)) (lf 9298023808194401697964) (lf 6913040483) (lf 3408169))) (node (node (node (lf 1384585) (lf 3211631) (lf 1384585) (lf 1384585)) (lf 7315267629) (lf 14430036103) (lf 9298226494919463764140)) (node (node (lf 47832446984211) (lf 16644292638) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 1712333) (lf 16980549813)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 9150449853405433594024) (lf 1008927827197264028) (lf 140203773386943)) (node (lf 99517145063557) (lf 34638307647519) (lf 9003074083391570215076) (lf 3473717)))) (node (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 7084410014100092207262) (lf 197919140266024)) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 1794255) (lf 130857723297968)) (node (node (lf 7896026205551422750854) (lf 2031779) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002857885867424759972) (lf 12544308438262308438036) (lf 136905708437736)) (node (node (lf 53330676293663) (lf 2031683) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 869299194305052832) (lf 136904835899561)) (node (node (lf 1812111379) (lf 86871887822876) (lf 1812111379) (lf 1812111379)) (lf 26941189333009) (lf 15906611405) (lf 111830139851395718072385586)) (node (node (lf 17044376608787) (lf 16644374568) (lf 17044376608787) (lf 17044376608787)) (lf 100617327796375) (lf 6376104027) (lf 17114816731)) (node (node (lf 15100813469) (lf 15033262176) (lf 15100813469) (lf 15100813469)) (lf 139100906021021) (lf 6510321697) (lf 3440925))) (node (node (node (lf 9731907719) (lf 3359079) (lf 9731907719) (lf 9731907719)) (lf 1417379) (lf 15369609413) (lf 68726792429645)) (node (node (lf 3557007381) (lf 10603487262) (lf 3557007381) (lf 3557007381)) (lf 106114751766673) (lf 14966972559) (lf 9224480056518695862450)) (node (node (lf 33537051025429) (lf 105565330604086) (lf 33537051025429) (lf 33537051025429)) (lf 12416639145) (lf 6510321693) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 16913358972) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 1876069) (lf 3162411))) (node (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234829) (lf 127008023044231) (lf 69826438094895)) (node (node (lf 10256777031044682629126) (lf 12080021539) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550856883) (lf 1843409) (lf 8523800663)) (node (node (lf 86441664369572614550765582) (lf 125357211287616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228341787) (lf 1826911) (lf 1148555359906676926)) (node (lf 125906229502117) (lf 96114251527134608856825886) (lf 61029808365639) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27a60cb83e70859 0xd161a286d10699 0xc7618e86c9064d 0x1db21a6c2f90691) (w 0x1c041fd89eb8e5a 0x1014207826c93db 0x1ac435b876c93df 0x215644988548d63)) (q (w 0x1d863b286c30ec1 0x1d9638985ad0a5d 0x1ff24f8c89d1075 0x1e144f649f3913a) (w 0x224c44849f58b16 0x17e24fcc84913ef 0xcb22f9c5f30d8a 0x7bc12d83f9041a))) (q (q (w 0x1e443cb87cb0fc6 0x1c04000878f0f2a 0x1b4436d86108bf3 0x1b3c36a87788f97) (w 0x59c063815493f7 0x5d41c3815a82ab 0x1ae4197416782de 0x228440289fd8eda)) (q (w 0x20f441f87a30f4a 0x168c2cc84a4907b 0x3ec177832e93ff 0x280e39c875a9403) (w 0x108618183010841 0x42c502c7130a65 0x282644e889a940f 0x1d3c3b68a0b911e)))) (q (q (q (w 0x283639686ff0b26 0x283e0a380e902d9 0x14c629886cf0a6d 0x24b2508c59b08de) (w 0x280a509c98706ea 0x1bdc4f14a038dde 0x1b2c3ad4a158de6 0x28660da8138942f)) (q (w 0x100e201840d04d9 0x1802206c1b30271 0x224c3de4a1b8bae 0x287639c875e8f7b) (w 0xdd432486ef0e51 0x287e4ac892912b6 0x20c641d889d1061 0x28863fa88890f7d))) (q (q (w 0x284a511c8931025 0x1b043934a2586e6 0x289e51287298e52 0x24fa413c88d104d) (w 0x284e5098a2506e2 0x211a512c4ff0b95 0x1afa514c89b113a 0x1ca243fc7a910fe)) (q (w 0xdbc49f4a2b8c92 0x6d40994a2d86d6 0x28c644487f4945f 0x28ce49a8a2b1381) (w 0x1fc202ac47700a9 0x28ac4b84a3593e6 0x10741a44a379256 0x224c4194a398e2a))))) (q (q (q (q (w 0x28f633385ee9477 0x28860b28a21061d 0x212a51fc7a90fe1 0x288c3f9484b909a) (w 0xc1c521c4291483 0x291e42585c0948b 0x14d2524c71b0691 0x1bbc3914a4b88ea)) (q (w 0x1efc4448834949b 0x14ca3dfc1650a3e 0xdd44ac48358b3e 0x1d72516ca2d1252) (w 0x11dc29b4a4f8e72 0x14c229bc7130b62 0xfa43b64a5188ee 0x295644e881094a7))) (q (q (w 0x204252bc4ff0921 0x28c41884a5993e6 0x291421486ad102a 0x296e3218728948b) (w 0x297646c83751189 0x3fa52fc6d10641 0xb6413647b58f6a 0x298e172844294c3)) (q (w 0xcb2532c1a90315 0x13fc2ea4a678ffa 0xc44356830694d3 0x1c2438689b8860f) (w 0x1bcc377895a8623 0x29b6333876094d7 0x20aa3d2c7a50f81 0x96c24a87e7108a)))) (q (q (q (w 0x29be38687228f83 0x1c92538c70f0e45 0x11dc00a46498c92 0x1bdc1e2875e94e7) (w 0x96c3cf87e894eb 0x1ac6358851e8fd3 0xd2253bc6c70a69 0x14c1294a798e2a)) (q (w 0x29f6110834494f7 0x1d7a53fc6bb0bd1 0x2792540c3d10dee 0x1cf41364a838dfe) (w 0x281e2d88a06950b 0x28a62e08a2913d9 0x12ce24784b30921 0x1fca543c28304d9))) (q (q (w 0x268400a47f39126 0xdd44b849a1923e 0x1b1c3af4a8986be 0x2a3633687609517) (w 0x21343fc4a8f8aea 0xc0400a4a91906e 0x2a561e883209527 0x226a54bc41504d9)) (q (w 0x2a6e2188a9994aa 0x251a41bc84d106d 0x29ca54ec94f0392 0xb9412b4a7388a2) (w 0x2a8636e8534953f 0x2a8e0df81a911e1 0x2a960eb81d904a5 0x2942553c65d0ec1)))))) (q (q (q (q (q (w 0x167c2984aa98b2a 0x2ab644e885e9557 0x1a72399c7330ed9 0x1b741a54aaf8cce) (w 0x31c0c44ab18d9e 0x13ec2b785ca818f 0x2ad638a834a9567 0x1c8a3f3c7e704b5)) (q (w 0x16942e94ab78e12 0x15242e74ab9836a 0x18d411282549577 0x2afe2b98a80957b) (w 0x1a72560c4d90d25 0x2a4c1a54ac3897a 0x2a4e111871908f2 0x135c2a284bb0949))) (q (q (w 0x1d6a562c5d30baa 0xb743534ac78d92 0x1b0c3be4ac98cde 0x6f4076813a9597) (w 0x23844768014959b 0x23b638d834a91c3 0x2b3e0ec81db120a 0x2a5617c86f71529)) (q (w 0x2b4632382e504a9 0x2b4e0de83cb0885 0x225256aca590859 0x222444a4ad79462) (w 0x2b6e56b874e95b3 0x15843a74add860e 0x2b86520830a95bf 0x1c7a571c0730265)))) (q (q (q (w 0x2b9e3058ae58e16 0x1e8c39688950e9d 0xc243bd87f51372 0xbbc156878b0746) (w 0x2594115897b03ce 0xdd41b183731266 0x253437086c303b2 0x157437889ad0de6)) (q (w 0x10ca3d1c6ef136e 0x4e23fac2bb0326 0x1e8c394489580e6 0x14c385847515ce) (w 0x223a3d1c60d0c16 0x16fc3a74ae793e6 0x2274408888f085a 0xfa4380832d0ffa))) (q (q (w 0x2b9c19645bf8e5a 0x1cb41f487010e9e 0xd8c1b789448ffb 0x2ba61f4832c95cf) (w 0x1c041f48ad50659 0x2bb6511889095d7 0x3ac09d4aef885a 0x1f64444881495e3)) (q (w 0x1e8e29d87a295e7 0x201c29487a71081 0x2bd627b84929083 0x21da56dcadb0611) (w 0x209e3408495104e 0x2bde0cf83ef0861 0x200257cc7390ef1 0xcb4400c8a11112))))) (q (q (q (q (w 0x221c3ca4afb8eda 0x2bfe00087e315fb 0x1f62580c3cf04d9 0xef458047d99112) (w 0x457e88289603 0x22443a74afd892a 0xbbc1844b038f42 0x2246448874c960b)) (q (w 0xc8a583c8871051 0x15b42a94b0985f2 0xbbc1964b0b8296 0x9b2587c701161b) (w 0x1e721dfc3bf07a6 0xbf4068479d8f3e 0x104c144826c8f3f 0xbe41a683230642))) (q (q (w 0x2c4e17f86de9623 0x8f241fc84d107d 0xbfc1364b1583ce 0x2c3e1f48b0e962f) (w 0x2bea58cc73b0dbd 0x1e14380858b07f6 0x100421e4b1b8e5a 0x2c7e447874e963b)) (q (w 0x10b2590caef0e9d 0x2c961858b239482 0x2c9e35282870d39 0x2ca63bd86c30e3d) (w 0x19da500c7071401 0x8aa595c69d164e 0x9b2596c2a5048a 0x1e844484b2f8e82)))) (q (q (q (w 0x1e5c3ca80008f43 0x1e5e3d48a668f2b 0x10ea3d4c6f10bdd 0x19da448c2ad054a) (w 0x299e34f86a5096e 0xc7a598c1490319 0x1e9c3ee4b3385f2 0x201e3d388068fbb)) (q (w 0x96a3d3c7a70ff5 0xd5c58447fb95fe 0x1f8e3f1825a95ff 0x1252584c6bb0659) (w 0xed413648299052 0xf341dd826c966b 0x2ce633385f0966f 0x2ba259dc2890641))) (q (q (w 0x2ba259ec701146a 0x2040ba4ae98e02 0x19d633a85f0967f 0x25a0c6b90ed9) (w 0x27323c7c7910f1e 0x1e463788a6b03ce 0x1f6a5a1c8130865 0x196c59747db90fa)) (q (w 0x1c1c1f38332965f 0x2d1e39c877a968b 0x20ca596c1d91659 0x1acc19548339446) (w 0x157c464432b8666 0x20ee52a883a8667 0x2c82511c2ef0661 0x1cb457583e90d5a))))))) (q (q (q (q (q (q (w 0x2d2656a8b0c94ab 0x1d3a5a5c57f0a65 0x2d3e1858b4d8d72 0x3425a8c2e3016d) (w 0x1fe45a74b53828e 0x108a44bc6e7112e 0x1f525aac147029a 0x37c5704b57913a)) (q (w 0xdd43944ae18dda 0x8ac12e8a6696b3 0x2d761f38b0c96b7 0x1b7a5afcb230611) (w 0xf5a1c7c391071e 0xabc0534387870e 0xf5e03b813a8723 0x1c925b0c2c90865))) (q (q (w 0x2cd25b1c36f0de6 0x1bc45ad4b358782 0xd8c1ba8b2d0dde 0x7644f087290e3e) (w 0xd8c1ba822a96b7 0x2d6c59482ad0e4e 0xc2a393c05303b2 0x29641954b29946a)) (q (w 0x1c9a5b2c43116b7 0x182e385860b0c1a 0x1c9e37983570e41 0x8f25b3c4d10b99) (w 0xfbc3b64b698fba 0x4241a44b6b8b26 0x12dc34f4b6d86c6 0xabc0554b6f8d4a)))) (q (q (q (w 0x2dc63218724855f 0xc7a5b9c6370e41 0xa1c3ae86d70506 0x2dde16a844096eb) (w 0x1f025bcc09f0171 0x22825bdc1410286 0x18ac3904b7d9112 0x9842114b7f8e16)) (q (w 0x1bcc5374b8184ba 0x215e56c88569707 0x2b6628785950a5d 0xede1db83c704d9) (w 0x9b25c2c5a50ef9 0xb842214b8785c2 0xbec103831e9713 0x14c1a54b8b84c2))) (q (q (w 0x19f43e04b8d80a2 0x13fc2494b8f8cf6 0x2e4e31587289723 0x8ba5cac5db0c21) (w 0x11409c4b97855a 0xd245c68b969733 0x2e5e08885350696 0x3bc09d80250645)) (q (w 0x1dcc35c83349737 0x222443e88a11006 0xeda5cec86310ca 0x2e7e2208443080e) (w 0xb5413683b71639 0x2cd21dbcb9f05c2 0xf045c44b1d85aa 0x2e7e27a85d49713))))) (q (q (q (q (w 0x2e743014ba18ade 0x1d4c42b85e6973b 0x215e371866103c6 0x1fa44dca3f1135) (w 0x2df4431407f803a 0x2df631b8968947f 0x252c4ab89ff11c9 0x110c170840293ff)) (q (w 0x21f44324ba3887a 0x2e9627885d290cb 0x2b3a5d3c59f0ba5 0x2e5e5cb8acf8222) (w 0x2ea6278859b0ba5 0x173a5d5c5710ba9 0x217a5d6c5950ad6 0x1bc578485f96ae))) (q (q (w 0x2ebe04c8b7a96af 0x4fc04b80990ff5 0x6540bd817f0282 0x1dec3048346812f) (w 0x164c47c40998816 0x147a304c9b713ce 0x21f442c4a919522 0x4e4011813490b3)) (q (w 0x2ece37887249763 0x11025dac70b0c4a 0x101c5c34bb7854a 0x2e1e21e84430802) (w 0xe4a5dcc40104d9 0x102c1a341498292 0x9418e4bbb8e2a 0x199c3ae40238046)))) (q (q (q (w 0x2a1e1538a86977b 0x2a1a5dfc0470c29 0x110c190832705f6 0x2f06369877a864f) (w 0xc7a5e1c9ef16ed 0x1de25e2c6c50db6 0x1b6c1914bc78d06 0x1e740004bc98d8a)) (q (w 0x59403d8b7a8f3b 0x274a5bdc19502c6 0xad43514bcb8426 0x2f3e2ce8530979b) (w 0x176c31187170c29 0x101c5db834697a3 0x11042038b34976f 0x27c0c74bd38886))) (q (q (w 0x2f5e1c1842297ab 0x28363c383ef1419 0x1d3a54bc41b152d 0x8041914bd98ace) (w 0xac41a34bdb8df2 0x1c5439c841b0ef6 0xd34156834a97bb 0x1cf41368bdf85f2)) (q (w 0x175c3014be18d96 0x2f9638c834c97c7 0x2f5e1a68bdf17ad 0x281259dcb3b0645) (w 0xc08f4a058b3a 0xf741a24be7800a 0x1b945064be98416 0x2fb61d48beb8ace)))))) (q (q (q (q (q (w 0x2fbe2b383a91419 0xd3240dc81d1035 0x141405d4bf1952e 0x2f7c5888bd697e7) (w 0x2fc2588c2f90642 0x1e1c3a74bd78e2a 0x2f745804bf18e5a 0x2cbc3bd4bf585f2)) (q (w 0x2fe63798a7097ef 0x2fee27f862d0921 0x2ff60dc84030881 0x2b3a431c88910c5) (w 0x101c5bb4acf8652 0x2dde1e483b904da 0x2ffe334845f0bdd 0x9b2600c57f0b9d))) (q (q (w 0xf6a601c3c90772 0x1dea1edc25d04ce 0x176c3074c058dae 0x1f2640e87c8980f) (w 0x1daa604c5551801 0x11e45fd4c0b8e5a 0x2dae3968b6a981b 0x1e043be868b165d)) (q (w 0x1254583881e981f 0xfbc54d445d88ba 0x42451c481f96d6 0x3ec4b94a3985f2) (w 0x2c745c34a9b91f2 0x105c3be4b0797a6 0x1d7220bcb2f04da 0xc8419386d70caa)))) (q (q (q (w 0x1e02193c3c5087a 0x25aa3bfc77f0d96 0x47a3c0c8f501f6 0x27aa58ec2f905fa) (w 0xa2c1034bd38b26 0x12c157428b8052 0xe460258390855f 0x8c2145c1d70515)) (q (w 0x764116423183b2 0x1d1632d8744845b 0x1202349c6570d25 0x11542ee448188a2) (w 0x145622985148bbb 0x8aa233c44f08cd 0x764119422b83b2 0x8be0ec822e8467))) (q (q (w 0x81a33bc6550ced 0x75c101420783ae 0x8260eb82088407 0x2b02102c1d70409) (w 0x1bbc3c84ac18cae 0x2bfe3798afe8f23 0x28e2393c70f0e4d 0x75c5434a3986aa)) (q (w 0x19963268664950f 0x86a331c64d0cc5 0x1124236421b83a2 0x1a06327868088db) (w 0x7ba2ecc6510bb1 0x46429b41ef839e 0x19461b38acc8a6f 0x19d255ec0671579))))) (q (q (q (q (w 0x1c3c5b646758dea 0x294e3808a52959b 0x2daa5a2c0fb1689 0xf3c5ba4b6b8dfe) (w 0x2dd637f8bd296db 0x2b1241ec7011079 0x9ac5c54ac5889e 0x2a4e2288a929717)) (q (w 0x295257dc70115f5 0x1c5404c4a558f0e 0x207e37f881e8133 0x1ff25c7c64f171d) (w 0x1c145ce47fd8f0e 0x2e5e1948b96973b 0x22fcc1cf0bf1 0x1e4c000479b8f36))) (q (q (w 0x63cc80008f27 0x96a061c7b10185 0x1f8412d47998fbe 0x96e3f2825a8f63) (w 0xe02140c7eb0501 0x209424a43819012 0x1f8641584948fbf 0x150a24ac82d0929)) (q (w 0x21442ec45439086 0x1f9644086be8bb3 0x1afa3f5c8830d7d 0x22743e246bf910a) (w 0x30e44e80c28f8b 0x150a1c0c89d0701 0x224c3f245439126 0xa0643e82808fcb)))) (q (q (q (w 0x1f1a3f5c8890fd5 0x20743e147c7909a 0x1e6644587988f87 0x1e4a3efc88b0fbd) (w 0x22343d84793911a 0x176644685d88f63 0x1f32404c8871041 0x21e443547cd90f2)) (q (w 0x643c8000903b 0x1eba12dc87904b5 0x21143cd47af908a 0x1f8642287e08f37) (w 0x523ddc80f0f75 0x114c00a449d893a 0x113e227801488a7 0x52222c4450029))) (q (q (w 0x115400a445188a2 0x126624c801488ab 0x52251c4a30029 0x265c00a480f9262) (w 0x20964bc80149043 0x52415c9a50029 0x263c00a482d9352 0x21164b180149087)) (q (w 0x52426c99b0029 0x252c00a48519326 0x56467801490d7 0x1292009c0130949) (w 0x3c25240098012 0x12960ee85dc801f 0x1152222c90b0889 0x7542ec445583ba)))))))) (q (q (q (q (q (q (q (w 0x177647e880e8bb3 0x2092407c9171041 0x248c41548219212 0x20ae493882c904b) (w 0x2112416c90f1085 0x246c4264843920a 0x21364898850908b 0x52428c90110d5)) (q (w 0x1e1c5b540159186 0x21e637b8b6c90d7 0x2e5a40fc787103d 0x2964214487d8e36) (w 0xc22440c3e71402 0x3032441c1e714fe 0xe8c46d488580ca 0xbc43fd48878742))) (q (q (w 0xc1c18581e505e6 0x2cec01282069113 0x2154441488b8646 0x2682441c6eb0fe6) (w 0x276c004800f0026 0x13fc2318492911b 0x40c4d048938c72 0x3ec197489d821a)) (q (w 0x1c6430a48c387ce 0x1a72484c223119f 0x822498c66909f6 0x18d455e82530506) (w 0xfec500494b844a 0x2cec1ec832092c7 0x29e23a0c6d70e82 0x191c2484979952e)))) (q (q (q (w 0x12b43e0498f89fe 0x179c2f4864d04ee 0x1df415a841e9327 0xc8a4cbc73915f2) (w 0x266e37b82f903ee 0x231a3a0c6c30e81 0x172a4d2c3a30752 0x1e43df49a989e2)) (q (w 0x30a53fc6e908b6 0x2a1a061c2f3027e 0x9541298347082a 0x1c54341862f0f96) (w 0x2ebc0bf42f38446 0x10560bf809b02f6 0x28023e5c3a11101 0xf9c440c2ef1652))) (q (q (w 0x4340818850957b 0xb4c16f8bb89653 0x2c216fc443087a 0xc7a058c2a70566) (w 0x2e2c17d8b6b805a 0x21e4153826d16db 0x2e2e1938443087a 0x2e5e18e828b02e9)) (q (w 0x2bf6286850b15f9 0x1d843af82871509 0x83c10a87fa950b 0x85639c877c841f) (w 0x2e2e1e286f71715 0xc84016828d040d 0x1d843af86d7063e 0x2ee6105823c975f))))) (q (q (q (q (w 0x2db617d8b6d0641 0x14d2399c5810e65 0x84c5f14bd38daa 0x16a42878b0a981b) (w 0x4540684b0b8e76 0x51c17e8c118a22 0xbdc1974c1381d2 0x305e3898214982b)) (q (w 0x223260cc3511665 0x1cf43af4c1b8b4e 0xecc12d880a983b 0x307e14182068767) (w 0x175c610c2130c09 0xfec2c587709847 0x11ce239848c984b 0x2232613c46f0ec9))) (q (q (w 0x2082614c5af0b52 0x30ae004800f0026 0x2784004800f1055 0x20403580ba985b) (w 0x30c61a88348985f 0x24521fac3f50ed9 0x24560e781d50bce 0x211c4038a0913f9)) (q (w 0x1d344ee49fd909e 0x2032619c64d0ca6 0xffe1bd83ff04b6 0x14c2329c6530e95) (w 0x1cc43a7480d8b5e 0x30de3898782986b 0x30e608a81191341 0x19343ef88710cc9)))) (q (q (q (w 0xb343cc87ec9877 0x13a43ef882e859b 0x1f7e13b866489d3 0x1fb617c83510641) (w 0x76432b82b11601 0x30f614c832c905f 0x1d52329c64d0ca5 0xe6c61a4c3f84e6)) (q (w 0x310601f8604986b 0x310e14d829717c5 0x311637b83c50fd9 0x1f7a620c03d1881) (w 0xf741964c478952 0x312e34186a49893 0x313619286d70ebd 0x19343ef87e910e9))) (q (q (w 0x313637b8c4c989f 0x18b4628c4750c1d 0xbe46184c538d06 0x3156018844e9863) (w 0x8fa62bc66f040d 0x9dc61f4c59803e 0x316e3418782987f 0x3152618c71b1861)) (q (w 0x26146154c5583ae 0x30ae1f58430930b 0x2be262ec7350ed5 0x19bc5274c5f8d12) (w 0x318e37b83cf18c3 0x10fa632c01308a1 0x10440d68c0f05c2 0x1f84439866298cf)))))) (q (q (q (q (q (w 0x21ee43d868098d3 0x31ae15e82c30fcd 0x4c004800f1059 0x140c45c49b39366) (w 0x11dc08e853498db 0x206c2164c6f8e36 0x31ce40a842c98e3 0x1dbe3b886af0edd)) (q (w 0x22323b8c4311532 0x1d8a63ac5750ada 0x46c47b4c778e7a 0x30e4614853098f3) (w 0x2f2e3168bca9873 0x282419786b914a5 0x1c146064c7b93e6 0x31fe4f78c0e98fb))) (q (q (w 0x2fda640c85f0481 0x2fde17082d513de 0x2232641ca090ed9 0x132c3024c858e76) (w 0x1c142eb861b181a 0x11d424844cb8426 0x3cc2348530981b 0x30363168c0c990f)) (q (w 0x322627684f71119 0x1d72577caef17e1 0xad420b4c8b8e7a 0x105e6318c1715f2) (w 0x1842631c00f18a9 0x18ac34187790da6 0x1de4369860e991b 0x18ac64686830f46)))) (q (q (q (w 0x323e4038868991b 0x1e2c2b083a91641 0x16242c087e09643 0x32463cb87d48b03) (w 0x27864f080131859 0x1dba616c7010ed5 0x32043024c93914a 0x186c2eb87050426)) (q (w 0xb8416a826c9903 0x76c0eb831e992b 0x326636b8322992f 0xc7264dc55d12e5) (w 0x11dc6324c9d8786 0x1c146104c6588de 0x20444f9832e9843 0x31ee3808c7a993f))) (q (q (w 0x124a4fec70113f9 0x2bb42194ca188c2 0x329623a85309947 0x329e2598467091d) (w 0x8aa63dc3e918f5 0x32a630a860f0562 0x32ae03085030921 0x122a252c6590949)) (q (w 0x122a656c491004e 0x84c5b24caf88ce 0x2dae5b583209963 0x1ac23084f90919) (w 0x1814647832a80d7 0x32d6321871e9967 0x32de23b811d0a61 0x2caa65cc51108a5))))) (q (q (q (q (w 0x2140ba4cbb8d12 0x32fe345877a997b 0x330616b809f016d 0x330e2c583ef0ee1) (w 0x1ca2662c7090e3d 0x315c18f4cc786d2 0x1b2c368875d16d6 0x30ae1608c2a98af)) (q (w 0xcb2664cc430861 0xf9638283e5042e 0x14ba665c2190661 0x18b43074ccd8b4e) (w 0x1c4c6294ccf8d06 0x183c305861098a7 0x1d32305c7090ece 0x126c2bc4cd18746))) (q (q (w 0x139c2e045798afa 0x334e2d18ba48afb 0x6340c582b3014d 0x335624f8599014f) (w 0x2e266bc7e5113d 0x135c2404095812a 0x336e5f380f099b3 0x337603780ef0275)) (q (w 0x2d1a193c6f7064d 0x17143af4cdf8e2a 0x338e333875a99c3 0x2ddc5c34ce58dea) (w 0x2e1e41b851e96ef 0x44409a485b90b6 0x20d6085883499cf 0x17ca5dfc045177d)))) (q (q (q (w 0x19a43534ce98cd2 0x33b63788ab699d7 0x4da4fcc9f90b81 0x14ca677c34b008a) (w 0x2c0c44f4cf18222 0xeb44f5872d1607 0x19bc3b04cf38ac2 0x33de034813a99eb)) (q (w 0x33e60888ab10a69 0x2eca67dc06508a5 0x190c5b14cfd8c7a 0x3406083813899ff) (w 0x1ca2681c05f0362 0x1c345264d058c6e 0x2e244f7843c9a0f 0x4d4021813a9a13))) (q (q (w 0x19ac0ff85f09a17 0x39407585dc9a1b 0x183c3d186109a1f 0x34462ed85f08f47) (w 0x2eea689c6ff13d5 0x30161138691180a 0x1e8a68ac04f045d 0x345e38586250bb6)) (q (w 0x1bc43338a1716e5 0x346616a843a96e7 0x1a9a68dc13d02c5 0x28fc3b54d1d89fe) (w 0x6040c2816e9a3f 0xe9c61f84328303 0x26a62cd89a8830b 0x298a61fc4ff0ba5))))))) (q (q (q (q (q (q (w 0xdcc4bb4a6386ca 0x348e31e871e9a43 0x2bba692c36f1291 0x6fc2e74aef8f0e) (w 0xc8417e8c549a4f 0x14ec4c84d29863a 0x34b60da85ce9a57 0x224a2e8c5050ba1)) (q (w 0x159c577489380de 0x1c4462d4d2f8752 0x34c6238860e98b7 0x2c7a5e3c711178d) (w 0x112c17783a310fe 0x166c5b34b1f889a 0x59e045816696cf 0x34ce0df81b502ad))) (q (q (w 0xdda69ac71718a1 0x34de099813500ee 0x34e634485a10efd 0x111600980090889) (w 0xc2a5dec6f51779 0x6cc09a4d3b81be 0x34fe38b85349a7b 0x4da6a0c3cb0ec1)) (q (w 0x1c5c5254d4380ee 0x11d427f8cac9497 0x351e6568cae9a8b 0x21726a4c3750c91) (w 0x1bbc65a4b6996d2 0x21726a6c7091a97 0x11bc29a4d4f8f4e 0x354e0d88ae29aa3)))) (q (q (q (w 0xc2a6aac6431989 0x17526abc87f0fe2 0xdcc5374d598a0a 0x18c45724d5b8dde) (w 0x357e2aa851e9abb 0x1bb406f8a910615 0x1dfa548c4470896 0x327c2164d618d12)) (q (w 0x359616484309ac7 0x25dc4a4821316b9 0xdd41b9836f125e 0x118457a4d678e0a) (w 0xe8c56a8b5c9ad3 0x1e1c5294ad587ce 0xdcc3944d6b8e5a 0x280438388409adb))) (q (q (w 0x23ac4c683e701f6 0x112c22485a50b3a 0x335c6b54d6f8afe 0x35bc4d387010e5a) (w 0xbbc226844b0afe 0xdcc52d4cd78dce 0x18963128ae49ae3 0x35ce29780510a65)) (q (w 0x35d627d84f1001d 0x29426bbc5710b9d 0x19409c4a51821e 0x11f623e85309af3) (w 0x35ee1f3819f0861 0x1bbc6bec70d0e3d 0x3606377871e9aff 0x3a6c1c7c71009))))) (q (q (q (q (w 0x14d429884d30a1e 0x13c38684910966 0x13c29a4d85808a 0xf9c0cd817a9b0f) (w 0x32363858c8c9b13 0x1b143788bbf194d 0xc31884790e3e 0x1a0c3054d8b8e16)) (q (w 0x17c26c6c6c50c17 0xdbc3944d8f862a 0x364e2c28d6a9b23 0x365617786e70615) (w 0xcba545c6d51515 0x1f926c1c17b1b06 0x153455d4d9785de 0x13d422f848c9577))) (q (q (w 0x366e2ce8c3e9b33 0x39c17e851101a1 0xb441194d9d820a 0x3a6cfc25704a6) (w 0x1112554ca111552 0x199c6454445801e 0x3686341869c9917 0x1a8a222c99d0889)) (q (w 0xfa45774da3854e 0x166c087847c9b4b 0x11dc6cc8aa888fb 0x154a554c065021e) (w 0x176c2fa4d998ad2 0x16542cd84449b4f 0x2c7e3968b1e9b53 0x23346d5c3ad1521)))) (q (q (q (w 0x3ec42089629b5b 0x1c5c23a86169083 0x12026d8c6351b5f 0x122c3868db380ca) (w 0x2dfc3218b630926 0x23aa6dac6f306de 0x6d44c6897717de 0x269c2e98a6f0392)) (q (w 0x1b94379836f156e 0xbbc6d54bef9346 0x23345f789491b57 0x15542b785711346) (w 0x36ac4d14bef8b96 0x36ac6da89489b57 0x15bc2b884bb119a 0x16d26d5c4970aaa))) (q (q (w 0x125c2ea8a6f036a 0xdbc3798ab70936 0x10a26dacbef1b56 0xdd449782c915c2) (w 0x268c2da86ef14de 0xf9c1d08cd71ade 0x25dc47588b3119a 0x7240da81c7037e)) (q (w 0x252417785d50326 0x125c5f78dab1b6a 0x22ce4b0899f0936 0xcba570c70d1969) (w 0x15ac6d64bef87d2 0xfec4754cb58aaa 0x172c2bf85990ee6 0x1cb43f588a1196a)))))) (q (q (q (q (q (w 0x1a0c22289a70e02 0x2cac17786790d0a 0x1bbc37889491346 0x18ac38f86e10de6) (w 0x1134225899d0e16 0x269c42088ea8fd7 0x11242cb85991083 0x21024cec57f0896)) (q (w 0x267422285a30b42 0x26342bf844b0892 0x11163828d251b52 0x2a42225c6431b21) (w 0x6fc4bb88cd0742 0xbbc2aa899f06e6 0x174c22589611292 0x1fac4cc84450b96))) (q (q (w 0x296c4b0899f1166 0x143c6b94445933e 0x111627f84448fd7 0xc22420c6330e49) (w 0x2ab430248b38746 0x25de4038c92919b 0x18524cec5111495 0x11d43868ca91b0a)) (q (w 0x3cc1974a918c62 0x32d63868cfe9927 0x1ffa58fc701163d 0x23ac30d8d671106) (w 0x111c1ba8a07125e 0x2c7c4d38c531332 0x1b1c362878b0746 0x157439486f1132a)))) (q (q (q (w 0x1bbc4d184451322 0x2524376870d0e3e 0x34843218961196a 0x34aa475c6430e52) (w 0x1116475898d088a 0x2ef2475c0771115 0x21405d49618e72 0xf44536498d89fa)) (q (w 0x266627686a4932b 0x10b24d3c5db0bdd 0x134c2464b1f834a 0x335e087853100ca) (w 0x267a690c0650265 0xd8c5d94445888a 0x349628785329767 0x94a695c68313f5))) (q (q (w 0x4346bc4d678446 0x33be0868cee9adf 0xd3a6b9c1bf0269 0x1ce46714d858e36) (w 0x36343904ce38dea 0x36a61b187289b1b 0xd2a538c36314e1 0xbc09b4dab8446)) (q (w 0x11c67c4027804e 0x16ca6d6c71b008a 0xd8c52d4db58936 0x36e6222899f1b6f) (w 0x36ee38783631499 0x36f6387863d1765 0x1be40fc80e70645 0x370603b81389b7f))))) (q (q (q (q (w 0x317a475c8eb026d 0x19ac2f84c5f8b42 0x37161a983209b87 0x119a6e3c3a30859) (w 0x37262458cad097a 0x32ee24b84f11975 0x14c4299847f1971 0xbec18f4cb98e2e)) (q (w 0xb3c5304dcb83f2 0x124c26c8db294c3 0xbc2334db38916 0x373e388860e9b9b) (w 0x3746258853f0929 0x185a589c7191625 0x80a6e9c6830e22 0x1ea41448dd58062))) (q (q (w 0x29b43ad86d30be2 0xa941294dd78cce 0xd845154dd984ae 0x69c0cf88aa9bb7) (w 0x9b41df8c769bbb 0x364070879c98ef 0x337e54b8cde9bbf 0xa446f0c38304d9)) (q (w 0x2926f1c75f0eb6 0xd6c1a280490212 0x143c66640498722 0xeb456f43918e26) (w 0xeac3a74adf8e5a 0x37960888530999b 0xeac184827b0ea9 0x22ca13dc9f70fe6)))) (q (q (q (w 0x2c8c459c1cf03a6 0x2c8e47f86e70746 0x2fe2459c6e71165 0x16746f2435786ae) (w 0xd4c077899a97f3 0x2e561138b949337 0x2e25e8c47517a1 0x314a6f3c505038e)) (q (w 0x36b409c4de98bb6 0x37b63368a4e9bd7 0x10f26f7c1ff0ce9 0x1c445a34df18366) (w 0x112c48e4df38d06 0x31462ed8c509beb 0x1f926fbc8010ed5 0x74c3728df98a12))) (q (q (w 0xed46e54dfb83aa 0x2cd26fec3650df2 0x2f0e6848b891786 0x124a4ccc6891331) (w 0x3312684c5ef096e 0xf742d287091596 0x2c3c58688df124a 0x24446b6890716ba)) (q (w 0x37d447f81d10a76 0x33f2565c91d0c86 0x1d24483891506e6 0x73c0e983091166) (w 0x1fcc6fa88ff0dce 0x249438487ff10aa 0x1ffc6fd891d0e5a 0x35b448349159596))))))))) (q (q (q (q (q (q (q (q (w 0x37d447f88b31bf7 0x186456587ff0fe6 0x247248ac91d122a 0x245648a89031b6e) (w 0x2b2e38783610e49 0x2c3a553c395154d 0x1ce43f289250ffe 0x7540e981d10e56)) (q (w 0x1d7a0eacdf511fe 0x37c1ca88c10ae6 0x73c0e9830d0612 0x73e6fa88ff0dda) (w 0xf7446f87091709 0x2c3c5868b5d124a 0x7540e787f113e6 0x240c52d8373120e))) (q (q (w 0x74429d89111b76 0x37d447f86ed0a12 0x2454490891d0dde 0x74e3878bb2839f) (w 0x37c20eac7a710d1 0x1a2c601472b86e2 0x230626985d48fcb 0x3632483c7191729)) (q (w 0x1c0c48c86fb0c56 0x73c48e86ff124a 0x2e563158cc4922b 0x1bfc49287031232) (w 0x182a5d9c1cf123a 0x24545d986c50e3a 0x1bfc48c8925123a 0x182a0e7c1cf0e06)))) (q (q (q (w 0x37d4591460b8c56 0xf9c6d489028e3b 0xf743be85b111be 0x73c486870d0e3a) (w 0x1c7637789210d86 0xce41ee832b1205 0x2814394877d01e6 0x243438681d10b3a)) (q (w 0x74636386c3039e 0x1c740cf8a0711bd 0x27cc0e889110f16 0x37d447f88b30fe2) (w 0x248436381cf121a 0x17520e8c6430dde 0x13fc19ccd1d0fea 0x15542ae865d1222))) (q (q (w 0x204c44c8bf10e9a 0x1b8445987f30f4e 0x190c6fa88ff0746 0x74449287870e5a) (w 0x24320e8c6ef1242 0x37ec0e881cf15c2 0x1b1c364887c839f 0x247432181ce83a3)) (q (w 0x1c76082899c839f 0x1a7c35384d50d25 0x21f60df8a688feb 0x13ec35348b38ae6) (w 0x14142e948df8cda 0xf2c54748ff838e 0x113622685d89207 0x1e8a2ecc4bb1b99))))) (q (q (q (q (w 0x1bd464547a38e16 0x24463268dd0921b 0x36fa48ac6f91b95 0x354061491986d6) (w 0x24763808c248187 0x1f2a461c7071185 0x1ce43a047cb832e 0x248638d8cf88e83)) (q (w 0x32ea492c19b1855 0x1b9c56f44a18942 0xd461a88b06933b 0x2c824a5c0031295) (w 0x1b0462b4adf834a 0x2c8637b8bae960f 0x3012591c19f1985 0x1bc46eb4baf8e32))) (q (q (w 0x29fe06e8a7e9767 0x16fa602c78519e5 0x1b3430b45bf8f12 0xbf448c46138c26) (w 0x246630d8c7c8c2f 0x252a4cec7851339 0x1e24591406780ce 0x2c8e20d8bae9297)) (q (w 0x30125d7c6371765 0x1c4c20b4bb38dce 0x123c0178ca6882f 0x24fc03a88b8980b) (w 0x155c2ad849480eb 0x79c37585e8984b 0x15cc4ca4c2b8bae 0x315e0098c62932b)))) (q (q (q (w 0xdec05e8c410ff5 0x8f418683090532 0x1f743d38b0d0662 0x84c38282ef100e) (w 0x9cc18447fb839e 0x1f743d387fb047a 0x8f23fdc21305de 0x186c62182a11922)) (q (w 0x310e48c82130e0a 0x8462080bd0f35 0x27cc18685e90662 0x1f5c3ea87f310aa) (w 0xca422282ef0dd6 0x186c0f387050bae 0xc32631c1cf0426 0xbbc3d387fb0032))) (q (q (w 0x1afa3fdc329088a 0x1f7c3cd872f0a1a 0x179c4c9801b095a 0xe43fd885d0bd2) (w 0x21c4631823f047a 0x111437587e70f32 0x186c30284cb0652 0x310c2eb87050426)) (q (w 0x246432781e705de 0x2bf435f450d839e 0x73c2568c3b0e62 0x1cdc28586be895b) (w 0x179c13b850d095a 0x1bac3fd885d0bd2 0x193c2658329088a 0x8fc01c823d1232)))))) (q (q (q (q (q (w 0x1c14109861b0c0a 0x7b418644ad8bae 0x1cde10983308997 0x5d400281af02b5) (w 0xa2e145820702e6 0x1f7e39d856d1501 0x1bac1868d4f0bd1 0x264e58486028ff7)) (q (w 0x1d82540c70313a5 0x23fa57ec66f079e 0x8841294b098b3a 0x18b42474c3b80c6) (w 0x2c00180f098fb 0x1c4c287853881e3 0x1e3c3d980e28a73 0x3bc67b40e3839e))) (q (q (w 0x41407381348f67 0x162c2c389b89917 0x23bc2c288fa8b0f 0x1c1c4da45858b0e) (w 0x1b9c2df458792e2 0x173a2dfc2ef0746 0xbe46e248c19182 0x32ee1d3874e9923)) (q (w 0x1c041778c9f0855 0xa3c6f04c9f87d2 0x29940b781710566 0xf407f418d831a) (w 0x2b62661c32f065a 0xcaa679c71708ea 0x11b267bc3fb01f6 0x16443e048239046)))) (q (q (q (w 0x25a2c6c1cf0b1a 0x73c5bd4097839e 0x2e3e0e78b8e96f7 0x83a444c1cf1111) (w 0x73c3c7420f839e 0x60e780008f1f 0x1e723c9c1cf0f25 0x73c3ca479d839e)) (q (w 0x1e6e0e7879a8f2b 0x10523f3c1cf0fcd 0x73c3f44415839e 0x1f8e0e787e28fd3) (w 0x1ec23ccc1cf0f31 0x73c12d47b1839e 0x1f060e787c084b7 0xb32635c1cf18d5))) (q (q (w 0x73c1d942cd839e 0x313e0e78c4e8767 0x377a1ffc1cf07fd 0x1acc5a041cf839e) (w 0x1c94385896a9683 0x3ac4d04acb9596 0x4e40e68cf981ca 0x36364da8111026e)) (q (w 0x1aac5a0819f1649 0xfbc3c4858b0eda 0xb9c29d8d8c9b7f 0x16dc0bb8c3b04ae) (w 0x36360ef84270c8e 0x2c3c105864704a5 0x27cc0ef8d8d12e2 0x67c1f7842d1022))))) (q (q (q (q (w 0x155463b4d8d8f12 0x77409985c1039a 0x199c45c85f109ce 0x1bd424a82e705a2) (w 0x191c4e5867b04a2 0x1f4c13781eb0436 0x1e543cd879d0fc6 0x2f407c820b053e)) (q (w 0x2a2463d8b0f01e6 0x276c4f180771b1a 0x193c2db8177084e 0x1cd439989eb0ede) (w 0x8d4069858b0eda 0x20444f9801f03be 0x36fc21688191096 0x36e43c4819f07de))) (q (q (w 0x1e6c3e9821a98ef 0x1dc08881368fa7 0x5ec01d817c9b1b 0x5f60e781450077) (w 0x1aac63b8a310611 0xfbc2c58b410eda 0x1e240cf8c730f12 0x15142d94a3187de)) (q (w 0x31463138c5098e7 0x1144632854d01a1 0x118c299853518de 0x17cc36d81dd0db2) (w 0x129c31c86670be2 0x19e462889d3171e 0x44438d86f513b6 0x2f407c85f898ef)))) (q (q (q (w 0x26d463b897118f6 0x7844f189cb0a76 0x2d046dc893f03ce 0x1ccc4f5876f0c9e) (w 0x1e242c5876d0e6a 0x20444f980d307de 0x1fcc184801f03be 0x67c518842d1026)) (q (w 0x162c3b686ab1682 0x17e66df83ef0f12 0xa7c518c79b0fcd 0x31ec58780bd01f2) (w 0x27cc327858b0f12 0x25cc1ba8d8c98ef 0x7ac0f38c771282 0x31da6c6c01f01a6))) (q (q (w 0x35244b9894103c2 0x36344e686f11b7a 0x1dbc29d89b70e1a 0x7c3c4858b07de) (w 0x363631e8d7e98ef 0x28aa6e2c9371266 0x37166e28dcb86ea 0x2fe05e80bf02f5)) (q (w 0x18760f7861d0481 0x18740f3861f0bc9 0x187612c867d0536 0x37160f581e11b89) (w 0xa8c30e803702fd 0x1f3440e825b053e 0x193c01d81450f72 0xa7c02e861c806f))))))) (q (q (q (q (q (q (w 0x1f8c3e7886d0f5a 0xdc3ca879b0f26 0x162c25484e71b8a 0x1eec0be40378c9e) (w 0x17042648037092a 0x14ec28d851d01be 0x1ad4355864f18ee 0x1ccc3b68735003e)) (q (w 0x2fc3c4876f13d6 0xfbc2c5819f0f8a 0x21543ec884b1b72 0x204440988151032) (w 0xfbc3c4819f085a 0x67c5af85f91b7e 0x162c3b686ab1682 0x2d7a01bc3ef0f12))) (q (q (w 0x36c201dc93f03ce 0x31444e5803b0446 0xee4da89d312e2 0x1e8c36283751595) (w 0x376c4b540bf8c66 0x1bf4380803b017e 0xdc37d86a90dfe 0x162c5a0876f0cf2)) (q (w 0x2fe1f78789033e 0x25ac0f38dbd138d 0x79c49941459272 0xcec525417d935a) (w 0x1b1430986d90e4a 0x12a631884750f46 0x12a449581e712d1 0x2d7c0a28d1702fa)))) (q (q (q (w 0x1bf4380803b017e 0xdc37d86a90dfe 0xfbc3b78b410cf2 0xde0cf858b0f12) (w 0xdc01dcc711149 0xde0cf878907de 0x2fe14682830d41 0x1f3a0a2c78f0f55)) (q (w 0x275a0f7c1ef0f36 0x1252254c7090e16 0x1aec30144958f3a 0x2c32264caad0662) (w 0x85c33e83f91bee 0x1c6c08b85328a3b 0x1cec2bb45f98a22 0xc3230ec75d0ec2))) (q (q (w 0x1f945a347ab83ce 0x1ee636b8ac68f5b 0x2f7a3ddc1c90ba9 0xd6c1a447cd86aa) (w 0x1f3e36e86cf0222 0xc24185801f03dd 0x1f961b38cdc83df 0x207612e826707a9)) (q (w 0x38a563c3531665 0x87458b40e3817a 0x2d3a565c34512f2 0x27dc3f9856701be) (w 0x3bc1aa8bda962f 0x2d3e1498090968f 0x2f7e37683a11a75 0x1842638c7191b55))))) (q (q (q (q (w 0x20242364c778c46 0x4441a5446d9052 0x345e0878d789013 0x35e609c80c50275) (w 0x2c326d5c6ef0eb9 0x196c6d54db18426 0x163c5c7465b8caa 0x37522c7c76b13d6)) (q (w 0x18dc3d485f1198e 0x196432a82630de2 0x1c3467e465993b6 0x196632c89c8998f) (w 0x310c13e839d0fcd 0x2ab418485e718c6 0x1f5c3ea87f310aa 0x277c37581e7047a))) (q (q (w 0x196c4ab821305de 0xd7421b836912de 0x186c2eb864b0576 0x14321aec93d0cb2) (w 0x36c418483f304fa 0x27cc3f986fd05de 0x21542f387d5155a 0x186c2eb81e70fae)) (q (w 0xd1c68a8348886f 0x196608883448c97 0x276a32dcb690bcd 0x10dc11e47d794b6) (w 0x1f5c1ae89da927b 0x72c2ea435d85ca 0x255e388877a8faf 0x21ea3cec79d1045)))) (q (q (q (w 0x37542f748238fd2 0x40409a487b8be2 0x27263188d6c92df 0xd761ae89d113b6) (w 0x339a4e8c04f1731 0x44409c49df86b6 0x3ac072845096d3 0x14ca5ccc1bb0266)) (q (w 0x42450c4ab19562 0x1d82631c0771887 0x9f42f34ce78ae6 0x42c098427984f2) (w 0x33f63848d8084fb 0x1fa268acb5913b5 0x10aa6d5c397073e 0x73c4884dbf9482))) (q (q (w 0x1d345f882190cf6 0x2c343b58a530616 0x27cc50487f313ee 0xbbc21588111026) (w 0x1cb437686fd07d2 0x3b41ec41cf8746 0x24f2488c31f0646 0x186c10981e70dd6)) (q (w 0x37160398490927b 0x1723c9c7930f69 0x140c34e405d828a 0x195c1318d1505d6) (w 0x190c1ae865504d2 0x98e0858530828b 0x9a636086d1063d 0x276a1aec0531b0d)))))) (q (q (q (q (q (w 0x217c5f14145828a 0x195c34f47b5962a 0x51632181450caa 0xc2232ac3950855) (w 0x1bac1844657946a 0x1bac32b485f83ce 0xbc4184465783ce 0x162433d876897c7)) (q (w 0x34563cc88708ed3 0x17a26c3c20f0c09 0x31720f4c1e908b6 0x8443ca45e987c6) (w 0x12142f94c5d8fc6 0x1b1c29944858912 0x374603b898e9b9b 0x180a6eac5050d45))) (q (q (w 0x8dc5864dd78d6a 0xa8430142378856 0x5144ed429d853a 0x330c00087b6828b) (w 0x249427287c08543 0x276e1808b52924b 0x62a661c1a71ac9 0x1bd42f84ddb809a)) (q (w 0x378607087949bbf 0x26126f8c6610e99 0xc1a6fac56b0ae2 0x202a6fdc1e70742) (w 0x303a12dc3b104b6 0xc1a1d8cc67078e 0x37c2405c39f03d6 0xf0c5cb4c67874e)))) (q (q (q (w 0x1a9a5cbc36701da 0x2a526f8c6670c72 0x2ad254ac0ed06aa 0x6f45cb4dff86aa) (w 0xd6c2058348972f 0x380e094848c9c03 0x18525f0c14517c1 0x76413642298452)) (q (w 0xd241a58401080e 0x6462c4e05828a 0x381e17c8dfe98b3 0xc9a6e9c62d1ba5) (w 0x259c1b381c9192e 0xc9e62283c50dee 0xfd215fc2bf0fc5 0x18e424543f58e6a))) (q (q (w 0xd6c7024e0989fe 0x1a0c2ed8dce9c17 0x1c547004dcf8c46 0x38360cd84289c03) (w 0x4d2707c715069d 0x15644144e1186b6 0xb1415f45638ac6 0x199c31c85f2857f)) (q (w 0xa5c02e823e858b 0x36e43ca87e3057e 0xafe1ce8be280bb 0x20a61f083eb0fc5) (w 0x36e4107805d0479 0x57e0af842880bb 0xc725f1c6b90e95 0x6d445f4e1386ce))))) (q (q (q (q (w 0x2d565aa80d09c2b 0xd1a70bc20f0c05 0x255a70cc1db03b2 0x1a0c63b4e1b8d06) (w 0x181a63bc7110bb6 0x136434e4e1d8426 0x1c443488af89c3f 0x388e31185ee9c43)) (q (w 0x388a07bc0f71829 0x5144f74c158bb6 0x9b60a2826c93df 0x100a562c1451589) (w 0x5145334403828a 0xefe0a283be94cf 0x2cd259bc145166d 0x5145954b35828a))) (q (q (w 0x2e8e0a28ba29657 0x2a1a1a8c14506a1 0x51454b4a87828a 0x2ff60a28bfc952f) (w 0x2c02601c1451805 0x5145884b01828a 0x2fd60a28bf49623 0x25e25ebc14517ad)) (q (w 0x5141794979828a 0x260a2800885e7 0xb7a5c5c1451715 0x51454242df828a) (w 0x3e0a2800e950b 0x105a009c1450025 0x5145fb4417828a 0x31fe0a28c7e97ef)))) (q (q (q (w 0x2f0a64ac1451929 0x5145bb4bc3828a 0xede0a283b696ef 0x2aa2632c14518c9) (w 0x5146f14aa9828a 0x2a460a28a909bc7 0x298266fc14519bd 0x5146ba4a61828a)) (q (w 0x6360a2818c9aeb 0x1eb262bc14518ad 0x51456547ad828a 0x1cc417a887e828b) (w 0x2b2e004885090ff 0xf1437b8c971715 0x2400988429c47 0x389e00988249c4b))) (q (q (w 0x35d62758d750012 0x13ac4f04e2989ea 0x3c4224e2b89ea 0x2e42716c0090026) (w 0x172a717c0770c8e 0x191c27f8b910bb2 0x4c0078aca9c63 0x2400985dc9597)) (q (w 0x38d62eb85e69c67 0x324637b8bf51921 0x38de36882fb132d 0x1d5252fc6c114bd) (w 0x1ae41844e398746 0x18a63148da69c77 0x369e004800f1c4d 0xc240f782710855)))))))) (q (q (q (q (q (q (q (w 0xe5c1cf87e683df 0x389e1d488c484e3 0x1d3a71ec1bf07ad 0x75c1914e3b9c76) (w 0x38544694e3f83b6 0x8846ff4aa39546 0x29f60868a7c9bff 0x385616882dd04d9)) (q (w 0x39060e481bf1195 0x2b1e37c81f9158d 0x104e20c841304d9 0x390e03b8e311a85) (w 0x120426b84d90ef1 0x51654b81449c8b 0x1a8a723c2ab1601 0xef45808e150d16))) (q (q (w 0x19b43ad875d096a 0x12023aec6f70e72 0x123424980510c6a 0x63270ac5a10b8e) (w 0x2ad4482418d828e 0x150a482c1db03b2 0x7ac18445438e5e 0x71c4544ab5873e)) (q (w 0x3c7194e49837e 0x3892725cba11c67 0x10041364e25801e 0x125627384948803) (w 0x2422726c55f11b9 0x242631a8c710db6 0x37f43208a6104ad 0x4040c64c7183f2)))) (q (q (q (w 0x110c16c8402831b 0x29845fe42d98e56 0xb6616c83c90772 0x632200c4070801) (w 0xa9c126418d8022 0x1dc50c472b9602 0x16642d18aca94c3 0xb660da82d89bfb)) (q (w 0x2cc62098b3104d9 0x393e06c80e11461 0x9b2484ca931211 0x3b471e4a93851a) (w 0x70e0e183b69c7b 0x394608481b50269 0x75c4808aff123d 0x9341428a9695ff))) (q (q (w 0x1df2729c715068e 0x7dc18e8e530682 0x1c5417c889d00da 0x40c6dd88249ca7) (w 0x11842464e55821a 0x22745eb4e5789ea 0x2cec7028b109cb3 0xc643954e5b85f2)) (q (w 0x116403e87be8e57 0x7dc72c45658aca 0x26823dfc91f03e2 0x3bc073889d1bfe) (w 0x2b1c6708e429bff 0x8845c0872b17c2 0x350c07389a114fa 0x278c4cd889d1b82))))) (q (q (q (q (w 0x247c3b38bed142a 0x236463188f700ee 0x2232395c4271c7a 0x168470a859708c2) (w 0xf5c6a1889d1ca6 0x29f603b891f0a42 0x29f2563c2f91bfd 0x1cac4f28ac70e82)) (q (w 0x2272395ce3d084e 0x261c0e481390fca 0x1cae4e080770e56 0x1cac38786f30c91) (w 0x28ac4ac46498a76 0x2562324c6490e57 0x192453ec36106a6 0x40408389a08c93))) (q (q (w 0x37fe343861098c7 0x223270ac56b1119 0x390e2d085970ae2 0x318a6ecc6471bb1) (w 0x298653081b519ba 0x3352729c5a31119 0x1a34351415182a2 0x199c31d85f08d1b)) (q (w 0x19d633a826c9cbb 0x120425e860d0d39 0x1284233805104a6 0x38bc6e884ff0c8e) (w 0x1d1c03b8d4317ce 0x191c53d4e5f8bbe 0x268453dc0771ba2 0x39c731c0ef1cc3)))) (q (q (q (w 0x2fb44f28e5f1ccb 0x236453088f70a42 0x397e29d89c11c7a 0x37046bc8a7b023d) (w 0x148472f89870392 0x14ec4e08a6100ee 0x120425e8da094f7 0x191c250846700a2)) (q (w 0x350c7178dd109fe 0x14a26d0c5df0e8e 0x11a42bf851f1062 0x38bc6e88e3108ae) (w 0x20c606980770a12 0x14845f689e51b42 0x38f446c856701f6 0x27445684e318bbe))) (q (q (w 0x261c0e48d791342 0x25c453d81f71c62 0x23dc03b85210b0e 0x29ee29d89c114c2) (w 0x27cc4fb8b4d0669 0x65c21788111026 0x82c15d83a907ce 0x31c41298257130e)) (q (w 0x29ec4e581f90c82 0x14842c3891f0ace 0x3ec71e88d900ee 0x14ec4e08a6111ee) (w 0x37645804a7b92e2 0x38c603b891f063a 0x278c29d89c11cca 0x126c2da4e6594f6)))))) (q (q (q (q (q (w 0x13fc2e5846709ae 0x119a733ce2f1ba2 0x399e7178e670ade 0x7dc2ef85210ece) (w 0x38bc3ae84669cd3 0x7dc73489e50ebb 0x29ec4f185df1cca 0x14ec4e08a61123e)) (q (w 0x185c7318e309ccb 0x278c73289cb03f2 0x192429d89c114f6 0x24545e286748c93) (w 0x94c12b82a51602 0x7e403b86410ceb 0x1ba44f189cb122b 0x192648f86490dca))) (q (q (w 0x35aa53dc1011085 0x2cdc18e4e319416 0x2a9433a4e6381da 0x28ac324467583f2) (w 0x210638588408c93 0x28ae2b585710025 0x376a324c6490e55 0x184c4e9472b80a2)) (q (w 0x2be415a8de2954b 0x2e1639c8b849bb7 0x192611a8a2d0c91 0xd4c48f8ac71921) (w 0x30ec3a08e449923 0xbcc38a8ac70f7e 0x1e1c4f286471ba2 0xd4c71e8077084e)))) (q (q (q (w 0x1f9444e8dc08f7f 0x399a563c3530392 0x278c4cd8c91122a 0x298456389870f7e) (w 0x25c448f89c106a6 0x1c8c3878a3686a7 0x14841a9836d0de6 0x26821a9c649046a)) (q (w 0x14ec1a947bf81ce 0x397c0fb8da086a7 0x1b9429089cb1062 0x20c671e88d90ace) (w 0x7e430b88931cc1 0x298447b80fb1062 0xca4324878713ca 0x19264e083530e0e))) (q (q (w 0x37440e484ff1589 0x19244c389c11c5e 0x1b403184548c93 0x185c31d86751cba) (w 0x2f9c013461783f2 0x19d43ae8e668ceb 0x1484717861714c2 0x28544e0891f0652)) (q (w 0x1c4457c461793c6 0x14645bd468f8d1e 0xd4c32486169063 0x185e2b88e1486a7) (w 0x1926334845f0be5 0x28de2cb85a11119 0x14ec11a8a2d06a5 0x2b1e2a2857686a7))))) (q (q (q (q (w 0x2b2a61dc53b129d 0x12026d0c5690ade 0x3856247849309a2 0x7ba71ec4f51119) (w 0x385272ec81b0f4e 0x4340fd84631ace 0x1dc320835f113a 0x1b0436685f49c2b)) (q (w 0x29ee0838a7a9cbf 0x398608381011055 0x8ca5c6cb8d08a1 0xe7c5c74e65854a) (w 0x345668a86629cd3 0x38ba735c9990901 0x39b627f8dd1158a 0x2232737c4f70d4d))) (q (q (w 0xf742144e718b2e 0x39d63f98bde9ce7 0x261273bc2ef1185 0x7641274e7989ea) (w 0x1b143054e7b83ae 0x39d673a87fe9cfb 0x223273fc0a10171 0x2232740c5690ade)) (q (w 0x2e842e78cd30ad2 0x2fbe1778bee9d07 0x359a742cba11381 0x16644464d678c6a) (w 0x317c4464e8799a6 0x9b2744c5690ade 0x6d47414e8b8cde 0x3a147434e839382)))) (q (q (q (w 0x3a0e4e081b51d06 0x2b4c1e582cf1509 0x2a166ff826c859f 0x12b26ffc0df11b9) (w 0x1fc422d8e87955a 0x175c21b830d0ff6 0x3a3617786ed03ce 0x3a1a747cd5d12d5)) (q (w 0x179c42e88530fba 0x179e17785d703ce 0x85234cc69917ed 0x85639c877b09ba) (w 0x192e1a388910c95 0x214e2cc8abb1b31 0x184a5fbc6ed1b2d 0x1cec3af4d978d0a))) (q (q (w 0x3a1e34286a49b33 0x52621f81491929 0x2682167c573059d 0x8042fa4e9180ca) (w 0x13c30a4e9388c6 0x315c27686a6809f 0x17bc39d8c9508be 0x1bd459c4c578be2)) (q (w 0x24343698c569673 0x315e33386f5177a 0x18a274ac6910c21 0x12b20fdc46303f6) (w 0x21543ed886503d2 0x175c37487ff1006 0x23da314c2ef03ce 0x1f45bd4e979d06))))))) (q (q (q (q (q (q (w 0x1bd44e54b7b82ca 0x315e31c8c569d33 0x13fc6f84e9b9396 0x1a7c3438c029be3) (w 0x3a764868c948d0f 0x26126cbc4711b2d 0x3a1a4c2c5690ade 0x11a46e44e8789da)) (q (w 0x2de616b8b789d3f 0x154a748c06f1d21 0x53e36386c3029e 0x1a7a698c6851a61) (w 0x18a46d84ea1854a 0x3a961f4861b1d47 0x3a9e46488b312cd 0xefc1e9868b19bd))) (q (q (w 0x38d630d8e3499bf 0x2d02750c2b11d41 0xfa4575842d1532 0x29a46698da09d53) (w 0xa242f84eab836a 0x1b2c3668bbd10f6 0x3ab631b86670dea 0x3abe67187151d11)) (q (w 0x21ee43d82830be1 0xa1426e88ff05d5 0x1b4c2ed8bbd0d26 0x1a741558eaf10f6) (w 0x1bd44e08df109fe 0x23da43dc6390cce 0x15b43b14eaf957a 0x104c0c74eb18e76)))) (q (q (q (w 0x34463118d109d67 0x4e2746c61b1d19 0x20aa75ac3630212 0x4cc037806516a6) (w 0x6fc2ea482b8352 0xf561c183d496a7 0x37f275bc2ef17bd 0x6d42ea85d30ade)) (q (w 0x3ae673885ce9bfb 0xc22739c81b1ce5 0x3ac59f4ebb83c2 0x1d7c4608c84967f) (w 0x27040df85731d0a 0x3af65048b40990b 0x39c63be82151ce1 0x1d6c40e86731bc6))) (q (q (w 0x1ce437a891f143a 0x33c2a785149bc7 0x1fcc5a0830a819f 0x10ac40888131412) (w 0x2c4c06783928a9f 0x130c5a740cf85fe 0x14e62d385389627 0x2d1a5a7c71718a1)) (q (w 0x42453d4b4785f2 0x192631c864894f7 0x1892628c62d1b2d 0x186c61546258de2) (w 0x3de38380f69857 0x348a2e8c1c70ba1 0x1c045f74d978de2 0x3a4e37c8e9297df))))) (q (q (q (q (w 0x105a698c62d1a61 0x9dc62744178b62 0x33363738ccc989f 0x2ac2265c6eb0995) (w 0x1c146d84ab18e36 0x2bde3c48af69b63 0x1e72071cdb901c5 0x1c1470e479d8892)) (q (w 0x7a637481e89c3b 0x2ad23b4c6fd0ed1 0xd946384ab58dd6 0x31c63738cd086cb) (w 0x542668c6e71c71 0xdac48a41518016 0x9ee373827a922b 0x117258bc6e7162d))) (q (q (w 0x1c0428e4447888e 0x1126224846c88bb 0x2982236c2f91c6d 0x38fc588451d86d6) (w 0x73e3c381ce94c3 0xec23dac61b0f69 0x186c2f343b18822 0xb3e1b882ce8823)) (q (w 0x1052256c1e70959 0xeb458b4415832a 0x10de37584368bcf 0x63216cc37105b1) (w 0x186c314418d81ca 0x104637584108c53 0x30fa588c6ef1ab9 0x300258bc1930afe)))) (q (q (q (w 0x15a42e54c018326 0x6d46694e378b32 0x1d8439e8e8a9c73 0x1fc2745c3bf0ebe) (w 0xc3429388cd919a 0x84c17786290662 0x25d42eb861b03ce 0x1bec254894312ba)) (q (w 0x190c374871f198a 0x273a254c6ef1b76 0x1bbc38f8cc51d5a 0x3afe31e89ce8df7) (w 0x12a625486430df5 0x1bee38783630e49 0x259c7528ae51379 0x14ec37f86ef0df6))) (q (q (w 0x1bbc5724ec18c86 0x115c6af4ec38c7a 0x1c7c3658e5f0ebe 0xc341ca81df0dde) (w 0x1ffc3f98a3b0616 0xbbc76189bd1b62 0x36f431e896707d2 0x253c3768ec11376)) (q (w 0x357e29d8509126a 0x334c5d088531c59 0x27cc5f78781036a 0x79c177830d0fe2) (w 0x36ec37789391d1e 0x1e0636786cb1622 0x115c32e8db30d39 0x1fdc42c8c2b1c6a)))))) (q (q (q (q (q (w 0x3a9c27f83a1060e 0x36ec290892b03ce 0x1bbc38f87811622 0x334c72548538dd2) (w 0x2af447181b51c6e 0x22cc27f8a5d0742 0x1e044298ea51c6f 0x1ca437486ff0a76)) (q (w 0x18123c0c6ef0e3e 0x19e4432869d1d3e 0x164c5a28b9d1006 0x3aac27f88e501f6) (w 0x175c429c3e90dfe 0x2b9c4a9861b0426 0x177c39487811252 0x190c2548d5f1622))) (q (q (w 0x397e75689c68f03 0xc2c51aca351b61 0x25a41d083e905de 0x36ec4598ead11aa) (w 0x2c4438f8e5f0dda 0x38dc4954e5f8dde 0x1e046dd86ed1cbe 0x357e2548d5f0e52)) (q (w 0x1c7c6af8ead12a1 0x1e0632186ef0f02 0x357e55687db0959 0x38de6dd8d7112bd) (w 0x35b45138e8d1301 0x334c4b188f4944f 0x7244f98ba11c5a 0x3a3418689810fe2)))) (q (q (q (w 0x258e17786e903ce 0x12a471b8643144d 0x251a254c7811622 0x1e042548a279ae2) (w 0x35b4756897e8953 0x12a432186ef0e3e 0x149c30244a98f02 0x1c0c3ff88610656)) (q (w 0x372c22584a88f03 0x38b62cc8e528953 0x2b2424080510289 0x1dc27f8dd105e6) (w 0x28f20a2c71518be 0x1b4c6f742f38c72 0x2c044868bbd04da 0x199c31c869d0556))) (q (q (w 0x2f8251ec9cb1be2 0x1bdc5de831f03fe 0x2f545984dd185f2 0x35bc3df4b318826) (w 0x4240da8e511762 0x13ac00447bf86aa 0x3ec74b4bd589ea 0x293c5b68a929bdf)) (q (w 0xd545ee8bf5063e 0xc7c0ff8bd69527 0xd545a38bf5113a 0x1d7433a8e2e97bb) (w 0x151426f888c8ebb 0x23fc6ac80b91d0a 0xb2445c8073038e 0x272c0f38a450576))))) (q (q (q (q (w 0xe840cb887b07de 0x3a0c46c897111ee 0x24fc27f88b31bde 0x2fd64ac84271382) (w 0x2fd271bccf90269 0x2fd625489e50a76 0x15bc2ec84731119 0x19ec41844738ad2)) (q (w 0x1ef442a8a1b0bca 0x19744088813155a 0x1d6c2148565052a 0x2c845f083951602) (w 0x22e4164847315fa 0x274c0e385d70c36 0x268444280651ade 0x1ba447580e701de))) (q (q (w 0x247c4cf89d90bbe 0x65c27f86f7127e 0xd5417c88b311b2 0x391c34e4e5387de) (w 0x18e43338df11ba2 0xd547298e479396 0x37bc741897111ee 0x270448f850909fe)) (q (w 0x12a454189e50a76 0x2fd65fa852701e6 0x5fc03981c70129 0xaec16487c51172) (w 0x79c1838a450fe2 0x2af44b8887b1396 0x24fc4ac86ed0742 0x23640cb84ff084e)))) (q (q (q (w 0x270474188f71166 0x1d6a04ac4a90a76 0x2bf423384bd17c2 0x26840328473091a) (w 0x23ac23480e701de 0x1bdc27f891f1ca6 0x11ce2ef835505f2 0x11a4214883b0a51)) (q (w 0x22e424682c91077 0xc8c1ca81c70062 0x1bc0778b6b1736 0x21ee1aa82f9127e) (w 0x21ec44e84731c8d 0x2a0c48f850906aa 0x22cc46c819709fe 0x164c1f780950dee))) (q (q (w 0x14ec4e08e8311ee 0x11ce5fa84a913ca 0x314474382a50455 0xe5441d4be18c5a) (w 0x1cec3ad875f1b92 0x2f8474085cb0b6a 0x142429088850c5a 0x23640cb84ff1506)) (q (w 0xfbc04a86f71166 0x270474188f70b26 0x2fd425489e50a76 0x4fc518483b88e6) (w 0x5ec0f180390282 0x1f1c11e82410c0a 0x19f40f487db10ca 0x2e7442a8803100a)))))))))) (q (q (q (q (q (q (w 0x175c30d878119ee 0x276441d89d30426 0x2fd4541893f133e 0x164c45988d9032e) (w 0x270474188f707de 0x11cc4b889e50a76 0x3a0201cc5df0952 0x23fc6ac80b909be)) (q (w 0xb2445c8073038e 0x28f2239c4ff0576 0xfbc04a84730072 0x13fc74188f70b26) (w 0x24fc29d89c1123e 0xe65fa84a913ca 0x2f8204ac35b16ed 0xe5474d4781910a))) (q (q (w 0x1e041fd888112c6 0x15a4740809512e2 0x279449f891f14d2 0x261c74188f70392) (w 0x12a429d89c10072 0x1764246483b8dda 0x315c5c549638276 0x20ec4ac83c506ce)) (q (w 0x247c01c89870392 0xe6254853b1382 0x1c544e08e8914d1 0x11ac4188c2a9077) (w 0x274c540861b1436 0x19e4341899f13b2 0x2ab442c87a50ef6 0x1fdc3fc83dd07d6)))) (q (q (q (w 0x15941838a450fe2 0x22e44c383a10592 0x6fc0e381c911b2 0x142438a883b0326) (w 0xe474188f70e72 0x79c376853b1382 0x39c2418c4a9127e 0x7244e98e850e22)) (q (w 0xcc41ee89870426 0x1fc44f98a011186 0x161c17780fb061a 0x14840f3883112e2) (w 0x3a0c47b8739127e 0x12a429d89c10072 0x321446c48318dda 0x3ae241dc3950742))) (q (q (w 0x16845d24a319182 0x3a145188e81147b 0x50c2234a319382 0x5940b1851f095e) (w 0x79440987bd1476 0x8541ee8a450852 0x378c2aa8e81098e 0xe843e589710e2a)) (q (w 0x256437688311396 0x3a0c47b89d90a12 0xb240df88d90326 0x7244c381c71172) (w 0x14ec4e080391462 0x2a4a0f2c4a9127e 0xc9210ac6f705f2 0x196c0ef831f0256))))) (q (q (q (q (w 0x274c10985d70c36 0x11b432e8e810d1e 0x1ce46708a4f143a 0x261c0e388b90592) (w 0x1122223c6f70392 0x14a40bf81430136 0x274c710857f02f6 0x27c45a282110426)) (q (w 0x10a440887c513e6 0x111c1ca8b010aca 0x25c42c380fb07ce 0x14842ef86e9042a) (w 0x23dc48f89d90a12 0x6fc46c81931d06 0x261c0e388b90592 0x270401c8a310392))) (q (q (w 0x794254893f0a76 0x247c17c8bdc8893 0x189c74a44af8dee 0x84c4e987110bb6) (w 0x20444f98b450416 0x25841ca8b010852 0x272c257897107ce 0x261c16481e50892)) (q (w 0x64c0e381c91172 0xe474188f71462 0x14ec4e0891f127e 0x39b44e040398952) (w 0x796254853b0072 0x172c1c987570dbd 0x135c39e8d330a2a 0xd0c1a0826d093e)))) (q (q (q (w 0x37642528481067e 0xc0138d6704a6 0x399c5648031000a 0x191c4c784ff1c5e) (w 0x2af44b88a8900ee 0x72446c89870742 0x3a0c47b81e5037e 0x14ec4e0891f0a42)) (q (w 0x12a44ac86ed0072 0xac23340278bbe 0xd7c70a8dc083cb 0x3a0c41d8eae867f) (w 0xcfc4b886f50dda 0x14ec01c80271396 0xd0e25489590a42 0x4ec6bc8cdb1b81))) (q (q (w 0x261c50982d9059e 0x247c290833f0686 0x1dc11a853b1382 0x9c4e586f50072) (w 0x7ec48442cf8952 0x199c70f848083f7 0x7ec320898f09fe 0x2a2470a8d4301e2)) (q (w 0x261c1d08abd12e2 0x6fc0e488f711b2 0x272c37a82cf036a 0x14844ac86ed004e) (w 0x1dc29d89c1123e 0x399a013c4a90072 0xdac2908e2f0cea 0x245429d89c10a3a)))))) (q (q (q (w 0x9c2548039123e 0x7ec4cd8e6683f7 0x148401389150a3a 0x12a429d89c1123e) (w 0x191c0a240278072 0xe8455e89711512 0x247c29089590dda 0x236474188f70072)) (q (w 0x28c40e48987037e 0x12a429d89c1004e 0xdac48a875c828b 0x9c74181451922) (w 0x247c29d89c10072 0x26ea013c5210952 0xdcc756897d1d4a 0x3574394871f137a))) (w 0x253c49a86ef0c86 0x112c4e289670dfe 0x1ccdbb0a76 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,846777897163235461),(19,16979255316),(27,4685909879624235917343),(28,9372085537054408376407),(29,14130782456952109105184),(36,7600927857562304512143),(39,74357498236005667501695111),(42,7932847631706153353351),(46,402911936814960922834865905627892243546116),(51,8523422683936004055175),(53,112713230590085),(58,136348636086288),(63,9887797135016103903245),(74,1139516820879065248),(75,389300641935207681905832873525591345864708),(76,631424986496493030499767738546),(83,549707643026093256057979797638),(88,7047444454062500708488),(95,1071984268623061157),(97,124824616379946375282081811),(99,57429880105953286979477646),(103,5071206585475893846501901630660791),(113,1918587497101152796676),(120,98966516703367),(123,1396163717401862163),(164,5071080303198994971969329325924509),(167,9039904516195933970589),(168,68010157747890537482051728),(170,837758051981418645),(175,792301272474824569175759085589),(179,4462669916623847844076646281920645),(190,8412679160296561352741),(192,67405731727066671241920652),(194,7708107969703015840630590578991136),(198,8191345248616664244371),(225,8301904129064732737693),(231,314474552710676099483480530992),(232,9039940542241825022120),(233,136904768790711),(234,2941237),(242,125358017388685),(244,13134550210374361489413),(247,239480563594219354340567087726833666352938218430808070),(257,810742502202318980),(258,1026919682631073957),(259,1026915284316102788),(260,1026919682631049348),(263,2150190453584585897409895756611588),(266,77078356079855239423131810),(269,10847144907794660253702),(276,74357498236005667501957255),(277,819750800968704134),(278,1035927981531660455),(279,1035923583082487942),(280,1035927981128999046),(281,1035927981531652230),(283,435612939840078501487211919295455374417957),(301,307041168638452088749129302044),(305,122060220711071),(308,1112492474403037348),(310,102266259734690),(312,14905446628856040955950),(316,107598678058756990325727277),(317,126035239624308495621701677),(318,7932928701998145110152),(320,128452353101016640017170444),(325,310374907631947240924395466014091417723028),(334,108203214755541699262930991),(336,421969742839352174943318742096617521856516),(343,113260906135695),(351,11363757363134139375652),(354,139103590449316),(358,32038895664264827462058000),(367,58337607600940520094040209),(377,1139544861513105604),(387,1387141674136010772),(392,136905774579798),(398,846777897163456660),(403,9334921795540850835510),(405,1396149973036613654),(409,819740900598718518),(412,6490955450993076798540810050609212),(418,855785096552431766),(422,9076653869361651949718),(424,869295345544478880),(425,1116992224732307508),(427,16711606453),(430,1108003719927357575),(434,8449478080004202184840),(448,124826092160020613624643610),(451,9298023808193998979227),(455,9076897086833086128283),(456,140202431144134),(472,77078097798422106008182941),(473,307041168527758110209454997532),(475,7121271975399509983389),(479,1139514621251829917),(490,7084410015749225414812),(491,101166412464276),(493,1135011022027219100),(498,11437445232199360462895),(506,115457138711701986000461855),(511,311992928795602618697247981598),(512,869299743725289634),(513,869299742987010207),(518,869295893823799432),(520,32644797613767974375989252),(521,860288145685758111),(522,389300641935232441916208542080267184160785),(523,9408979006507244077215),(528,9371810785588281720979),(539,89767428043307229095829545),(546,1491011),(547,2843689419778610317284207305932563627951710249),(550,216060880781411),(551,887298196832829572),(552,896305396087570564),(553,950348591616016516),(554,124804368744580),(558,38690312250158638896160815),(563,125358017388676),(566,77078356052838589461323934),(569,9335169517704041603113),(574,123709488226439),(576,1035945575865442438),(578,1062975419496824969),(586,17614238560735380225211535125561524228),(588,923326993851793540),(590,932334193106534532),(592,9408974512256620175567),(593,986377388634980484),(594,15436906723),(598,7261835529744121302002566739337220),(601,127557107761288),(612,8377402724799867251619418779992086),(613,11363649242107861958661),(628,32039854998555396720312336),(646,886396201694690895436865437737),(664,122060220711062),(667,140202162249863),(668,1148538315932745878),(673,126035128804232467466305562),(679,21270224085808818997929907575645929492),(689,14610384314611744227394),(700,138553499295900),(702,871548476862227120909902413841),(704,122408425186410819356295234),(706,1144031963700273247),(707,136353804632183),(710,2576128491667288936085707345477676),(711,34894779011852227190011069044398328064087014342687),(735,38388006895667805359087654),(744,123709958094993),(748,125359158239381),(750,756685010740740136),(755,1878071421746716701),(756,115457138711701987074252859),(761,1062977070777794724),(764,122060220588179),(772,9372081014208897974367),(773,140204444541154),(777,1071984270166769830),(779,1117016417478754461),(782,76473561164705936614850716),(786,16711999717),(788,11474338740137988890665),(804,15369609380),(805,4990042273254063605149242020479144),(808,106115020071048),(809,14020102025498824892508),(810,11806767457876792819760),(811,11474329710398611537961),(812,968378385838825638),(817,1639370194458083372),(818,1639378441399271468),(826,7896093773841564942469),(827,1135037413527748780),(832,1648378493358686254),(835,626468995062089370050976153762),(838,1062963875161702575),(841,1144045712428351662),(844,9408947491206262562978),(856,63477533134946012230999058091984011284),(863,130568490055422470280331314),(893,136905574121655),(910,15503909011),(915,136904768413877),(916,16712007864),(917,8191250673024489439367),(921,115457138711701986202050622),(923,93696104915636158038614038),(928,77078282130749907755303060),(930,1144052860663316666),(944,139104060407996),(946,1148536116574019782),(948,115457138711704185628008527),(951,14093889002892771967038),(952,316951037510537185169835950112),(959,140203706269886),(960,1040455222873735336),(967,1751936540138848260),(968,1121531005711491109),(969,25994340227052891329839108),(970,1787965337157812228),(971,15237542063728671211558),(972,1751958533056086060),(973,1823994134176776196),(974,3763487110841554223108),(975,7748447747163028619411),(976,126035239624324992524451900),(977,9187550532977523703905),(978,3514653),(979,3547445),(980,9187541525778134745284),(981,93091568209844249846685716),(982,77078356160925530878091426),(983,3318029),(984,1769972931565568044),(985,828761847977091205),(986,292187098531873319065309487142),(988,139104060407987),(989,123709823779009),(991,1117016414928412831),(992,262470492037476332793191841836),(993,3547421),(994,3383583),(995,3514655),(996,3547423),(997,26296534901074886576562205),(998,1107986125795221654),(999,968389931314954423),(1001,252559716987521837668862312452),(1003,1013430876397641873),(1004,3449129),(1005,3481897),(1006,3547433),(1007,139102919237789),(1008,14942340130748496445506),(1009,1783483730447679532),(1010,106115020095621),(1011,1819512527466643500),(1012,1842030525603495980),(1013,1108007568822427783),(1014,9002880406064719110292),(1017,3416373),(1018,9372008966515296960686),(1021,257522057164172478927826354196),(1022,2576175539735826751410799137669158),(1024,3137847),(1027,3547447),(1028,9076766459352336187558),(1029,11363649248705133256724),(1030,968387732626989206),(1031,1026900988382969956),(1037,3547457),(1038,864795044384989340),(1039,38388006850631808615448607),(1040,864771401797632064),(1041,33551602663459632861003820),(1042,1134987379439861884),(1043,274854729019115366590001463342),(1044,14610298723676822274079),(1045,628937015130259996583509786750),(1046,963850593599782998),(1047,1139542110049312935),(1049,2793793),(1050,1108009217821393055),(1051,3514709),(1054,103670111970446155260026902),(1055,3514711),(1056,1121530463137497257),(1057,819735405523927094),(1058,1035908187637710950),(1061,3514721),(1062,1008886589873487968),(1064,810728206269186100),(1065,189338270409628375177672383375932273213899081941155878),(1066,3416421),(1067,2535603289261842429467074712936489),(1068,3481957),(1069,13171497736768433192980),(1071,11363649245956354228265),(1073,3449191),(1074,3481959),(1077,14093884498192089227295),(1084,1139511872942645421),(1085,12455265727039049925545859893032190543898347157746175027970070),(1086,15101296797),(1087,1022576255735541137062188507191),(1088,287228385538451353318900097044),(1089,126034354072493372836585513),(1090,15503990919),(1091,1134992872366907445),(1092,419247152002633912475140212974033521770502),(1093,604183654732200676539210301577),(1094,136354073264332),(1096,869298094524981415),(1097,15369773189),(1098,101165808402577),(1099,129359785628248726321930260),(1101,3137845),(1102,136351724003460),(1113,16980385949),(1120,123709823770784),(1121,11437373174605322534943),(1126,93393873465262491872837670),(1127,8560329705973257527462),(1135,1139538264174731440),(1136,711649014467035166),(1141,73752887540551840397705364),(1142,7932928714643804045462),(1151,15101313169),(1153,139101979811997),(1154,1148519070989205558),(1155,8781695141208258961583),(1158,139103590383803),(1160,5111771392894694571468327621066916),(1164,13208364209366676987945),(1166,115457138711697588155244575),(1168,968382783885336742),(1170,29231460138606606613498989140765307521265477869585),(1176,1071984270032773325),(1182,38387195256937462955900969),(1189,4685968444011913281567),(1195,1148555359906750654),(1200,140204712960188),(1201,68916926115772029073621128),(1207,828750303037915283),(1211,11474451344426015637566),(1212,77075810226508334890238102),(1218,9335065932723052347456),(1222,7563957791726800871560),(1225,7261870196599025378302320429162534),(1226,1139536614907093149),(1227,631425893670432554441829171358),(1228,140203303493808),(1230,14020097521897922011165),(1232,136349240836228),(1234,810733703222796349),(1235,9003074085041173471428),(1236,123709823836367),(1241,981902380337037398),(1252,16711999681),(1256,101166278246535),(1261,63475357754257671850197139),(1263,968380035038970004),(1264,1144034165945630846),(1268,96718788228420168440864797),(1269,115457138711705835902058558),(1270,115457138711705834291126303),(1271,1148524020670759074),(1272,3383639),(1273,3383607),(1274,14093884498192760234015),(1275,3416445),(1276,115154907121677145612091424),(1277,140203706269907),(1278,106692426519482728196792342),(1279,8302039248048467902494),(1280,11437373172956055117855),(1281,1148557009912430812),(1282,1148541614467727510),(1283,140202162667679),(1284,3383679),(1285,3137917),(1286,314474553190408551085539557407),(1287,56826191963905616159858828),(1288,123709488226454),(1289,12415664168),(1290,16443154556),(1291,1139546511787262172),(1292,1013411081899655304),(1293,108203214782563847118823494),(1295,98964368425000),(1296,19275672069133640936976286897315938316),(1297,11437512780696078565398),(1298,15101313244),(1299,136901277777972),(1300,21270224108092647469477738754936668191),(1301,1013431426018943123),(1302,12415565864),(1303,1013397337400311944),(1304,1148557009844699232),(1305,123157651128360),(1306,11400551742402673942569),(1307,1148554259522642124),(1308,140200014946463),(1309,3416405),(1310,140202833731744),(1311,3137895),(1312,2629941),(1313,11400380605617169367072),(1314,160950945671151468505186172948),(1315,129662016957052695708565536),(1316,7932955736791659724950),(1317,127008023134358),(1318,139104933036216),(1319,1148557009576886460),(1320,14899929223),(1321,115457138711704185023766583),(1322,314474552304843223513463832608),(1323,127558449938568),(1324,2629943),(1325,2039992),(1326,101715294879772),(1327,1112492474403037332),(1328,5152341179578412069757485218709652),(1329,869298094323605664),(1330,8191070527389791600782),(1331,9298230997419579277484),(1332,15101296800),(1333,136905640345652),(1334,139103590645948),(1335,136905573982392),(1336,16712106167),(1337,968383332164452484),(1338,1139548159443738805),(1339,1108020212937572502),(1340,9408695262688423854230),(1341,87421308928054),(1342,101717107875892),(1343,250091696255034213660782370821),(1344,136354877857879),(1345,139654620700759),(1346,609136625549358421578226122914),(1347,105015844151461),(1349,139102986592444),(1350,139102986543292),(1351,139101979771037),(1352,9187519004480523124904),(1354,139100503318685),(1355,1148522920622260386),(1356,3137857),(1357,9297978755151536250903),(1358,810736450055700532),(1359,8560158546095726952584),(1360,1108003719122149526),(1361,88517128732700),(1362,9150657044827889516646),(1363,139102985756733),(1364,125909182636167),(1365,1013428126947205270),(1366,3383655),(1367,1139541563179573456),(1368,8191322743814277611670),(1369,139103322226893),(1370,11363649248705133297709),(1371,140204444647608),(1372,140202833739935),(1373,123709756276891),(1374,287228385649131817761157406740),(1375,1139548159779184797),(1376,1144045712428294318),(1377,1071984268623323333),(1378,1013424278723928224),(1379,1008928926910218396),(1381,981897982156111924),(1382,1121500773102272671),(1383,118209849516195),(1384,869295894495019144),(1385,1139516820946288797),(1386,2596457949942945162422234955120671),(1387,3121461),(1388,1108009218089869510),(1389,2596457951153752716569418014277668),(1390,2596457951153752716569418014162964),(1391,37783433390982034291671069),(1392,16712106199),(1393,87970997764241),(1394,136905574121703),(1395,136901613240372),(1396,11437553318590417354790),(1397,316951035850177090650282180640),(1398,3121473),(1399,314474553190408538990710325280),(1400,828750302903599237),(1401,2629929),(1402,127557107744904),(1403,11806488217657465503775),(1404,1148557009711120606),(1405,316951037953259041289128001574),(1406,139102986346669),(1407,100616253898804),(1408,1139514621721690274),(1409,115759370157600644539318332),(1410,11363716799950899028004),(1411,76473671809121789301661864),(1412,140202833797265),(1413,1139531116677685405),(1414,11437512784544503603238),(1415,11437553318590417379366),(1416,16980582631),(1417,130302598054029),(1418,89464348029142593159110694),(1419,15100272673),(1420,76473634987712128990462130),(1421,38388006895662307465281567),(1422,7896021713497137275014),(1423,96718788372538105765789725),(1424,76472970796818191319736488),(1425,9408879915221015519407),(1426,2596435651003860257737006890876948),(1427,130857454665901),(1428,824257697989820468),(1429,9298230997419579539660),(1430,833265998501306502),(1431,1148555905367113890),(1432,4503148070054836992469201363058833),(1433,9002857885867559002276),(1434,869298644079460514),(1435,851279847053607069),(1436,1139538264443338916),(1437,9002839869819446468756),(1438,11400659830442998251558),(1439,8117414157133615865989),(1440,14093889002891697963059),(1441,15348267565816805195808),(1442,11437373174605322436639),(1443,125906363785349),(1444,2596440602764017399259206200377376),(1445,1108003719927218271),(1446,114852675792886372512530483),(1447,130857387729111),(1448,7674624745369370738828),(1449,123709823778973),(1450,42207248647614553676782130088520089747),(1451,101165808459909),(1452,16712007849),(1453,1445689568937689110),(1454,93696104744499372399837215),(1455,2596435651003860257737006890909728),(1456,96718788228420167501348881),(1457,136905708339381),(1458,316932297389270077608584019990),(1459,8302025743298712887456),(1460,968375087236645000),(1461,9002857885867424759941),(1462,73752887558569537844977832),(1463,130857454641328),(1464,136905708437688),(1465,1139547610292125880),(1466,115457138711705833821421599),(1467,9334921797192467628192),(1468,7674633752569565028488),(1469,3166850113202627106908418604445470220431294481),(1470,1121524412534521910),(1471,136905574113464),(1472,1144019871287582878),(1473,136903627571381),(1474,9408979023552627327135),(1475,15827828883382608625684),(1476,869295895300382880),(1478,609126650177158998776142250116),(1479,314470321470415540720478142508),(1480,127558449922184),(1481,16711999672),(1482,140204444647655),(1483,8412706195644597207197),(1484,60150036978055297937506438),(1485,9002839869819446362245),(1487,123709823754400),(1488,139103322087584),(1489,7121289990347775279263),(1491,1013428127618302111),(1492,123709488226464),(1493,1013424279126278301),(1494,1013430327111319709),(1495,9335174023513095176360),(1496,101165808402565),(1497,314474553264218049226603929629),(1498,136904701681848),(1499,74356059178275094828277920),(1500,10921224649951651635236),(1501,9408708773487305965734),(1502,139105000005820),(1503,9076843046387410083975),(1504,1148553160883462334),(1505,9408708773487171616928),(1506,1022420481855627428),(1507,140204511650014),(1508,1022418282630906004),(1509,1117020804383842343),(1510,1062963874087960751),(1511,1148541614467629206),(1512,127008962699430),(1513,1130538760830238870),(1514,123709689569413),(1515,77075810226509984157679766),(1516,114852675792889672658026525),(1517,8449437547608159715461),(1519,1387144422915194909),(1520,1040445325591249030),(1521,114852675792886373586534451),(1522,8523251547150365401238),(1523,963870386419851397),(1524,828762946816958503),(1525,38388006850631809420746781),(1526,4686035992508765560861),(1527,11437553318590417379350),(1528,114852638899398225093468220),(1529,8301827554674377588872),(1531,126035018231857714196570165),(1532,1148541614467629239),(1533,127008694124680),(1534,68009198625294442967613599),(1535,1099005867797004493),(1536,123709822853153),(1537,1139516821281816738),(1538,1044960471164297352),(1539,9076870068535266418886),(1540,123705796321373),(1541,115457138711705835902189630),(1542,127008023117960),(1543,9408947485158747242658),(1544,7932901679850289528979),(1545,968373436358566035),(1546,1099008066954502340),(1547,1148557008100319422),(1548,9002880406064719110308),(1549,9408956492909435797708),(1550,1139544860908814523),(1551,1026918033095172228),(1552,108202698242201285109932073),(1553,886400735277397602011667947561),(1554,15053020599040051101762),(1555,140202162667727),(1556,1117015317564457119),(1557,13134545706772720951337),(1558,115457138711704186097483831),(1559,7674638256169058181253),(1560,7932969250889076744342),(1561,14020660473501886275644),(1562,114852675792886372512571451),(1563,9408965508355497582782),(1564,9150553446643297149060),(1565,123157382619188),(1566,93696104699460627078701094),(1567,15101313184),(1568,108203214755541699262603271),(1569,1013411083510341768),(1570,1139516820879220884),(1571,1639378441399312433),(1572,11437841578103627202598),(1573,1148545463832150192),(1574,9335043396581295685780),(1575,4575283464424686755886),(1576,15503843494),(1577,140203236540631),(1578,108312969494662),(1579,1139536612759666850),(1580,10920940888539839766533),(1581,1148555359436914878),(1582,17613609726801645310645872814238875652),(1583,1148557009711014095),(1584,1148557009576493229),(1585,136350113390724),(1586,8043748802220791185540),(1587,940873120095352198417305051181),(1588,269902968788186869195566759980),(1589,14905446628855839596585),(1590,16644710416),(1591,118211594346631),(1592,114852675792889672121196597),(1593,9371954918371362455710),(1594,1139547059999326365),(1595,140203236565158),(1596,1117010917370028062),(1597,124826313813702166018711574),(1598,127006882168968),(1599,9408947485158948569250),(1600,31133566412661804285370376),(1601,124826313813717562738589758),(1603,122060219670551),(1604,16644784337),(1605,968375087102427283),(1606,1148554809681100897),(1607,2941239),(1609,11437661434119002185778),(1610,106115355779234),(1611,1098981675520925859),(1612,9261364504478491115668),(1613,1135007168165814326),(1614,7121271974300132548756),(1615,316951035850177090650483589142),(1616,1044949476517675141),(1617,14056995480657136582688),(1618,127008492937366),(1619,1044960471164190852),(1620,609136625549358428175966994566),(1621,127556637565063),(1622,127557309087877),(1623,8560316185279173542020),(1624,2596403464562838815329111993745430),(1625,2393581855892524201324165458083862),(1626,16711868597),(1627,122060220588167),(1628,8523395679379461947524),(1629,940873120095352198416701071405),(1630,66498484090639526938181777),(1631,1148555360443285679),(1632,7674633752569565028492),(1633,96718788372538105765634065),(1634,140204444647656),(1635,136904567349432),(1636,487337521147055890867025548293671013965856),(1637,93696104915636158038458375),(1638,114852675792889671047356461),(1639,1148553160413692102),(1640,114852675792881974466060341),(1641,123708950970527),(1642,557139212270719285252192338054),(1643,968387732627292295),(1644,1035950524204638342),(1646,101167217770629),(1647,9408978992213727133853),(1649,140204712960220),(1650,139105000005852),(1651,1139540463197847709),(1652,1044961021390258340),(1653,1044961021591658672),(1654,140204444524728),(1655,9076626847213796098183),(1656,1108007568553951415),(1657,127008694296791),(1658,139102986404013),(1659,11437553330685045162015),(1660,136349979156614),(1661,950348591616041092),(1662,140204713124072),(1663,16712122549),(1664,828750303037816967),(1665,101165741252743),(1666,16711983288),(1667,139104932782264),(1668,73753035317191154129731720),(1669,101165808386183),(1670,9003056068993060610221),(1671,756691059061342248),(1672,1099008066954502308),(1673,115457138711705834291388478),(1674,32947139744644019507281964),(1675,118209849327751),(1676,869299194305118383),(1677,85839452097665674579779604),(1678,129757943177392),(1679,108505815248920068880187454),(1680,87970997764231),(1681,136905708437733),(1682,1108007568822427798),(1683,123709958095005),(1684,73751743860435318383739014),(1685,140203236507859),(1686,123709958095007),(1687,38388006981236198748717085),(1688,135255434215631),(1690,1071984270166999255),(1691,74960485185585412266180756),(1692,140202833731774),(1693,11363716799950764785693),(1694,869295893823799444),(1695,1040449725517054102),(1696,1139540462862344349),(1697,101166412382356),(1698,1044962122244219013),(1699,1044960471835836614),(1700,136905708437673),(1701,16980582646),(1702,17114833145),(1703,2924853),(1704,1108003719927685270),(1705,87421241950353),(1706,17114800372),(1707,2474746160557239841457292339200020),(1708,123709823385745),(1709,139104932782273),(1710,16712106215),(1711,8621046651157975999391358970568708),(1712,140202632405182),(1713,2596440602764017399259205999001622),(1714,96718788228421267012976657),(1716,127557107253381),(1717,14093884498192558989367),(1718,16712007873),(1719,101167351988359),(1720,2040001),(1721,1013411081765437588),(1722,9298172442926567227516),(1723,1013431975707672733),(1724,101165808377992),(1725,96718788372538105295929375),(1726,136905574121687),(1727,139104932921559),(1728,139104933036264),(1729,2393557084698662332589892580884502),(1730,7932955736241568268438),(1731,32702415023542671729326757736682564768141433520132),(1732,708130114626322905633826979857),(1733,16711999623),(1734,139104932896983),(1735,604186074354943536045479108789),(1736,16712007861),(1737,115457101809195093984813111),(1738,11363757332347545362452),(1739,16712122597),(1740,1139544860909068476),(1741,140202833797280),(1742,118209647952019),(1743,574473698252265855907775185030),(1744,9335065932723052249140),(1745,1071986467646464175),(1746,314474553190408538990576066592),(1747,1135026966690889852),(1748,16712007863),(1749,15089914069593136472110),(1750,968375087236456583),(1751,1071984270166909094),(1752,11437445230550093045801),(1753,8818588628804915822788),(1754,9371954918370355814558),(1755,2039991),(1756,67),(1757,16980582583),(1758,16711983287),(1759,11400664334043095466032),(1761,9003056068993060544676),(1762,127557309087889),(1763,96718788498638895332106272),(1765,2039977),(1766,1108020213407473814),(1767,140203236565190),(1768,626466877818379891282898337942),(1769,140203236311206),(1770,1071986468787191953),(1771,108203399286036679835312166),(1773,5172640922157994983524606187921570),(1774,711647912471830561),(1775,9335115478367811158180),(1776,14647012061239258005510),(1778,122060220711095),(1779,1013406682913554568),(1780,140203236565207),(1781,7932928714642595954823),(1782,1148557009576632508),(1784,139103590686896),(1785,140204712976574),(1786,8302030241949530955840),(1787,93998705413544518783713342),(1788,126035018231867610875224114),(1789,93091014645392451370721300),(1790,9335065925574481666100),(1791,1144000075715223573),(1792,1148524020133937302),(1793,936857587298869397),(1794,74356059178275094828253334),(1795,1148518522441482390),(1796,125909182496964),(1797,9076667379610442629270),(1798,96716463925156081685487633),(1799,9408695262138332397718),(1800,869295344135094420),(1801,869298094323564692),(1803,32702415028987521927355516847590045967915260461060),(1804,1107989974287311011),(1805,140204511649982),(1806,108202919607636518030991401),(1809,76472970675218802156044448),(1810,981897982156128310),(1811,6198808639032118452264),(1812,1135030815786934396),(1813,1144038015041675390),(1814,1117016417612955807),(1815,15101100201),(1816,14056991010045139886135),(1817,981897982156013608),(1818,107598678076772488547999780),(1819,9150413810862841315462),(1820,15101190303),(1821,7708078259142072991503992664530980),(1822,1117016417277452494),(1823,1098979476296196244),(1824,123705863176220),(1825,9408956494009484419229),(1826,77078245480481431196590214),(1828,123705862881296),(1829,76472860107356444338421800),(1830,1144000075715584093),(1831,262463237744585288282276012038),(1832,1013411083510341780),(1834,1121496922663714940),(1835,1013422629388877957),(1836,631424380225586124581655298180),(1837,5152341179578116917347605451817108),(1838,39553315465867901123831022353452373601292562612230),(1840,1144001726661034110),(1841,6789217066326187851933),(1842,1035927981732978822),(1844,21103746035594396545697033529974014005),(1845,77077581325628386514960518),(1847,129757943013552),(1849,15975740591099454292000),(1850,1400655221797306397),(1851,11437373174605322559519),(1852,8302016732800856096832),(1853,1044936280432255139),(1854,140204444655847),(1855,62871780364728738858016904),(1856,1139547060267884750),(1857,139104865214560),(1859,127558852665520),(1861,9335151500564068843677),(1862,38387195256937462955843604),(1864,16644194441),(1865,1044961022799421573),(1868,139104865919076),(1870,9335083931727190958242),(1872,129757942767783),(1873,292185285143143902069819613225),(1874,314472437090649399869382762537),(1876,316951036920110767672687640608),(1878,9335174033409303806120),(1880,9335151509363181977757),(1881,549700692145365843807275499662),(1882,1121496923267915912),(1883,1387144423049437213),(1885,93091568025196665124528169),(1886,15237587135461690163251),(1887,1144051210187161700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe40a2c53b1381 0x1bdc1de8b6c8073 0x2d1c59d8e5883f7 0xb3e48f835505f2) (w 0x270216cc0690265 0xe601c853b1a9a 0x313439e828d0515 0x2afc1e887df0ec2)) (q (w 0x6d45f3428b8ae6 0x2cec09d8137040e 0x2934368888b0646 0xcfe377836f1b76) (w 0x1a921a1c36f1a09 0x37c464436b854e 0x2572225c9450893 0x37c46b44a99bfe))) (q (q (w 0x3a9442944af92a6 0x84c383861b0bae 0x147606f88d48a2b 0x37c465456592a2) (w 0x190c1b98515128e 0x12bc6dd844b14b6 0x12be2b286ef1aba 0x12bc46280df143d)) (q (w 0x9c3a388b30952 0xcfc3778d550072 0x9c01c80d30a42 0xcfc7568d96867f) (w 0x236219fc33f0686 0x25641a1c0df1166 0x12be19f8039004e 0xe401380d30515)))) (q (q (q (w 0x3cc43d428b895e 0xc8c59d88eb040e 0x37ca28ac35505f2 0x84c4e9862d06d6) (w 0x1a2c40889f3168a 0x2c0416483e70852 0x111c45c8987072a 0x25c40c981c70392)) (q (w 0x24fc48f82151462 0x16dc74188f71396 0xfbc28a421589fe 0x25c41938987032e) (w 0xc9e2c986f70b6e 0x1f1c408815f02f5 0x57e0cb880513e6 0x5fc294809b0f39))) (q (q (w 0x71c3e289f11172 0x3a042148a691022 0x274c3f18781074a 0x84c10682f50f2a) (w 0x57c67b88c30422 0x267c4ec819708e6 0x3ec1948593127e 0xd9c711415f87f6)) (q (w 0x57c193436b8392 0x13fc10a89e51506 0x16dc74188f701a6 0xe4284836b130e) (w 0x37425789cb0dd2 0xcfc14588d901ae 0x16dc7414215804e 0x1dfa145c33f0072))))) (q (q (q (q (w 0x13c434486a3054e 0x293c7408b010b42 0x199c37a891f19c6 0xaac5808dd0864f) (w 0x25c434e889d06aa 0x18e46f8889309fe 0x2364333891f02be 0xc9c54189e5132a)) (q (w 0x2c0462b898682bf 0x37406b82ab02be 0x37c427f88d90d3a 0x142433389950c72) (w 0x85448f8039004e 0xcfc257828b11ee 0x19f44bb83e48073 0x372c01c40d787d2))) (q (q (w 0x9c1a18a2c81bb 0x37429d89c1046a 0xd4c4ac415f8072 0xf5c0df88d901be) (w 0x37429d89c102be 0x9e01380d30072 0x9b201cc1530aa5 0x37637b8b01183a)) (q (w 0x54e36986c50ebd 0x10fa0afc1bf01e1 0x8561e58e8b05aa 0xa2e0ed81d90695) (w 0xc9e2d180a1031d 0x9b219fc4d30171 0xe943f342a7854e 0x1bac3d543438732)))) (q (q (q (w 0xdae1dc8c9486a7 0x2a3a1dcc7a706a5 0x83458643d799be 0x27405943f987f2) (w 0x111e1ba8840887f 0x344201ac0351111 0x36fc42f44738dea 0x1456177885e895f)) (q (w 0x300a2b2c6571401 0x189e2208443055a 0x251a320c3731315 0x2b4232bc37306de) (w 0x10ea32dc37100ee 0x252347c2e506e2 0x1e244c340958366 0x984212475793ca))) (q (q (w 0x27bc3d6475d84ba 0xa1435147618792 0x1fc41a9466f8cde 0x1e9c62c83528f03) (w 0x104471a885d0fba 0xbbc375861b03ce 0x1e9c42f44118426 0x1eae756871e8f3b)) (q (w 0x1eb60ee860b1235 0x1ef61958c8f1231 0x1a8a3efcd4f060d 0x165c5e3483189ba) (w 0x214e27684909077 0x29b45d786d31b1d 0x18dc3338ce516e6 0xb24409842890f7)))))) (q (q (q (q (q (w 0x1e763ce88689113 0x3722b2c2ef0ac9 0xf9c2b240dd95fa 0x230e15e84308acb) (w 0x230a475c62d1d0d 0xb5c13643ed87da 0x230e069830685af 0x2402484c0730919)) (q (w 0xb0c2194915992e 0x76432d4977874a 0x263e1fe876e8cb7 0x39fa4cac2bb0d4d) (w 0x11c24544ef89de 0x3ec63d499b8926 0x13dc00449f18b26 0x2efc0994a1d89da))) (q (q (w 0x9ac13380dc943f 0x275c20889ce949f 0x6940d388a89513 0x250c1f4892a9527) (w 0x220e4418b42957f 0x7b43d883970611 0x1bac10d87d30fa2 0x3dc19780fd156a)) (q (w 0xbbc40387a7161a 0x86e0888a4a81fb 0xc2623a86350c29 0x1f4638d8a770df5) (w 0x28723e9ce7d1729 0x190c6bf4ac98722 0x2bf63428c0695a3 0x113a5a1c6c70a5d)))) (q (q (q (w 0xe4c64a4b73995a 0x1a4c05f4b8b8876 0x2fe12e849709ee 0x158a5cac20d18b9) (w 0xd3a2b1cdb90f2a 0xb8c1364b9d8222 0x2840c58de70716 0x71c2788b79064e)) (q (w 0x183c029822a8317 0x2b5c3a943278c22 0x1b9c06f85670616 0xed464a438b875a) (w 0x2e245d18bfd0ea7 0x2e262b48a2496f3 0x25c41778e7517dd 0x2e96029834e9747))) (q (q (w 0x2e225d7c3c919e9 0x9c4a64b898b2a 0x2fd601389b497bb 0x1a8a5fec46f0a5d) (w 0x166c5fe4c0789b2 0x17e4656845297fb 0x13ac2378bfd196e 0x26ca275c59b0e36)) (q (w 0x1b642974bfd804e 0x2be63898af8983b 0x1eea50bc6c1142d 0x1b045a147bb89f6) (w 0x2e845d4888c9687 0x2e860e48d5b1712 0x1d6a5e9c6cb17a5 0x29de5e98a1714ee))))) (q (q (q (q (w 0x1d525f1c6ad17c5 0x16ca355c7510d56 0x152e29885350a96 0x6143a8cc350fc5) (w 0x1d562048a48830b 0x29266e7805318ed 0x3aea0e1c35b0385 0x45c06843ab8756)) (q (w 0x14ba626c5110602 0x14ba62cc6d10dba 0x1daa229c45108a6 0x320c408489b9136) (w 0x320e1d0803698bb 0x9b459783850131 0x2c8c220843d050a 0xe8c01b40998816))) (q (q (w 0x2c8e17f8c94870b 0x8bc677815f13a1 0x1b241a4834b055a 0xd8c3878dcb14e2) (w 0x7640ee861482bf 0x1856487871708ea 0x32162d685a71595 0x1c74245835d16e5)) (q (w 0x39ea5b9c4750e2e 0xd6c4904c918c8a 0x2bac58b8912992f 0xfa417785bf15f6) (w 0x1e1c52d83631086 0x214449183a30e5a 0x443218b631afe 0x244e386800d000e)))) (q (q (q (w 0x1b1c3bd8a07083d 0x9943218cc50d86 0xd8c58bc70d04d6 0x97c379891099b7) (w 0x76e13581d703b6 0x97e66d8acf162d 0x210c42282131225 0xdd41b185dd1522)) (q (w 0x77400680070022 0x19e412f892714b6 0x3400380111042 0xaec64888fc84bf) (w 0x206c3d3842b10be 0xbbc1d1876b114a 0x203c428870107d2 0x2b3c66381db1086))) (q (q (w 0x1e1c396874704be 0x3400380111042 0xfa46fb8db091fb 0x214442188450e02) (w 0xdbc1b185dd1522 0x1cb43c388fd06ea 0x1c008882103ba 0x245a47ec25f001a)) (q (w 0x200c43289191b1a 0x2a441f488451b62 0xdbc1b188511086 0x1bbc6a485dd03ba) (w 0x4400680070e1a 0x249c47e8923149a 0x3400380111042 0x331247ec25f0e1a))))))) (q (q (q (q (q (q (w 0x2462488c6f10c7a 0x2114488880f0f3a 0x210c54882ef0746 0xdbc1b185dd10a2) (w 0x34003801106ea 0x296c6a6892303ba 0x44410825f11fa 0x108a12fc00d000e)) (q (w 0xd8c70c828b14f6 0x1c00888430e1e 0x9961358265001a 0x243c1b7802703b5) (w 0x75428641db84be 0xf7c1d18661160a 0x1bac0138ea31246 0x104430d81e70e06))) (q (q (w 0x44003800d10a2 0xdd41b185dd1086 0x97c487882114b6 0x44003800d03b6) (w 0x1e1c44d8b0483ab 0x9c49183a30e5a 0x296c1ba85dd03ce 0x184437f83e90cf2)) (q (w 0x1c2c315892704ca 0x1bac0ea891b0f5a 0x243c41081dd03b2 0x247c0ed885104be) (w 0x7560088007001a 0x3dc6d8821903dd 0x206c40387a7161e 0x1e1c177874d1132)))) (q (q (q (w 0x249c13283e90e5a 0x18944228d970e12 0x199c49186e70746 0x1bc431b85f10cba) (w 0x7740eb81d5122e 0x97c48788211216 0x3448f81db10a2 0x11ca003c011000e)) (q (w 0x18b430a400d8cce 0x76e2348dc483ab 0xbbc06c80e10541 0x97e06c8de083df) (w 0x1a0c7c4db031d 0x30fa132c91f1ae2 0x1bdc48a426b8392 0x174a211c901078a))) (q (q (w 0xd9c21144738b3a 0x357c3fb44239202 0x8fa26dc2ef0fe2 0x6e45d345dd886e) (w 0xc2638b83088c2b 0x1c1b380ed1939 0x46c598479d83ae 0x226e0858aaa8f5b)) (q (w 0x23f617783a31ac5 0x242e21e8a870885 0x243e38586311951 0xf6240fc19b103d) (w 0x244e1c1825d081e 0x20b23ebc5050fad 0x20b248ac0e701de 0x3322416c103021a))))) (q (q (q (q (w 0x10fa14ec5d7053a 0x27dc355406180c2 0x11c46a346ab9026 0x27dc71d44718c62) (w 0x246e29d89b8922f 0x1fcc4fb8b4d10bd 0x29ee0d38b60949b 0x10ca48bc7f3122d)) (q (w 0x2d12555c2c90336 0x11ec57e4acf93e6 0xa0c14687f4962f 0x84c511428384ba) (w 0x2cc62d48d249447 0x2d3637383a316bd 0x9b25b0ca1d0925 0x32a25d3ce0505fe))) (q (q (w 0x175c3fd404f809e 0x56e2a4815a9923 0x5d20c6c1a90319 0x32521c3c16f070e) (w 0x6842194b6d96da 0xd6c6f54c9d8752 0x32460f38c909993 0x1eaa66dc5951a49)) (q (w 0x1bbc74c47ab8c6e 0x35ac266876a99c3 0x35401e8a090ac6 0x2c946b18811003e) (w 0x2bac6d2842d169a 0xfa4380872d05de 0x158e1d486e70f0e 0x2e42671c19b1ac9)))) (q (q (q (w 0x2b9c3944d3380e6 0x19c47374d498652 0x353e08285349a9b 0x3196632846f0011) (w 0x151426984b51595 0x175427d89fe9ab7 0x282c5f84d5f8b9e 0x2b9c505c9a51ad6)) (q (w 0x359e52d8d658cae 0x27fc4ae86e50ae2 0x174c55c895b0afe 0x357c2aa84ff1bfa) (w 0x2d624ffc1b502ee 0x200467b463f8c7e 0x25744a6886b1abf 0x18dc4728cc51afa))) (q (q (w 0x18fc494821313fe 0x254c3788a71128a 0x13442984d7d8c4a 0x166c46085cb024a) (w 0x35b46be89469b1b 0x1eac4ad4d7d8c6e 0x18fe378863f1afa 0x59e24d857102cd)) (q (w 0x2e4c1b18a91023d 0xc0028dcb13fe 0x25323d5cd5d0d8a 0x28244f88d6b1696) (w 0x15546b249f18f0e 0x1a42ea857f1732 0x22bc28281c711fe 0x1e1c4f8881119c6)))))) (q (q (q (q (q (w 0x2b9c4ae83e71952 0x182c49488e506c6 0x24046e589ff1726 0x1c2c6b689470006) (w 0x29ac37086c70d8a 0x4ca370c7ab1aba 0x15c52b47ab81d6 0x2d1440187db0482)) (q (w 0x186c109894d1c8a 0x49461f49f192a6 0x35f62ce8a051697 0x1a946c7c2b70155) (w 0x22bc28280691bce 0x35f44f882bb0592 0x2b9c4ff84a111ca 0x1ca436186c7145a))) (q (q (w 0x18fc4a88709198a 0x1b846b689470006 0x347c48c49f18e8e 0x4ac01949198dfa) (w 0x12f425f84c30baa 0x2cac593869d040a 0x12fc09785d48257 0x13fc595869d0256)) (q (w 0x246433c83750e8e 0x1e1c5168ae707d2 0x25743968d6d128e 0x2544370895313e2) (w 0x2f72095c7290c7e 0x256c535871f0e1a 0x494508412b8256 0xfbc57742059752)))) (q (q (q (w 0x4ae321812a8dc3 0x1b862b383a90dc1 0x10a41098acf1021 0xea430583e712a6) (w 0x1ca44ad86c515ce 0xb243218cfd198a 0x64c54e81c7115e 0x24a45a985d5118e)) (q (w 0x231e2db8dcb09f6 0x257248cc81b19c5 0x36ca463c94d118e 0x3314362869d0c16) (w 0x356c25d84bf0c86 0x16844728acb118e 0x25742d285970b3a 0x15c426b8cae918f))) (q (q (w 0x1b8c4ff8d650b6a 0x15fc095863f12a2 0x15146ad85550ece 0x190c39488c70a42) (w 0x27c65ee895a89af 0x359a26bc52109ae 0x231c31f89510dc6 0x36844ad85550afe)) (q (w 0x15142cd8acb0ae2 0x356226bc4d7129a 0xb2440f4acf838e 0x16544a68a27195f) (w 0x175446084fb1596 0x23946e58929118e 0x135c56788af13fe 0x35ac54c8ce2944f))))) (q (q (q (q (w 0xfec5138a9d0f0e 0x24a4463857f0b6e 0x22bc4ff88e51b96 0x57a26bc4d7159e) (w 0x2b9c594815f9726 0x4ae09584d7128a 0x135e4ad8ad117b9 0x494299412b8256)) (q (w 0x289e0828850918f 0x254c33c82130f79 0x33143618bc70ef2 0x18fc4a887090c86) (w 0xf9c6e589290256 0x27fc47280fb0cae 0x27c23deca5b15ce 0x14843de895d103e))) (q (q (w 0x195c16489ff11ca 0x4ac47f88af14b6 0x256a3decdcb1252 0x12fc59549f195a2) (w 0x190c27f85cb0d3a 0x2044504876b0cf2 0x1c0439687870862 0x2a663a389290592)) (q (w 0x355461f86c7118d 0x27c454c895d0e1a 0x66c1f387bd129a 0x22bc52d865715ce) (w 0x372c4ff88ff11ca 0x289a095c12b0c7e 0x27f42e0463f821e 0x11a4550834e8f7b)))) (q (q (q (w 0x180e30186010416 0x114a463c4fd1981 0x46665c8119022a 0x264e40388631325) (w 0x1e8a4f8c70d1b2d 0x2e523d1c7091782 0x16c41d849ff85ea 0x289e591843a8763)) (q (w 0x25641b98a5b12b1 0x22944c988a09533 0x2cb24c9c7010ed6 0x2a76307861100a6) (w 0x2a866ae86c51521 0xe3c36f85510e89 0x1d1627b8cea8aa3 0xb5616a8c031d39))) (q (q (w 0x2c5a181c30301a1 0x19a460a4b178e2e 0x2ca631f85349647 0x33c2270c4e11b1d) (w 0x162c5144b2d8e36 0x1d964fd87649453 0x30b226ac4d509a2 0x32ec4114bc187d2)) (q (w 0x1bf426782a3186a 0x5fc4f5876f0d52 0x211c3e489f71412 0xfbc2e0884f1092) (w 0xa8e396878b0b16 0x133e386810b1a49 0x1dba354cc411995 0x2b2a423c58b07de)))))))) (q (q (q (q (q (q (q (w 0x2b2a424c5a90b5e 0x213e4808c6510a6 0x14c2429c10b1aa5 0x31542474acb98ca) (w 0x30b60378cfa97bb 0x1312620c4971b69 0x2be2660c4610116 0x2c5a57cc6890b5a)) (q (w 0x1ddc3514b178c46 0x1eb60d587ac9997 0x34fa675c71318fd 0x45c1a5447f88fe) (w 0x375208bc71b0602 0xba405d4cf185d2 0x1c4c1d84cfb838a 0x1ce46ed877c8763))) (q (q (w 0x347e1f48cc299fb 0x6fc00280eb02cd 0x11d431a8ca6800b 0xdd44a0416780ee) (w 0x1c7423a8bdc8c6b 0x1036085840c97bb 0xa9e1c18285054d 0x182244c4890a69)) (q (w 0x11e41144d3f89f2 0xcec3cf42298e32 0xd3a19dc2f90642 0x1c641138907056a) (w 0x13645ff8012869f 0x1be42ed88cf09b3 0xcdc19049078a26 0x4a1c1c2f90706)))) (q (q (q (w 0x17d42f884bd1a62 0x33c5f2831517ff 0x1b5437c85db0e32 0x33628980cd0a22) (w 0x3341c189070c21 0x1be42ed87190196 0x233c26c86108197 0xbe406586df0e86)) (q (w 0x33637c87190bb6 0x3145f2831717fd 0x1d0c1c680cd0676 0x32c36f838f0712) (w 0x1be417c85db0e32 0x89c686826c8197 0x32c00886f90bb6 0x9b418b8dc2819b))) (q (q (w 0xbe4062834f0696 0x33406580110df2 0xc92067c7190bb6 0x1be40ff85f10522) (w 0xcee29d89b4844f 0x33406782271509 0x176c38c80110196 0x176c11440cb85f2)) (q (w 0x33439389a0819b 0x32e2ed8e930196 0x2c62066c6f91a19 0x11942fb40cf8a1e) (w 0x32a113c6f90402 0xf3c19240cb8c46 0x3062114c6f903fe 0x1be42008b3503fe))))) (q (q (q (q (w 0x2cec4bc8a60869f 0x9c499438385f2 0x22dc0cd88f08713 0x142c2ac8542871b) (w 0xf3e17f8a86871f 0x31f226cc2c91939 0x377a285c451089e 0x75c289c6670c72)) (q (w 0x9dc3a641d783ba 0x174a0eec3a70856 0x2bb45f842778b2a 0x1e1c1f483a90856) (w 0x15663778bf48a87 0x20b22f8c70d16c5 0xda45c145f78222 0x133e2d484ce86d3))) (q (q (w 0x11ca416c1bb167d 0x4443e844738392 0x1d5608d87548fa3 0x2bf2467c71b1739) (w 0x18e43a249078c46 0x29862888d4e8e8b 0x211a26ac5ad09a9 0x101c1a748478f12)) (q (w 0x189e0ec8626869f 0xeaa43dc6f110f5 0x1c5c08c43ab8dce 0x2a160868cc88233) (w 0x208a3b2c5ad0ec9 0xbbc256464f8c9e 0x208e71f8e5a895b 0x2dca167c6f9059d)))) (q (q (q (w 0x125c23841d983b2 0x245e373891688e3 0x28a2543c61b1921 0x38fc1c14a298f0a) (w 0x2bb63828ea28707 0x62a57ec7051d49 0x1b8c526418b8b46 0x1aa638286a8949b)) (q (w 0x2dea58cc36f1ac9 0x194c0c24b3f832a 0x180e38d8602830b 0x7ba151c19f0545) (w 0x1c1c07e41ef9b72 0x2cc15480aa81fb 0x13fc62542a98176 0x2c8e22f8b228ca7))) (q (q (w 0x2dce2db8aa30b99 0x1a8430882a5064d 0x20ee39f883a96f7 0x724135854514d1) (w 0x1c5454b8c0e9707 0x2b0e5618b2a973b 0x1b4c59782a50c21 0x14fc3a74be58e22)) (q (w 0x19c4262472f8e5e 0x30f411e408d811a 0x414087884c847b 0xdf41bd832e898b) (w 0xdf60778e1286f7 0x349a5ffc0851a7d 0xd8c0af4c0f8ad6 0x6c00c87fa82bf)))))) (q (q (q (q (q (w 0x10dc582823f09b6 0x79c2eb82ef0426 0x7e42418b7a8033 0x34442ed87170c1e) (w 0x120e37c8623182a 0x26221b6c36d1081 0x1c8a307c37317be 0x1c8e26b8a6b06de)) (q (w 0x38a42808abb19a9 0x21040788d209083 0x369a420c305036a 0x9d45ca4a6b89f6) (w 0x2884522832b027e 0xde44f987a502c6 0x1fc43fc8887032e 0x183c0f38989083e))) (q (q (w 0x268c4ee863506e6 0x23e437682ef0652 0xde61ee88db01be 0x5c1bc84870e51) (w 0x244425182b5139a 0x3cc08287790efa 0x349456c87eb0e7e 0x13546d384cf181e)) (q (w 0x173c2e98555096a 0xde62ce87091246 0xb2420fcdcb1281 0x2f7c3f988130852) (w 0x22ec44383e7090f 0x71c46d898911f2 0x64c0df81c9036a 0x25ca1bcc2ef06f2)))) (q (q (q (w 0x1c3439183791b6e 0x221c24388ba86f3 0xfa439181c705de 0x236c1bc89e70e1a) (w 0x121e4b985d30326 0x174c24381c91311 0x21046078e28890f 0x2ae42d287090e46)) (q (w 0x17542b888da89ab 0x1ffc3f98e2917be 0x25cc4c482ef1cee 0x1c8c1b18373024a) (w 0x369c1bc89b70e12 0x258a3f5c5a10b2e 0x39545c9806f0902 0x221c55e8973021a))) (q (q (w 0x33b43768379136e 0x15c446d80df0fd6 0x16842cb8da70baa 0x2eea420c7090e46) (w 0x43404c8bb7045e 0x27cc39b89d48133 0xbbc1a987f11726 0x262404c89730e0e)) (q (w 0x15c446d80df1082 0x107c11a89230baa 0x1c8c0798379136e 0x16842cb8da70e12) (w 0x273455b86c90e52 0xd1a04cc7eb19da 0x25cc1ee87db1772 0x37ec3e58a450fee))))) (q (q (q (q (w 0x262406f82c9110e 0x71c0e488db1176 0x2621a3c193037e 0x273430c834709f6) (w 0x33b439486c90f22 0x165c6d387eb156e 0x1c24391841f0b42 0x174a04cc379136e)) (q (w 0x1b0c3bc87290d2e 0x23e234bc709156e 0x186434b81b5068e 0x1ca43648791139a) (w 0x1c8c20f8ab719da 0xd1e1bc89b70e12 0xd1a34bc1a11489 0x26447c43479696))) (q (q (w 0x275204cc3470b4a 0x365c4e686290fa6 0xdcc4b989891cee 0x1c8c20f8a5b06c6) (w 0xd1e1bc89b70e12 0x2641a384d511f1 0x22ec16486968133 0x18c43c8849300e6)) (q (w 0x27cc6d889d51aba 0x221c06f860f0fe2 0x17542b884bb11b6 0xbbc20f8e291b4e) (w 0x25cc1f4836f12b6 0x279c1b9898906c6 0x166461f43478132 0xd1e0da8cd3068e)))) (q (q (q (w 0xde6084835702bd 0x2e4c4e68e8d13a9 0x2644f3841f1a0a 0x15c446d895b01be) (w 0x174c2cc85a31b4e 0x25cc0da84ff0baa 0x39c445437986f2 0x19450a88251a0a)) (q (w 0x1b445cd841f046a 0xc143918a15036a 0x41c41244d586f2 0x2e6c26a8d791432) (w 0xc1450a87230da2 0xd1e1a381b506f2 0x18a44ea8d8b121d 0x8d436286f1139a))) (q (q (w 0x4f46c4437992e6 0x19424e88bb01a2 0x16d4096812700e6 0x1b3c36885450922) (w 0x30fc534889309fe 0x18a44e68d970c7a 0x11a41bc8d5d13aa 0x142446d8529037e)) (q (w 0xdcc4c489230c1e 0x2a6c30482ef0e02 0x20fc3e387ff0fe6 0x256c4db8a01100a) (w 0x279c1fd841f06de 0x25cc1a388f90132 0x121a1bcca5b06c6 0x296c1b181bf0b8a))))))) (q (q (q (q (q (q (w 0x18ac353448786f2 0x36c421489d50576 0x1fc43f989f31026 0x236c4438bdf032e) (w 0x166c6d38571097e 0x107c24385d304ee 0x279c1fd83731312 0xbbc1a388f90132)) (q (w 0x256c1bc836312e6 0x222213bca5b06de 0x71c5ef88bb0fe6 0x175446d88870326) (w 0x262420f827716a6 0x2644f383fb06e6 0x25cc177834711f2 0x296c1b7895b06c6))) (q (q (w 0x49466d8a6a84ef 0x173c2ca8a6a883f 0x1c3452d8d8d083e 0xcba20fc27706f2) (w 0x2eb407988db1cea 0x17246ba82ef1a4a 0x9dc20f85c3096a 0x1c041fd83790e1a)) (q (w 0xdbc4b9898912b6 0x23e452d836306e6 0x26604c89e7068e 0x1eaa13bc07b0501) (w 0x12ec6a3428180de 0x2b145c843478916 0x52c2b5855286e7 0x201c40d82368297)))) (q (q (q (w 0xde604c89e2846f 0xde61bc853b1385 0x1e8a20fc45b09b5 0x18b424044878d06) (w 0x135623a8dc4897f 0x154e08781051049 0x2e322d2ca1d0919 0x170e17c80ef01ce)) (q (w 0x95c2e4c69b1a69 0x18263238d9f195a 0x191c30484751b3d 0x183e3618c988c13) (w 0x23b234bc54d02b1 0xd9c5e1469b85f2 0x4142888a048e47 0x26dc65a89e28e6f))) (q (q (w 0x18e44b1479186f2 0xf7c6a489448f47 0x30d444c881b085a 0x2a644a389590736) (w 0x198435584328f57 0x2ae2355c2c3074e 0x130c33b47c789fe 0x71444a42938526)) (q (w 0xe6c17a8d628987 0xb5e17182d685eb 0x150a3f5c1af1755 0x36922a1c6e50ace) (w 0x157426b48418ace 0x2ca2444c12b129e 0x13dc32186c7195a 0x222e642870d1aaa))))) (q (q (q (q (w 0x1ac27c843f10a1 0x1242035cc41010a 0x67c51484e30c86 0x1cc035884911ca) (w 0x282c3868a610376 0x347c45788890dca 0x15fc6b588a51036 0x253c3c5888b12ba)) (q (w 0x2a644a384d70256 0x1f42035cdcb1252 0x1ae03589450c86 0x31ac06080f90f35) (w 0x10c4196832b03d2 0x206c40388550f56 0x308443488610c86 0x25541f387050426))) (q (q (w 0x11a4444878b1292 0x16c4472819f00d6 0x4ac4a78a99128e 0x186c2eb84d70dca) (w 0x1bc44a887d312a6 0x3066e589291aaa 0x3044a28ae703a1 0x3066e58d550fa6)) (q (w 0x3940b884c102d9 0x6a41408851028e 0x251c26b8395134a 0x2b9c5f441d19532) (w 0x308430289eb128a 0x2fc44478aad1412 0x175c30d847703a2 0x251c4a7878b0dfa)))) (q (q (q (w 0x372c49488891532 0x1ac29684690afe 0x310426b895d0dca 0x2e3a0e8c0c10256) (w 0x32ec3a58a1b0cbe 0x22844fb8863186a 0x23941f789eb113e 0x74463288490a7a)) (q (w 0x11d44a986fd0c36 0x253c3c589491202 0x222454c89470256 0x11a42bf8dcb1252) (w 0x2574372872d00d6 0x2e620e8c4d70182 0x347a21fc47700e6 0x35ac45788a51036))) (q (q (w 0x331c58c8ae7087e 0x257437281d112a2 0x15fc035852d0182 0x4ac4a7878b1202) (w 0x222454c894709ae 0x2142035cdcb1252 0x30b423b8c651ad2 0x14cc2988d250a22)) (q (w 0xb2465840c19202 0x140c23a88af12a6 0x135c3c58493091e 0x67c31f806f01e6) (w 0x23941f3812b129e 0x30408889450216 0x1ac6e589290c86 0x74654c89470e1a)))))) (q (q (q (q (q (w 0x186c38282131965 0x11a423a89530bae 0x1184427850f0a5e 0x1bc47283e703a2) (w 0x44431f810b128a 0x254432180c101e6 0x1c3454c894713e2 0x1ae0358dcb1252)) (q (w 0xe9c1618ca318cd 0x4ac61d40c18dc6 0x2c7a035c06b129a 0x20c5a8412b87d2) (w 0x7462cd8de48107 0x224c05f8e2f0405 0x135e31c864908be 0xb62035c06b12b1))) (q (q (w 0x36cc498460581d6 0x42c0c789848c7f 0x12e4049418f9742 0x97416980b10172) (w 0x10f43a984408127 0x1bdc16a8b6c85a7 0x2c8232fc2e5078a 0x1f7411e474b94da)) (q (w 0x1aa106c20d100e 0x2cd4035423d8e46 0xe84521830a8e47 0x1aa3a9c0df05de) (w 0xd541c147ab878a 0x2c12367c6c70d9e 0x308211bc7a7046e 0x16b460d47d1947e)))) (q (q (q (w 0x2126087847e8fbb 0x27fa3a0c74100d5 0x194680484f85ee 0x218e1bc89b690a3) (w 0xf161e2865f0885 0xbbc1a9841f150d 0x1b243618148883f 0xeac56b8ccc8293)) (q (w 0x1d2410686be9113 0x136c07d885f07fe 0x2bb433080e10662 0x186c208841f0c52) (w 0x79c37582130bae 0x83638382ef0a12 0x2b1466c80471721 0xab411943ff89fe))) (q (q (w 0x52e2cc814a8d7f 0x1d2638985a71a49 0x222e07381051a85 0x225602980450919) (w 0x32b2325ca270c95 0x3532450c62d08ea 0x12fc72b42e185c2 0x125c001806f1722)) (q (w 0x15142ea44bf88c2 0x18e468e45458ba6 0x1140218344915f 0x23b62ca8a2491cb) (w 0x20c20fec1fd06f9 0x9c4d5483189da 0x119623280089203 0x153a487c0991385))))) (q (q (q (q (w 0xf8c257454f87de 0x5b2491c2f1072e 0x18ac6d4415b82b6 0x1cc0d88eb482db) (w 0x25166db89669253 0x6024a3cad11385 0x246bb85710116 0x2fc2045c14b035e)) (q (w 0xe8c6fd81af95ae 0x1bcc4af806b0896 0x18944b48d5d1ae2 0xdca225c8c90ace) (w 0x1b4c4ab437389fe 0x13a305c60b0d06 0x4946ae86c506e6 0x1c2c6e58b93024e))) (q (q (w 0x5b60b689450c56 0x31c42aa865d0671 0x1e9c409889917e2 0xe8c39684ff0fe6) (w 0x5b40af43398f0e 0x5b631589450e4e 0x2d4c2b585711c49 0x1ba427f84710896)) (q (w 0x372c495862512d2 0x2c4404c87d312ea 0x38920b6c94502da 0xa8a225c4ed09ee) (w 0x292c47384e301e6 0x126c28785a91a8e 0xa8e2ae847512da 0x10e02181151085)))) (q (q (q (w 0x1b642888bbf1085 0x11c42d980430a6a 0xa8c2258c0d1142 0x16dc31586250e16) (w 0x11d46b8895f02da 0x10e4b287d312ea 0xc2422582471819 0x1c9436c850f009e)) (q (w 0x10c2988b430a5e 0x18ac385896508ea 0x25ca021c16d0a76 0x18ac6d480431622) (w 0x1a1423d86128087 0x5b63198b58809f 0x91e1b786f316fd 0x273c1d186411769))) (q (q (w 0x10c17783530616 0x23740d08d1a8547 0x1fac24c88bd01a2 0x34cc037812d024e) (w 0x2b141b9855513c2 0x2f846548a690a8a 0x13fc36286c70d92 0x1c2c6ae88851726)) (q (w 0x262c49380430652 0x23ec0da86311ada 0x35b44c583a31cee 0x27cc3d2853b138a) (w 0x18c415187f10ff2 0x26e401383790dca 0x5b44a1824700d6 0x18944e742a38086))))))))) (q (q (q (q (q (q (q (q (w 0x10c177894310be 0x3984238808a8613 0x1bc40a5882b1c56 0x357436186c70d92) (w 0x1fc44f98e7711f6 0x35b44c583a30612 0x10c03589b90c62 0x34c254891b138a)) (q (w 0xde40b682470546 0xdb2045c9b9004e 0x2f7430442a38de6 0x1dc0b380670d8a) (w 0x10c1948375088e 0x2a8404582a30c62 0x365c04580430652 0x22e3e980678e16))) (q (q (w 0xbd20b3c3a31b29 0xa5c07e42a387be 0x19e45e040fd8856 0x223c1058a090c22) (w 0xbd63968bf10ffa 0xf40f743098aaa 0xf6177832f065a 0x243a0f7ca0913d9)) (q (w 0x91c035436d9622 0xcbc427832a888f 0x173a225c329088a 0x6d444d859f031e) (w 0x63c013897a831f 0x17845c3418f92fa 0xe2c42f8d570ff2 0x37d446583ad01be)))) (q (q (q (w 0x39e2238c6e30aaa 0x11c42e785d50b32 0x2e4c71c865705de 0x6d402187010a12) (w 0x24b4312897f0e5a 0x3572238c06712f6 0x243c23888350d8e 0xfec4be88e9031e)) (q (w 0x10c385806707d2 0xf74305418f87ba 0x63e0b68d71031e 0x96415e84af0cc5) (w 0x13343f0882710e6 0x35ac3b5853f0962 0x22945f8874d04b3 0xbbc37382371132))) (q (q (w 0x1c2c2fd8b6300d6 0x26fc0c78329088a 0x10c380816d126a 0x35c44be87870e5a) (w 0x11c631587d300ce 0xe8c254cb6300d5 0x25f4385862b08e2 0x84472744719ae2)) (q (w 0xdb6238836c8a7f 0x2fc4619825918e1 0x1e1c11b8899114a 0xca422287010e5a) (w 0x96637383a305de 0x193c41385410701 0x9640454471899a 0x10c0c78b11121e))))) (q (q (q (q (w 0x201c73b45418bf6 0x1664452893311c6 0x15fc7198d6b0b2a 0x2d4c46085cf09f6) (w 0x159c2aa8a5d037e 0x19c362878705ea 0x18ac5c987d31aba 0xbbc1d186e70a82)) (q (w 0x2c4448780430e16 0x111e223816d06da 0x150602187010115 0x2a74193825d14cd) (w 0xeac15f853e864f 0x1e9c1fc8b0d06a6 0xbbc1948445100e 0x173a1d5c1e70dce))) (q (q (w 0xfe64658e411bea 0x3cc299852512f5 0x217c3f889f3065e 0x1dcc2bf83f9075a) (w 0x19e434283ab114a 0x19c36286c7064e 0x18ac5c987d31aba 0x63c194870b0bbe)) (q (w 0x10c17787471306 0x5b4223892d0a82 0x25fa0c7cd7106da 0x35c4223818f0c4a) (w 0x63c396808a831f 0x63c32b8b92831f 0x2c444c4418f888e 0x63e6b88447031e)))) (q (q (q (w 0xc9e0c7853b12f5 0x5b419383291541 0x42c40643278086 0xc9e4e4832686db) (w 0xca454886c515c9 0x1821d5c6310086 0xfa412c40618362 0x2d8c033806b07f3)) (q (w 0x17ec49b862b0fa6 0xc9c0b680430e16 0x3232223c6250e8e 0x79c5a6453f8b56) (w 0x91c03582ef0a83 0x63c3c583e7033e 0xc9c0b68933088e 0x134c4d942478086))) (q (q (w 0x14fc3418b6f0d4a 0x12bc03382bb191a 0x1e2c3a385fb04b2 0x5b44998447031e) (w 0xbbc315824711de 0x91e19383a30086 0xf741f4848700cd 0x18ac193818f0086)) (q (w 0x121c12384a8890f 0x3f2123c70b0c56 0x964452893b1036 0xca42228d930b7e) (w 0x22c1d1878b0e8e 0x63c0b680430bf6 0x121c1238447064e 0x3f6385862b0952)))))) (q (q (q (q (q (w 0x17c2123c74707f1 0xc221fcc0fd0c56 0x394608816f0db6 0x18405b8499030e) (w 0x181427e80851972 0x13c267810b1c66 0x82c47188ad118a 0x1c2c2fd85bf04b2)) (q (w 0x3f43a38427000e 0x2c7c17786e30c56 0x10b40d3819f0326 0x63c3c5842b0576) (w 0x121c1fc806b0746 0x5be021816d064e 0x2ad4253829f08e1 0x1fcc71989eb0ed6))) (q (q (w 0x204c02784cf1412 0x82c49d88e31022 0xdc2df825902de 0x1f4c03387010e5a) (w 0xfe403582ef0746 0x5b419484450bf6 0x63c3c587470086 0x121c31580fd064e)) (q (w 0x176c2ae82f480cf 0xe8c3738259126e 0x17ec2f8806b05de 0x1d1c021816d0e16) (w 0x3f4193818f0f16 0x22c03384870c56 0x5b41d588628087 0x32b2021cb110086)))) (q (q (q (w 0x389c4a0406797aa 0x3f66a5890e8117 0x2c920b6c8011781 0x1e144be416f872e) (w 0x5b45f741878f0e 0x584185416d8e5a 0x1b9c177856317e2 0x19dc68e41618752)) (q (w 0x2cac56082ab04ba 0x14ca0c7c4ff1a8e 0x2c9208ac511022a 0x250a12cc2ef07d2) (w 0x1654719429f998a 0x2ea42ea85cf09ea 0x143c2d4803885eb 0xc261e1806a8073))) (q (q (w 0x1c7a185c53b1269 0x1202193c70d1b9a 0x201c58643ab8e56 0x116c0f687fa8787) (w 0xfe60858d3c83db 0x24fa223cb6b00d5 0x11bc1b644719ae2 0x12a63168dae890f)) (q (w 0xdae220836b0879 0x194a21ec46f19ad 0xdcc1a344af8c5a 0x365c534864309fe) (w 0x1c2452d8125024e 0x14fe5d48e4a89eb 0x6fc1a383ff187d 0x2af406f88c510fa))))) (q (q (q (q (w 0x190c27f87c711c6 0x24ac37383a31b2e 0x10c52d8363145a 0x25043c389430e12) (w 0x35c44968933004e 0x13d432183268b53 0x1e1c4a183278b3a 0x13d62d48d71125a)) (q (w 0x1e3439a81410701 0x1e3c3ca88a70fc6 0x2ab419786a901ea 0x1fc416082c713e6) (w 0xe845ef875303da 0x22b446283e701be 0x71c0df85d711c6 0x14fc49b8193036a))) (q (q (w 0x16dc49d892f13e2 0x18645c48d71125a 0x10c49c87051b02 0x25046dd892b05de) (w 0x33fc03586ed09ea 0xb1e49f85a90e1a 0xe063458da30ef5 0x24fc0138ad11265)) (q (w 0x13d43c5894089eb 0x24d449f8d71125a 0xf943f142c7858e 0x3e443f89f30f2a) (w 0x2f428b81eb1022 0x2d7c2168d6301c2 0x238c0cf83e7164a 0x281c2eb870505de)))) (q (q (q (w 0x1b1c49b892b0746 0x35546cb8363145a 0xb1c49d892f14b6 0x35c449680431272) (w 0x2b8a05ec6e50e1a 0x13f404280611a1e 0x6940d388c5115a 0x42c6b8892d0326)) (q (w 0xd8c3648b7083d7 0x2bbc1ee8abf159a 0x1b9c471855d03d6 0x35c449683850746) (w 0x250405e89430e1a 0x13d665a806a83d7 0x3b403541eb83d6 0x145e29d893281db))) (q (q (w 0x121c71941eb83d6 0x2f44a1453f899e 0xb660d882d8817b 0x35c4496838509e9) (w 0x25040f5853f11c6 0x1aa05ec941017a 0x2f428b41eb85fa 0x69435c8b24817b)) (q (w 0xbf637383a115be 0x1aa1b3c36700d5 0x7c403543cd879a 0xdbe1b7806a83e3) (w 0x1aa18fc31f00d5 0xd3403543238646 0xc86190806a869b 0x1aa1dac3b500d5))))))) (q (q (q (q (q (q (w 0xc9403543c18782 0xc7618e806a864b 0x1aa28bca0f00d5 0x39c03540e981d2) (w 0x3be077806a81cf 0x1aa18bc31700d5 0x1bdc035453f8de6 0x16ae37c806a8b53)) (q (w 0x1aa0fbc1f700d5 0xbe4035435586aa 0xc4e189806a85f3 0x1aa17dc2fb00d5) (w 0xef403543bb8776 0x7e60fc806a877b 0x1aa0ffc1ff00d5 0xc141bb42018402))) (q (q (w 0x80e182820286ef 0x1aa104c3050411 0xc640354315862a 0xc6e18d806a8633) (w 0x1aa1e8c3d100d5 0x19440354609942a 0x1846599806a8c17 0x1aa312cb3700d5)) (q (w 0x28e403540238046 0x18c643c806a8c57 0x1aa319cb3b00d5 0x2f5c03546419602) (w 0x194e5ed806a8ca3 0x1aa32bcbc500d5 0xc141ed46639792 0x19de609806a87b7)))) (q (q (q (w 0x1aa342cb1d00d5 0x311403546a99862 0x105e20b806a8da7 0x1aa379c7ed00d5) (w 0x2c1c03546f7905e 0x1c2e66e806a8df3 0x1aa393ca6300d5 0x29d4035472b9a52)) (q (w 0x1d366ce806a8e6b 0x1aa3b5c79f00d5 0x1ecc035478d9916 0x3c618280f08f1f) (w 0x1aa3cfc7e500d5 0x1f34035426984d2 0x1f365a3806a8f67 0x1aa3e9c3051039))) (q (q (w 0x2e5c03547e5952a 0x1fee703806a8fdb 0x1aa400c82300d5 0xd94035446d88da) (w 0xd461a8806a86cb 0x1aa406ca5f00d5 0x1efc035481d9cc6 0xb3e167806a8f7f)) (q (w 0x1aa411cd9100d5 0xc1475641fb83f6 0x20be749806a9057 0x1aa1eac30507a9) (w 0x374035484f949e 0x21ce5bc806a81bb 0x1aa1abc35700d5 0xc1469b48799c26))))) (q (q (q (q (w 0x17c62f8806a914f 0x1aa1c3c305070d 0xda4035479d8f3a 0x32e065806a86d3) (w 0x1aa1a7c34f00d5 0x89c03543838706 0x336066806a844f 0x57a114c22900d5)) (q (w 0xc1426b415f860a 0x120e241806a860b 0x1aa26bc69b00d5 0x183c035469b8f22) (w 0xdf61be806a8c1f 0x1aa2e1c5c300d5 0xb4c03543c5878a 0x1e4648a806a85a7))) (q (q (w 0x1aa367c6cf00d5 0x197c03541fd83fa 0x1d2e3a5806a8cbf 0x1aa445c88b00d5) (w 0xbbc69d406b99fe 0x29a43d18490915b 0x1f9a3d1c1c909fe 0x1edc07f83f107ee)) (q (w 0x26d2000c0010f36 0xeec19240ff9ae2 0x15240ac43bb85f6 0x37c1d6888087ef) (w 0x38f42ea47b78dca 0x22065d48617175a 0xae248ac6630be9 0x99c1ec89130872)))) (q (q (q (w 0xae63578dd684cf 0xf663168c890915 0x267221cc5b104c5 0x1abe3c2856113f2) (w 0x2952489c1c90f3d 0xd541a6491b8426 0x163e396858e924f 0x24ee2b4856f18c9)) (q (w 0x360230ac4ff0c29 0x30824a2c82b0c6e 0x2526556832d0d76 0x2424a6c477194d) (w 0x7141e08b13044e 0x21e40198663037a 0x8043cf806f08c6 0x169c3bc403386ce))) (q (q (w 0x14ba048c7130e7e 0x9c1bc4227890a 0x2cb408886ce86f3 0x1b043688322890b) (w 0x1b941d68bd8929f 0x1fb63f688d892a3 0x9841e3815b02e9 0x5d60bc8b0c82b7)) (q (w 0x5e610880f90661 0x5d617781750661 0x125c24f857b1181 0x2ea474085d4878f) (w 0x19a431c85ee92a7 0x43c09945ef88be 0x39424c495580ca 0xdec1d9495981d6)))))) (q (q (q (q (q (w 0x206c403842d17de 0x16fa1bdc3e90e02 0x24a445a45bf8426 0x1d3c44c881b14f6) (w 0xe8c3c386e70aba 0x25941c288ef0e5a 0x16fe4da89330b7e 0x16fc4d780431369)) (q (w 0x22d631c8b608b7f 0x24a61b7894f00d5 0x25ea4adc9111371 0x6d4342495d9ae2) (w 0x26da342c13b026e 0xe841d188d119ce 0x197428a8963872a 0xdbc4b2841109b6))) (q (q (w 0x10c4d78a5b06c6 0x372c499895d002e 0x26cc25c818092db 0x23045a98be70b32) (w 0x6fc2b981330b9e 0x2e1447741819b76 0x2d741ee89b90622 0x1fc44f98db1161e)) (q (w 0x84c38282ef17be 0x24a225cc043135e 0x60446884b90402 0x24cc4ae8dbb12ca) (w 0x6064b689ad1b96 0x2d740798a2f11dd 0x256a2ccc2ef0662 0x1ffc3f989f702c2)))) (q (q (q (w 0x25b44d689b10b32 0x372c49982130e0a 0x26dc4ae8043135e 0x1a1432941618302) (w 0x1ff2342c00306de 0x6fc4ad8d6b1812 0x58440388d1114a 0x1c1410982ef0b32)) (q (w 0x24cc02189af12ca 0x1a141d186e71b96 0x6044db896d135a 0x25b44d68dbd12ba) (w 0x159c3fe895a82c3 0x84c17784b9136e 0x26bc682836312ca 0x1bb446883a10086))) (q (q (w 0x107c6db89648303 0x3ac3c88181135a 0x372c499816101a6 0xc02189af12ba) (w 0x6c615416180de 0x136c3ed8859047e 0x19744b185150fee 0x6e30d82130822)) (q (w 0x6c4b285f702bd 0x10c4d7893302fa 0x26d46e589ad02c2 0x57e1b78a5a8037) (w 0x26d44ae89b50036 0x58643282b88037 0x2bac57d85551801 0xfa439687870ffa))))) (q (q (q (q (w 0x26dc1d186e712b6 0x34141b782ef128a 0x26bc53889650426 0x25ec49986f10086) (w 0x84c1f4899282fb 0x6c07f817c8303 0x6e4da8dcb136a 0x26d20becdcb1369)) (q (w 0xe8c5a442b99aaa 0x16666dd89b48973 0xae62ac82b91371 0xd4c61580210959) (w 0x20ac38f402185de 0x219401089ad0c6e 0x200c3f988550fb6 0x84c15c8b0f0ffe))) (q (q (w 0x10c4d7859912ca 0x15640be8933136a 0x12b66db89b48573 0x2ab458683df0a19) (w 0x145433087f113e6 0xf7e38282130822 0x26bc4d684ad12ca 0xe8c49989b50086)) (q (w 0x12b60be82b9136e 0x26dc2df83111a45 0x1bc400d89ab0572 0x57c4da817d095a) (w 0x1c24035417d936a 0x5860b0880280d7 0x5f64da817d12b9 0x4ea15cc1eb0641)))) (q (q (q (w 0x19409b431181da 0xd6c347864a895b 0x166607f897a8ab3 0xbf20dcc1b910e5) (w 0x1445d242fd8f16 0x82c1098aa48b7f 0x24d405e893e8bef 0x6de0db85cc8c97)) (q (w 0xfd2342c1ff0649 0xfbc01d43f58b16 0x1c2467e403b90d6 0x201c07b8e5c8e3f) (w 0x35ac57d88a50432 0x24ac55f83a305de 0x341437d893306de 0x2504372872d13e2))) (q (q (w 0xb1c378863710f6 0x24fc3b385df125e 0x11c6238892c81ef 0x167451240f781ee) (w 0x1e46488893e8df7 0x24fa07bc0f71286 0x3de07b89390086 0x31a468a84cd0bd1)) (q (w 0x17a64f8893e899b 0x250c2c98d2d11c5 0x24fc05e89350f22 0x15fc2f489330712) (w 0x2fb41bc40f781ee 0x1e461c086408bd3 0x2f2415c63d0be1 0x21ce49f80bd95a2)))))))) (q (q (q (q (q (q (q (w 0x397243dc53b1266 0x1ff444c80d90432 0xbbc19c8bf11b2a 0x2afc51686e50746) (w 0x296c6cb870f1256 0x24e44968cc5053e 0x10c6b886f10c7a 0x24bc1638379127e)) (q (w 0x24d407b85550bbe 0x27c449940f790f6 0x38ca07bc93f01ee 0x6fc2b8856b1752) (w 0xefa14fc1bf05ea 0x13dc3368a8f0702 0xa7c4398934858f 0x31943448764853f))) (q (q (w 0x190c250818e85eb 0xe2407b8e330086 0x2e7a1c4c29f127e 0x21f231ec1bf0ae2) (w 0xc2c31e83890ad6 0x250a14fc29f1266 0x2af419c88e30f8e 0x22c3218823115a)) (q (w 0x24fc07b89370dd2 0x23141bc80270c96 0x37c0af408b853e 0xa7c462893f0116) (w 0x22c6db892a8117 0x2542045c471127e 0x1af435b8bdf15ae 0x57e44b88370a3e)))) (q (q (q (w 0x24cc05e83271269 0xd8c495430b8116 0xc2c4a183391d6e 0x24d44a084f514b6) (w 0x24b405e864315a2 0x3dc49b86e91ae2 0x22c499829f118a 0x15bc546408b927e)) (q (w 0x2e84013801a817b 0x3de1b8808a8037 0x223214fcc870c0d 0xdc454f430b8b2a) (w 0x15742af88da864f 0x242328ce886e3 0x11966e5808a8713 0x15da095c7890255))) (q (q (w 0x57a238c497093e 0x13d44e0415f81be 0x14b42d385a48aef 0x95e12b808a8b2b) (w 0x244c303c57701fd 0x192e3c689a08c7b 0xda61b383690392 0x1a262d487ab0641)) (q (w 0x3fc31e83690aed 0x152c36c8d3086d3 0x12442f684668aef 0x14c400184d3087a) (w 0x1cd2269c065021e 0x14c45e98c41158e 0x12f425b848c8bdb 0x1b1436d8320896f))))) (q (q (q (q (w 0xb96172808a8c7b 0x345a0fcc1f90115 0xda430383670392 0x1b74190436981fe) (w 0x6f411e46078d8e 0x7ac19146b78f3a 0xf040fe46c581ce 0x7560ea850a83fb)) (q (w 0x142e088840b0d51 0x17b213ec1b304f9 0x1eac37985c30222 0x1c6c21183670b52) (w 0x1bce20086a88bdb 0xd9c07381eb0d11 0xdf6100837c8e6b 0xf121a7c34f0d51))) (q (q (w 0x329a211c42306ce 0xc9c1b281f714e6 0x222c03b86470cb6 0x3082193c0ff06ce) (w 0x196e19a8365991e 0xbb462c80f308d2 0x186c2eb8213026e 0x274c077806f088e)) (q (w 0xad452884a908a6 0x7ec37c84251122 0x1cd4304808b0bbe 0x11c4639843b07ba) (w 0x25c438083270e96 0x2b4c1e281b30bda 0x1eac1b3891f0cbe 0xda42db87850d36)))) (q (q (q (w 0x2f32229c9e501fe 0x243430e8425096a 0x17b422989cb0cce 0x2b4c21d874b0366) (w 0x18243d5865f078a 0x3fc1b387850d36 0x247c19383690b6e 0x247c62b43c593ca)) (q (w 0x4441a744259396 0x114e68b864a869f 0x114a15cc0e70571 0x17b61be84b586ce) (w 0x138c31c8a730921 0x6cc09488f71452 0x247c1a789710326 0xae41be85ed0aba))) (q (q (w 0x43c25683670b56 0x109434d82b91342 0xda407f836706fa 0xdf64e585ab13ca) (w 0x227c4fb86e50e9d 0x1cb40d988f713ea 0xc2446c8561096a 0x25c41ca87ab0d36)) (q (w 0xd3e4f2891f069e 0xca212c78f1171 0x272c1be834f01de 0xce1e2836901fe) (w 0x23dc08889f512e1 0xd3e03783f9026e 0x1c6c1bec1110f65 0xfe447b89f512e2)))))) (q (q (q (q (q (w 0x15843a7888f1412 0xe54184872311b2 0x1cb4077891f06ce 0xfec1d78414895b) (w 0x22e44b8874f09ce 0x1f244fb884b0b82 0x71446c80f30222 0x229444f88a30326)) (q (w 0xd3c3cf860b026e 0x9f42ae88f70b16 0x1cb437184ad0046 0xda407f83671b72) (w 0x12521a7c0ef13b2 0x84409f81430136 0xcd40bd817f0b82 0x228c40387c91096))) (q (q (w 0x84c32d409b914a 0x124c41384690c32 0x138c27284e7091a 0x1db439986b50f7a) (w 0x22e42af809b123a 0x64c0e288d901e6 0x36e4211860b026e 0x1c0434482ed13b2)) (q (w 0x9f447b83fb0b16 0xa54369897106ce 0x7ec395802304da 0xd3c34d86090f56) (w 0xc00b80ef03fa 0x22c1b480ff06ce 0x14d204dc5df123e 0x2684087891f14e6)))) (q (q (q (w 0x1b1c36e831e82f7 0x9a418e80e702f6 0x8b20bfc0ff06ce 0x152c02a87170e36) (w 0x103462084d30152 0x26840878a5114e6 0xda42db836701ce 0x81c12e80ff123e)) (q (w 0x177c4f283c50136 0x268202ac3270066 0x4da054c105021e 0x3fc054836700aa) (w 0xc9c4f2809b02fe 0x1fb202ac3c50066 0x14ca0fdc5550abe 0xd9c40683f90d2e))) (q (q (w 0x8440d981548423 0x6f44d085110e9a 0x98402a845300ca 0x2a41b3817f040e) (w 0x3fc4f283c50136 0x15619380330bbe 0x27d447b81b308a5 0x1d3c4b8888f1412)) (q (w 0xf0434d86f30e5a 0xd9c02a83950f56 0x7ec05486e9123e 0x3fc4f283c50136) (w 0xda419380330bbe 0x1540e2845280ab 0xf14019809b06ce 0xce07f832713ca))))) (q (q (q (q (w 0xca02ac2fb0725 0x33aa019c0ff09ea 0x26e27a891f0782 0x1a2c3bd8a7317a5) (w 0x27bc39187130152 0x1d3427a891f0782 0xed418485b102b2 0x4da0aac09b0b4e)) (q (w 0x8f20bfc0ef00de 0x183c65f41fb8246 0x1b7c3ba82668423 0xc6c1898231094a) (w 0x29410881f70402 0x14ac0fd813b038a 0x55400180ef02fe 0xd9c04d85b10b5a))) (q (q (w 0x1eac391850b0e26 0x247c1e089ef0612 0xc41ec409b89ea 0x27bc1b389570c1e) (w 0x1c8c04d86910782 0x3bc27a85a7123e 0x183c4ab40a58a5a 0x3bc0528137004a)) (q (w 0x1a441e089ef06ce 0x13d448f87230136 0x11fc36a8956814b 0x1d3405280a90932) (w 0x16c42d387dd02b2 0xf044f783b50612 0x247c391809b0d22 0x247c1e08ceb09ea)))) (q (q (q (w 0x26e07f803309ea 0x984202868f040d 0x1d3415c81590b56 0x2a44d0874906ce) (w 0x247c11e81b30d6e 0x165409b40a589ea 0x7f4011803119d6 0x247c1b38879014a)) (q (w 0x39c4d0402389ea 0x8e27a802301de 0x2e2c25b86991995 0x322436a87dd0922) (w 0x1c4c0bd8a5114e6 0x1d24001800b123e 0x4a40bd86dd021e 0x55c001871306ce))) (q (q (w 0x2c35b810f0e92 0x8f40d9809b0046 0x3fc01984f5123e 0x11c3038534814b) (w 0x8c08780a5026e 0x3fc01987130136 0x1ae43d0402386ce 0x10b46b188130d5a)) (q (w 0x270429d80228067 0x307a04dcd71008f 0xbec19085ab1226 0x72448584430e4e) (w 0x2961b388790136 0x8f407fc3c70b69 0x8c290811f0022 0x9ac0e483090f56))))))) (q (q (q (w 0x244c6b88c631706 0x18644d389d28023 0x47e11d82430426 0x342c05280110269) (w 0x2ada008c3670392 0x4402383670a7e 0x1e145818d12808f 0x1b94290855d0b0a)) (q (w 0x100c16941558e5a 0x2941e0836704ca 0xfec0aa417b8366 0x23dc4e0897113ca) (w 0x1eac34d83950046 0x5ec0238011014a 0x2bfc1a840119ae2 0x46008809b0392))) (q (w 0x9ac023cb8301fd 0x8f46b889e48137 0x26a052c1c904ca 0xd9c6b88bf50372) (w 0x4407680230a42 0x2943b381c904ca 0x26e0d988508023 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17614015394803177156301048845757890564),(2,1013422626704695429),(3,1573027),(4,119860593524869),(6,139103724937380),(7,119860593524871),(8,15101075508),(9,119860593524883),(10,702641815212294172),(12,2576153253188748146221171624812585),(13,16980385985),(16,7261984144513478249273217291558953),(17,12952715316),(19,2072663),(25,21270183525945603092099231982985412630),(26,419250309122047034703644909542538930888724),(27,4685909879624235917343),(28,9224362949183750496415),(29,316951038063907982183596556319),(30,767558490841733636093177479189),(33,2040039),(35,5152356029117629684397350390579356),(36,7600927857562304512143),(39,1044962121573064870),(42,9224227824150619832372),(46,402911936814960922834865905627892243546116),(48,936836143399403655),(51,1044958823239434373),(53,17114800180),(58,136348636086288),(63,9887797135016103903245),(65,7674624745370176069774),(69,1376296),(70,8117504253867792375965),(72,140203706245335),(73,3914977999496187675971710406951044),(74,1139516820879065247),(75,389300641935207681905832873525591345864708),(76,138555177050236),(77,106115221414023),(83,549707643026093256057979797638),(84,136353871487108),(88,7047444454062500708488),(94,139103322087612),(95,9371990951015598104741),(96,316950433490380760820528521248),(97,124824616379946375282081811),(99,57429880105953286979477646),(101,127008962437172),(102,1044961022799355956),(103,76473634987712128990503090),(107,316951037252282768137432481839),(110,1139531663682060340),(113,1918587497101152796676),(115,10000425012),(116,86321663205428),(118,10537312308),(119,10000310324),(120,85771907293237),(123,12953526312),(126,136905707454560),(138,1108007568553533587),(139,968375087236694163),(140,8523395679379462021252),(143,402935533451752793340480380489748885831688),(149,96718751479049958212427805),(162,16644833367),(164,606648956931242254369006280861),(165,9224385467181551575197),(167,9039904516195933970589),(168,68010157747890537482051728),(169,139103456428220),(173,477897147109524877472645136524),(175,2596457949339478435348294385704989),(176,11474428817081627369510),(179,11363757335096324431892),(182,316951038064011564974690705430),(183,2596435651003860253233407263506452),(186,93696104699462275607814171),(188,93696104699460626541699079),(190,1753174),(192,2596462902913688551228468929945641),(194,65804493899323038724579080074456055840),(195,1008911878305341565),(197,68009715035039967707537544),(198,999920074226901139),(199,76776087749503674897670348),(215,93394205601238557242433596),(219,8302034753246813479057),(225,1013416031312691357),(231,314474552710676099483480530992),(232,1013428127551504567),(233,136904768790711),(234,8523053362375193296982),(235,16980418723),(236,8560329699926749085863),(237,127557308653639),(238,7708107969703015867665382482886701),(242,125358017388685),(244,13134550210374361489413),(245,12013690932),(246,31435797993665151767838725),(247,124826313813719210395099167),(248,95119098552372),(251,92919806599220),(252,125905154768936),(255,125905692565556),(256,125905155432500),(257,774711505958502453),(258,123709488226489),(259,1026915284316102788),(260,1026915284114505781),(262,20937876497287303352027800830663368745),(263,2150190453584585897409895756611588),(266,626471412470835603103376736413),(269,127008023134391),(275,609137834401373061459521863817),(276,9335083923479846879284),(277,819750800968704134),(279,1035923583082487942),(281,1035927981531652230),(283,71947061712476749553207377256276992041),(291,38388006918185803495940137),(299,8560118009300698333224),(300,2596462901098639416655118619377684),(301,307041168638452088749129302044),(303,1787965339506745350),(305,122060220711071),(306,163),(309,15101313217),(310,102266259734690),(312,14905446628856040955950),(315,1052281676603528315020660416529),(316,107598678058756990325727277),(317,126035239624308495621701677),(320,87971467542661),(321,1144041864137384101),(325,1107986675685154966),(329,138554371768461),(334,59489443499396471053103704625692139552),(335,7261652348468857451956025294110743),(336,421969742839352174943318742096617521856516),(337,316950433342644675346402902038),(339,105016045478050),(340,515045321926098099812703469702),(343,113260906135695),(348,1098981675520647220),(351,11363757363134139375652),(354,139103590449316),(355,77078356178969067452121245),(358,32038895664264827462058000),(359,9408956496205822722100),(362,1139536612759576738),(363,102266460979345),(364,716154814057291909),(367,58337607600940520094040209),(368,127557107720365),(370,12953460776),(377,1139544861513105604),(378,9408821380522031284386),(380,12282388532),(382,37782510824075525559132180),(385,7748474768760792842387),(386,9371981943267929989173),(387,1387141674136010772),(389,9150598493086072553676),(392,828750302903599156),(394,103916265316404),(395,101715899752500),(396,103914923008052),(398,846777896022474804),(400,9002857885867223187508),(401,9002839868169239298100),(402,9002857882567748780084),(405,1396149973036613654),(409,819740900598718518),(412,765117070277509517429027905589),(413,16644751457),(415,67405252188283597323616392),(417,14905446628856040898589),(418,855785096552431766),(419,1044960472708284614),(422,9076653869361651695668),(425,11363649242107862130708),(426,12416639028),(427,16711606324),(430,1108003719927357575),(434,93997819861729392307134505),(437,9334921800491069620384),(438,118211393142943),(439,16711622708),(440,138548934877277),(441,1044958821964054664),(443,9150449853405433495605),(444,1015895),(445,4828285581157753144975103945726275757495517206),(446,1108003718115483700),(448,9408965512754483560623),(449,609140250887782074881311670324),(450,4686035998006323879967),(451,5111711971772292256281481385705525),(452,8560320694376492990597),(453,4612235516959112183837),(454,8264852992934283845665),(455,1878069770399211546),(456,140202431144134),(469,569519521350397852855865434266),(472,9408807857625500999837),(473,307041168527758110209454997532),(475,7121271975399509983389),(476,15975335260535250034708),(477,9002853371271070253108),(478,139100906020916),(479,1139514621251829917),(481,15975411826677053300774),(483,1135030815048335516),(486,103915459944500),(487,860288146155643045),(488,139100905775156),(490,7084410015748688412725),(491,9408979001009820156061),(493,1135011021691519029),(495,309516143387735215280178503721),(498,11437445232199360462895),(502,96718788507646093580116000),(506,115457138711701986201788447),(507,995397782834741403),(508,968380035106070676),(511,70126184053354924594487456),(512,869299743725289634),(513,869299742987010207),(518,968380035106070664),(520,3984960646211910934569),(521,860288145685758111),(522,389300641935232441916208542080267184160785),(523,9408979006505968984116),(527,3800484172986658922516),(528,9371810785588281720979),(530,9150413810861229899792),(539,89767428043307229095829545),(540,140202162569375),(542,118211393126535),(543,7932996257091933094033),(546,1491011),(547,9002857885867223064628),(548,819740897712709653),(549,6287839163020111044943508718927876),(550,216060880781411),(551,887298196832829572),(552,896305396087570564),(553,9150553435645630513204),(554,124804368744580),(558,38690312250158638896160815),(562,2039848),(563,125358017388676),(566,77078356052838589326934068),(568,123160135065756),(569,1148541614467711169),(574,123709488226439),(576,1035945575865442438),(577,71939794170730649237241908),(578,8191322748212323975220),(579,14430101663),(580,9076847541189870796937),(588,923326993851793540),(590,932334193106534532),(592,9408974512256620175567),(593,986377388634980484),(594,15436906723),(596,130857387614374),(599,140203236532400),(601,127557107761288),(604,2596457949942945193948532865024032),(607,123709421101189),(609,106115221340305),(610,1008924524165496928),(612,8377402724799867251619418779992086),(613,11363649242107861958661),(614,285858029665083915074058001847105062935877063497072684),(615,136903896260767),(618,1044962121573073041),(619,7932928714642998607924),(620,96718788498638893922623505),(621,93393320049403090404974596),(624,131402243891334),(628,32039854998555396720312336),(629,8560302678328783331490),(631,7637744768021773295752),(634,16711868468),(646,886396201694690895436865437737),(649,139103590695076),(650,11363649245956488470569),(651,56825417196149820548546612),(654,1026906483658760213),(664,122060220711062),(667,140202162249863),(668,1148538315932745878),(671,16712114228),(672,2596457944805010460585259159592992),(673,4686035980413466705949),(674,123709756670112),(677,628947897159989211547749826710),(679,21270224085808818997920896527764807700),(680,628949711360505988119847649435),(681,1135025313731870844),(684,74357424277872794943283362),(689,314474552821352054828417941533),(690,250090184470570409514183761951),(699,5152341175650583887257640564408470),(700,138553499295900),(702,871548476862227120909902413841),(704,122408425186410819356295234),(707,136353804632183),(710,2576128491667288936085707345477676),(711,4259616578595242566997593294432965046781181983),(716,14362001472),(722,981893583572369541),(724,16980549684),(725,16443547700),(735,9076694405056833142919),(737,74356280539203978268942388),(740,8560329705974398591153),(744,123709958094993),(748,125359158239381),(750,21103604058730494755186195042805252104),(755,1878071421746716701),(756,572004985794191389),(759,134155788370125),(760,136904768675892),(761,1062977070777794724),(763,74962182511230063470780455),(764,122060220588179),(769,59487313999912299240833095701996822626),(770,720662262109577349),(772,16442687540),(776,9002857885867558862900),(777,1071984270166769830),(778,123709488111775),(779,1117016417478754461),(786,851275997957562420),(787,9334921797191997907104),(788,11474338740137988890665),(789,140200014766132),(792,1139511872674177076),(793,9002839868169843277876),(794,1135044007711178792),(798,1022420481855356980),(799,574473699912666502067576742084),(800,1139514621251829812),(804,15369609380),(807,4095636594410358423596),(808,77075810226505035684167732),(809,8449437545956878884916),(810,11806767457876792819760),(811,1022420481855488052),(812,968378385838825638),(817,1022418281489924148),(818,1639378441399271468),(823,1139541561568633005),(826,7896093773841564942469),(827,968361341596360756),(832,1648378493358686254),(834,73752924452052736723288116),(835,626468995062089370050976153762),(838,1062963875161702575),(841,1144045712428351662),(845,16912449588),(853,316950432715576977328081018912),(855,314474552489441279634735104029),(856,63477533134946012230999058091984011284),(863,1035932929870848134),(866,1098979475155214388),(871,7785390790849267400756),(880,38388006981236196735442973),(891,1139542110049198132),(893,140202833838295),(901,101165808263220),(910,15503909011),(911,77078356174464369454448802),(916,16712007864),(919,114852675792886372714111036),(921,115457138711701986202050622),(923,140202833797267),(928,77078282130749906077515828),(930,15369609392),(932,140202431144086),(934,118207835955252),(936,65804493423953156612541914218265690156),(937,287221736446420953760455196701),(938,7932969247590541836447),(939,1144050657679908961),(942,1144019320927789214),(944,9408979023550479835298),(948,115457138711704185628008527),(949,7748326147773932134452),(951,14093889002892771967038),(952,316951037510537185169835950112),(959,140203706269886),(960,15200572009439448866836),(966,968375085693034548),(967,828750302098268212),(968,5172640922157994947488110506950708),(969,25994340227052891329839108),(970,1787965337157812228),(971,15237542063728671211558),(972,1751958533056086060),(973,1823994134176776196),(977,1013418780763029640),(978,3514653),(979,3547445),(980,9187541525778134745284),(982,549710363957796167558068674705),(983,3318029),(984,1769972931565568044),(985,1107986125392363572),(986,292187098531873319065309487142),(987,37782141875679404195307549),(988,139104060407987),(989,123709823754433),(990,21270224038767098501290703002733379606),(991,1117016414928232500),(992,262470492037476332793191841836),(993,3547421),(994,3383583),(995,17114603679),(997,26296534901074886576562205),(998,125906363392052),(999,968389931314954423),(1000,115758484614792717451845673),(1001,864795044049289269),(1003,123709823656081),(1004,3449129),(1005,3481897),(1006,1148554259388358860),(1007,1607818055877165076),(1008,14942340130748496445506),(1009,1783483730447679532),(1010,139100503121972),(1011,1819512527466643500),(1012,1842030525603495980),(1013,1013424279126270109),(1017,3416373),(1018,9372008966515296960686),(1021,1148518521434718260),(1022,2576175539735826751410799137669158),(1024,628947897897719350260078379060),(1027,3547447),(1028,9076766459352336187558),(1029,11363649248705133256724),(1030,1112492474402766900),(1031,1026900988382969956),(1037,3547457),(1038,6789185535631103860788),(1039,38388006850631808615440401),(1040,864771401797632064),(1042,1134987379439861884),(1044,14610298723676822274079),(1045,136904567349300),(1046,990895282651799685),(1047,1044961022799028276),(1048,129757339050160),(1049,2793793),(1050,1108009217821393055),(1051,3514709),(1053,140203236532443),(1054,103670111970446155260026902),(1055,3514711),(1056,314474553190286939051522261021),(1057,819735405523927094),(1058,1035908187637710950),(1059,14093884489946423107615),(1060,127008023134343),(1061,3514721),(1062,1008886589873487968),(1063,139102986395700),(1064,101165808476295),(1065,118208171507857),(1066,3416421),(1067,2535603289261842429467074712936489),(1068,3481957),(1069,13171497736768433192980),(1071,11363649245956354228265),(1073,16913186940),(1074,3481959),(1077,14093884498192089227295),(1086,15101296797),(1087,1022576255735541137062188507191),(1088,1117016417075724445),(1089,21269757553241875813112242404375994400),(1090,15503990919),(1091,1134992872366907445),(1092,316950433490340221827147997225),(1094,136354073264332),(1096,869298094524981415),(1097,15369773189),(1098,114362363994247),(1099,129359785628248726321930260),(1101,123709488152735),(1102,136351724003460),(1104,127008023117957),(1107,74960485185574416478797877),(1110,11363716799950899027997),(1111,129757741850800),(1113,16980385949),(1114,1031444174589722757),(1120,123709823770784),(1121,1387190602873348132),(1123,7563953288127307718796),(1126,93393873465262491872837670),(1127,968378385771675814),(1135,1139538264174731440),(1136,711649014467035166),(1138,855785096552194183),(1141,15503843504),(1142,123709823869143),(1150,2596457949942945193948532864974870),(1151,15101313169),(1152,139103255052384),(1153,139101979811997),(1154,1148519070989205558),(1155,1108012517295775942),(1156,114362498449553),(1158,139103590383803),(1159,138555176222816),(1160,17114800357),(1162,604184865318294815094921658420),(1163,126035239624308496091488292),(1164,130870942632534541198417937),(1165,2576175535806817837663254319800352),(1168,968382783885336742),(1169,316951037178365184154731413545),(1170,29231460138606606613498989140765307521265477869585),(1171,1107989974219931700),(1176,1071984270032773325),(1181,9335065932723656384674),(1182,38387195256937462955900969),(1187,1121519466946986080),(1188,68627683121558699099494753616242483238),(1189,4685968444011913281567),(1190,8560316189122900320388),(1191,1112490274037334068),(1193,9335169517714109235360),(1194,118208238616711),(1196,923326994590113926),(1200,140204712960188),(1207,828750303037915283),(1211,96718788228411921164140573),(1212,77075810226508334890238102),(1222,7563957791726800871560),(1223,115457138711697587953852447),(1226,129757943038001),(1227,631425893670432554441829171358),(1228,140203303493808),(1229,127557309071495),(1230,14020097521897922011165),(1232,136349240836228),(1236,123709823836367),(1256,101166278246535),(1261,63475357754257671850197139),(1263,968380035038970004),(1268,96718788228420168440864797),(1269,115457138711705835902058558),(1271,1148524020670759074),(1272,16711983319),(1273,3383607),(1274,14093884498192760234015),(1275,3416445),(1277,140203706269907),(1278,106692426519482728196792342),(1280,11437373172956055117855),(1281,1148557009912430812),(1282,1148541614467727510),(1283,140202162667679),(1284,3383679),(1286,314474553190408551085539557407),(1288,123709488226454),(1289,12415664168),(1291,139104798736604),(1293,108203214782563847118823494),(1295,609136625549358407283098419335),(1296,19275672069133640936976286897315938316),(1297,93696104915636158239940630),(1298,15101313244),(1301,1013431426018943123),(1302,12415565864),(1304,1148557009844699232),(1305,123157651128360),(1306,11400551742402673942569),(1307,1148554259522642124),(1309,3416405),(1310,140202833731744),(1312,2629941),(1314,160950945671151468505186172948),(1315,129662016957052695708565536),(1316,140203236565127),(1317,127008023134358),(1318,1032480683002375749970774368297),(1320,14899929223),(1321,115457138711704185023766583),(1323,127558449938568),(1324,2629943),(1325,2039992),(1330,8191070527389791600782),(1332,15101296800),(1334,139103590645948),(1335,136905573982392),(1336,16712106167),(1337,968383332164452484),(1339,9335115471769801638038),(1340,9408695262688423854230),(1341,96718788372538105631416337),(1342,101717107875892),(1343,250091696255034213660782370821),(1344,136354877857879),(1345,139654620700759),(1346,968380035038969991),(1348,628943061603883831368224251945),(1349,139102986592444),(1353,702640713217089569),(1355,1148522920622260386),(1361,88517128732700),(1363,139102985756733),(1364,125909182636167),(1365,96718788228420167501340689),(1366,3383655),(1367,1139541563179573456),(1368,8191322743814277611670),(1369,139103322226893),(1374,287228385649131817761157406740),(1377,9298230997419579539653),(1378,1013424278723928224),(1379,1008928926910218396),(1380,1148536116506837125),(1381,8191336271656999207062),(1383,15101296785),(1384,16980582615),(1385,1139516820946288797),(1386,2596457949942945162422234955120671),(1389,2596457951153752716569418014277668),(1390,2596457951153752716569418014162964),(1391,37783433390982034291671069),(1392,16712106199),(1393,87970997764241),(1396,11437553318590417354790),(1397,316951035850177090650282180640),(1398,31435871794157193626296361),(1400,828750302903599237),(1401,2629929),(1402,127557107744904),(1403,11806488217657465503775),(1404,140204712845519),(1405,316951037953259041289128001574),(1406,38387195256942960648298537),(1410,11363716799950899028004),(1412,140202833797265),(1413,1139531116677685405),(1415,11437553318590417379366),(1418,89464348029142593159110694),(1419,127008962699471),(1421,38388006895662307465281567),(1423,96718788372538105765789725),(1425,134155922612429),(1426,2596435651003860257737006890876948),(1427,130857454665901),(1430,122060220809399),(1431,1148555905367113890),(1432,1108005919286091926),(1436,1139538264443338916),(1438,11400659830442998251558),(1439,386578382959305066761281567924922548912145),(1440,14093889002891697963059),(1442,11437373174605322436639),(1446,316950431387276289435437924384),(1447,130857387729111),(1449,123709823778973),(1450,42207248647614553676782130088520089747),(1451,101165808459909),(1453,1445689568937689110),(1454,93696104744499372399837215),(1458,316932297389270077608584019990),(1459,8302025743298712887456),(1460,968375087236645000),(1463,130857454641328),(1464,136905708437688),(1465,8302034753246812422172),(1466,115457138711705833821421599),(1467,9334921797192467628192),(1470,1121524412534521910),(1472,1144019871287582878),(1473,15101288641),(1476,139103322202327),(1478,609126650177158998776142250116),(1479,314470321470415540720478142508),(1480,127558449922184),(1482,2150098843603716459575852614696964),(1486,1148539963052490914),(1488,139103322169537),(1489,74960116002942729469534230),(1491,609124836788429574634028155030),(1492,123709488226464),(1494,1013430327111319709),(1495,139102986444973),(1496,101165808402565),(1497,314474553264218049226603929629),(1502,139105000005820),(1504,115457138711704186097508407),(1507,140204511650014),(1509,1117020804383842343),(1511,1148541614467629206),(1512,127008962699430),(1518,8560329699923728597126),(1521,14020102025498287898675),(1522,631425288912419899384035377314),(1525,38388006850631809420746781),(1527,11437553318590417379350),(1528,114852638899398225093468220),(1529,8301827554674377588872),(1530,16980574422),(1531,126035018231857714196570165),(1532,1148541614467629239),(1533,127008694124680),(1534,1139530566855147724),(1535,7563885733583007129735),(1537,1139516821281816738),(1538,1044960471164297352),(1539,1062963875161890992),(1541,115457138711705835902189630),(1542,127008023117960),(1544,7932901679850289528979),(1547,1148557008100319422),(1550,1108010317802823878),(1552,108202698242201285109932073),(1553,886400735277397602011667947561),(1554,15053020599040051101762),(1555,140202162667727),(1556,1117015317564457119),(1557,13134545706772720951337),(1558,116009349562505),(1559,7674638256169058181253),(1562,114852675792886372512571451),(1563,9408965508355497582782),(1564,9150553446643297149060),(1567,15101313184),(1568,1144037465621373086),(1569,1013411083510341768),(1571,1639378441399312433),(1572,11437841578103627202598),(1573,1148545463832150192),(1574,968374535534575763),(1575,4575283464424686755886),(1576,15503843494),(1577,140203236540631),(1578,108312969494662),(1579,1139536612759666850),(1580,122060220711091),(1581,1148555359436914878),(1582,97021019962581091720347710),(1583,1148557009711014095),(1584,1148557009576493229),(1585,136350113390724),(1586,981902929958592674),(1588,269902968788186869195566759980),(1590,16644710416),(1591,118211594346631),(1592,114852675792889672121196597),(1593,9371954918371362455710),(1594,1139547059999326365),(1595,140203236565158),(1596,1117010917370028062),(1597,124826313813702166018711574),(1599,9408947485158948569250),(1600,31133566412661804285370376),(1601,4685909879623765975069),(1604,16644784337),(1609,11437661434119002185778),(1610,106115355779234),(1611,968382784489316518),(1613,1135007168165814326),(1615,316951035850177090650483589142),(1616,1044949476517675141),(1618,127008492937366),(1619,1044960471164190852),(1621,127556637565063),(1623,38388006850631808145678353),(1624,2596403464562838815329111993745430),(1627,122060220588167),(1628,8523395679379461947524),(1630,66498484090639526938181777),(1631,1148555360443285679),(1632,8707854109071897763973),(1633,96718788372538105765634065),(1639,1148553160413692102),(1640,114852675792881974466060341),(1645,1108009218089869462),(1647,9408978992213727133853),(1648,16980549732),(1649,96718788228421267012968465),(1650,139105000005852),(1653,9408839394919600980130),(1655,9076626847213796098183),(1656,1071986468787331217),(1657,127008694296791),(1658,139102986404013),(1659,11437553330685045162015),(1660,136349979156614),(1661,936854835097075848),(1662,77078356160953570572337314),(1665,101165741252743),(1666,16711983288),(1667,139104932782264),(1668,73753035317191154129731720),(1669,101165808386183),(1673,115457138711705834291388478),(1675,118209849327751),(1676,869299194305118383),(1678,129757943177392),(1679,792320315454780923692930375697),(1680,87970997764231),(1682,1108007568822427798),(1685,140203236507859),(1687,38388006981236198748717085),(1689,127558449922193),(1690,1071984270166999255),(1692,140202833731774),(1696,1139540462862344349),(1698,1044962122244219013),(1699,1044960471835836614),(1702,127557107581101),(1704,1108003719927685270),(1705,87421241950353),(1706,17114800372),(1707,2474746160557239841457292339200020),(1711,14130777965446639697951),(1712,140202632405182),(1717,14093884498192558989367),(1719,101167351988359),(1720,2040001),(1721,1013411081765437588),(1723,1013431975707672733),(1724,101165808377992),(1725,96718788372538105295929375),(1726,1148541614467727545),(1727,139104932921559),(1729,2393557084698662332589892580884502),(1730,7932955736241568268438),(1731,32702415023542671729326757736682564768141433520132),(1734,1013430876867518649),(1739,16712122597),(1740,1139544860909068476),(1741,140202833797280),(1746,314474553190408538990576066592),(1748,16712007863),(1749,15089914069593136472110),(1750,968375087236456583),(1752,11437445230550093045801),(1755,2039991),(1756,67),(1757,16980582583),(1758,16711983287),(1762,127557309087889),(1763,96718788498638895332106272),(1769,140203236311206),(1774,711647912471830561),(1780,140203236565207),(1782,1148557009576632508),(1784,139103590686896),(1788,126035018231867610875224114),(1789,93091014645392451370721300),(1791,1144000075715223573),(1792,1148524020133937302),(1793,936857587298869397),(1796,125909182496964),(1797,9076667379610442629270),(1798,96716463925156081685487633),(1799,9408695262138332397718),(1800,869295344135094420),(1803,32702415028987521927355516847590045967915260461060),(1805,140204511649982),(1806,108202919607636518030991401),(1814,1117016417612955807),(1816,14056991010045139886135),(1818,107598678076772488547999780),(1819,9150413810862841315462),(1820,15101190303),(1825,9408956494009484419229),(1828,123705862881296),(1830,1144000075715584093),(1832,1013411083510341780),(1835,1013422629388877957),(1842,1035927981732978822),(1844,21103746035594396545697033529974014005),(1845,77077581325628386514960518),(1849,15975740591099454292000),(1851,11437373174605322559519),(1856,1139547060267884750),(1862,38387195256937462955843604),(1864,16644194441),(1872,129757942767783),(1876,316951036920110767672687640608),(1880,9335151509363181977757),(1881,549700692145365843807275499662),(1883,1387144423049437213),(1886,15237587135461690163251),(1887,1144051210187161700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c0088d710289 0x8e031808a8023 0x1eea031c6450115 0x94c04540a58ae2) (w 0x148438e81d481ff 0x314c23a8c1c828b 0xd6c32c41558e22 0x4441aa865082f7)) (q (w 0xf8c16187e882ff 0xfb46d5842d0866 0x6f468b8cf88373 0x10c4d741d59ae2) (w 0x7ee19487050b0e 0x7f60d081971155 0x52108c4251341 0x22fa116c84d034a))) (q (q (w 0x4d2118c1a5033e 0xd5409a423d81da 0x540cb88e084a7 0x22aa133c0ef01ce) (w 0x22fc47081a100d2 0x5403488a884d3 0x40c13481970336 0x64c09a8d0b0276)) (q (w 0x1c3c0fe88d8802b 0x274409c834b00be 0xbe400a8267021a 0x35ba00ac3550326) (w 0x22320fec3550326 0x126424e84a306ae 0x394400380ef01ce 0x109c1aa801503fa)))) (q (q (q (w 0x3b41aa8e50802b 0x1b0431941fd802a 0x239402284130696 0x64c09a426785f2) (w 0x54076835504d3 0x23dc0cd8210802b 0x43408183570326 0x560fe8355002a)) (q (w 0x7f6426819f11c1 0x7f43c78ddd0719 0x64c084810d0206 0x234a0fec01506aa) (w 0x207454988b70342 0x1a4012894f0f66 0xd540c980ef0262 0x7f400a8427000e))) (q (q (w 0x99c4ed884c80d3 0xd5407681310d9e 0x7f41294007800e 0x340c11642118326) (w 0x22dc10880e7045b 0x23c400388d30342 0x5421383550326 0x2a4a003c06903fa)) (q (w 0x3b40738231045a 0x9a4034801506aa 0x1e1aa81fd000e 0x65c0cf823d11a5) (w 0xd5400a81fd000e 0x3a40b840078326 0x18e45574015828e 0x31cc6cc406989fe))))) (q (q (q (q (w 0x140c48440e98b66 0x84656889a083fb 0x113a116c6f505e5 0x8445fe423184ca) (w 0x99424e84990946 0x191c0454211904a 0x7ee38381fa847b 0x315a01cc7430071)) (q (w 0x6ec30241d783ae 0x99e0d58bfe84a7 0x1b3a089c11313b5 0x1b9c15f42698022) (w 0xafe377871e84fb 0x32fa169c40f1a31 0x1e2468f42f3881e 0xc261aa85c285f7))) (q (q (w 0x22b2145c28b174d 0x1e1c0b643138dda 0xc6e23188b482db 0x245218fc0110909) (w 0x193463443278b56 0x24e1598092866b 0xea070c0e103d9 0x1edc1bc403b8f0e)) (q (w 0x6630d801883db 0x2d520a4c1ad0291 0x36e400042b38842 0x57e1d6815e8003) (w 0xd3e194890512f1 0xdd4045435185f2 0x22a1b3c72906af 0xb7404542db85b6)))) (q (q (q (w 0x7ce0f9808a85bb 0x22a0f8c1f10115 0x18bc04543698c76 0xd861b0808a86eb) (w 0x22a1acc3590115 0xb4404542e785ce 0x916122808a85a3 0x22a038c0710115)) (q (w 0x1b4045407780ee 0x7de0fb808a80db 0x22a1afc35f0115 0x924045438d94fa) (w 0x87610e808a8493 0x22a10fc21f0115 0x88c0454225844a 0x7d60fa808a8447))) (q (q (w 0x22a125c24b0115 0x93c04542218442 0x936126808a849f 0x22a12ac2550115) (w 0x8d4115408b84a2 0x8be11a822e8457 0x80a103c235040d 0x8d41754203846a)) (q (w 0x8d611a837684a3 0xce2175c6fd0b1d 0x100c0a443398dce 0x17d414682028293) (w 0x123a1bbc6f10f52 0xebe11e839380ee 0x333a1dac23108a2 0xab411543c18e22)))))) (q (q (q (q (q (w 0xed613283b4878b 0xddc1d183df101d 0x8441b1836f1086 0x10c42284550462) (w 0xed44d08d711042 0x268432189a10e52 0x145407084da8423 0xdda1dac2ef0463)) (q (w 0x1c2439043778c6e 0xb9c0e08bf287b3 0xd7c40440818102 0x88410841c18e36) (w 0x2624568897a87bf 0x35c44c043e39ae2 0xb7412b44058086 0xb74168826c881f))) (q (q (w 0x125c48f8aca8843 0x8844904423893e 0x44409b8cf908ee 0x1242212c35f00ee) (w 0xc2a227c077047a 0x10405b430b8b36 0x43410840418176 0x842228cd790272)) (q (w 0x84222ac45111ca 0x394108447f8046 0x277c5d88a85090b 0x123e088835b037a) (w 0x4e409a8dad0909 0x12565d884858222 0x40608381010421 0x8ba1dbc35b076d)))) (q (q (q (w 0xc0408b8a790836 0x1dc03282110e3a 0x106e088813700de 0xc0a044c08902b5) (w 0xd5c519414d829a 0xc0e65b822e82b7 0x270224cc9111375 0x186c1da406b80d6)) (q (w 0x296c1b1835712ce 0x26f42eb806b0746 0x27046b8897d0086 0xcc42938c2080d7) (w 0x84c38189f3155a 0x27040358498876b 0x1ae4e0870901fa 0xbbc28a83b50fe1))) (q (q (w 0x1e4207ec61b0bae 0xed66f684f70cda 0x19e435d8c49186d 0x27cc5568e1d1842) (w 0x184a24ec2130e0a 0x2d223cc479044a 0x73416d808709fa 0x56e0ad89c085b7)) (q (w 0x127e4be8d711381 0x8aa1aec35d0465 0x19c4351422b854a 0x2fe05f8202854b) (w 0x70412a82ff0841 0x338c45b44a386be 0x234c55181bb07de 0x12b624f806b138a))))) (q (q (q (q (w 0x12d622f863915e9 0x4cc09c823501dd 0x26f430d8366896f 0xd9e30c89c10086) (w 0x27dc2b386e517e1 0x10b401d88131546 0x1ac4e2818707d2 0x134e0c9849f084e)) (q (w 0xe8c1d480ed11a5 0x4e438689ab09a6 0x1bc424f8725026e 0xd9c4dd81d312ce) (w 0x59a269c9c10c32 0x64c3f9813301a6 0x84c6d884b90ffe 0x1bf4269835706de))) (q (q (w 0x259c1f48043137a 0x18641b389bb03a6 0x1ac4e281871382 0x2c12269c49f084e) (w 0x1ffc64f87f30472 0xdbc6d883a30dce 0x37e211cc3e906ae 0x2fbc0b687ff0bfa)) (q (w 0x127c37e82ef0dce 0x5b603589c50e5a 0x163226dc0ef0ca5 0xcc15e8ea90962) (w 0xa8c109891b0586 0x64c0fc83951962 0x1bf409d8323101a 0x23c2019c6d107d2)))) (q (q (q (w 0x84446981070bd2 0x136c01980c501da 0x1b4438689ab02da 0x134c07982390e4a) (w 0x27144df8991030e 0x26f424f842700d6 0x74c4b386f10086 0x270430c83671376)) (q (w 0x270c56889008067 0xce4e08033018b 0x2702062c0c51381 0x41e4e086431b52) (w 0x3b40c9884111a5 0x1ac4e281370272 0xdbc0838967093e 0x5b606286e51382))) (q (q (w 0x159c0c9831111a5 0x27dc4088bf1085a 0x3cc19587ff13e6 0xfa4213818702da) (w 0x84c24f806b138a 0x10c4de810712ce 0x1b944e0836f02b6 0x2d6c256416d818a)) (q (w 0x3b409b813b01e6 0x109c062818711a6 0x127c03589c507d2 0x26f408389670426) (w 0x27041b7815b0086 0x74c1d4816c83a7 0x13320b6c49f018a 0x204463881dd0962))))))) (q (q (q (q (q (q (w 0x27cc44c88a50e5e 0x6411b8afb0ffa 0xe8c37382ef1b62 0x84c0c0867d02da) (w 0x56c083896707d2 0xcc06281870e5a 0x127c21389bf1322 0x270402189bd0dfa)) (q (w 0xc72019c06b138a 0x22a062c0ef03ee 0x2332083c20b03be 0x194019416d88d2) (w 0x17c40e789468303 0x13144c8870d0912 0x1dc03988b70592 0x213438e89bd0a22))) (q (q (w 0x27140c0803300de 0x74e4e0849f00d6 0x8e61a482ad045d 0xc044e08363022e) (w 0x1c740e989670e36 0x1dc037884d098a 0x25ba08bc1810066 0x234c551836f01da)) (q (w 0x207c2a181cf11e2 0x213445b89670592 0x194039806f1b7a 0x127c03589c51322) (w 0x10c4de89ab0066 0x6064dd81171382 0x45c0c089011385 0x73e08b89008303)))) (q (q (q (w 0x40c18082390695 0x10c032806f109a 0x270401983630e1e 0x149c63d87d483a7) (w 0x186c64082410a46 0x1cc45b42398426 0x10c4de82390592 0x61c0e989671382)) (q (w 0x27140c081cf1386 0x15c24f842700d6 0x56c08b89ab0066 0x95c73280fe8067) (w 0xd2c1e7825480d7 0x874136415b868a 0x25e454b82ff068a 0x40c1808e008303))) (q (q (w 0x92c3628210830f 0x3fa0e7c02300da 0x88401181d382b6 0x90603183d88473) (w 0x301a116c5db0459 0x3dc569424b89a2 0x1c4c3b042a385ca 0x16a439c83b4855b)) (q (w 0x265c0a78cfc863b 0x1c4c2d3856d1616 0x169c2878b2c829f 0x8f43418478868b) (w 0x9b40f8825686cf 0x8ba10fc21f008a 0x1b5c179877b0d06 0x102c0bd81111c02))))) (q (q (q (q (w 0xf6c16942f38e26 0x10ec0d9875c85a7 0x75a1dac3c90886 0xb5431186670d0e) (w 0x3c00982108793 0x15bc2b480098012 0x167457c8a25001f 0xc7e184831e8027)) (q (w 0x1a4c33782510d45 0xf6667a8b9c879f 0xda433582dd0d4d 0xda40fc85f287b7) (w 0x224c554821088f3 0x3494092806a893f 0x3154230857b068a 0x1dc23b8a731722))) (q (q (w 0x1c4c2ce823d089e 0x4960df873709fe 0x2f921a2c6231261 0x1a0c6258477964e) (w 0x87e10f824e895b 0xa92127c4f10011 0xeb418942a589f6 0x13165d480088963)) (q (w 0x2ea45d680a50011 0x1b410840a58392 0x95a268c023099b 0xf7a143c287051a) (w 0x13420adc15b03e6 0x39c1c141f38602 0x47426b41038206 0x95a08ec38d0442)))) (q (q (q (w 0xeec168821f099a 0x1b141b480ed103a 0xe360fc8a2d0b56 0x44a1c7c583071d) (w 0xd7c5b441138a22 0x33f462f800e8777 0x1336336800887bf 0x22269c5710011)) (q (w 0x16741ef44db8142 0x56c12b43df8e26 0x6f4578415b8302 0x53c16380088a17) (w 0x53e389873915f2 0x121c08587490011 0x169c2b683d8858f 0x2be41eb8cdf0012))) (q (q (w 0xf6657c800e87af 0xf6427f81250ba5 0x496132859d144a 0xd7c1eccb5708a1) (w 0x103a28ac1bf00ee 0xc7c5fc41f183e2 0xc7e132859d0e26 0x15c42b582f50011)) (q (w 0xbd62ce8a2504ca 0x28b4188c1bf0621 0x14c035440f80ee 0x169c004405381fe) (w 0x19ac11382568a57 0x169c2878ceb03ea 0xb944cc87450012 0x56a0fac713047a)))))) (q (q (q (q (q (w 0x1c5403b81870222 0xdcc3d1415b86b2 0x8f403b80f70392 0xe4c231814481ef) (w 0x89423a837500ee 0x2b240a2422797a2 0xd9c1ba807703b2 0x1b6423a86830952)) (q (w 0x13ec004435998a6 0xc74048800886cf 0x11a424e409195f2 0x1c4c29985310daa) (w 0x383c158822e8727 0x1b74158c5bf0f06 0x12a60dd8cbc893b 0xf362d583cd0d09))) (q (q (w 0x28145e786d50561 0xb62158c59d0e26 0x127429842d98216 0x12760888713165a) (w 0x249a296cbb108a9 0xc7429545318222 0x14ae3898c1715f2 0x386c257862d08ed)) (q (w 0xe1a23bc4ff0d06 0x29241e2456981a6 0x1cdc24f43c598ee 0x24434586408adf) (w 0x316a2b8c71312c2 0x19a4004873f0b4e 0x1a0c58b83c50906 0x120e1d18ada878b)))) (q (q (q (w 0x134a26ac50309a9 0x19ac45744d38ad6 0x8de1d182368ad7 0x1a0c41d83450011) (w 0x160e6608202868b 0x102c17987cf18dd 0x16160dd898c85e7 0x6ac4c684db0171)) (q (w 0x136c279800889b7 0x1c458582e7131a 0x5ac463800885cf 0x27c3d681890b5e) (w 0x46c1df83d30832 0x27e1328b0b0356 0x28404185af1d65 0x9940d5811b09e6))) (q (q (w 0x12a403089588107 0x1f02030c08509fa 0x22050cb8f131e 0x2c2c041809f00c2) (w 0x15d4004406184ca 0x186585808300c2 0x20e38d81111c15 0x1c9204fc2f102dd)) (q (w 0x1c6c03186ef06c2 0x296401e411b884a 0x1c041f48037085a 0x5ae0318d7e807b) (w 0x1dc445282970785 0xfa42c4867f0ede 0x58422e416f8e02 0xbbc5c783e5042e))))) (q (q (q (q (w 0x22e417388f682c3 0x6260c981a7033e 0x143c0b9854d0a5d 0x329c6028c890056) (w 0x11d41138c0d075e 0xae03b823d0e2e 0x1e9c58781070619 0x1dc445282bb100e)) (q (w 0x58413885810ede 0xe7c01589d3171e 0x276412c809f072a 0x8f41f482ef133e) (w 0x1bb40c4851b00ee 0x15542ab855b02d6 0xac0a789e48057 0x9940b5842712e2))) (q (q (w 0x1d426d88b88057 0x2c2c64482bb0582 0x16f408d802a80eb 0x5861eb814e8057) (w 0x2c3a0b9c2650eae 0x201c42a85eb020e 0x229444f82bb0bae 0x1dbc3b886210cca)) (q (w 0x36ac5c7886f10ea 0x16e412c809f073e 0x155c376851b0a32 0x267c4ec86190ab6) (w 0x96204fc07707d2 0x187a01ec6ed007a 0x27646d5886f013e 0x10c204fc521007a)))) (q (q (q (w 0x162c40888f700ea 0x187c1f280d713e6 0x27c0b787e110da 0x53c17789e507d2) (w 0x156c2ab874712e2 0x5cc0c4899f13b2 0x46c13284270056 0x1d430c8d7e80eb)) (q (w 0xa6c327402b8056 0x27e2af88d880eb 0x169c266402b8056 0x99457c8a03057e) (w 0xae0b5802a820f 0x924122869316dd 0x1c6c6c28349043a 0xac2ae89e28237))) (q (q (w 0x9b417f8348829f 0x1ca20b7c2650826 0x53c031855d0c6a 0x1f7c615402b8056) (w 0x2654441406383ce 0x160a0a7c457097a 0x31ec3c0408d811a 0x5ce4b880f305de)) (q (w 0x18a006c00d1395 0x9940b0418988ae 0x117c046864882c3 0x25541408210811b) (w 0x86c0b98a4a8357 0x272c231822c82e7 0x2a2c52581730152 0x5ce01b858b072a)))))))) (q (q (q (q (q (q (q (w 0x32245258c2d1819 0x5cc47b8b0b0216 0x146c38e816113ca 0x278c01584270aaa) (w 0x274c2af88d90aba 0x2b8a0b9c5bd04ca 0x10fc2a5422d8376 0x20b44b880a90e36)) (q (w 0x1f0445c8db1098e 0x229415e82c9100e 0xe5c5c788471296 0xdc1f78395073e) (w 0x267c4ec85b702ee 0xee2122c26513ca 0x180c467886905da 0x1dc43da83dd0416))) (q (q (w 0x9262eb861b0dfa 0x30944058a410371 0x156c2ab867b171e 0x63452882108373) (w 0x248c0dc82490afe 0x18445c81a70592 0x2344e5841f12e2 0x322400482810cda)) (q (w 0x2c2c0d4810b090e 0x5844f2824511ee 0xac21385550a36 0x15744f1899f13b2) (w 0x157c46c855b0aae 0x1252030c5bd02e6 0x2b444ea408d86c6 0x5ce03080430aba)))) (q (q (q (w 0x2baa046c1110119 0x84c1d081a50f12 0x2df446a89cf05de 0x41c6bf8a710c6e) (w 0x248c734418d8dde 0x23e416480371296 0x2340dd81a91176 0x36e43c48afd12e6)) (q (w 0x18a45ae88f8811b 0x326c50382130e0a 0x296c6aa83630d8e 0x27c44e6808d13ce) (w 0x2362ad855715a2 0x6345388afd0665 0xdc437781071c9a 0x15740308173011a))) (q (q (w 0x2712015c5550056 0x23b41b340618932 0x153a046c9a916a6 0x45a0b9c6e70746) (w 0x3174216418d8056 0x6342aa808c8373 0x1a4c16b82a4831b 0x1f4c1e7873d04da)) (q (w 0x19b427d80bd0eb6 0x1bbc02189a90012 0x9161328b89020e 0x2a8c37e83ef0371) (w 0x175446b857f0326 0x159c3c3872d0b96 0x24487888709f6 0x15544d488ed048a))))) (q (q (q (q (w 0x92608b8043084e 0x96675b83e91469 0x2d7436a883511f5 0x1fc433989f30eb6) (w 0x84c20f8eb7139e 0x363400489750e0a 0x1bbc6838b891b76 0x37fc4eb8567121e)) (q (w 0x1c34021824911ba 0x11942aa81170df6 0x52a08bc02b031a 0x52e2878cdb0d96) (w 0x42c2e68b6706ce 0x9260df859f1136 0x254c2e784fb0615 0x2ac12e838684e3))) (q (q (w 0x263402080b7025a 0x15a40b940ab810a 0x1e1c21382bb05c6 0x1040558e3682e7) (w 0x23dc213808502e6 0x2d3c4e5408593c6 0x19e43f9885f13a6 0x1dc440986b30dfa)) (q (w 0x66c67182c90372 0x1e1c05480851172 0x1427d872d07de 0x166c2ce830b13ca) (w 0xe8c12488f70afe 0x173c0df827113c6 0xd7c2424005837e 0x2161af81111762)))) (q (q (q (w 0x22055cb8107a9 0x5ce5598b891352 0x320dcc56713c5 0xf3c52281df03ce) (w 0x3645c84270592 0x25c435182bb0ea5 0x46e376811b0d26 0x18343a981c112e1)) (q (w 0xdd4353869d0576 0x19b43dc8a770236 0x4445d1411b8dda 0x37c00641c181e6) (w 0x1f4c05581c10236 0x23dc33680bd07de 0xc2c0c981c70b8e 0x5cc138859b0b3e))) (q (q (w 0x1d9c46c83a1084e 0x27040c68555001b 0x23640dc802b022e 0x2792055c117031a) (w 0x45c4e080ab0df6 0x2622015c5550056 0x852055c97d0aba 0x9945d781ad0806)) (q (w 0x10445538018822f 0x52408b411b8dd6 0x45e1328baf0796 0x2ebc48187dd19d5) (w 0x137c19f414984ca 0x6b603680a8831b 0x27a10ac2a3013d 0x261c2aa8a6d0796)))))) (q (q (q (q (q (w 0x14cc2a6888c813f 0x67445c42499aa2 0x3cc0548d83105a 0x33e40b8813d0492) (w 0x274c38b8a8b1092 0x162c17784110e02 0x279447b897107f6 0x52408b83b70cba)) (q (w 0xf2c4818d41037a 0x27c4e5855f11b2 0x261c2aa89e3042a 0x157413289c10056) (w 0x2e840dc409f9382 0x45e04f802b130e 0x27c08b80a511b1 0x119404fc02b130e))) (q (q (w 0x257c08d897e822f 0x35fc4c58a710c6e 0x45c05586ef020e 0x27c2028d710aaa) (w 0x159c04c40ab8056 0x35c42aa88cb048a 0x27c055808d08ca 0x13a2015c5550056)) (q (w 0x1da40a184ab167e 0x28241fe816302ca 0x223c3578bb30f86 0x1cb437e858b1132) (w 0x2361d68785133a 0x2661d186e71b49 0x358204fcb310011 0x20c429740ab8b5a)))) (q (q (q (w 0x31d436586d50496 0x199c16a8a6d177a 0x2232083c2650796 0x2208bca110296) (w 0x27ba08dca1119b6 0x994136414984ca 0x6761328b2e82e3 0x2a5a0dcc2650c49)) (q (w 0x994601421584ca 0x92e1328640848b 0x105a136c26505bd 0x99463f429784ca) (w 0xa8e1328c948537 0x3192152c26516ed 0x99465c42bf84ca 0xb5e13284008583))) (q (q (w 0x37204ac2650129 0x99427540dd84ca 0x70e13281c285bf 0x4620c5c2650315) (w 0x994616411984ca 0xb5613282d485cf 0x2e72153c265054d 0x9945c642f184ca)) (q (w 0xc36132843e85ff 0xdaa184c2650611 0x99449d433384ca 0xd861328558867f) (w 0x5fa1b5c26514e5 0x9941c6417f84ca 0x56e132815a86e3 0x7d218ec2650639))))) (q (q (q (q (w 0x9941d841f584ca 0xe3613283de870f 0x10821d7c2650945 0x99410f43b184ca) (w 0xede13284ac843f 0xf22156c2650559 0x9940c043b984ca 0x24613280908303)) (q (w 0x11da1dfc2650a55 0x9942b843c384ca 0x2dc2708cf084cb 0xb5c14782910082) (w 0x72c13684410812 0x7470b40418a0a 0x186c2eb86fd171e 0xb8c05a401d9856))) (q (q (w 0x1cec2a48762816f 0x162c13188f68397 0x2ec410842638afe 0x26e08581b30136) (w 0x108a0d9c2ef06a5 0x1b5424e426d8b5a 0xa462d8841d140e 0x934122802d0125)) (q (w 0x189c19984430262 0xb617281c500e2 0x93412280290161 0x189c19984430152) (w 0xb940e28071005a 0x1ec03c8b948053 0x35406d82a0805b 0x201c3d3816705de)))) (q (q (q (w 0x1ff40cb88990432 0xe841f4856317e2 0x24e373870505de 0xd7c1dd82db0301) (w 0x3a0400640b18222 0x1f9c14a8232801b 0x50409b879b01e2 0x58c07980f901ea)) (q (w 0x1e43e287a5082a 0x1fc43fc807b00fa 0x1f6177830f1442 0x10ec10480030d7d) (w 0x22e403e839503ae 0xa41da80df0dda 0x25c41fd8bb313c6 0x9544ec899f0056))) (q (q (w 0x8f4172825703be 0x274c37e88d90332 0x103447b89e50b16 0xa0c145402980ee) (w 0xa4088871b043a 0x8f4172825504ae 0x1b1c630402980ee 0x10ec448814906ba)) (q (w 0x253203ec713055a 0x1f416982330006 0x95401481f502b6 0x284c11e82e500ee) (w 0x64447b4029930e 0x36c451183fb01e6 0x33944f98549158e 0xad4189873b0fe2))))))) (q (q (q (q (q (q (w 0x1d141ca8c89056e 0x75c353869f0fea 0x272c31c82d50cce 0x261c46c80df1d1a) (w 0x25c44e989e50dfa 0xc4a03ec9c10052 0xeb44ce88990f4e 0x23644b8807d13c6)) (q (w 0x5ea03ec9e51382 0x75c3fa84351d42 0xa9431c82d50cce 0x4fc00e40d586b6) (w 0x59413f81430282 0x21643d28e3502c6 0x1fdc3fc8459155a 0x37c18380630fe2))) (q (q (w 0xc3a00ec1e70dda 0x1f3c176853502da 0x44412e84070106 0x11c463940838e36) (w 0xa2c1178baf196e 0x1c6c088820b0106 0x3a2041c09506b6 0x2ac423784350d92)) (q (w 0x44464b817b0696 0x33ba06dc35b0e36 0x224419e822f01e2 0x36c041839506c2) (w 0x272c0f3861b0bae 0x1bf4152809501aa 0xd6c38d89d313ca 0x1f437688d901be)))) (q (q (q (w 0x20e4c389c10052 0x1d5404d80c907f1 0x20c4f1808d11ee 0x130c45c81a301be) (w 0x279403e811106b6 0x23644ec899f0056 0x1f64e0898713a6 0x80a041c2ad03ad)) (q (w 0xb8432484b5004a 0x3cc0558749111a 0x27cc6d88a2307ba 0x20c4f184b10fe2) (w 0x37c20f89cb0c72 0x1f417989710e0a 0x270446c89870052 0x148401e402593a6))) (q (q (w 0x279446c81a50742 0x1a82014c4270eae 0x5bc349867105ba 0x1dc1af83af043a) (w 0x1c6c243810b047a 0x192403780be807b 0x313a03ec639096a 0x2c7c219837f17e2)) (q (w 0x226414e8e3502c6 0x2ab442c87a51026 0x1fdc3fc87f30f4e 0x79c30d8dfb0fe2) (w 0x37c376807d1396 0x322444684a7007a 0xa44b8871b1662 0xdc47b810b090e))))) (q (q (q (q (w 0xac4f287570dfa 0x6941d0842713a6 0x1e4165402991b2 0x1ec43f187ef0f2a) (w 0x4fc10c842904ea 0xe840ba83e70282 0xf617783e50e0a 0x45427b8ca11341)) (q (w 0x1c4c2d88537058e 0x59203cc077047a 0x1e944098163007a 0x1fc43fc87f313e6) (w 0x267c01580df1d6e 0x23640d283a113b2 0xabc058888c807b 0x4441d7826d0e92))) (q (q (w 0x1e447b803d12e2 0x109c4e9823d00ee 0xf64e080250052 0xb1c08a82e70969) (w 0x2d7447b85b1140e 0x107c3f889cb13e6 0x84c38280df1d6e 0x94203cc71311b2)) (q (w 0x25843a280730512 0x2c52041c4b50c92 0x21c41078799057a 0x9fc3328141027e) (w 0x1e9471a816302ca 0x1fe422d87db10b2 0x186c6fd80630fee 0xe0404189cb03ce)))) (q (q (q (w 0x267c3a387390cda 0x129c1d0842713b2 0x1fa031c6ed01be 0x25dc3f381650f5e) (w 0xf841f587a51556 0x179c17e88971026 0x18c4f1878b02be 0x223425380df0dda)) (q (w 0x9b43a488f71912 0x1e44b881110522 0x6940148713007a 0xac4e980250742) (w 0x964e088d913b2 0x95c12a822517b9 0x18b450982e500ee 0x32241738c0c8053))) (q (q (w 0x1c5c0858b311496 0x13c2a5403d8e3a 0xcb4197820b01e6 0x272c0d987f113e6) (w 0x2ecc4f183b901be 0x25c4177870107f6 0x23dc38b862d11b2 0x11d44f28263007a)) (q (w 0x944c380291382 0x4442bb821a8053 0xa2027c4750e2e 0x23644f2804f1906) (w 0x9401e88f71382 0x1b6464481d88053 0x18e1e08dd30722 0x9431684750052)))))) (q (q (q (q (q (w 0xd6c26188b8804b 0x744b881950222 0xc141d689cb083e 0x23dc44680f713c6) (w 0x18545c18ba11752 0x27644cf802b0392 0x274c46c802501be 0x2844006401d93ca)) (q (w 0x3601288d90382 0x1dc5c8845702bd 0x2364376802b047a 0x344f18787004a) (w 0x46c18289ca8053 0x1e9c38d80291bf6 0x2fc4049889912e2 0xe840e0800d13c6))) (q (q (w 0x14844f2801d130e 0x37c4ec899f0056 0x274c01286ed11b2 0xf7436e82b0801b) (w 0x25c45228111165a 0x64c164841f03ce 0x22e44c389cb0746 0x11cc2b789e31b36)) (q (w 0x4c2ce8b09024a 0x37c27f89d3001a 0x2682006c8d9004a 0x3438e88851142) (w 0x1342006c02509fe 0x4e09c813501ca 0x41405484d10a15 0x284c00681bd0026)))) (q (q (q (w 0x22414d4013930e 0x4b408989a0803b 0xfcc12d402580ca 0x2bb400c829904e6) (w 0x1bb44e5893d0c36 0x5744ec89e3020e 0x344c3848f12e2 0x1f44e540298026)) (q (w 0x3941b58e8d1872 0x23dc085828101a6 0x27944e080291636 0x123c4b8821305de) (w 0x261c0de89d30026 0x186c2ee4079801a 0x30a42f789cb03ce 0x304405386c90db6))) (q (q (w 0x4cc4d08057028e 0xa0403c8d5312aa 0x2c6c47b810b090e 0x6f44e089e50052) (w 0x123c4b8821305de 0x274c009800d130e 0x107c25a89ca8053 0x25c406981d5025a)) (q (w 0x5c203cc00d091e 0xa8c5b782e10d16 0x2684288814d0912 0x223403c89550266) (w 0x274c13687490502 0x261c38981bd0026 0x7203cc00d0052 0x18a44e5831b0b4e))))) (q (q (q (q (w 0x2a45118cf900de 0x1e40798105021e 0x1c140148713070e 0x4c0de848f12e2) (w 0x764e9800d130e 0x3941b584b31871 0x6a408588a70502 0x199c7584029801a)) (q (w 0x329c64486f500f3 0x394075836b089e 0x113a03fc077047a 0x1e52041c4ed08de) (w 0x2492044c0f901ea 0x31ec2e0881109ce 0x162c1f4819f13fa 0x272c6708078811b))) (q (q (w 0x282441b86b080f3 0x132c22d87f10ff2 0x3e4044825f00f2 0x27644cf853d011a) (w 0xe542c583e905de 0x278c01b8397073e 0x1d7a046c6ed070a 0x144429986c10d96)) (q (w 0x124c52884611342 0x234644888d0b66 0x25c4015822d1172 0xdc1ca807f0eae) (w 0xe144f1808318ea 0x34212802911ee 0x2794213823d00ee 0x1ccc492407f9382)))) (q (q (q (w 0x204445288b909ce 0x31ec1bd882d0b82 0x1fc07980a913fa 0xe5c4f187e318ea) (w 0xe1406b8395073e 0x1d5c1f4858b006e 0x27644cf802b13ca 0x25c438282ef02ba)) (q (w 0x109401488f7033e 0x109c11e8077001a 0x1d4203fc0831382 0x204c04489f704f6) (w 0x371c592801f042e 0x1b9c5a684b911fa 0x5844f1878b0746 0x23dc0cf807f07ce))) (q (q (w 0x25c417787050052 0xac11e8077084a 0x270400689d9133e 0x2d5c1b5401f884e) (w 0x140c0dd8d790922 0x272c45c863900e6 0x2194408802105f6 0x27cc3f988550fb6)) (q (w 0x8d457487ff1006 0x3419482ef0426 0x216c6154029884e 0x31bc246850708ae) (w 0x34c0728cf906d6 0x1f401289cb0266 0x322444684850dda 0x6a42438b310502))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c088800d0056 0x7c4f2802912e2 0x964e989c1003a 0x94c42e89191171) (w 0x115c4e584671856 0x11bc248848d0c72 0x1fe006849709da 0x212c399857d0141)) (q (w 0x204440c867b1412 0x1bf41648ce31296 0x2361f7858b033e 0x1cc186807f0a95) (w 0xe7c1cb808d1172 0x9447b803707de 0xa44b881110e36 0x267c01589e50eae))) (q (q (w 0x109c4e0800d13b2 0x9600e89d3003e 0x14dc1488cf9114d 0x109c00681a90216) (w 0x944e9801d003e 0x1c141098ad48053 0x22e415d8584806f 0x29344098a7b0866)) (q (w 0xe8c3c584b51396 0x784272833480ff 0x212c2e0838f19a2 0x4f44fb8a4d122e) (w 0x313440988190afe 0x268467c8aab0bf2 0x1cc03780651172 0x267c01584a700fe)))) (q (q (q (w 0x67c1d1878b001a 0x9b43a4888c80ff 0x25c403f81110127 0xa447b819f006e) (w 0x940b089e30f16 0x270400e8427003e 0x59a00ec9d3001a 0x9c44f183a3035e)) (q (w 0x33e4376847d0c2e 0x6fc015813301a6 0x15cc138401f801a 0x204054801e804b) (w 0x2640cd88b900e2 0x4c04289710056 0x340df802513c6 0x167c6bb81168027))) (q (q (w 0x261a00fc1bf0216 0x96006801d014a 0x23dc17a801313c9 0x4e006801d003e) (w 0x444054823516ad 0x4c00286171422 0x740df8025084e 0x162c3de4005801a)) (q (w 0x54c34a8d348027 0x351c644856d1a82 0x11d41e589030772 0x324c2a5401d8c5a) (w 0x82c4528c51100e 0x11d438b8b1b13ea 0x351a00fc3fb0e02 0x18b424b890709da))))) (q (q (q (q (w 0x4c27188a0804b 0x942a580f30152 0x744c38757033e 0xbbc1fd801f13c6) (w 0xac4f2804f12e2 0x23dc23a8717001a 0x364e08005007a 0x4e316847500c5)) (q (w 0x33cc44280671341 0x11d43168013001a 0x2fc2002c0050e3a 0x1c041d182371132) (w 0xe84095400d87d2 0x7e0cf8036803b 0x1444173845f1a11 0xa650382c70db2))) (q (q (w 0xde43087310a19 0x219431b802112fd 0x35fc3f988550fb6 0xcb44c487ff1006) (w 0xbbc10983fb1636 0x13e02189810dfa 0x1502031c24713a9 0xbbc1f3878b033e)) (q (w 0x25ac4ea88f5138e 0x1c63148b5c80cf 0x1c1410988f9139a 0x219c2c08a4680ff) (w 0x14343f380ad015e 0x10dc1ce82cd047e 0x79c30d8019127a 0x24253807d12fe)))) (q (q (q (w 0x22244748487099e 0xbbc027821308ba 0x10c4c084651b72 0x1cb43c286e71306) (w 0x14841f18d711316 0x666db8d7112be 0x124c18684630aa5 0x236c03985031b8a)) (q (w 0xbec00e89cd1176 0x1f6c43288110042 0x200c4f987f310aa 0x279c1098b0f0ffe) (w 0xdc241401d93aa 0x273c33081e7149a 0x133c004807d1512 0x275c00f88fb090e))) (q (q (w 0x1b9c1d1878b001a 0x2b4402182ef003a 0x7623280190c86 0x25a442981e71185) (w 0x2453d807d1162 0x121c267881b0f4e 0xe8c3a788e71132 0x1e2439683850dce)) (q (w 0x6400e897512e6 0x2b4402184651b6e 0x23a41fd8aec8033 0xd8c41a861b12be) (w 0x296c23286c712fe 0x262c4be8ae113e2 0x35c438680431302 0x1b9c3c3800c803b)))))) (q (q (q (q (q (w 0x20d45ae88fa801b 0x27c436389cf0c52 0x2714109870515c2 0x1c34021800d13ae) (w 0x6400e8ad1121e 0xfbc175402188ca 0x227c473827d10ae 0x20d40f3861b0bae)) (q (w 0x25a419c8a4d094e 0x1cb43c3818f0d8e 0x25d44b58ae113e2 0x11946db802112ce) (w 0x64487801d0746 0x2b446dc870d0086 0x36400040198c86 0x2bb407086611446))) (q (q (w 0x18a420f82ef02f2 0x1c1430d85d70822 0x260c4bf895f11d2 0x602183e31302) (w 0x23cc30d85d70461 0x1fc1d1878b003e 0x53c004401d85de 0x1cc28185a70926)) (q (w 0x29ec1ee88b10efa 0x29340cf8813085a 0x239c1d1878b0c36 0x19c00e897312d2) (w 0x84c3828070803b 0x26f403088f112ce 0x281c000801d1afa 0xd8c36186c7184e)))) (q (q (q (w 0x296c6aa891108ca 0x2b4432180190ece 0x14021870d1ae2 0x6da000c5210056) (w 0x6613380059c5a 0x1df200ec00117e9 0x2234045873f066e 0x3534250828d050e)) (q (w 0x8f416e83db1a3a 0x7e178871509fe 0x88c1a581f303a5 0x861af871906ea) (w 0x2702015c0010675 0xde4c3802b01ee 0x13e373856702bd 0x13fc22781b506e5))) (q (q (w 0xac4e0823d00ee 0x23640df837280c3 0x18447b83e703da 0x13fc03b823d089e) (w 0x44da8971006e 0x279201bc02b1382 0x236400089b50bd2 0x261c62188f70a2a)) (q (w 0x1dc01b835f01ee 0x39aa030c02b1382 0x1c540c0823905ba 0xd7c000802100c2) (w 0x13fc227823d006e 0x1202010c02b1382 0x88c1a089e51a72 0x43401880ff0bd2))))) (q (q (q (q (w 0x3dc4c38021113a 0x2e4422788d911ee 0x1dc11e85151886 0x26d401b835f09fe) (w 0x8601589c10002 0xde51b88ff1171 0x1061ad82e90081 0x384402480c70a59)) (q (w 0x126084835b0812 0x80a030c1a10ac5 0x272c31c864905c2 0x1fe441b851f0bc2) (w 0x37c258838b1aae 0x29a425f85550a12 0x1844c3826b1c5a 0x2a0c01089d905de))) (q (q (w 0xeb437388b9136a 0x2fd44f1872d11b2 0x401589c1036a 0x179c409406193ca) (w 0xb240d087870866 0x30fc2d18049130e 0x278c1d6806112e2 0x8400081b517ea)) (q (w 0x22e44f2802b1382 0x32bc4f1404991b2 0x26d41358bf5130e 0x261c0e4804680c3) (w 0x18400e89e3195e 0x2704010804911ee 0x44da89e50056 0x6fc61f401d9172)))) (q (q (q (w 0x38b2023c02b1382 0x7427f80470fd6 0x23aa023c02b1382 0x1264428c510456) (w 0x14a43b985ff13a6 0x201c5fb883f114a 0x280428487ff100a 0x16d44b880fb07f6)) (q (w 0x32bc4c38b830386 0x11c47b859300c2 0x7445989e30e5a 0xac4e080211172) (w 0x44da8a8313ca 0x33ec2608e2c803b 0x1cc280826b0fae 0x261c12c8246808f))) (q (q (w 0x278c4f28021008e 0xac4e0801d17ea 0x7b2030c9710002 0x25c403088f707f6) (w 0x236400089b513ca 0x115c31c8d3280c3 0x2b740f3804f1396 0x1e1c39686e70aaa)) (q (w 0x23dc084813301a6 0xeb4020898717d6 0x23644f28bf513c6 0x18400089b50042) (w 0x270400e81c700e6 0x159c56e404f8056 0x1425a89cb03ce 0x42409980d3009e))))))) (q (q (q (q (q (q (w 0x261c3c38beb11ee 0x23641d680610082 0x1cc2808021136a 0x2fd44f1872d0dce) (w 0xac4e0801d038e 0x4ea002c9e50002 0x33e2020cd0319f2 0x62c09986170032)) (q (w 0x11c02082350212 0x71c03985010042 0x1401589c1003a 0xba40c686168033) (w 0x35ac4c38c3f14d2 0xfec5008807114a 0x71c5fa89e300e6 0x1401589c1003a))) (q (q (w 0x279400c88f70b26 0x33e2020c001136a 0x227409980d3006a 0x77415d82bd185e) (w 0x206c3d389f70856 0x21ac1f788a5113e 0x70c4c383a30f0e 0x6447b804112e2)) (q (w 0x278c373872d000a 0x140403981c717ea 0x27644cf89e5003a 0x27040108001136a) (w 0xb40b240058056 0x27cc06187a50662 0x7b43f887f907e2 0x142406f85670962)))) (q (q (q (w 0x261c00d89e3075a 0x161c17780fb0f96 0x26d44ec899f12e2 0xac4e080210002) (w 0x39cc41c4019832a 0x115c2a3851f0efa 0x2e442bd850901be 0x44da8639096a)) (q (w 0x278c37388d90742 0x13fc00285cb0aaa 0x286a00dc02b1382 0x2a0433c846b0c36) (w 0xf0c3bf8b3f13a6 0xf741f58aad0f4a 0x37ec52287f10ff2 0x6c4e581e701be))) (q (q (w 0x6544da89d9133e 0x645fa87150742 0x840e489870592 0x446c87c711ee) (w 0x13fc00285cb0aaa 0x8ba00dc02b1382 0xc041a580d11a56 0x3a4409781230252)) (q (w 0x9841fb801b00ca 0x13fc17885cb04ba 0x261c16480190e2a 0x1f1c47b80210392) (w 0x1446c802b1382 0x175c30d8d868037 0x2a0403d846b027e 0x59459f816313a6))))) (q (q (q (q (w 0xfac55687a50786 0x1fc43fc83dd07c2 0x159c53f8dfb148a 0x267c0f3850901be) (w 0xe840ca89b513b2 0xb240008bf513c6 0x23dc01081c9130e 0xac4e080050f8e)) (q (w 0xd1431f401d91b2 0x744e5863908be 0x400d8a370b42 0xac4e0800509fe) (w 0x27cc51189d28037 0x12c415d87f1095e 0x25c42c3801901f6 0x23dc0108001136a))) (q (q (w 0xac4e080050f8e 0xd141ff8e088033 0x7661f85a10c72 0x61c205835b08a9) (w 0x274c30d8242805b 0xf743ca83c300b2 0x261c16484291052 0x58c03d813f005a)) (q (w 0x1f6c3d2881302ca 0xc1c3fb87f90fe6 0x744e581e714fe 0x12ec28480df0032) (w 0x28dc2aa83ad097e 0x28c461f8a6913c6 0x27644cf81950036 0x23dc0108001136a)))) (q (q (q (w 0xac4e080050f8e 0x144690401991b2 0x12ec15481fd01e2 0x28c41e38a370982) (w 0x1cc0e38acf11fe 0x1f1c27f80191172 0x6601589c1000a 0x6fc43e8e43187d)) (q (w 0x270400280190037 0x35c44c140058056 0x766b8898a8033 0x23a2010cd7112fd) (w 0x2cf40b3402b9ae2 0x22016c2ef0426 0x2c9c10a403589fa 0x10c03189d68083))) (q (q (w 0x159447a4047800a 0x5f40028043138e 0x23041b3404f8002 0x6fc2e7859716a6) (w 0x1860df8a3d09a6 0x296c1b1891112d1 0x196232800480c7 0x4033c53b02f9)) (q (w 0x2403e834680e3 0x30fc534854507fe 0x10c0008e39036a 0x1ee27f80050c86) (w 0x229429485ff0ee5 0x20144038bf7107e 0x3ec1fd8cf70ffe 0x84c03d802b0b26)))))) (q (q (q (q (q (w 0x1cb452d836312be 0x1c401983790a12 0x1014381801d00ca 0x146b8800102fa) (w 0x8346db895e803b 0x2444232802106f2 0x10146b8801d0ece 0x40be80050032)) (q (w 0x3428d802c8033 0x5f4013804706f2 0x3603280190002 0x1a9445e82bb1c19) (w 0x2424884dd00e6 0x6fc61f8545158a 0x2af44f98dff1022 0x1b341bb8e7707ce))) (q (q (w 0x1f46cb889311f6 0x273c75f84ff00f6 0x10c02380fd001a 0xe8c01386ed00ca) (w 0x14ec019801906f2 0x36002800102fa 0x2834464855510f9 0x1ec1b188e70bd2)) (q (w 0xe8c376806514b6 0x14ec019801906f2 0x34002800102fa 0x746db8974803b) (w 0x1202006c005001a 0x13a00ec48b1336 0x221c23289110f8e 0x18400c817d004e)))) (q (q (q (w 0x3400080710066 0x2af44794021800a 0x8407e851d0f8e 0x5f43768027110e) (w 0x18423289110032 0x3400080710066 0x36dc4b54021800a 0x11240c4402b8086)) (q (w 0x13fc2508363003a 0x221c015864314b6 0x1840108063004e 0x244423280710066) (w 0x10c0be8019001a 0x93a000c001000a 0x274108400589f6 0xb7c1558692801b))) (q (q (w 0x16841db8bc68033 0x27a00ec34509e2 0x1752010c10b090e 0x6fc5c48ba906ce) (w 0xd9c2e6402b8ae6 0x1bc38e8210805b 0x10c6a281448087 0x10f45a784668087)) (q (w 0xb042a58c4109ba 0x11d438b8003021e 0x10e44280428007 0x842023c47b06d9) (w 0x427a404f80be 0x41de890c80bf 0xea40d2891a80c3 0x1964f9894880c7))))) (q (q (q (q (w 0x18a037cb1b11ed 0x27cc26440638ac2 0x1ee0008a2c80e3 0xb4410f80e70421) (w 0x198c12583bd005e 0x199c59c84790cae 0xbe000836903f2 0xec44e880390399)) (q (w 0x3fc03580091956 0x1dc324805304ae 0xda40fc8083044e 0xe62db800106e2) (w 0x1ae108806d00d5 0x109c1b885790071 0x1ec01780010b6e 0xc108402f82fa))) (q (q (w 0x2c8c38e882f0042 0x18e42d585db0e2e 0x8403740398002 0x38c2010c6d105da) (w 0x1be48d8bf10b76 0x16ac32480210649 0x255410840218002 0x23447b86770352)) (q (w 0x804054822d1172 0xe541cd83a70042 0x3b42ae821313b2 0x86000806311b2) (w 0x67c45c885311ed 0x3b4010891b034e 0x2794031855d11b2 0x111401c89d312e2)))) (q (q (q (w 0x421387570b6e 0x18e000802f0d36 0x92429a874d06d5 0x1b3436c84630152) (w 0x42898649058a 0x98c25a82be80fb 0x2ba411d8b4100ae 0x20544f98a090fb2)) (q (w 0x22e417d82c91022 0xfa42ef8079045a 0x1f410080a903be 0x72c3b540798002) (w 0x12441b582bf0a22 0x16ac0398503096a 0x1fe00086390cce 0x16402d858b0f25))) (q (q (w 0x2ba411d82f71682 0x2d944f98a090fb2 0xbec1648811102a 0x23640d2807f1172) (w 0xc5c18a80a900f2 0x84c03e81df0402 0x1d5c2db803913a6 0x44f283e9084e)) (q (w 0xbc222806312e2 0xb24636849280c7 0x2a40938b6508c6 0x47a03fc63901e6) (w 0x22e41648cc315e6 0x117c0ef805700e6 0x24c3348649096a 0x23dc0cf83e700fe)))))))) (q (q (q (q (q (q (w 0x42d586390052 0x204435c879680ff 0x1e2c1f389e915be 0x84c03f40818752) (w 0x1a6c1e2878b13a6 0xbc031826512e2 0x43c29a40638002 0x118c03fc21106d6)) (q (w 0x144c16286cd0db2 0x20e00085ab0d8a 0xe44e9802100dd 0x1b942ae85b713ca) (w 0x24c23180a88043 0x431c8649064e 0x18f40b4876a80df 0x4dc2f78e910db2))) (q (q (w 0x80405484530126 0x20446c80ed00de 0x274c47b87050426 0x18e42d58de90052) (w 0x8601080010dca 0x279407683d100f1 0x99401c89d30426 0xdaa014c0010b6e)) (q (w 0x140c1ca84910572 0x162c0e68ea900e6 0x64c21385b702ee 0x16c3c9406f8002) (w 0xcb411d82f700b2 0x20545b289f30fb2 0x22e417d82c91022 0xa403788f70362)))) (q (q (q (w 0x274c22982130326 0x77c100870107d2 0x99403e89e50072 0x16dc2d580210d36) (w 0x1a6a010c0010c72 0x109c3c5875704ca 0x11144b880210002 0x864da802f00c6)) (q (w 0x40108011130d 0x33436d83cc8043 0x14ec01040298002 0x8441580668043) (w 0xde40be40218002 0xe60008322805f 0xc8202cc0010699 0x4192405b8002))) (q (q (w 0x1be000851680c7 0x3ba03cc00101cd 0x40f5407d8002 0x22e000853e810b) (w 0x16aa046c0010b51 0x417c40958002 0x26e00081fe8133 0xc6204ec0010401)) (q (w 0x41e8409f8002 0x29600086088143 0x6e2053c0010c21 0x431540ab8002) (w 0x2be0008630815b 0x198a058c0010495 0x433b40bf8002 0x31e00087408187))))) (q (q (q (q (w 0xeca064c001052d 0x437b40cd8002 0x35e000870a81ab 0x1d3206cc001088d) (w 0x43c640db8002 0x38600087b281bf 0x38a072c0010f99 0x43f240e38002)) (q (w 0x3a600087fa81cf 0x11b2075c0011001 0x43df40ef8002 0x3de00082ce81e3) (w 0x37207cc001109d 0x41c140dd8002 0x3fe000822881fb 0x135a065c0010195))) (q (q (w 0x434d41078002 0x43600083088213 0xd52089c00104d1 0x41b741178002) (w 0x3b600080ec8237 0x4208fc00103f1 0x415c40118002 0x49e0008452824b)) (q (w 0x7da02ac00100a9 0x400a41298002 0x1e0008006802b 0x5fa095c00106a1) (w 0x41be412d8002 0x4c600086c4825f 0x73a09dc00106e1 0x418e413d8002)))) (q (q (q (w 0x31600080c4827f 0xc420a0c001081d 0x408141438002 0x51600081f08207) (w 0xefa08ec0010239 0x413241498002 0x2460008090829b 0x14c20a7c001063d)) (q (w 0x3fc0b840018002 0x184155808500f2 0x3fe6f88069093e 0x14144a941538066) (w 0x5f20adc05f038e 0x424010837902a6 0x14c52b803282a7 0x1ec098806b0046))) (q (q (w 0x47c2fd8021012a 0x84019402386d2 0x15fc0f788108043 0x23dc45c85cd19c6) (w 0x6fc061822d1456 0xfa40828a1100f2 0x47e00889870f0e 0xb240c98ae31171)) (q (w 0x159c1d485431b4a 0x261c4f2811f11b2 0x13fc24f8079020a 0x17c00886e50ade) (w 0x4cc129804e823f 0x357c5ba404f81da 0x57e08d8d048263 0x1bc53280a30155)))))) (q (q (w 0x17bc0478e2d0012 0x5440a380d10db2 0x34846a98211010a 0x2540df80ed0052) (w 0x224c080815f0c72 0xcac2928d6a8053 0x226444788071412 0x23642b383a917e2)) (w 0x1b940af88f70052 0x84c1f487870262 0x6f82fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,135254360178871),(1,9371986444118106816647),(2,15101280465),(3,12281454625),(4,14631420108),(6,716152614832693380),(7,139103322218702),(8,193),(9,140204377432279),(10,8117414157133750182035),(12,628945781835020355566958993585),(13,140204377383069),(14,1148545463832322273),(15,631425591512778154370728525864),(16,15369765046),(17,125906296037416),(18,135255434059974),(19,2072663),(20,125909182177437),(21,139103322169501),(22,8302034753247484952736),(23,1753212),(25,1835104),(26,119860794867857),(27,1148554259522486288),(28,1098979476094877844),(29,38388006850631809420754975),(30,136354945753247),(32,9408911461860494532791),(33,127558852813015),(35,127008023109791),(36,1040455222873735209),(39,720662262109585553),(41,574473698805677192465142054952),(42,1126004373065261210),(44,1107989974287310998),(45,1098981675520901268),(46,402911936814960922834865905627892243546116),(47,2040023),(48,16980418747),(49,1098981675118133396),(50,8376927351593282889380696152154150),(51,1753185),(52,139104194699489),(53,574473698252265853157788139560),(54,9195003944),(55,4645228936936128333591590855958569),(56,1022574139820154865833218457622),(58,4095636594410358448172),(59,1122344),(60,1220755),(61,1515560),(62,1220741),(63,1108003719927185540),(64,2535593389368157882677043222798365),(65,1139536614236029092),(66,1466515),(68,14647012062339440762884),(69,2040053),(70,2072821),(72,1148557009711120599),(73,1148554258851397782),(74,2007269),(75,389300641935207681905832873525591345864708),(76,1499315),(77,15369347237),(78,15369281669),(79,12684927125),(80,16980091037),(82,2007164),(83,1098981675520942244),(84,136353871487108),(86,17114259615),(87,139100570394797),(88,16980091054),(91,7674624737122832187528),(94,139103322087612),(95,124806919127188),(96,316950433490380760820528521248),(97,118208171581587),(98,103366442131496),(99,9408969986663806894228),(100,140204712845471),(101,15504023735),(102,37480611392548597035008028),(103,76473634987712128990503090),(106,139104261480615),(107,12349341829),(108,1098981675520901253),(109,14429667475),(110,16980345006),(111,118209849327763),(112,135252212572310),(113,126113435359428612),(114,15369429125),(115,16980041885),(116,140200014823574),(117,76775866442592694123544724),(118,1286293),(119,9408979010356273111198),(120,136354542837919),(123,1148554259790749844),(124,16980345019),(126,74357940782199960312660116),(127,139103590686935),(128,10671546500),(129,9076897068139643592851),(131,968375087236694166),(132,2064508),(134,135253286379669),(137,116010758881428),(138,1108007568553533587),(139,1515703),(140,1040453574142976132),(141,2039993),(142,118209782013992),(143,8449622213881022046249),(146,134153036562579),(147,1117010917437210756),(148,11074052136),(149,1148519072331563158),(150,140202162446508),(151,135254360121519),(152,316951038063907980533993619487),(157,15369216040),(158,1099006414532190248),(159,140204713099469),(160,15100780584),(161,123707407442056),(162,1044936280230658088),(164,140204712845502),(165,8302021239695863947414),(166,140204712960215),(167,140202833797303),(169,15369420924),(170,140203236507863),(173,139103322169489),(175,2040037),(181,139104932782120),(183,74355727132373220223869078),(184,12483674284),(185,1139534415682830551),(190,1753174),(194,65804493899323038724579080074456055840),(206,140204578291884),(213,7932820613957216796818),(214,1117010915222429736),(232,1013428127551504567),(237,127557308653639),(242,125358017388685),(244,13134550210374361489413),(253,14362271799),(254,13289160849),(258,123709488226489),(259,1026915284114505769),(264,9798992004),(272,100616522227752),(278,86321730322577),(279,1035923583015108649),(286,1908776),(288,1148554810553204776),(294,6789194543930004275240),(299,8560118009300698333224),(305,9150553443339997028447),(310,1148554258851422358),(312,9335169517714444837024),(315,1052281676603528315020660416529),(316,107598678058756990325727277),(329,138554371768461),(335,7261652348468857451956025294110743),(339,12819341489),(340,515045321926098099812703469702),(343,113260906135695),(345,5152252032179510928849073786224787),(360,11879702568),(364,968361340992364677),(376,140202632208556),(378,140202833797277),(381,96718751479049957876768785),(383,74356280539203979342659716),(385,69521425950584441463431209),(389,1117016417613045964),(405,1396149973036613654),(415,1139534415615680711),(417,14905446628856040898589),(423,9408668240540568223894),(427,16711622696),(428,140203236450344),(431,12416639016),(434,93997819861729392307134505),(437,118210855846020),(442,15638257704),(444,1015895),(445,4828285581157753144975103945726275757495517206),(452,8560320694376492990597),(454,1148557009576796375),(457,8377266582831491193191153260748841),(469,569519521350397852855865434266),(481,140203236532414),(483,1135030815048335516),(492,828762947488817288),(502,96718788507646093580116000),(506,115457138711701986201788447),(525,1148536114828992660),(529,1117014767808667798),(540,140202162569375),(546,1491011),(549,6287839163020111044943508718927876),(550,216060880781411),(551,13960265768),(552,828762947488645252),(562,2039848),(563,125358017388676),(574,123709488226439),(575,80273543823400),(576,1035945575865442438),(592,9408974512256620175567),(594,15436906723),(603,614076294640225619793507557417),(607,123709421101189),(610,1013429777355866272),(618,127558852731025),(620,96718788498638893922623505),(631,7637744768021773295752),(668,1148538315932745878),(673,4686035980413466705949),(677,628947897159989211547749826710),(680,628949711360505988119847649435),(693,125909182316717),(695,140203102314711),(707,136353804632183),(716,14362001472),(722,981893583572369541),(740,8560329705974398591153),(744,123709958094993),(748,125359158239381),(756,572004985794191389),(763,74962182511230063470780455),(779,1117016417478754461),(810,11806767457876792819760),(826,7896093773841564942469),(832,1648378493358686254),(838,1062963875161702575),(853,316950432715576977328081018912),(880,38388006981236196735442973),(910,15503909011),(921,115457138711701986202050622),(930,15369609392),(939,1144050657679908961),(994,3383583),(995,17114603679),(1000,115758484614792717451845673),(1004,3449129),(1008,14942340130748496445506),(1009,1783483730447679532),(1012,1842030525603495980),(1027,3547447),(1037,3547457),(1049,2793793),(1053,140203236532443),(1054,103670111970446155260026902),(1059,14093884489946423107615),(1061,3514721),(1064,101165808476295),(1065,118208171507857),(1066,3416421),(1073,16913186940),(1087,1022576255735541137062188507191),(1088,1117016417075724445),(1098,114362363994247),(1101,123709488152735),(1102,136351724003460),(1135,1139538264174731440),(1151,15101313169),(1193,9335169517714109235360),(1211,96718788228411921164140573),(1269,115457138711705835902058558),(1272,16711983319),(1273,3383607),(1274,14093884498192760234015),(1275,3416445),(1277,140203706269907),(1284,3383679),(1291,139104798736604),(1295,609136625549358407283098419335),(1307,1148554259522642124),(1309,3416405),(1321,115457138711704185023766583),(1325,2039992),(1335,136905573982392),(1343,250091696255034213660782370821),(1344,136354877857879),(1366,3383655),(1369,139103322226893),(1377,9298230997419579539653),(1383,15101296785),(1384,16980582615),(1396,11437553318590417354790),(1403,11806488217657465503775),(1404,140204712845519),(1412,140202833797265),(1419,127008962699471),(1432,1108005919286091926),(1440,14093889002891697963059),(1442,11437373174605322436639),(1458,316932297389270077608584019990),(1464,136905708437688),(1465,8302034753246812422172),(1472,1144019871287582878),(1476,139103322202327),(1480,127558449922184),(1494,1013430327111319709),(1496,101165808402565),(1504,115457138711704186097508407),(1509,1117020804383842343),(1518,8560329699923728597126),(1521,14020102025498287898675),(1528,114852638899398225093468220),(1530,16980574422),(1533,127008694124680),(1538,1044960471164297352),(1541,115457138711705835902189630),(1542,127008023117960),(1553,886400735277397602011667947561),(1559,7674638256169058181253),(1562,114852675792886372512571451),(1567,15101313184),(1571,1639378441399312433),(1580,122060220711091),(1585,136350113390724),(1596,1117010917370028062),(1597,124826313813702166018711574),(1600,31133566412661804285370376),(1618,127008492937366),(1621,127556637565063),(1623,38388006850631808145678353),(1633,96718788372538105765634065),(1655,9076626847213796098183),(1673,115457138711705834291388478),(1675,118209849327751),(1687,38388006981236198748717085),(1690,1071984270166999255),(1705,87421241950353),(1720,2040001),(1721,1013411081765437588),(1725,96718788372538105295929375),(1741,140202833797280),(1746,314474553190408538990576066592),(1758,16711983287),(1784,139103590686896),(1793,936857587298869397),(1814,1117016417612955807),(1828,123705862881296),(1835,1013422629388877957),(1864,16644194441),(1876,316951036920110767672687640608),(1886,15237587135461690163251)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xaec1648745006d 0x23641d481970852 0x2d144f988110036 0x27943e388f707ce) (w 0x1c14032403782be 0x1bc01b40658426 0x8408f817d0426 0x261a011c1530046)) (q (w 0x8e008802302be 0x40410880790269 0x42201bc85101ae 0x1be1bc817d01fe) (w 0x2cc408c809d0711 0x2c5c311810b0b3e 0x65c6d2408f8e2e 0x28e37285670752))) (q (q (w 0x1c5c10880a9143d 0x2745d683888157 0x27658b81bf0c46 0x21406d85110aa1) (w 0x6fc076809d0156 0x23dc4f280a311b2 0x188c38b808f003a 0x27c44e989870bb6)) (q (w 0x2160088747012a 0x23dc01bc1b5006d 0x1ec09d88d90bd2 0x57c311801d13ca) (w 0x1cc2348bfa811f 0x32bc41e88b90a52 0xa447b859301f6 0x744f283e90f0e)))) (q (q (q (w 0x14240fd815f0c46 0x2140af89d3011e 0x21dc226887e8053 0x302c2c8868100ea) (w 0xb0c4478a091a26 0xea42a18bf1057a 0x23c01488d90ace 0x1b942ef878707d2)) (q (w 0x2140be850903f6 0x188c00e89e500de 0x840af802313a6 0x76008815f130e) (w 0x5c2010c0890895 0x1a46f880af0556 0x57c4b8402380c2 0xa7c038401d803a))) (q (q (w 0x14040ed4029955a 0x164c45c883d0a52 0xfa438080fb195e 0x50c0d6813480c3) (w 0x1be03d80ed037e 0x1c608c807d05b1 0xf741f78c790691 0x32ac0b781cc80eb)) (q (w 0x84417f809b1a2e 0x39c081812f0106 0x26404a80e5022e 0x227431c801d0e36) (w 0x278c213801d01ca 0x278c0a689e48107 0x37c431c8018810b 0x42400e80cb00d2))))) (q (q (q (q (w 0x6604280830ece 0x3b4034cd2f11b1 0x227400080fd07ba 0x109c04a80e5022e) (w 0x64372871b000e 0x13cc01a4019803a 0x7342284035816a 0x29c153828f006a)) (q (w 0x26c29c804b008a 0xbfc074821101da 0x40c07b812d015a 0x39408b889d0002) (w 0x1c6c2138099012a 0x15bc00c89e5003a 0x660af801913ca 0xd600c80670065))) (q (q (w 0x6443181170045 0x16a011c035003a 0xec46c839501da 0x1c04c80950bd2) (w 0x7400c817d022e 0x29c142856a8077 0xec4f2812b0136 0x8c0728117113a)) (q (w 0x57c01a801d012a 0x6600c817c8047 0x14ec01980f111ed 0x64011801d006b) (w 0x261a00cc01d1b7a 0x57c00c801d8022 0x8e38089708033 0x6aa01dc62d09a9)))) (q (q (q (w 0x11608580c301da 0x1e403e836b1809 0x6411e8077026e 0x2fc2e48c0c8097) (w 0x1f4094806b04ae 0x8f408781050152 0x12e03d80770096 0x3343ff885504f1)) (q (w 0x84c33e8ea915d2 0x2f7436d806280b7 0x1c740018d351d22 0x1ad402d89d30c5a) (w 0xfd45298b410cf2 0x272c4ec8767108e 0x270447b858b07d2 0x6405280ed02ba))) (q (q (w 0xdec079822c8007 0xbec1f682c31172 0xc452881b15ee 0x27044ec81090142) (w 0xe076815d11ee 0x8411680170151 0xbec1f681851172 0x227c40d880713ee)) (q (w 0x15744fa80c1114a 0x111407680030e5a 0xfa44e089d90046 0x12c4e586e912e2) (w 0x1792001c01911ee 0x21d42e08af7188e 0x2154425881108b2 0x20144f987e10fd2)))))) (q (q (q (q (q (w 0x2ba41a183a50ffe 0x84c33e867b1d52 0x157c051858b0dd2 0x4cc0798b64802f) (w 0x3a442fb8c050592 0x1c7423a88b9039a 0x5c4e9862d0076 0x294c5a086790d6a)) (q (w 0x1114399884707ea 0xfa44e589d90046 0x12c3b3875712e2 0x23644e088f70b16) (w 0x175c0f440178032 0x1f8c01d802113a6 0xfb44bb83991172 0x201c42a842d05f6))) (q (q (w 0x5c452889f1036 0x111447b800311b2 0xfa44e589d90046 0x1d9c4e0875712e2) (w 0x112001c0190096 0x1e400640178352 0x214c28180b9096e 0xaec45c81b100e6)) (q (w 0x25c41f4843105f6 0x3608587670eae 0x2ba423482631d79 0x3440889f300ca) (w 0xc01e89d30426 0x27043ab897107d2 0x23da001c04b0ece 0x6940cf88d9008a)))) (q (q (q (w 0x3cc63d400d8326 0x9417d854b1022 0xec23a88b904c6 0x186c4e98717007a) (w 0x272c4b8804b0006 0x270400687670eae 0x842001c9870032 0x1dc09b807900fa)) (q (w 0x8608e835f0222 0x4bc6528303020d 0x4da011c71b022e 0x3b408982b31d22) (w 0x4bc0008111022e 0x60c5c040258e36 0x3640538127040e 0x26408480a50162))) (q (q (w 0x1c6c0978001022e 0xf600c81110046 0x1bf445c803b13a5 0x282421789eb0592) (w 0x2fc444c888f1036 0x8c2bf803d0752 0x4444c380070ece 0x157c38d800107ba)) (q (w 0x1ba4010802511b2 0x643b387571396 0x1c6c04c80748003 0xc00089c08047) (w 0xcaa000c011136a 0x14bc079846906ca 0x2001c2130a66 0x1c340458b710236))))) (q (q (q (q (w 0x44407540018002 0x14ec000817c804b 0x149c3e88b408003 0x84c1f4832b15d2) (w 0xca01dc5d70c36 0x74400740018002 0x4bc01280dd021a 0x40468767022e)) (q (w 0x18b402140258e36 0x10e08d8a5a807b 0x842022c0191396 0x314092800908fa) (w 0x2e2403d808d017a 0x4e45d8847e80b7 0x1ec0da810b01be 0x2acc5c484c480c7))) (q (q (w 0x1a32033c59f036a 0x2c4007875909e2 0x27c054813680d7 0x4f406a824d0252) (w 0x171c33688df0d46 0x1ac13881730616 0x1ec02d80b105a2 0xc401c405b82d6)) (q (w 0x2a409081230b4a 0xcfc211820518b2 0x254c5c48173001e 0x395a007c05f09fe) (w 0x1fc748806508d2 0x10a436a80db1022 0xe543ad8a1702b2 0x171405e866d01f2)))) (q (q (q (w 0x254c4e9800f0616 0x2e2401584ff007a 0x17c0ad88b90592 0x17c0ad88b90336) (w 0x3e0bb83e90002 0xae30d803d13a5 0x9447b8971001e 0x29402d8ad100ce)) (q (w 0x3e02280010212 0x1bc47b80a311b1 0x29ba012c00100c6 0x1ec01280318116) (w 0x236400386e0804b 0x18c03788f712e2 0x1ec01280310002 0x96022800f0dc6))) (q (q (w 0x23640df805f1101 0xc6000805f0146 0xb2015c05f0055 0x32044e980470c2e) (w 0x13c02b88b90592 0x3b40a580c30266 0x42c0da859f00be 0x274a016c89b08d2)) (q (w 0x22e4447806500e2 0x150c2b382c917e2 0x11a401688d90752 0xc447b859f1136) (w 0x1b8c000805f0056 0xfa40128045001e 0x1a40768d72804b 0x1c08881170046))))))) (q (q (q (q (q (q (w 0x9402f800112e2 0x5f4022800f0dc6 0x4402f8986801f 0x2362007c00f0b32) (w 0x447b85e90282 0xdc0078011130e 0x182011c07b0002 0x447b81311796)) (q (w 0xfa401381090f0e 0x1424008898712e2 0x186c4348c22804b 0x274c109832b100e) (w 0x14945b986170092 0x23644b8857f0a46 0x195400a402b89fe 0x4cc45c8e910592))) (q (q (w 0x38b425f8c631aa6 0x5dc008898716e6 0x13fc46c80ed036a 0x12401d89d2802b) (w 0x206c40380150c2e 0x401589eb114a 0x1e1c37f8521008a 0x261c1f480270212)) (q (w 0x25c401281770022 0x5646c800f0046 0x18b41d581e50919 0xa4c2bd86a10a92) (w 0x174405d84ef0982 0x6428281b500e6 0x1db45e0857f0cf2 0xb2444788b91412)))) (q (q (q (w 0x159c2a18bf10576 0x9400a815d0752 0x1484000897107d2 0x114371872d0dfe) (w 0x8c01381090f0e 0x560088987001e 0x392408b807307b1 0x32bc2f488b911b2)) (q (w 0x3c00889870002 0x9c0848015006a 0x60218023001e 0x1ddc00480ef019d) (w 0x2440a48af9027e 0x109c004c713011a 0x644f285fb094a 0xbc4f280c90002))) (q (q (w 0x22007c0010212 0x12c4da40098192 0x152011c53b002b 0x27c0ab85cb0eee) (w 0x126c25d819d02e2 0x144233868b026e 0x14c33a8ac30016 0x12840a284930902)) (q (w 0x1f1c27f823d089e 0x8c019814100ee 0x148400787470bf6 0x6403d89e5002a) (w 0x26d4010800b8002 0x1e403b8136801f 0x227407482210422 0x5600089e506be))))) (q (q (q (q (w 0x279400f84bf146d 0x14ec019800100da 0x3c00a80270a42 0xd644da400b8016) (w 0x400589d313ca 0x2e4200ac53b001f 0x20ec0028ac300ee 0x27944e983750d06)) (q (w 0x2fd400580151382 0x400c800f0a42 0x2e00e800588ca 0x22c1ab82411315) (w 0x1600080050016 0x160028d710015 0x2a2000c00113c9 0x8b40dd8503185e))) (q (q (w 0x35ec66182bb1172 0x2e00280ed07ce 0x38c02e85e30a3d 0xfc07a86bd17c6) (w 0xcac19681e9186a 0x28ec42a89f70fb2 0x204c40a89f300ca 0x20446c800b1022)) (q (w 0x175c37489d907ce 0x157435587050426 0x143c589cb001a 0x136445c400b8032) (w 0x2364408807d05b2 0x5c08a839306d6 0x23dc2d8810b0872 0x244f1878b0016)))) (q (q (q (w 0x261c00984a513a6 0x14000871312e2 0x274a004c9b50032 0x26d4004861b0026) (w 0x1400089c11396 0x264e0853b0032 0x73404384f9016d 0x1e415781271d22)) (q (w 0x24c13680ed00fa 0x444096841b020e 0x244da8117015a 0x264e0853b0002) (w 0x2e004814f0001 0xf0c341862d0081 0x2941c6400d89fe 0xbd4000400f93c6))) (q (q (w 0x19e401440138012 0x10a4001881113f6 0x22e447b82c907ce 0x64c3898b090f8e) (w 0x272c2eb861b1b36 0x5544e987050426 0xea400c80050b3a 0x261c005800f12e2)) (q (w 0x400988d90012 0x19840f182768007 0x204440b89f30896 0xea41648a7f0852) (w 0x7f2005c0050ace 0x12ec15480b3009a 0x2b3c1e38a370982 0x22e40e388ff00e6)))))) (q (q (q (q (w 0xf9c07d81970016 0x1f1c00d88f711b2 0x2fd401789cb13b2 0x161c4b889b50a12) (w 0x244c3801909fe 0x380a005c0010006 0x3e00c810d0bb2 0x2ab404b85230c01)) (q (w 0x10a407988110f8a 0x8bc33c83dd01d2 0x31c67787790efa 0x22e41648a7f001e) (w 0x23fc2e5825d04de 0x267c4ec8c3f05e2 0x1c5400380990a12 0x186c4da8a8109fe))) (q (q (w 0x272c00689d30bae 0x2c05688f7022e 0x23642b389870752 0xc01780090036) (w 0x3e00c80050002 0xaec28f88330851 0x33bc22b86a301a6 0x225433883dd0eee)) (q (w 0x3a41a78059045e 0x28dc25f889d01c2 0x23641d48567001e 0x272c37481170036) (w 0x2644da8509005e 0x13fc38a8987000e 0x240058003001a 0x10c00c80050002)))) (w 0x22 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h44 h60 h76 h100 h106 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1580,Z2615⟩,⟨⟨Z284,Z3835,Z284,Z284⟩,Z1102,Z1817,(R Z2829 u56 56)⟩,⟨⟨(R u76 Z539 76),Z3984,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u121 Z1277 121),(R u100 Z2055 100),(R u57 Z3012 57)⟩,⟨⟨Z757,Z4072,Z757,Z757⟩,Z1470,Z2385,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,Z1601,(R (R (R Z2673 u36 36) u56 56) u60 60)⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,(R u21 Z1144 21),(R u101 Z1896 101),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z592 76),Z4013,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1337,Z2170,(R Z3100 u128 128)⟩,⟨⟨Z791,(R Z4098 u60 60),Z791,Z791⟩,Z1512,Z2416,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),(R Z1657 u128 128),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z420 1),Z3941,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1190,(R u101 Z1940 101),(R u121 Z2930 121)⟩,⟨⟨Z621,Z4032,Z621,Z621⟩,Z1384,(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨Z818,(R Z4138 u60 60),Z818,Z818⟩,Z1537,Z2459,Z3456⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3786,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1062 85),(R u100 Z1751 100),Z2771⟩,⟨⟨(R u42 Z479 42),Z3962,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u120 Z1223 120),(R u101 Z2000 101),Z2946⟩,⟨⟨Z684,Z4051,Z684,Z684⟩,Z1429,Z2345,(R Z3208 u128 128)⟩,⟨⟨Z894,Z4161,Z894,Z894⟩,Z1556,Z2547,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,Z1585,Z2627⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,(R u85 Z1107 85),(R u100 Z1854 100),(R u120 Z2840 120)⟩,⟨⟨(R u76 Z544 76),Z3988,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1310 u28 28),(R u57 (R u42 Z2067 42) 57),(R u121 Z3026 121)⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,(R u85 Z1482 85),Z2390,Z3274⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R Z1627 u28 28),Z2677⟩,⟨⟨(R Z350 u69 69),Z3896,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1158 85),(R u37 Z1908 37),(R u57 Z2914 57)⟩,⟨⟨(R u76 Z602 76),Z4017,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1341,Z2196,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u76 Z804 76),Z4102,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1516,Z2421,Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1024,(R u37 (R u1 Z1672 1) 37),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z440 65),Z3945,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨⟨Z647,Z4036,Z647,Z647⟩,Z1390,(R u101 Z2311 101),Z3167⟩,⟨⟨(R u76 Z822 76),Z4143,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1541,Z2476,Z3467⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3792,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1068 85),Z1765,(R u120 Z2791 120)⟩,⟨⟨Z491,Z3966,Z491,Z491⟩,(R u120 Z1228 120),(R (R Z2034 u36 36) u56 56),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z700,Z4057,Z700,Z700⟩,Z1433,Z2358,Z3232⟩,⟨Z899,Z1560,Z2565,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,Z1589,Z2642⟩,⟨⟨(R Z297 u69 69),Z3874,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1111 85),(R (R u100 Z1869 100) u108 108),Z2850⟩,⟨⟨(R u76 Z548 76),Z3999,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1314 u28 28),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨⟨Z776,Z4085,Z776,Z776⟩,(R u85 Z1493 85),Z2399,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,Z986,(R Z1631 u28 28),(R u100 Z2681 100)⟩,⟨⟨Z400,Z3902,Z400,Z400⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z612 76),Z4021,(R u76 Z612 76),(R u76 Z612 76)⟩,(R Z1365 u28 28),(R Z2218 u108 108),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z808 76),Z4127,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1524,Z2427,Z3401⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,(R u120 Z1215 120),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨Z657,Z4042,Z657,Z657⟩,Z1421,(R u101 Z2322 101),Z3182⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1545,(R Z2485 u128 128),Z3500⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3810,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1077 21),(R u100 Z1797 100),(R u120 Z2795 120)⟩,⟨⟨(R Z510 u106 106),Z3972,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R u121 Z2974 121)⟩,⟨⟨Z720,(R Z4062 u60 60),Z720,Z720⟩,(R u76 Z1437 76),Z2370,Z3236⟩,⟨Z920,Z1565,Z2589,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,Z1596,Z2647⟩,⟨⟨Z308,Z3879,Z308,Z308⟩,(R u21 Z1131 21),(R u101 Z1890 101),(R u120 Z2892 120)⟩,⟨⟨Z556,Z4003,Z556,Z556⟩,Z1331,(R u44 (R u42 Z2128 42) 44),(R u121 Z3040 121)⟩,⟨⟨Z781,Z4089,Z781,Z781⟩,Z1503,Z2412,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1002,Z1646,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z404,(R Z3915 u60 60),Z404,Z404⟩,Z1180,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4027,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1373,Z2222,(R u121 Z3132 121)⟩,⟨⟨Z813,Z4132,Z813,Z813⟩,Z1530,(R u44 Z2436 44),Z3446⟩⟩,⟨⟨⟨Z147,Z3780,Z147,Z147⟩,(R u21 Z1044 21),(R u42 Z1729 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u42 Z469 42),(R Z3958 u60 60),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1219,(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨(R Z668 u69 69),(R Z4047 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1425,(R u42 Z2335 42),Z3204⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4156 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1550,Z2511,Z3510⟩⟩,⟨⟨⟨Z258,Z3823,Z258,Z258⟩,(R u21 Z1081 21),(R u100 Z1801 100),Z2806⟩,⟨⟨Z529,Z3979,Z529,Z529⟩,(R u121 Z1265 121),(R u100 Z2050 100),(R u121 Z2981 121)⟩,⟨⟨Z736,Z4066,Z736,Z736⟩,Z1447,(R Z2378 u106 106),(R Z3258 u128 128)⟩,⟨Z924,Z1571,Z2593,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z1582,Z2616⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,(R u85 Z1103 85),(R u100 Z1845 100),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z541 76),Z3985,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u121 Z1280 121),(R u120 (R u100 Z2056 100) 120),(R u57 Z3013 57)⟩,⟨⟨Z760,Z4073,Z760,Z760⟩,(R u85 Z1475 85),Z2386,Z3263⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,Z1603,(R u120 Z2674 120)⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,(R u21 Z1145 21),(R u101 Z1898 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u76 Z596 76),Z4014,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1338,(R u44 Z2175 44),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z792,Z4099,Z792,Z792⟩,Z1513,Z2417,Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),(R Z1658 u128 128),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z429,Z3942,Z429,Z429⟩,Z1193,(R u101 Z1941 101),(R u121 Z2931 121)⟩,⟨⟨Z622,Z4033,Z622,Z622⟩,Z1387,Z2299,(R u121 Z3150 121)⟩,⟨⟨Z819,Z4139,Z819,Z819⟩,Z1538,Z2463,Z3458⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3787,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1064 85),(R u100 Z1754 100),(R Z2776 u56 56)⟩,⟨⟨(R Z480 u12 12),Z3963,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u120 Z1224 120),Z2011,(R u57 Z2951 57)⟩,⟨⟨Z694,Z4052,Z694,Z694⟩,(R u76 Z1430 76),(R u42 Z2346 42),Z3209⟩,⟨⟨Z896,(R Z4165 u60 60),Z896,Z896⟩,Z1557,Z2560,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z1586,Z2630⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,(R u85 Z1108 85),(R (R u100 Z1865 100) u108 108),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z545 76),Z3991,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1311 u28 28),(R u57 (R u42 Z2070 42) 57),(R u121 Z3027 121)⟩,⟨⟨Z772,Z4078,Z772,Z772⟩,(R u85 Z1487 85),Z2392,Z3280⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,Z983,(R Z1628 u28 28),(R u120 Z2678 120)⟩,⟨⟨(R Z352 u69 69),Z3897,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u37 Z1909 37),(R u57 Z2915 57)⟩,⟨⟨(R u76 Z603 76),Z4018,(R u76 Z603 76),(R u76 Z603 76)⟩,(R Z1362 u28 28),Z2209,Z3105⟩,⟨⟨Z805,Z4124,Z805,Z805⟩,Z1518,Z2424,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1031,(R u37 (R u1 Z1677 1) 37),Z2700⟩,⟨⟨(R u65 Z441 65),Z3946,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1205 u56 56),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z648,Z4037,Z648,Z648⟩,Z1391,(R u101 Z2313 101),Z3179⟩,⟨⟨Z823,(R Z4145 u60 60),Z823,Z823⟩,Z1542,(R (R Z2482 u108 108) u128 128),Z3488⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3797,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1069 85),Z1782,(R u120 Z2792 120)⟩,⟨⟨(R u76 Z496 76),Z3967,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1229,(R u100 Z2042 100),(R u57 Z2955 57)⟩,⟨⟨Z705,Z4058,Z705,Z705⟩,(R u76 Z1434 76),Z2359,Z3233⟩,⟨Z901,Z1561,Z2566,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,Z1591,Z2643⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R (R u100 Z1870 100) u108 108),Z2858⟩,⟨⟨Z550,Z4000,Z550,Z550⟩,Z1319,(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1496,Z2401,Z3319⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,Z988,(R Z1632 u28 28),Z2682⟩,⟨⟨Z401,Z3904,Z401,Z401⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4024,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R Z1366 u28 28),(R Z2219 u108 108),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z809 76),Z4128,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1525,Z2432,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3775,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,Z1216,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z660,Z4043,Z660,Z660⟩,Z1422,Z2325,Z3183⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4151 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1546,(R (R Z2486 u108 108) u128 128),Z3505⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3816,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u21 Z1078 21),(R u100 Z1798 100),Z2796⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u121 Z2976 121)⟩,⟨⟨Z722,Z4063,Z722,Z722⟩,(R u76 Z1439 76),Z2371,Z3237⟩,⟨Z921,Z1566,Z2590,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,Z1597,Z2651⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u120 Z2895 120)⟩,⟨⟨Z557,Z4004,Z557,Z557⟩,Z1332,(R u44 (R u42 Z2130 42) 44),(R u121 Z3041 121)⟩,⟨⟨Z785,Z4090,Z785,Z785⟩,Z1504,Z2413,Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1010 u28 28),(R Z1654 u128 128),(R u120 Z2686 120)⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,Z1182,(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4028,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1375,(R u44 (R u42 Z2224 42) 44),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z814 76),Z4133,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1532,(R u44 Z2442 44),Z3449⟩⟩,⟨⟨⟨Z153,Z3782,Z153,Z153⟩,(R u21 (R Z1059 u5 5) 21),(R u42 Z1732 42),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z476,Z3959,Z476,Z476⟩,Z1220,(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨(R Z670 u69 69),Z4048,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u76 Z1426 76),(R u42 Z2340 42),(R Z3205 u128 128)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4157 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1551,(R u121 Z2516 121),Z3512⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,(R u21 Z1083 21),Z1808,Z2823⟩,⟨⟨Z531,Z3980,Z531,Z531⟩,(R u121 Z1268 121),(R u120 Z2051 120),Z2999⟩,⟨⟨Z747,Z4069,Z747,Z747⟩,(R u21 Z1449 21),(R Z2380 u106 106),(R Z3259 u128 128)⟩,⟨Z925,Z1572,Z2594,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,Z1583,Z2618⟩,⟨⟨Z288,Z3841,Z288,Z288⟩,(R u85 Z1104 85),(R u100 Z1848 100),(R u120 Z2838 120)⟩,⟨⟨(R u76 Z542 76),Z3986,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1288,(R u120 Z2057 120),(R u57 Z3014 57)⟩,⟨⟨Z763,Z4074,Z763,Z763⟩,(R u85 Z1478 85),Z2388,Z3267⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R u65 Z64 65),(R u65 Z64 65)⟩,Z972,Z1605,Z2675⟩,⟨⟨(R Z348 u69 69),Z3886,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u76 Z597 76),Z4015,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1339,(R u44 Z2177 44),(R Z3102 u108 108)⟩,⟨⟨Z793,Z4100,Z793,Z793⟩,Z1514,Z2418,Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1020,Z1659,(R u120 Z2691 120)⟩,⟨⟨(R u65 Z434 65),Z3943,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1194,Z1957,(R u121 Z2932 121)⟩,⟨⟨(R Z643 u5 5),Z4034,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1388,(R u101 Z2304 101),Z3155⟩,⟨⟨(R u76 Z820 76),Z4140,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1539,Z2465,Z3460⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3789,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1065 85),Z1757,(R Z2777 u56 56)⟩,⟨⟨(R u76 Z486 76),Z3964,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u120 Z1226 120),Z2020,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z697,Z4055,Z697,Z697⟩,Z1431,(R u42 Z2347 42),(R Z3210 u128 128)⟩,⟨⟨Z897,(R Z4166 u60 60),Z897,Z897⟩,Z1558,Z2562,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,Z1587,Z2639⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,(R u85 Z1109 85),(R (R u100 Z1866 100) u108 108),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z546 76),Z3997,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1312 u28 28),(R u57 (R u42 Z2074 42) 57),(R u121 Z3028 121)⟩,⟨⟨Z773,Z4083,Z773,Z773⟩,(R u85 Z1488 85),Z2394,(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,Z984,(R Z1629 u28 28),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z370,Z3900,Z370,Z370⟩,(R u85 Z1166 85),(R u37 Z1911 37),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z605 76),Z4019,(R u76 Z605 76),(R u76 Z605 76)⟩,(R Z1363 u28 28),Z2214,(R u57 Z3106 57)⟩,⟨⟨Z806,Z4125,Z806,Z806⟩,Z1519,Z2425,Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1036,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z447 65),Z3947,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1206 u56 56),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z650,Z4040,Z650,Z650⟩,Z1392,(R u101 Z2317 101),Z3180⟩,⟨⟨Z827,Z4146,Z827,Z827⟩,Z1543,(R Z2483 u108 108),Z3493⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3799,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1788 u36 36),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z497 76),Z3968,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1235,(R u120 (R u100 Z2043 100) 120),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z718,Z4059,Z718,Z718⟩,Z1435,Z2365,Z3234⟩,⟨Z903,Z1562,Z2583,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,Z1592,Z2644⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,Z1129,(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120)⟩,⟨⟨Z551,Z4001,Z551,Z551⟩,Z1325,(R Z2112 u106 106),(R u121 Z3038 121)⟩,⟨⟨Z779,Z4087,Z779,Z779⟩,Z1500,Z2409,Z3321⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,Z989,Z1635,(R u100 Z2683 100)⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4025,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,Z1367,(R Z2220 u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z810 76),(R Z4130 u60 60),(R u76 Z810 76),(R u76 Z810 76)⟩,Z1527,Z2434,Z3424⟩⟩,⟨⟨⟨Z139,Z3776,Z139,Z139⟩,Z1040,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z465,Z3953,Z465,Z465⟩,(R u120 Z1217 120),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨(R Z665 u69 69),Z4044,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u76 Z1423 76),Z2329,Z3184⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4152,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1547,(R (R Z2487 u108 108) u128 128),Z3508⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3817,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1079 21),(R u100 Z1799 100),Z2797⟩,⟨⟨Z524,Z3974,Z524,Z524⟩,(R u57 Z1248 57),(R u100 Z2048 100),(R u121 Z2977 121)⟩,⟨⟨Z723,Z4064,Z723,Z723⟩,(R u76 Z1440 76),Z2375,Z3251⟩,⟨Z922,Z1569,Z2591,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,Z967,Z1598,(R (R (R Z2668 u36 36) u56 56) u60 60)⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u21 Z1140 21),(R u101 Z1894 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z558,(R Z4011 u60 60),Z558,Z558⟩,Z1335,(R u44 (R u42 Z2132 42) 44),Z3093⟩,⟨⟨Z786,Z4092,Z786,Z786⟩,Z1507,Z2414,Z3327⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1011 u28 28),(R Z1655 u128 128),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z408 1),Z3917,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1378,Z2276,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z815 76),Z4134,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1533,(R u44 Z2447 44),Z3452⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3783,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1060 85),(R Z1735 u36 36),Z2753⟩,⟨⟨(R u42 Z477 42),Z3960,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u120 Z1221 120),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z671,Z4049,Z671,Z671⟩,Z1427,(R u42 Z2341 42),(R Z3206 u128 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4158,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1553,Z2537,Z3515⟩⟩,⟨⟨⟨Z262,Z3830,Z262,Z262⟩,(R u21 Z1085 21),Z1809,Z2824⟩,⟨⟨Z532,Z3982,Z532,Z532⟩,(R u121 Z1271 121),(R u120 Z2053 120),(R u57 Z3010 57)⟩,⟨⟨Z748,Z4070,Z748,Z748⟩,(R u21 Z1452 21),(R Z2381 u106 106),(R Z3260 u128 128)⟩,⟨Z926,Z1573,Z2595,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1584,Z2619⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,(R u85 Z1106 85),(R u100 Z1850 100),(R u120 Z2839 120)⟩,⟨⟨(R u76 Z543 76),Z3987,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1309 u28 28),Z2064,(R u57 Z3015 57)⟩,⟨⟨Z765,(R Z4076 u60 60),Z765,Z765⟩,(R u85 Z1481 85),Z2389,Z3268⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,Z1606,(R u100 Z2676 100)⟩,⟨⟨(R Z349 u69 69),Z3887,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),Z1905,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u76 Z599 76),Z4016,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1340,(R u44 Z2179 44),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z797,Z4101,Z797,Z797⟩,Z1515,Z2420,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R u37 (R u1 Z1666 1) 37),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z437 65),Z3944,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1196,Z1958,(R u121 Z2933 121)⟩,⟨⟨Z645,Z4035,Z645,Z645⟩,Z1389,(R u101 Z2310 101),Z3158⟩,⟨⟨(R u76 Z821 76),Z4141,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1540,Z2470,Z3465⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3791,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1066 85),(R Z1763 u106 106),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z488 76),Z3965,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u120 Z1227 120),Z2026,(R u57 Z2953 57)⟩,⟨⟨Z698,Z4056,Z698,Z698⟩,(R u76 Z1432 76),(R u42 Z2348 42),Z3211⟩,⟨⟨Z898,Z4167,Z898,Z898⟩,Z1559,Z2563,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,Z1588,Z2641⟩,⟨⟨(R Z296 u69 69),Z3873,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1110 85),(R (R u100 Z1868 100) u108 108),Z2849⟩,⟨⟨(R u76 Z547 76),Z3998,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1313,(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z775,Z4084,Z775,Z775⟩,(R u85 Z1490 85),Z2398,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,Z985,Z1630,(R u120 Z2680 120)⟩,⟨⟨Z372,Z3901,Z372,Z372⟩,(R u85 Z1167 85),(R u37 Z1912 37),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z608 76),Z4020,(R u76 Z608 76),(R u76 Z608 76)⟩,(R Z1364 u28 28),(R Z2217 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z807,Z4126,Z807,Z807⟩,Z1520,Z2426,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z450 65),Z3948,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,(R u37 Z1974 37),(R u121 Z2937 121)⟩,⟨⟨Z654,Z4041,Z654,Z654⟩,Z1393,(R u101 Z2320 101),Z3181⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4147,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1544,(R (R Z2484 u108 108) u128 128),Z3495⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3800,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1076,(R u100 Z1796 100),(R u120 Z2794 120)⟩,⟨⟨(R u76 Z499 76),Z3971,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u57 Z1239 57),(R u100 Z2044 100),(R u121 Z2973 121)⟩,⟨⟨Z719,Z4060,Z719,Z719⟩,(R u76 Z1436 76),Z2369,Z3235⟩,⟨Z906,Z1563,Z2588,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3617,Z35,Z35⟩,Z954,Z1595,Z2645⟩,⟨⟨Z305,Z3878,Z305,Z305⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R u120 Z2891 120)⟩,⟨⟨Z554,Z4002,Z554,Z554⟩,Z1328,(R u44 (R u42 Z2121 42) 44),(R u121 Z3039 121)⟩,⟨⟨Z780,Z4088,Z780,Z780⟩,Z1501,Z2411,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,Z990,Z1643,(R u120 Z2684 120)⟩,⟨⟨Z403,Z3909,Z403,Z403⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4026,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,Z1372,(R Z2221 u108 108),(R u57 Z3124 57)⟩,⟨⟨Z812,Z4131,Z812,Z812⟩,Z1529,Z2435,Z3427⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,Z1041,Z1712,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u42 Z466 42),Z3954,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u120 Z1218 120),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨(R Z666 u69 69),Z4045,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1424,(R u42 Z2330 42),Z3203⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4153,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1548,(R u57 Z2490 57),Z3509⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3820,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1080 21),(R u100 Z1800 100),Z2804⟩,⟨⟨Z528,(R Z3978 u60 60),Z528,Z528⟩,(R u57 Z1251 57),(R u120 (R u100 Z2049 100) 120),(R u121 Z2979 121)⟩,⟨⟨Z724,Z4065,Z724,Z724⟩,Z1442,(R Z2377 u106 106),Z3257⟩,⟨Z923,Z1570,Z2592,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,Z1600,(R (R (R Z2672 u36 36) u56 56) u60 60)⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z564,(R Z4012 u60 60),Z564,Z564⟩,Z1336,(R u42 Z2142 42),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z787,(R Z4097 u60 60),Z787,Z787⟩,Z1511,Z2415,Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),(R Z1656 u128 128),Z2688⟩,⟨⟨(R u1 Z411 1),Z3940,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1188,(R u101 Z1939 101),(R u57 Z2929 57)⟩,⟨⟨Z619,(R Z4031 u60 60),Z619,Z619⟩,Z1381,(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z816 76),Z4135,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1536,(R u44 Z2448 44),Z3454⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3784,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1061 85),(R u100 Z1750 100),Z2770⟩,⟨⟨(R u42 Z478 42),Z3961,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1222,(R u101 Z1999 101),(R u121 Z2945 121)⟩,⟨⟨Z677,Z4050,Z677,Z677⟩,(R u76 Z1428 76),(R u42 Z2342 42),(R Z3207 u128 128)⟩,⟨⟨Z883,Z4159,Z883,Z883⟩,Z1554,Z2541,Z3517⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3833,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1086 21),Z1811,Z2826⟩,⟨⟨(R Z534 u12 12),Z3983,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u121 Z1274 121),(R u120 (R u100 Z2054 100) 120),(R u57 Z3011 57)⟩,⟨⟨Z749,Z4071,Z749,Z749⟩,(R u21 Z1461 21),Z2382,(R Z3261 u128 128)⟩,⟨Z927,Z1577,Z2606,Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
