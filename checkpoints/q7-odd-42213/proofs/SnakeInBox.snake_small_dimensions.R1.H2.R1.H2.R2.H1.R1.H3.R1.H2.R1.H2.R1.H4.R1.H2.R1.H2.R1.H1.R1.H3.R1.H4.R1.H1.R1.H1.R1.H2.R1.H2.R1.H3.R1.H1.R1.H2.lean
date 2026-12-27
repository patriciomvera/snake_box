import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2732223 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 127008023060679) (lf 15638241449)) (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 16040730831) (lf 1007667)) (node (node (lf 47832446984211) (lf 16644374568) (lf 47832446984211) (lf 47832446984211)) (lf 1499317) (lf 6376104027) (lf 139104999932092)) (node (node (lf 6936696433977169445004) (lf 15772221512) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956063) (lf 9371950412022486253726) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 99135754491495030974873608) (lf 68726792429645)) (node (node (lf 9961593105863934074886) (lf 123155906297886) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 123709085573321) (lf 8389566565)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (lf 8254906427) (lf 15101305051) (lf 9408965512754617893054)) (node (node (lf 7010483411371519295630) (lf 138553498501216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200551833775) (lf 6913040483) (lf 3424567))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 10920940888539839889416) (lf 1794253) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 1597603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 1728595) (lf 17114783927)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 35738221977629) (lf 9298167940976811278492) (lf 3350935)) (node (node (lf 88521357631633) (lf 17046683755) (lf 88521357631633) (lf 88521357631633)) (lf 12953575613) (lf 1062977070777794724) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 125353990062096) (lf 40134926016521) (lf 40134926016521)) (lf 3288703013) (lf 15906513101) (lf 15906709681)) (node (node (lf 10537312403) (lf 16912449571) (lf 10537312403) (lf 10537312403)) (lf 11363716799950764785700) (lf 5839151127) (lf 17114816731)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472861) (lf 123710025162911) (lf 3391773)) (node (lf 123708011454609) (lf 11953832472922519257092) (lf 57731273498697) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 118211393151111) (lf 16712016041)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 13893165199) (lf 111830139851395718072385586)) (node (node (lf 47832446984199) (lf 105565196386356) (lf 47832446984199) (lf 47832446984199)) (lf 2039991) (lf 14967070931) (lf 70927023726655)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 6510321697) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 128107132035269) (lf 16980484325)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605737) (lf 123709085573265) (lf 8523800679)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 14832853149) (lf 70926889394241)) (node (node (lf 8191210140627843072142) (lf 16644866148) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9371810785588751548590) (lf 107598678076773038304280644) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 1925327) (lf 17114718415)) (node (node (lf 10134659219) (lf 14362632278) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 1794259) (lf 16712130793)) (node (node (lf 10404369013426366930962) (lf 126456722931776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311901) (lf 53332690001999) (lf 3547567)) (node (node (lf 12953329823) (lf 139654889193596) (lf 12953329823) (lf 12953329823)) (lf 1597507) (lf 108203214755541699262988326) (lf 3162443))) (node (node (node (lf 11342520455) (lf 139647641436176) (lf 11342520455) (lf 11342520455)) (lf 7315234853) (lf 15906611405) (lf 130857723101360)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (lf 12685058213) (lf 103367511432038389123694614) (lf 2072701)) (node (node (lf 51131384569883) (lf 1925187) (lf 51131384569883) (lf 51131384569883)) (lf 139100905906333) (lf 140202699612375) (lf 3408159)) (node (lf 319523) (lf 13490495621) (lf 1621353597059760200) (lf 3227993)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 8486466154191170060422) (lf 909419)) (node (node (lf 774704907479523460) (lf 92369580261406) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879702695) (lf 1712209) (lf 2023603)) (node (node (lf 14429642899) (lf 117659824472116) (lf 14429642899) (lf 14429642899)) (lf 16711590057) (lf 9224371956933029675162) (lf 115457138711704186097745982)) (node (node (lf 86441664369572614550798350) (lf 16644751446) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140200686117047) (lf 123710025113761) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 1044945627757707400) (lf 16980484269)) (node (node (lf 927837190414786694) (lf 12080021539) (lf 927837190414786694) (lf 927837190414786694)) (lf 11215908654132681342992) (lf 114912724066449) (lf 7986798647)) (node (node (lf 10134659209) (lf 126456051843126) (lf 10134659209) (lf 10134659209)) (lf 1548349) (lf 15101304989) (lf 3187075)) (node (node (lf 35736342749213) (lf 15772467302) (lf 35736342749213) (lf 35736342749213)) (lf 70922862583857) (lf 128108474425541) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3178881) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 5436448837) (lf 140203773452463)) (node (node (lf 12013723795) (lf 15302156388) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 14698569875) (lf 8389615707)) (node (node (lf 120407194837147) (lf 138551351017536) (lf 120407194837147) (lf 120407194837147)) (lf 95509714830349899919622172) (lf 52232909938719) (lf 3326221)) (node (lf 12953329821) (lf 811075) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 11342520453) (lf 92369446043676) (lf 11342520453) (lf 11342520453)) (lf 12685025453) (lf 1695823) (lf 1007733)) (node (node (lf 1220741) (lf 13087604776) (lf 1220741) (lf 1220741)) (lf 34638307581975) (lf 999917328870719638) (lf 114852675792889672658288700)) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356244535) (lf 122609976598687) (lf 3195173)) (node (lf 1368227) (lf 8412634141899923931268) (lf 136904835916005) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 5436416071) (lf 1958123)) (node (node (lf 17043571204103) (lf 10603749406) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 44535388905489) (lf 1859795)) (node (node (lf 12282159239) (lf 12080472116) (lf 12282159239) (lf 12282159239)) (lf 2040001) (lf 68725987057741) (lf 1148555360443678910)) (node (node (lf 105014166282391) (lf 126458870415456) (lf 105014166282391) (lf 105014166282391)) (lf 105015911309471) (lf 1013431976714698912) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 745551) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686313) (lf 15101206729) (lf 16712130775)) (node (node (lf 1319061) (lf 138550679928886) (lf 1319061) (lf 1319061)) (lf 33539064504349) (lf 16980353229) (lf 3260675)) (node (node (lf 35736342732817) (lf 2031723) (lf 35736342732817) (lf 35736342732817)) (lf 11806492703664705601568) (lf 1062977070778040516) (lf 3506497))) (node (node (node (lf 40133315338247) (lf 92368640737296) (lf 40133315338247) (lf 40133315338247)) (lf 1925295) (lf 7315628109) (lf 16040960209)) (node (node (lf 1220629) (lf 1335403) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 14094467220) (lf 8255135803)) (node (node (lf 837756402579759250) (lf 14362001475) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 140202833862875) (lf 3293463)) (node (lf 123708011454621) (lf 1859779) (lf 9076843046387410583718) (lf 3359063))) (node (node (node (lf 13490266249) (lf 10469531676) (lf 13490266249) (lf 13490266249)) (lf 11611185293) (lf 7449862223) (lf 974931)) (node (node (lf 12147990677) (lf 125355600674856) (lf 12147990677) (lf 12147990677)) (lf 11437512780695877238806) (lf 6510272585) (lf 139105067180253)) (node (node (lf 103914386186389) (lf 123158724870216) (lf 103914386186389) (lf 103914386186389)) (lf 35738356211743) (lf 8265145767599913156766) (lf 3375401)) (node (lf 29140078370853) (lf 56630687883271) (lf 15638257833) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 118210990497927) (lf 136904835899593)) (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 14027448463) (lf 811091)) (node (node (lf 30238650327047) (lf 138549740404776) (lf 30238650327047) (lf 30238650327047)) (lf 1581239) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 8117288054694580748428) (lf 16644636744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638576148511) (lf 1843297) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 114912455614661) (lf 68726792429613)) (node (node (lf 87420906365063) (lf 125354929586206) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 14027448521) (lf 8389566517)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665754) (lf 139103322218715) (lf 70927023841377)) (node (node (lf 8191075032088930599054) (lf 139653010145376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200551833759) (lf 15504023779) (lf 3473719))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929608) (lf 1925325) (lf 17114718439)) (node (node (lf 1204243) (lf 13422362659) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 6107619411) (lf 16577781975)) (node (node (lf 17044376608787) (lf 117660629778496) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311925) (lf 1826911) (lf 3416479)) (node (node (lf 106113677910173) (lf 17047576702) (lf 106113677910173) (lf 106113677910173)) (lf 12953575601) (lf 1892455) (lf 3293509))) (node (node (node (lf 9740205138888510980100) (lf 126453501706256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094042157) (lf 14832738501) (lf 130857723298000)) (node (node (lf 12147925139) (lf 16912769148) (lf 12147925139) (lf 12147925139)) (lf 11363716799950764785684) (lf 6376054807) (lf 17114816699)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 140202833862863) (lf 3490077)) (node (lf 8265006124671624773776) (lf 13758963909) (lf 57731273498665) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 127008023044231) (lf 15638012073)) (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 16040845519) (lf 2056439)) (node (node (lf 10256777031044682629126) (lf 12080144436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1581237) (lf 16846151899) (lf 115457138711704186634747998)) (node (node (lf 34636696870935) (lf 125358687682646) (lf 34636696870935) (lf 34636696870935)) (lf 69823216607263) (lf 8657838113) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 128106595131529) (lf 15906676941)) (node (node (lf 113811198713999) (lf 139648580960286) (lf 113811198713999) (lf 113811198713999)) (lf 26941055115281) (lf 14027448465) (lf 8523800663)) (node (node (lf 118209782145159) (lf 117659958689846) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 139103053766813) (lf 1729453183866994752)) (node (node (lf 8191210140077751713934) (lf 138553766936676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1581121) (lf 107598678076773038304280612) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 1794243) (lf 17114718383)) (node (node (lf 10403094675) (lf 15033172003) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 1728659) (lf 16712122600)) (node (node (lf 10404369013426501148690) (lf 12885778496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 69825498701911) (lf 3383707)) (node (lf 15100813471) (lf 565315) (lf 108203214782563847118569510) (lf 3195211))) (node (node (node (lf 13490004103) (lf 86871887822876) (lf 13490004103) (lf 13490004103)) (lf 7315365933) (lf 14832738445) (lf 130857454665904)) (node (node (lf 10537312389) (lf 100066832859176) (lf 10537312389) (lf 10537312389)) (lf 12685058197) (lf 118211661586583) (lf 70926889607277)) (node (node (lf 51129505521685) (lf 2031683) (lf 51129505521685) (lf 51129505521685)) (lf 7084401006900703232156) (lf 122610245099679) (lf 3490079)) (node (lf 417827) (lf 15369609413) (lf 1621353597059530792) (lf 3277145)))) (node (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 8486466157489704943750) (lf 876643)) (node (node (lf 918828892453732493) (lf 98966650126366) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819243183) (lf 53331750412361) (lf 2056419)) (node (node (lf 10671546503) (lf 123157382692916) (lf 10671546503) (lf 10671546503)) (lf 2039989) (lf 1810525) (lf 115457138711701987074490430)) (node (node (lf 86441664369572614550765582) (lf 138552827412566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115691307167) (lf 123709958095056) (lf 3391797))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447522) (lf 1044949476249747592) (lf 15906480301)) (node (node (lf 44531361882121) (lf 12080930868) (lf 44531361882121) (lf 44531361882121)) (lf 11879702697) (lf 15101206733) (lf 7986667575)) (node (node (lf 1237141) (lf 12214689846) (lf 1237141) (lf 1237141)) (lf 35738222026805) (lf 139103322218701) (lf 3195139)) (node (node (lf 53328528793629) (lf 16644882534) (lf 53328528793629) (lf 53328528793629)) (lf 70922862567473) (lf 130307766132933) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3211649) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 7315529805) (lf 140203773255855)) (node (node (lf 12013756563) (lf 15435874339) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 14832672917) (lf 8389615675)) (node (node (lf 120407060603027) (lf 139650862661696) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 52232641437727) (lf 3244303)) (node (lf 15100813469) (lf 1614019) (lf 9076870068535266394310) (lf 3391821))) (node (node (node (lf 13490004101) (lf 98966515908636) (lf 13490004101) (lf 13490004101)) (lf 11879686285) (lf 5436465223) (lf 958547)) (node (node (lf 1482901) (lf 109962437656616) (lf 1482901) (lf 1482901)) (lf 11437260579116744491030) (lf 1108007568553951382) (lf 114852675792889672121417788)) (node (node (lf 88521223397525) (lf 17046683715) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244511) (lf 140202699579551) (lf 3227941)) (node (lf 1466531) (lf 1630279) (lf 128108608659657) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 30239321546759) (lf 5436416069) (lf 1925347)) (node (node (lf 25840603766799) (lf 13087522846) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 53331750395921) (lf 1859763)) (node (node (lf 14429642887) (lf 15772057652) (lf 14429642887) (lf 14429642887)) (lf 2039977) (lf 53332555702301) (lf 1148555360443547838)) (node (node (lf 105014032031895) (lf 15033262176) (lf 105014032031895) (lf 105014032031895)) (lf 140200551866551) (lf 123709957996704) (lf 3522869))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (lf 26940786663461) (lf 12175328519692063703106) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 123709085524113) (lf 16712130743)) (node (node (lf 1220745) (lf 139650191573046) (lf 1220745) (lf 1220745)) (lf 68723570860085) (lf 14832738461) (lf 3293443)) (node (node (lf 53330676293661) (lf 2031851) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228421268288176160) (lf 1062977070778040484) (lf 3522881))) (node (node (node (lf 40134925950983) (lf 98965710602256) (lf 40134925950983) (lf 40134925950983)) (lf 1925307) (lf 100344827939109294114897932) (lf 16040960177)) (node (node (lf 29139004465171) (lf 1925283) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 120960373522580) (lf 17114833147)) (node (node (lf 981871590655615122) (lf 14362894422) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 123710025195679) (lf 3162395)) (node (lf 12953329809) (lf 1613893) (lf 9076870068535266164902) (lf 3408215))) (node (node (node (lf 7379454313395251101828) (lf 13087506460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 7449731087) (lf 974899)) (node (node (lf 12147925125) (lf 126455112319016) (lf 12147925125) (lf 12147925125)) (lf 11437512784544503480342) (lf 23086153800) (lf 139104127525053)) (node (node (lf 121508719730843) (lf 125357748158536) (lf 121508719730843) (lf 121508719730843)) (lf 69823350956087) (lf 9371954918371161194654) (lf 3408169)) (node (lf 55528357437477) (lf 118211393167559) (lf 136904835915977) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 127007083520135) (lf 128108474212521)) (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 14966972615) (lf 811059)) (node (node (lf 47830836371463) (lf 139649252048936) (lf 47830836371463) (lf 47830836371463)) (lf 16711688375) (lf 16846135515) (lf 139104060407996)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705591) (lf 8657838175) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 88858040197222780681601030) (lf 128106595147973) (lf 13429720636300764741676)) (node (node (lf 113809185431687) (lf 126454441230366) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622121) (lf 114912858284177) (lf 7852564533)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 12819341499) (lf 123709890977949) (lf 70927023841345)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551768223) (lf 8634112179769926238370) (lf 3506487))) (node (node (node (lf 79187223900077411688054791) (lf 3359103) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920940892388331913224) (lf 1695939) (lf 16040911055)) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 6107586579) (lf 16577781943)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 35738221912093) (lf 53332690034775) (lf 3449251)) (node (node (lf 123705863954589) (lf 16913465468) (lf 123705863954589) (lf 123705863954589)) (lf 12953559217) (lf 108203214782563847118798918) (lf 3342661))) (node (node (node (lf 9731907719) (lf 16644177936) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 15906480325) (lf 130857723297968)) (node (node (lf 1220755) (lf 17046683683) (lf 1220755) (lf 1220755)) (lf 11363716796102272647188) (lf 5839052823) (lf 16846119099)) (node (node (lf 33537051025429) (lf 15435874371) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971885) (lf 123710025097375) (lf 3522845)) (node (lf 1335331) (lf 125907840344261) (lf 57731273269289) (lf 3178841)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 9150634525732254580904)) (node (node (lf 95118293049477) (lf 10603487262) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 14966972559) (lf 2023651)) (node (node (lf 10671546515) (lf 13087703092) (lf 10671546515) (lf 10671546515)) (lf 16711688373) (lf 14967070875) (lf 115457138711704186634747966)) (node (node (lf 86441664234464075638292494) (lf 126458199326806) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115691405471) (lf 106390194929471084095471648) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 1044949476249747652) (lf 15906676909)) (node (node (lf 113810124955783) (lf 11274616867) (lf 113810124955783) (lf 113810124955783)) (lf 35737416605713) (lf 123709085556937) (lf 8523800631)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845856923) (lf 15101305037) (lf 1729453183732547648)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 35738356260913) (lf 107598678058756990325784612) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 14698602707) (lf 2056315)) (node (node (lf 87421711769747) (lf 15772155968) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 53332690001951) (lf 3457287)) (node (lf 123705863954577) (lf 581699) (lf 131407277777095) (lf 3244363))) (node (node (node (lf 9731907717) (lf 10469269532) (lf 9731907717) (lf 9731907717)) (lf 90673421238059478307602444) (lf 15906480269) (lf 129757943038128)) (node (node (lf 1286293) (lf 105564391079976) (lf 1286293) (lf 1286293)) (lf 846776247694688404) (lf 122609976533143) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280084) (lf 2031811) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9298023808194401697964) (lf 140202699612319) (lf 3522847)) (node (lf 811043) (lf 13758931077) (lf 1621353596925313064) (lf 3293529)))) (node (node (node (node (lf 873787397950718084) (lf 3178861) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1646665) (lf 1007723)) (node (node (lf 918828892453707908) (lf 100066161770526) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702671) (lf 53331750412305) (lf 2056403)) (node (node (lf 12282224791) (lf 125356405981236) (lf 12282224791) (lf 12282224791)) (lf 1581225) (lf 68725987057755) (lf 115457101795695841518534718)) (node (node (lf 122606352326811) (lf 139652339056726) (lf 122606352326811) (lf 122606352326811)) (lf 140200686117039) (lf 1013431976714698912) (lf 3424565))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 1044949476249731208) (lf 139104127590573)) (node (node (lf 97317584773257) (lf 12214255651) (lf 97317584773257) (lf 97317584773257)) (lf 12953460911) (lf 123709085556881) (lf 17114800375)) (node (node (lf 1319063) (lf 15772074038) (lf 1319063) (lf 1319063)) (lf 35738222026781) (lf 123709890863261) (lf 3227907)) (node (node (lf 35736342749201) (lf 138553901154406) (lf 35736342749201) (lf 35736342749201)) (lf 11806208975238779502624) (lf 128108474179749) (lf 3408193))) (node (node (node (lf 1122313) (lf 3342721) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 5436448781) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 15436374118) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 14765670596) (lf 8523833435)) (node (node (lf 102815008776339) (lf 13422362691) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472891) (lf 69825364418591) (lf 3178773)) (node (lf 106113677893777) (lf 1630403) (lf 9076870068535266394278) (lf 3178833))) (node (node (node (lf 11342585993) (lf 100066027552796) (lf 11342585993) (lf 11342585993)) (lf 15906250925) (lf 7449747535) (lf 958515)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (lf 11437512784544503578662) (lf 1108003719927611542) (lf 114852565098911132447113276)) (node (node (lf 103914654638235) (lf 17047249022) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956091) (lf 140202699514015) (lf 3309861)) (node (lf 1859747) (lf 56630687899719) (lf 16712016103) (lf 3408225)))) (node (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 7047094345) (lf 2056427)) (node (node (lf 43432789811215) (lf 109961766567966) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 53331750363153) (lf 1728691)) (node (node (lf 14429905047) (lf 16644472884) (lf 14429905047) (lf 14429905047)) (lf 1116998272919437480) (lf 68725987057693) (lf 1148555359906676926)) (node (node (lf 122606218076311) (lf 15772418144) (lf 122606218076311) (lf 122606218076311)) (lf 140200551866527) (lf 123709823778976) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (lf 10920688686960707141640) (lf 1695949) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 1597475) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 14027399313) (lf 17114783975)) (node (node (lf 1319049) (lf 12885450816) (lf 1319049) (lf 1319049)) (lf 68723570860061) (lf 16980353181) (lf 3318163)) (node (node (lf 53330676293649) (lf 16912449643) (lf 53330676293649) (lf 53330676293649)) (lf 11806492703664705503264) (lf 1044961022799544484) (lf 3547567))) (node (node (node (lf 22541129293829) (lf 100065222246416) (lf 22541129293829) (lf 22541129293829)) (lf 1053944579064430754) (lf 14027432133) (lf 16040927441)) (node (node (lf 29139004465157) (lf 2031651) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 14765555860) (lf 16980599003)) (node (node (lf 981886983952629915) (lf 15033172035) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557073053) (lf 123710025162959) (lf 3244315)) (node (lf 15100813457) (lf 55530505183301) (lf 9076870067985174806694) (lf 3424599))) (node (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 14027448519) (lf 1007715)) (node (node (lf 1237015) (lf 11275165736) (lf 1237015) (lf 1237015)) (lf 93696104730988573316399126) (lf 23086235720) (lf 139105000063196)) (node (node (lf 103914654638229) (lf 126457259802696) (lf 103914654638229) (lf 103914654638229)) (lf 35738356146207) (lf 9371954918371161129118) (lf 3424553)) (node (lf 29139809902597) (lf 127007486189767) (lf 16712016101) (lf 3375461))))) (node (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 127008023109831) (lf 16712016073)) (node (node (lf 86321394720901) (lf 16644276252) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 16040714439) (lf 679987)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 1499305) (lf 14832853147) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 139651399532616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672815) (lf 8657838173) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 110514274869385) (lf 13429788191944845393964)) (node (node (lf 96217938927759) (lf 16644292638) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622097) (lf 15101206735) (lf 2023543)) (node (node (lf 118208171532423) (lf 13087719478) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 16980353243) (lf 70927023611969)) (node (node (lf 8191210140627843104910) (lf 15772450916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7084410014100092207262) (lf 1876069) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 97318121824421) (lf 1794255) (lf 16040911023)) (node (node (lf 1812111379) (lf 14362001443) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 1761491) (lf 16577650871)) (node (node (lf 50029859676187) (lf 125357211287616) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311917) (lf 69825498701915) (lf 3514795)) (node (node (lf 10805829777) (lf 17047683198) (lf 10805829777) (lf 10805829777)) (lf 869299194305052832) (lf 108203214782563847118798886) (lf 3424585))) (node (node (node (lf 110510650499207) (lf 138548129792016) (lf 110510650499207) (lf 110510650499207)) (lf 4094009381) (lf 13758931085) (lf 1071986469257216176)) (node (node (lf 10537312403) (lf 17046986878) (lf 10537312403) (lf 10537312403)) (lf 11363716799950764670996) (lf 47834326425623) (lf 9372081034554964132026)) (node (node (lf 51129237069845) (lf 15436636262) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971869) (lf 140202833862815) (lf 3359007)) (node (lf 303139) (lf 15369576645) (lf 57731139051561) (lf 3211609)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 8412526040113757855906) (lf 8486430125394151096454) (lf 893035)) (node (node (lf 112711552966797) (lf 10940039198) (lf 112711552966797) (lf 112711552966797)) (lf 7449468943) (lf 8781650092566125265038) (lf 2023635)) (node (node (lf 12282159251) (lf 109963242962996) (lf 12282159251) (lf 12282159251)) (lf 1482921) (lf 14698569883) (lf 115457138711704186634616894)) (node (node (lf 86441664369572614550798358) (lf 15772336214) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117051) (lf 123710025212113) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3539315) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 936859236700815496) (lf 16980484301)) (node (node (lf 783713206245908614) (lf 11275624488) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416572945) (lf 14027432137) (lf 7986798679)) (node (node (lf 10805764245) (lf 125356540198966) (lf 10805764245) (lf 10805764245)) (lf 9224227824150620029082) (lf 16980386013) (lf 3162371)) (node (node (lf 18144022470673) (lf 15435915366) (lf 18144022470673) (lf 18144022470673)) (lf 70922862583869) (lf 107598678076773038304034852) (lf 3195197))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 1679437) (lf 140203773452495)) (node (node (lf 10403111059) (lf 15301640227) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 14430134419) (lf 8523849851)) (node (node (lf 102815008792731) (lf 16644571200) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 69825498701855) (lf 3178761)) (node (lf 10805813393) (lf 680003) (lf 128108608413863) (lf 3293515))) (node (node (node (lf 110510650499205) (lf 10940022812) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 8707854109071898083468) (lf 974965)) (node (node (lf 12147925125) (lf 11274838056) (lf 12147925125) (lf 12147925125)) (lf 1499191) (lf 1108007568553951430) (lf 114852675792889672658419772)) (node (node (lf 85837127663781805736280076) (lf 16912449603) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1564735) (lf 140202699579599) (lf 3178789)) (node (lf 1351843) (lf 15369543813) (lf 15638257893) (lf 3342681)))) (node (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (lf 30239724216359) (lf 40136939708425) (lf 1941739)) (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 53331750395977) (lf 2056371)) (node (node (lf 14429708439) (lf 126455917625396) (lf 14429708439) (lf 14429708439)) (lf 16711688361) (lf 68725718605853) (lf 1148555360443678942)) (node (node (lf 88521357582479) (lf 125359358771296) (lf 88521357582479) (lf 88521357582479)) (lf 140200686117023) (lf 123709958095008) (lf 3473717))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (lf 8486322021408760414342) (lf 745549) (lf 9298226494919463764140)) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 14027432081) (lf 16712130791)) (node (node (lf 1237129) (lf 16644489270) (lf 1237129) (lf 1237129)) (lf 68723839311931) (lf 139103322218653) (lf 3252619)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 11806492703664705601584) (lf 130307497435301) (lf 3440961))) (node (node (node (lf 22541129293831) (lf 86871082516496) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 7315497029) (lf 16040960233)) (node (node (lf 7748434236364146507923) (lf 1925155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 14765670548) (lf 8523833403)) (node (node (lf 120407194820755) (lf 13423370312) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 123710025195735) (lf 3277079)) (node (lf 123705863938193) (lf 1728707) (lf 8781695141208057757862) (lf 3342673))) (node (node (node (lf 13490069641) (lf 105563585773596) (lf 13490069641) (lf 13490069641)) (lf 12684992677) (lf 7449731143) (lf 1007735)) (node (node (lf 10537312389) (lf 123156577386536) (lf 10537312389) (lf 10537312389)) (lf 11437512784544503578646) (lf 1108007568553853078) (lf 114852675792886373586534460)) (node (node (lf 121506840682651) (lf 117661166649416) (lf 121506840682651) (lf 121506840682651)) (lf 35738356211759) (lf 9371954918371161194702) (lf 3309863)) (node (lf 1351717) (lf 47833655336967) (lf 15638257865) (lf 3490145)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 5436416009) (lf 1941613)) (node (node (lf 43432789794823) (lf 117658348077086) (lf 43432789794823) (lf 43432789794823)) (lf 16040583343) (lf 12396576851988690042896) (lf 1126035161941164210)) (node (node (lf 100615985488019) (lf 138550545711156) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 68725718491165) (lf 1148553160883421374)) (node (node (lf 122606218043535) (lf 16644833376) (lf 122606218043535) (lf 122606218043535)) (lf 105015642808479) (lf 1859683) (lf 3408183))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (lf 10920940892388331929636) (lf 1679555) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850312) (lf 1335363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 15101206673) (lf 17114783959)) (node (node (lf 87970997764232) (lf 13087801408) (lf 87970997764232) (lf 87970997764232)) (lf 35738221977645) (lf 139103053652125) (lf 3326211)) (node (node (lf 10805829789) (lf 16913358972) (lf 10805829789) (lf 10805829789)) (lf 11806492703664571285536) (lf 1062975421309026468) (lf 3178821))) (node (node (node (lf 40134925950981) (lf 123154966773776) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 14832771277) (lf 15906709713)) (node (node (lf 1243008891726479364) (lf 2031779) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11363464594523139899412) (lf 1761367) (lf 16980598971)) (node (node (lf 981886983818403986) (lf 15033983072) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472877) (lf 140202833862871) (lf 3293467)) (node (lf 15101075617) (lf 55530236715013) (lf 1908841) (lf 3473751))) (node (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (lf 15906349229) (lf 14966989007) (lf 1007699)) (node (node (lf 30238650327059) (lf 15771959336) (lf 30238650327059) (lf 30238650327059)) (lf 9076653868811560468630) (lf 1794139) (lf 139105000063164)) (node (node (lf 121508719763613) (lf 13422649416) (lf 121508719763613) (lf 121508719763613)) (lf 69823350956079) (lf 9371954918370892693662) (lf 3457321)) (node (lf 55528894308389) (lf 113812943986823) (lf 15638241481) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x272e0d883790771 0x1c3a4e6c53d110d 0x1ab41c489cf8d9e 0xe3c1ca825c93a3) (w 0x19e433f870e871f 0x19e641e87fe872b 0x1ffe35f856f09dd 0x1e723ecc8470fb1)) (q (w 0x1c8c4e849d3908e 0x20f441d49d58a9e 0xbd24ecc7f513af 0x81c1278387042e) (w 0x1cc439b876f0f0e 0x1ab4000872f0e6a 0x1a4434d85d493b7 0x25405280ba93bb))) (q (q (w 0x1a5438b40a5889a 0xbc1f849df8d1e 0x1bf426a84d70c52 0x5624f0c4c90dba) (w 0x5824f1c1730196 0x27960c18187064e 0x279e387868105ed 0x1d143a3884b0f4a)) (q (w 0x24023a2c7dd0fc2 0x1940348865055e 0x27ae34a84d693d3 0xb1c17b49ed8dfa) (w 0x1b6c37e49ef820e 0x27ce35f84f293e3 0x211c42249f5822e 0x1c3c4fcc83913ef)))) (q (q (q (w 0x1b3c35585550de2 0x434089801493f7 0x13c434784f693fb 0x13de2ae83fb09e3) (w 0x3ec4ffc3e909b1 0xb5c16a815e9403 0x253c18d88ec9407 0x281e34586fc940b)) (q (w 0xe4e1c6839304b9 0x1c023b0c83d0ec1 0x3cc26b4a098db6 0x283641e87b49417) (w 0x1f2a507c3191409 0xc544804a11906e 0x164a502ca05141e 0x211c3f94a138972))) (q (q (w 0x20a43444a15908a 0xc4c48048298e96 0x72c09f4a17861e 0x1e5641987949433) (w 0x2484263857313e5 0x14a50dc9111126 0x274c3c840538806 0x287e1f38430943b)) (q (w 0xf9c510c6290b71 0x289630285b89447 0x1e4a3fbc7f90fed 0x1fd42c64a27941a) (w 0x28ae20084f49453 0x1352516c56109e5 0xc6c48e4a2f87c6 0x1bfa50bca1711d2))))) (q (q (q (q (w 0xdec3874a318db6 0x28d642387b29467 0x21ca51bc9d30f65 0xf8c26e4a3981e6) (w 0x28f60df81a29477 0x167251fc79d05e9 0xb1c16f4a418972 0xb9c33a82de9487)) (q (w 0x1ad435c899485bf 0x291607988e885cf 0x1c12523c0f31239 0x1cf43ac4a498c52) (w 0x1d1e3a387628e7b 0x10ec3c487f10f9d 0x100c00a4759849e 0x93c3a0878a8ec7))) (q (q (w 0x292e26384d68f17 0x1c02526c6850b59 0x1aac4e34a4f86ce 0x27d62b989f494a3) (w 0x27462c68a1513a1 0x28e250ac1bf027d 0x14f426b4a3981da 0x10c422e843294a7)) (q (w 0x295e41e879294ab 0x25b646f896d0029 0x2966183831b126d 0x14fe29f862f0e09) (w 0x296e479831b1305 0x21121cdc39b04b9 0x29761de8a35946a 0x297e48981df1211)))) (q (q (q (w 0x1c123b1c3d50ec5 0x74c09f4a618c3e 0x29962b084f094c7 0x1ff4533c847100d) (w 0x1b5636a870e94d3 0x1442535ca690b91 0x14cc2c94a6d8dba 0x1e263c4824e94df)) (q (w 0x29c60e585670b35 0x29ce47b831b133d 0x198a53ac5070b2d 0x118c2264a7788ca) (w 0x166c2ce84850a06 0x13440a9851094f3 0x223c44d801494f7 0x45c08d81111137))) (q (q (w 0x256c4fe889e94fb 0x5c244fca7d1192 0x28dc1dc49fd8a3a 0x29fe3ca883e94fb) (w 0x1bc2540c833107d 0x2a0e16f8a7f94fe 0x1a7a542c51d0de1 0x14ec51d4a878a0a)) (q (w 0x2a2e03b813e9513 0x1362546c5130de1 0x274c41c4a8f87de 0xee42c486f09523) (w 0x1e7442387b31072 0x1b3c1bd86ad05ea 0x1bc454882f49527 0x2a46367837b0d5a)))))) (q (q (q (q (q (w 0x2a561848313120d 0xbd254bc37b05e9 0x2a66356837b14fa 0xee4506ca0d1075) (w 0x2a7635b86ca9537 0x20f43bd45cf8b9e 0x20cc3db4a9f8f26 0x1d243f14aa18efa)) (q (w 0x16f2551c7a709d2 0x12bc21a4aa587ce 0x29fc1704aa787c6 0x1a8c1a7851d14ff) (w 0x10ec508881e9553 0x20cc3ee4a118c7e 0x1f1e41987c68fbb 0x1e82555c6db0e2d))) (q (q (w 0xbd43d0c84b1066 0x20c439a4aad8e1e 0x972557c0010f0e 0x20cc3be4ab186ca) (w 0xd661ac8ab08efb 0x2ac63a1883b0de1 0xbd2559c2c705c1 0x2ade3568ab5858e)) (q (w 0xd6e1ad836904b9 0xea255cc1ff0b59 0xea60d481a30652 0x35a39fc7410e7d) (w 0xb5434f474185a6 0x1f863fc87e09577 0x2ada55ec1ff047d 0xe245564ab786f6)))) (q (q (q (w 0x1b3c39186ad0a9e 0x7fc2f385ac957f 0x2b0e41c86f09583 0xee2562ca9b0de1) (w 0x2b261718ac7944e 0x2b2e33582750cc5 0x18da4f7c6b313dd 0x8c2566c6631596)) (q (w 0x972124c2910492 0x28343774acf8dc6 0x2b461a186a3077e 0x1cd639b87350001) (w 0x18da39bc74b147d 0x28fe332866b08c2 0x216a569c14f0349 0x1d243c04ad5893a))) (q (q (w 0x1e9e3a487a68f03 0x93a3a4c7490f35 0x1e1c127479b955e 0x2abe34282f48f0f) (w 0x9723e6c7cd0875 0x14421b1c36306ae 0x1b842b68ad782a2 0x2b6e31485ba95b3)) (q (w 0xb6a54bc6ad152d 0x18d42dd42db81a6 0x2b7e340870e95bb 0x1cbe398872f0001) (w 0x1dfa398c7b5077d 0x1874567477f904e 0x1acc1bc82fa959f 0x2b8e36d871895c3))))) (q (q (q (q (w 0xbca124c1f10491 0xdaa179c2fb0cf6 0xb1c17c42fb84fe 0x36428984d695cb) (w 0xdec33a8ac495cf 0x902574c6cf1532 0xbe2575c1ff0bce 0x2ad23a5c74b0f3a)) (q (w 0x5340c2479d94fa 0x2bbe04480bc95db 0xb8c578c6810de1 0x1d0c3c9883b15e7) (w 0x1d6e41a875a8e87 0x13723c9c2bd0179 0x152c482483b87de 0x53406b4af591ea))) (q (q (w 0x2bca57cc0e715ef 0x2bce35188410f32 0x1de257dc06d0171 0x5440c24afd908e) (w 0x2c06157886695ff 0x2ad2581c31b1205 0x2b1c1704b0586f2 0x2c1e26384f2958f)) (q (w 0xcb6196832b0d3d 0xdb2584c08715f5 0x2c2e0c18271064e 0x21da586c2af077d) (w 0x28741714b0f869e 0xef451b82f29623 0x2c561ed84dc9627 0x8fa58bc47d0b29)))) (q (q (q (w 0x131c26c4b198f02 0x2c7642387fc9637 0x1c3a58fc1ad0771 0x16aa590c5550702) (w 0x1992591c2e50d0a 0x2fa592c66b08c2 0x51c3ac4b27814e 0x2c744224147828a)) (q (w 0x2c76419884a908b 0x1adc2f885a30bb1 0x1bbc54088009653 0x2cae2ae84ee9503) (w 0x2cb6266855709dd 0x25b2597c4cf09e9 0xd7412e4b318246 0x159c38d435386a6))) (q (q (w 0x18ec31e87589667 0x2cde34185c8966b 0x13a259cc68309d1 0x1f7c17e86878d0e) (w 0xe2408385550f46 0x2cee256859c85fb 0x2602400c8331001 0x187c37f49818c0e)) (q (w 0x2c7658e880a967b 0x203259fc5fd125d 0x129c2cd480d904e 0x2d0e2b0859a9683) (w 0x2d16253855d0b35 0x51a403cafd100d 0x26c3cd4afd8136 0x64c0a281430132))))))) (q (q (q (q (q (q (w 0x200a5a3c1af031e 0xfcc2e44803904e 0x2d2e0a7832e9693 0x1bfa5a6c14f0309) (w 0x1bfc4df4b4f8c52 0x2d4607984d8937f 0x1c5a5a9c6930e31 0x131c5a84b558c86)) (q (w 0x1cfe39f800096af 0x5b40b88081028d 0x8744d94b59835e 0x2d7635e85d496b7) (w 0x16fa5afc55709e1 0x29c0d4427584ea 0x1c941c089fa96c3 0xe6e1d0839a93f7))) (q (q (w 0x27ca5b1c5a10b8d 0xc0964b658abe 0x1f842744b67800a 0x1ef43dd484d909a) (w 0x2da625f80c08f77 0x17225b5c029030d 0x2db635783f50b42 0x2dbe36787250de1)) (q (w 0x10ca5b8cacf0e31 0x202a5b9c4b90bee 0x14bc26b480b9066 0x2dd62a185969067) (w 0x2dde1af835504b9 0x13625bcc5a30ba5 0x1ef43b64b7b804e 0x2df6367870c8edb)))) (q (q (q (w 0x2c825b9c40516e5 0x192c5674b218d9e 0x21f25bfc71f0e36 0x29725c0c9850692) (w 0x1c6a52ecb210702 0x2e0e567825d073a 0x1c7638e868b0e3d 0x8ca11bc1f1046d)) (q (w 0x1874373423383e2 0x195630c86548dcf 0x103a209c3d50825 0xf642d2440f87aa) (w 0x10361ea840c8b4b 0x8c21f8c3d307e1 0x7c411a423183e2 0x10461ea8410846b))) (q (q (w 0x84231bc6170c6d 0x7bc106421183de 0x84e0f78212841b 0x1b2a107c1ef041d) (w 0xcac16d471f8d72 0xcae307862685b7 0x892312c60f0c49 0x7a4113422583d2)) (q (w 0x189e3088640844f 0x18fa1f0c3cb07c1 0x79c103463f8c22 0x19060e78b08840f) (w 0x28ca584c5e116d9 0x1a945604a338d5a 0x2b860838ae09583 0xbf2590c6ab1641))))) (q (q (q (q (w 0x1ab43a242fd8d5a 0x29e61e98a788e8b 0x2ab24f0c44b13c1 0x1c945744aad8d5a) (w 0x29763558a5c95d3 0x2a4259ac6111669 0x3c0524a918e4a 0x276e0f389da814b)) (q (w 0x239dc73b0001 0x1ce400047338e66 0x1163a680448003 0x93a39cc783049d) (w 0x1e34136424f8f0a 0x1d363d4832284db 0xc8a3c1c7ab0645 0x1f2421d43238f5a))) (q (q (w 0x1e363e5843a8f0b 0x10ea3d4c7cf0875 0x1f4c22d443b8fa2 0x1eae415868888b7) (w 0x1a223d6c82f0d11 0x211c3b34689905a 0x1d36423874c8ecf 0x1e0a136c83d04d9)) (q (w 0x20f422d4783907a 0x1eae41e87aa88b7 0x1daa022c8270089 0x1ef43b2476b8ff2) (w 0xc8e3de83228ecb 0x1ce23dec8351039 0x20d43c24739906a 0x1dc641b87708f0b)))) (q (q (q (w 0x205a3d7c8370f5d 0x20dc39947c9906e 0x93e41b824e8e67 0x1dca3c6c8370f19) (w 0x20c43e047739062 0x1f2e41887e88f83 0x23e7c8231025 0x1fc43af40019046)) (q (w 0x1f0e3f887c28ebf 0x1cea3e8c7f10fd9 0x1fc43d4473b8fe2 0x1d463d887508f53) (w 0x52222c4450029 0xf4c00a43d787ae 0x1ec645e801487a7 0x521e4c3c90029))) (q (q (w 0xf6400a43d587aa 0x10fe21f801487b3 0x52225c44b0029 0x258c00a47d391e2) (w 0x1fb64ab80148fd3 0x523f8c93f0029 0x25d400a47f992e2 0x205e4ad80149027)) (q (w 0x5240ec9270029 0x257c00a482392ce 0x20ae4868014904f 0x113200ac87b0029) (w 0x230422640138026 0x26004844c905b 0x20b2007c00f0899 0x7d42d2444d91b6)))))) (q (q (q (q (q (w 0x7ce0f982da8b4b 0xf220f2c1e50f61 0x7d41ec42db917e 0xf6645787d28793) (w 0x1fb23d8c8d10fd1 0x22ec3f847d3918a 0x1fb647187f88fd3 0x205a3f8c8e71025)) (q (w 0x22dc40e47f99192 0x205e46a88229027 0x20aa40ec8cd104d 0x21bc00a48239166) (w 0x209e3928b20802b 0x2972415c44113c1 0xc052482d8e4a 0x20be0ff8b22814b))) (q (q (w 0x20c6007800907ad 0x20d626589df0c92 0xde44f78a370769 0x16be0ff85ae906f) (w 0x20f60ff8a4d05c1 0x18bc41a85631061 0x27b426584c90c2e 0x2dca418c52f09ae)) (q (w 0xfa41eb483580d6 0x14bc26b84dd0996 0xd041a18888908f 0xb2c164879a90f7) (w 0xb7c17181fd1177 0x17fc1f38434917b 0x20f2462c4b91183 0x236e3528a570cf2)))) (q (q (q (w 0x24007801312d9 0x43c1e948f19376 0x43c4b6490d8232 0x41c17b49278232) (w 0x12cc331493f86f2 0x158c00749578c56 0x9fc380495b8ab2 0x258e1c489ee92bf)) (q (w 0xf624b3c3db09b1 0x10ca4b8c0e501e2 0x245a4bac4b90c16 0x19924f0c90f07ea) (w 0x116a52ec5f90c86 0x147c1ee80830932 0xde449d445b8c42 0xd244394b218702))) (q (q (w 0x129c2c94b238686 0xf4a5b9c56316db 0x2e1626e8a0b0996 0x227644e83791251) (w 0x2740c78afd0325 0xd0441b409d8326 0xb1c58889ee906f 0x1c12588c37915fb)) (q (w 0xf6c26d4b878a7a 0x2e2e550823e9713 0x2e3610c821f0f35 0x1b525c7c6db0e35) (w 0x8745b145478a8e 0x2d2e1688b4a8dab 0x2e460f481e7047d 0x2e4e267812101ad))))) (q (q (q (q (w 0x23c25cac2cf05ed 0x1b7c3804b978ad2 0x2e6e10e85c89733 0x14f45cec0f909ad) (w 0x2e862348700973f 0x23c25d1c3fb0ffd 0x28c438084690a4e 0x14e45174ba58db6)) (q (w 0x15c42b588f0974f 0x1b1c09484f31753 0x1fa25d5c4c7174e 0x2eb6004800f0026) (w 0x1fc25d7c21b05f1 0x2ec64e18009001e 0x2ece043806f0181 0x63a5dac397078d))) (q (q (w 0x27dc4f34bb78eda 0x2ee63fd87f30f4e 0x183c30a86ef1379 0x119c01583f0937b) (w 0x1bb630a86ec9777 0x1bc25dec57109e1 0xcf619e8bbf8da6 0x25b25e0c53b11e1)) (q (w 0x2cc25e1c121024e 0xa243864b318256 0x20541954bc5850e 0x1e3a5e3c60f0f0a) (w 0x1f12158c2b10e72 0x7c3c7c3e10e7e 0x184c2d547c58796 0x2f2634285c88c27)))) (q (q (q (w 0x902376c60f0dd9 0x1bda5e5c1e903ce 0xcdc5df4bcd84c6 0x10e02185c8977f) (w 0xa16144828516c5 0xf82021c0410085 0x190c3354b6388a2 0x2f462d085a8979f)) (q (w 0x10de21c8437093d 0x10e630a86110e15 0x184a30ac6430e39 0xc41e946138c1e) (w 0xcdc1b983b897a7 0x2f5e00e824097ab 0x1c825e6c2651799 0x7bc5e94bd98c86))) (q (q (w 0x2f6e09482fe97a7 0x1f5a5d6c94d1759 0x1154042849f0ea2 0x115636b870c810b) (w 0x127e26c84630a81 0x28c23a8c6491555 0x2f761b287d78c62 0x2f7e05484ab0179)) (q (w 0xf1a5f0c01307a9 0xe5c0e18b7f0576 0x1ea440d862497c7 0x2f9e412863e97cb) (w 0x2fa615282a90f11 0x2fae1de8aa10485 0x2cc63638b3109e5 0x1b1c201812b09e9)))))))) (q (q (q (q (q (q (q (w 0x12bc1f1842e97db 0x13d42b4804711e2 0x131c35f8ba309de 0x1eec1dc4bef8806) (w 0xbfc10a824097e3 0x2fd63db83b897e7 0x1c4638986770e21 0x1c0a389c3bd146a)) (q (w 0x2c743884bf78dbe 0x64a5fcc6ad0daa 0x2ea42784bfb8ed6 0x1a045194bc39786) (w 0x2ff64e989f705ee 0x1b525adc5dd16b5 0xe3c5bf4bff8d62 0x300e40382429803))) (q (q (w 0xaec15a838f16e1 0x30164fb870e96e3 0x178c36a84770b91 0x11de10e86b10b42) (w 0x2dc42fb86431649 0x65c05d46d58c86 0x100421941978182 0x174c14d825c964b)) (q (w 0x18c434986df0bb2 0x2c922ecc7050e02 0x12bc4784b258bee 0x299c5a44c078946) (w 0x136423183f09693 0x140748c0989ae 0x15040e080b89817 0x303622380a90956)))) (q (q (q (w 0x1bfa54dca9b16dd 0x18c437f4c0f8dbe 0x2f4a608c25d06b2 0x241f84c13801e) (w 0x135c26c8463182b 0x30663d3880e982f 0x1ca428e83491589 0x306e39b8778958b)) (q (w 0x90c550caa10769 0x270c0098bb0983b 0x307e42787109763 0x2eb62b585711759) (w 0x1ac410e8c030b91 0x972601c5e30b42 0x2f8215dc2bb056a 0x2e6a5f0c3fb0806))) (q (q (w 0x274c17b4c218d62 0x1ab45fe4c238f66 0x30961bc854f17fb 0x28025dcc6ad1771) (w 0x15c42774c27898e 0xdec5fe4c2987f6 0x169630d85a497fb 0x30ae21980270859)) (q (w 0x2faa616c21d1625 0x2e845184c2f843a 0x30c607e82f29743 0x1b2a59ec3311679) (w 0x133c1eb4c338c0e 0x30de367870a986b 0x27c261cc6491599 0x1c6261dc62f0a72))))) (q (q (q (q (w 0x1c4a61ec64b074a 0x1b2a389c54f0702 0x11941f84c3f8d6a 0xddc11082f49883) (w 0x88c17c4c438d62 0x2fc01180bc988b 0x31262b484ee988f 0x312e32185f70ba5)) (q (w 0x173e2e985cf0ba9 0xd0c3774c4d8d6a 0x3146243840e989f 0xf9c10845cd8b9a) (w 0x2fc011809498a7 0x126c2c64023817a 0x315604a80c0817b 0x6940d1829d0161))) (q (q (w 0x315e3d588488163 0xf6262cc6c115c5 0x137262dc10d0226 0x18a437e4c5d8a5e) (w 0x318632f86fc98bf 0x2dc635e864316e1 0x57a631c5cd0e2d 0x1242074c65864e)) (q (w 0x28b608b8a2c98cf 0x1632634c49d10b1 0x47427949d993b2 0x1b3c558884898d7) (w 0x2ac628e834f139e 0x14414d85d10469 0x31be03583d698db 0x13cc638c485081d)))) (q (q (q (w 0x1ae42678c7389ea 0x44c03683d898eb 0xfa46294c77821a 0x31e604480c098a7) (w 0x273a63dc5a30b75 0x131c27a4c7d8d56 0x3ec07483d898ff 0xd8429e8a0881f7)) (q (w 0x17c42d185ce9903 0x321647d8c838d6e 0x2e3a643c4c709a9 0xf9c26a4c898d6a) (w 0x323629787049917 0xefa095c12b18fd 0x166a5e6c347179a 0x7ac17a4c8f8972))) (q (q (w 0xbc26b4c9183d2 0x1c9454d4c9389aa 0x32560ef85969537 0x15543a2c74509d1) (w 0x326606582da992f 0x141c2878c9309ae 0x327627c89549937 0x41c41385551099)) (q (w 0x213635983cf079a 0x1c7264fc59712b9 0x3c464c4ca18c96 0x3dc1f484dc9933) (w 0x164c25c882a9947 0x2f6635e8bd8994b 0x2d52653c3fd0ba5 0x2edc3f14b558d7a)))))) (q (q (q (q (q (w 0x32a61f78c14976f 0x2b0a655c4c713e9 0xf3c16383431052 0x157458b4ac387a2) (w 0x74c0e5815a962f 0x32be2538594995b 0x41c1e783cd192d 0xf345db84e8992f)) (q (w 0x1e418e4bb7879e 0x158c38e4cb1827e 0xb6a65ac6491967 0x129c65bc0130012) (w 0x166c24181a89973 0x32f636184f49977 0x1c1265fc27b0419 0x53443c4cc186c2))) (q (q (w 0x28ae3618a2a9987 0x2e6e1e883cd1735 0x32e21b0c3610e01 0xf9c26c4cb98966) (w 0x19242ba871c998b 0x1c0e29e8702998f 0x1b6c664c35f0dfd 0x3dc16d46358c6a)) (q (w 0x330c44c4ccb8196 0x2e842ba80089987 0x94c12b83271706 0x25a445f815f02b6) (w 0x32a25c1c6db0d6a 0x211c62e856508c2 0x71466585970b3a 0x1bf4193816102be)))) (q (q (q (w 0x14bc64986950e02 0x211e16d8969117e 0x2e86083854d176d 0x2564654c3e91939) (w 0x3c429e8a4b09ba 0x333e18d88ee999b 0xee43da86791582 0x2554176890b0682)) (q (w 0xfbc1f48bd312c2 0xb6c07883d10796 0x83c049803299a3 0x4fc189831b038e) (w 0xf3407e87448067 0x1b2a049c6ad079e 0x24c019820f8c06 0x152c27c895500e6))) (q (q (w 0x1a3c263853912b2 0x1c9c66884d909ba 0x94c193897306f6 0x57c0ad8b830376) (w 0x25740788ccd10f2 0x2ae2019c2db108e 0x2012049c3d10796 0x1b6c61e47459632)) (q (w 0x326c0198924908f 0x7ca019c93d12d6 0xce4b580330626 0xb940f9c7491009) (w 0x25ac18c80329573 0x13cc24284f48067 0x2e0e35c84f29633 0x4a61ec52f12b9))))) (q (q (q (q (w 0x33c06a89691632 0x14e43804ccd8d72 0x2a2a666cccd19a3 0x7fc6674a8b838e) (w 0xee43da8a5705c2 0x334e16383410d4a 0x226435a85750e35 0xdbc1bd837912e6)) (q (w 0x335e3038c3e99ab 0x242c669872712e6 0xf9c0dd89610626 0x255429e84d910f2) (w 0x6ec6614cd389f2 0x32c6694cc3836e 0x1c0461e8cd501aa 0x2e863598ba0987b))) (q (q (w 0x25646688c3d0025 0x25a418c893d199a 0x333625f859c987b 0x334606580d51065) (w 0x13cc27a84850af9 0x1ab444c8c9712b2 0xc4c4854c9792e6 0x1eec1dc834119ab)) (q (w 0x1c9c2a1870f109e 0xdec356895909e6 0x336466984d699b3 0x1c9c64b814d10f2) (w 0xdec668895d1986 0x25cc06780d50196 0x334629c8a4a992f 0xc6449e4cd38026)))) (q (q (q (w 0x1b3436d8c9719b3 0x14f45254c978d16 0x30f664b8c3c99b7 0x259464bc5fb1539) (w 0x2a6427c821d12aa 0x20cc4ae8cc30e4e 0x23bc19880d50196 0xc4c48582c70636)) (q (w 0xfc42fd85a499bb 0x1b2c29c84d90b62 0x1ad436d869f0dfa 0xdac13f8cdd12e6) (w 0x32c002814d0626 0x24f419380d301aa 0x150c2a68c9e81a7 0x24fc3d287e109d2))) (q (q (w 0x5d40bd890b058e 0x22640ae810706ce 0xf3c1e686b301a6 0x912069c93d064e) (w 0x121466941758ef6 0x256435c84f309ea 0x32c4b4831901a6 0xcc61e80cf01aa)) (q (w 0xce4b58c9b124a 0x292a065c46309b1 0x135a069c4c7093e 0x127c26b40cb8196) (w 0x16c60398c9c893f 0x1c6c0ce8195027d 0x2b0c36789730b62 0x1a8c18c893d0e52))))))) (q (q (q (q (q (q (w 0x56c19483131216 0x3541eb86b302be 0x127c4ac868f0d2a 0x21e428e8c9901a6) (w 0x34e4ae896f117e 0x4b40ce819b0e35 0x22641bc8ba0825b 0x25ca0cac1ad037e)) (q (w 0x1a8c56186cf025a 0x65409f83131216 0xcc4b781410b62 0x1a3c4b582db1996) (w 0x131c4ac86b30d2a 0x32a426e412d924a 0x24f4394812d0a26 0x25bc26389590632))) (q (q (w 0x25ac16d8ccb0066 0x2b040f982e0825b 0x242c163834303fe 0xc6c189893d11de) (w 0x25844aa86a10632 0x4b426c83ef07d2 0x25bc49283d10796 0xb6c665896b0066)) (q (w 0x326c4b5803301a6 0x1ffa096c95d124a 0x15bc5c14195880e 0x2e844b989590337) (w 0x330c1bc83431536 0x5043518319127a 0x35426b8513019e 0x2264065801319aa)))) (q (q (q (w 0x332c09680d5029a 0x326c492896901a6 0x2574019896f12d6 0x1ac42f28b9a819f) (w 0x356324871c81a7 0xef2096cc230771 0x29f4582419d855e 0x32e22d8c3790686)) (q (w 0xca45bf45fb92d2 0x29c40e9815d04a6 0x29f645f85fb0b36 0x2e0e36787251465) (w 0x2b0c28985fb0b25 0x1ab4189890b0d46 0x29f25d0c7250d9e 0x2a8a53ec9730d6a))) (q (q (w 0xde408389ef0d66 0x159c2af889912b2 0x308e2a183cf079a 0x30f63678c571705) (w 0x150c61189730d5a 0x1a8c16383d1079e 0x315c5d08a7c98af 0x326c49283131216)) (q (w 0x25ac067803312de 0x1b2a019c96b19b2 0x2a72067c6b70bea 0x1a8c34445f18be2) (w 0x1ab41e883cf058e 0x14b426e46898d9e 0x24c0ff8ab894fb 0x13bc02784f28127))))) (q (q (q (q (w 0xcb42fe85a4953b 0x3c06580ed02be 0x13d4286840b0812 0x25a408d84c7153a) (w 0xcb635c80330016 0x49c204c40909e1 0xde40db83bc9573 0x1ae42638a9c9743)) (q (w 0x326e3b587a49933 0x13d2196c32d0e3d 0x12cc2ce4c9f809a 0x2edc1bc893c9953) (w 0x41c35981ad03b2 0x7160e28596976f 0x20ca626c6431899 0x1a2c347870105d6))) (q (q (w 0x16ea65cc52f0d96 0x1a3437f82e985d2 0x17f431486cb0d16 0x323407c8c649987) (w 0x56a632c52f13da 0x167462e856502e6 0x197c1f8800f0b26 0x2c4158c650c5e)) (q (w 0x330c65c852f0006 0x5ce4ae841512d2 0x317434785b30d95 0x18bc1f8465f93da) (w 0x14bc4f68c5d0c52 0x1a940498cce98cb 0x36448589610bc2 0x57a049c41518ca)))) (q (q (q (w 0x24c524832702f2 0x2c297882b18ca 0xb1c4ae84150006 0x24e4b281731216) (w 0x143423f84b3001d 0x6a20b9c5970b3a 0xca40058cad0226 0x56c0af8565015a)) (q (w 0x141c2968531001e 0x5e64ae800b12d2 0x31964b481cb02e5 0x21344b986b516fd) (w 0x56449e82530652 0x32b40e981df0a1a 0x56a0acc899117e 0x5042a1850d176e))) (q (q (w 0x5640b94bb79132 0x24c4b7817918ca 0x25644ae800b12d2 0x5cc5db8a128127) (w 0x25544ae800b12d2 0x242a0acc9590126 0x2134344893d061a 0x256c27489730fc2)) (q (w 0x3c250859b0a86 0x14dc29a817712de 0xf340ac850702b6 0x1acc00583cf12d2) (w 0x41c049895512ba 0x2a5a0acc9591132 0x10d20adc80f0f4e 0x1ac0e5843314f2)))))) (q (q (q (q (q (w 0x56401989690972 0x33c4ae809312aa 0x181c4928033065a 0xcb4067809312aa) (w 0x2ab2019c9250066 0x23bc1bd82c7043a 0xc4c18d893d1216 0x152c39186cf0632)) (q (w 0x56661f89728127 0x24e4b786070126 0x2e6c2f18a2312c1 0x87455b87a3101a) (w 0xc4c18d890b11de 0x1ad44b98319127a 0x5ce35986cb0d1a 0xcb44ac80930c0e))) (q (q (w 0xcc0678965124a 0xcc1968959193a 0x24e2a58b828067 0x5de16386a305c5) (w 0x294a0bcc4c7174d 0x1a26263832d81da 0x135a426c6950e01 0x10c2287c50f0a0e)) (q (w 0x1a5454e495b880a 0x326c17b4a798d16 0x28dc49f4b9b831e 0x74c44c88791396) (w 0x143453a48798396 0xce019896a94eb 0x282a2fdc00f0bf5 0xf9c26e4bb7898e)))) (q (q (q (w 0x2d4c2ea4c6581e6 0xb4c26780d696a7 0x164a071c11101c6 0x132c26b4c9b8abe) (w 0x32b62638a2a993b 0x303a65bc00f196d 0x25a42fd4c0f8c52 0x25a465b45fb894e)) (q (w 0x32de149866892d3 0x2a6a4bac07912e9 0x46c2044cb986f6 0x330e2658cc48813) (w 0x332e2ab855d12d1 0x333e2ac86e10a21 0x334e23f84810e39 0x258e0838aa312c5))) (q (q (w 0x118426a86950df9 0x77c2cd4cdd88ba 0x3386296859299bf 0x25bc2c0813919a1) (w 0x72c49e8c571846 0xc4c485859d03be 0x110421e8ce10a5a 0x2592611c92512d6)) (q (w 0x181c2fa895501a6 0x33461bd82f698af 0x258e4b989631131 0xf3c1e685590ab6) (w 0x158c4b14ce18a86 0xf3467089690aca 0x332c4ac8543079e 0x2b0a4b1c6b119aa))))) (q (q (q (q (w 0x25cc35186cf0e4a 0x144c2978c3f12de 0x1ac44b58319127a 0x2b02561c9251216) (w 0x258447780d314d2 0x181c2fe860912aa 0x164c189890b1586 0x25941e883cb12c6)) (q (w 0x24944b58c23019e 0x258e2668a9c81a7 0xd0c39288790b2d 0x24f44858973058e) (w 0x132464a8a0b199e 0x258c4ac86b30a42 0xb6a43cc033124a 0x132464984d701ca))) (q (q (w 0x34c2fd88790a42 0x1a3c290851085b7 0x17ec16d80330d16 0x148c2fd42db81a6) (w 0x17ec36e8c6090f3 0x25bc06986cb10f2 0x17ea49ec96b05b6 0x1a3c43c80330a22)) (q (w 0xb6c4b7893d0d16 0x315c365403381a6 0xbcc10e89650d6e 0x1f8c3ef87a7101a) (w 0x2264083838909d2 0x1acc2ac855b12e6 0x332c23f895912d2 0xf3c1e680330a86)))) (q (q (q (w 0xb6e069896b124a 0x1acc1888ce11215 0xf3630486ca8623 0x17ee16d88ef12d6) (w 0xcc23f831112d1 0x23bc2fd86b912b2 0x34c4b5892505b6 0xb82019c0d30966)) (q (w 0x299c2e440d38686 0xc463d38c1e85b7 0xbda2fdc4cf1455 0x181c38f487981fa) (w 0xf3c2a58c3c9133 0x1acc019895d07a2 0x5643518925058e 0x335444c89590c0e))) (q (q (w 0x5cc35b896482b3 0x256430389250d96 0x33640ac896f1132 0x19e45608cd482b3) (w 0x25544928c571012 0x182447783d102b2 0x5ce1e585fd12c2 0x25721e5c0ed1495)) (q (w 0x5644aa803309f2 0xcc38f89588067 0x22c060403382e6 0x128c3354159896e) (w 0xf3e1f3842c82e7 0x18321e8c64d0cc9 0xff4219490b8472 0x24f60dd83b8924b))))))))) (q (q (q (q (q (q (q (q (w 0x13ba4aac0f1151d 0x131c5d14959881e 0xce019896a92c3 0x13ca4b2c36f05fd) (w 0x4745834969899a 0x1a642dc496f8d8e 0x16f465f85b8951f 0x330a561c6991583)) (q (w 0x1b1c17f4c1f81ca 0x30f636d8c5e9847 0x2d9262bc3090065 0x14bc26a4c61898e) (w 0x32fe29789f0992b 0x15f262bcc5712d5 0xabc1da4cc38882 0x1d462b187509997))) (q (q (w 0x54e268815301ad 0xee2197c155065d 0x1bc2174cd58686 0x10f42538c3880df) (w 0x2d2e1ce8b4a9873 0xadc12e8acf06c6 0x102c61a4cd9857a 0x30d636184f109e6)) (q (w 0x10d424380490825 0x1af42e94ce1885a 0x190c35e85da99c7 0x339e018820c99cb) (w 0x9de2dd85b904ee 0x18a452486fd0d26 0x1724145822499d3 0x6dc42b42258b8a)))) (q (q (q (w 0x19bc17b45c5837a 0xd6c5fb46758cea 0xca40af485784ba 0x1284256800e82bf) (w 0x31661cd8c5897ef 0x9fc675c32504b9 0xb8a676c7010dfa 0x133462448bb9176)) (q (w 0x44c50a4c498d7e 0x33c60af81a299df 0x33ce2238575171e 0x2a16367834f1509) (w 0x28ba67ac11d09e1 0x2ebc1034a2f8a5a 0x1e1c39d87730212 0x9a437b47738f12))) (q (q (w 0x275c52b834d05c2 0x79c0f580d284d3 0x33de35c8b0681a7 0x1eca069c6a301a5) (w 0x181c46142db85b6 0x1abc1fa85c899f3 0xee267dc1ed03d2 0x131c6624cfd8362)) (q (w 0x12fc0ee80be99ff 0x340e3178a309a03 0x33e2682c52f176d 0xbe267cc5df19f6) (w 0x1af45714cfb8f4e 0x2372684c6431a0f 0xc1f84d0b8626 0x17d467c88d29a1b))))) (q (q (q (q (w 0x1b3c2a5870a99f3 0x131c2988a0a9a1f 0x344e3218a3e9a23 0x22e468ac31911b9) (w 0xb8468588b10686 0x22c435181e703d6 0x233a68bca571a16 0x19240b94d198bfa)) (q (w 0x346e18c88b882e7 0x237467cccf9187d 0x22c445c8ab711ca 0x1e7c45a88091a16) (w 0x345668a81e91a2e 0x345668a830911b9 0x298268bcab711c9 0x2adc68d4a618662))) (q (q (w 0x36416f879113a6 0x135c45a88e50662 0x1a3c35d86b50e02 0x7a429786cb0d16) (w 0x238468588b103ce 0x14f44364d1d9a2a 0xb8419883410e02 0x1e7c5568a570ce2)) (q (w 0x1c9c2a58a9706f6 0x1aec35a88b511ca 0x79c0f581e90d16 0x34544708d0b1162) (w 0xc6445c8d1d1196 0x36458a48cb8d96 0x4fc0e488b8962b 0x1541d680d9111a)))) (q (q (q (w 0xb9417080fd020e 0x324417c8bcb1722 0x7a43d387810e92 0x342c45881e703d6) (w 0x232c18488b50bbe 0x345a5c8c31b115a 0xb843c889d319f2 0x1bfc18c83311172)) (q (w 0x22d40f581e90d2a 0x203c68a88e10612 0x2e4440285ab0c3e 0x232c2ef81e703da) (w 0x22e668588b10d4a 0x1b2409c8cf311c9 0x3f468588b1156e 0x346c0f581e905f2))) (q (q (w 0xbe4083888d015a 0x7943c8800f13a6 0x39429c852705ca 0x136426a80d901e2) (w 0x16b41ed88b9065a 0x7ac0f48b91100a 0x22d40f681e711ae 0x177c68a88e10612)) (q (w 0x342c45886a51196 0x2dda0f2c8cb1a32 0x213441946c98c96 0x11fc2ce488d8a5e) (w 0x7960f288dc9173 0x1abc46985f5187d 0x79446e86ab11ca 0x232e2fa8c4c83cb)))))) (q (q (q (q (q (w 0x22d246bc5130795 0x105c18485c90d62 0x1dfc40182410b5a 0x7a43c8879714ce) (w 0x22c435281ed03ce 0x294c43641e99a16 0xb94470834101b2 0x1a940f480d305c2)) (q (w 0x17d446788c311a6 0x1c7c2ef85fd0c0e 0x342c45881e703d6 0x34e0f288c7098e) (w 0x346c069831b1159 0x79606c896681a7 0x19520f3c1110bf5 0x7a6332866d0902))) (q (q (w 0x7ae0ee84bf0b35 0x23720f6c4c71065 0x1adc2e740d381a6 0x66e263819a8b9f) (w 0x4aa2fdc45f19b9 0x149c415412b8d8e 0x21b6359893e9057 0x20da2d7c6a50b5d)) (q (w 0x2c63a48378362 0x11262248c38915b 0x343a458c6a31509 0x3cc5c248b58e46) (w 0x231e0dd8ac49187 0x309236ac6bd0da9 0x6dc38948cf8e4e 0x20be352882e8e27)))) (q (q (q (w 0x3032469c5e317f1 0x1c8c55848dd887a 0x23963938a9291c3 0x15ee2bd84470afd) (w 0x15fe2eb868d0bb5 0x302a2ebc5e317fd 0x1c8c45845db8996 0x22d635588b49163)) (q (w 0x1c4a221c4430da9 0x17f467446d58e4e 0x238635188e08e27 0x16b249fc0c9165d) (w 0x259e2d081ff0d4a 0x293a542c0131825 0x293e29e80f913d6 0xc7c06280430f35))) (q (q (w 0x8fc17282e1050e 0x1e043a48ab505f2 0x87435882c70f4e 0x98c170431f81a6) (w 0x1e043a4831f047e 0x8fa18fc21d058e 0x178c142828d1836 0xa162eb821d0d62)) (q (w 0x7c02180c50e75 0x274c17285ad05f2 0x1dec3bc8a570cf2 0xbbc01982c70d4a) (w 0x178c0ff86b10b42 0xb923cdc0d3043a 0xb1c3a4831f0032 0xf8218fc2ef0066))))) (q (q (q (q (w 0x6c20b8a9388ae 0xc7c40285ad0b56 0x1e243e1879b0482 0x8742f185c90d4a) (w 0xb1c14285a10d62 0x34c2eb861103fe 0x1b6426287ac8f37 0x1f343e083e0898b)) (q (w 0x13143c743e188ae 0x115c132879b07c2 0x20142d685ab082e 0xbbc01986a5063e) (w 0x8fc2eb861108ee 0x178c2e482410072 0x34c2d086b1043a 0xc7e10282e48073))) (q (q (w 0xf8631882bd0cd9 0x1c1220bc5a50d3d 0x7cc2d644c588ca 0x171a36cc6a505ca) (w 0x16d41f8478f955e 0x1abc4d945b58062 0x1b6c360869e8f5b 0x18c41b287048f83)) (q (w 0x2ac62af81ea955f 0x12e429881d90b39 0x46c08887f083b3 0x2c2460c82f8958b) (w 0xb3c17c4b2f8d66 0x1acc4c84b858202 0x1a8c4724b91926e 0x165a472c2c70686)))) (q (q (q (w 0xd1c37848b99172 0xa7413e8cea9797 0x69451e8183030a 0xbd4020810a97f3) (w 0x1242784bff85ee 0x10045964c0b808e 0x41c1794b2d8d86 0xfa40374c0d8712)) (q (w 0x12d4254800880df 0x2d1e0698b46896b 0x2d620a3c0d3028d 0x34c59a4b5981a6) (w 0x22f606988bc966b 0x1cba5c6c0d31719 0x34c000472f81a6 0x1cce06987328003))) (q (q (w 0x1cd239fc0d30e7d 0x34c39d473581a6 0x1e2606987888e77 0x1e2a04ec0d30139) (w 0x34c3c3478b81a6 0x1ce606987388f0f 0x1d62127c0d3049d 0x34c5f4475981a6)) (q (w 0xac606982b097d3 0x22ea3e2c0d30f89 0x34c3b948bb81a6 0x1dce07383d881a7) (w 0x24c233dc67b15bd 0x146c2c64adf8d6e 0x16a422c858c9827 0x80c3ac83dd092e))))))) (q (q (q (q (q (q (w 0x260c4d4863b0c7a 0x17e430586011366 0x1ed43dc86790fee 0x177c30887270776) (w 0x384075896c8777 0x19ec0db8ac887bb 0x1c9c2a7870f0ce2 0x292c4c84c1b8702)) (q (w 0x12742c684f90a26 0x1d403c88651306 0x78c2898856984b 0x126c0fa813f0b1a) (w 0xacc31488650b76 0x18ec125843b057e 0x80c11383bb1352 0x1e1c3bb825f04c2))) (q (q (w 0xa2c39a873b0e7e 0x3f40628103042a 0x309452c8bfd156e 0x6241d589bb138a) (w 0x273c38886110b06 0x1b5c33e86710a8e 0x8e406c854f0e1e 0x1ecc4e9801d03ee)) (q (w 0x306c1dc87b90fee 0x315c39381b70702 0x64401d873e844f 0x3740b380db031e) (w 0x63c01d81908777 0x89c3ca82e090af 0x153c33d870f0ce2 0x6dc5fa87270702)))) (q (q (q (w 0x15f2113c3810e4e 0x135c24287958a06 0x13d436384c709e6 0x1b1c08e8bf5898e) (w 0x2a92612c5830e0e 0x331434c8c398bfe 0x276a626c4f91306 0x24dc5fe80c50206)) (q (w 0x26a46268991184a 0x315c48081ff03f2 0x1c44308867b0312 0x1c9c2a7870f0dae) (w 0x1ecc4e980d90702 0x295c170801d03ee 0x6dc11383b90f6a 0x153c38786710cf6))) (q (q (w 0x89e60d83810e4e 0x304a612c73b0f11 0x2840a484fb093a 0x1d4c3ae87cd0fde) (w 0x1faa3aec7350e7e 0x304e27d85ed0f9e 0x313618d8c8511f1 0xc6c63ac30911d5)) (q (w 0x314063818e990b 0x5243ad8754818b 0x7e464240c781be 0x1c3c36b86110e72) (w 0x1c440db8193051e 0x526393854f0702 0x172410181f91899 0x125c20c803d028e))))) (q (q (q (q (w 0x18e427d875d083a 0xf623d828f0c22 0x1d4c3e6849b0141 0xf4274803f0e6a) (w 0x59c2c681490fca 0x64c147847b018e 0x18441ca88cf031e 0x299c3ec801d0cfa)) (q (w 0x151c3b381b7018a 0x153c38786d70e22 0x89201ec3810e4e 0x18fc10181f90bda) (w 0xfe41086110f0e 0x28610385e90485 0x16a20a4c8110ede 0x524112c1ff0bd6))) (q (q (w 0x93431e82890516 0x114c24d8063007e 0x184423a8b630f9a 0xfe40887bf0e9e) (w 0x1f340a4c47b0321 0xfc2c6851b02ce 0x41439a873b0eee 0x19ec43684f909ca)) (q (w 0x19c42a387110c22 0x1c9c38786d70cfa 0x6dc062875501be 0xfe00e83810a9e) (w 0x59c1dd81490875 0x31320a4c6110a36 0xa245e38beb0b52 0x10c020863f049a)))) (q (q (q (w 0x1f343c68735103e 0x107424b841b083e 0x13ec0a4858d08ea 0x1d543f280df007e) (w 0x19f433886110c72 0x273c2a3870f003a 0x6dc06287270e22 0x28201fc3810a9e)) (q (w 0x93431e8289044a 0x7e460980428143 0x2843c3863f0406 0x1fac3e587710f9e) (w 0x125c22884fb0fce 0x163423a878508a6 0xec0c880c702ce 0x1cbc0828041006e))) (q (q (w 0x184401e803f0f7a 0x299c00e867d0ce2 0x1d9c4e981b7018a 0x1c3c36b87110a8e) (w 0x315c1c087270a9e 0x1ee433c877d0fee 0xee43d987b50f6e 0x306c1c08727036e)) (q (w 0x19ec0db8ac7044e 0x1c9c2a7870f0ce2 0x3645fa40378702 0x24dc2c18ac9023a) (w 0x1ab418d803b9322 0xdc353866f0d56 0x1c9c0db854f0cf6 0xf638381890702)))))) (q (q (q (q (q (w 0x23d201fc3091261 0x24ba021c98b03fe 0x320c18488eb03fe 0xec01e8ac7007e) (w 0x19bc35586a90d5a 0x19ec31c80370d4e 0xe040c487070e22 0xde0db854f0e4e)) (q (w 0xdc01dcbf1109d 0xde0db87270702 0x259c2d584570655 0xf60ff86a50b42) (w 0x28613d826f0ccd 0x1dd2062c72f0e9d 0x2aaa063c2070e76 0x3c40e41498d6a))) (q (q (w 0x81e4ce80130012 0x89631784af0cc5 0x299c17c86850b8d 0xe5623184c4844f) (w 0x2b8a172c1ff05c9 0x117c21743bb8d92 0x32c6498025083b 0x1a5c37e441f87c6)) (q (w 0xa0413f818688a3 0xb8c00e80c684ff 0x95c1b540c785c2 0x28dc4e5446384a2) (w 0x137223ac37905ee 0x175224bc3e901e2 0x7fc12244c58bde 0x175402885d28bd3)))) (q (q (q (w 0x17b610e8ab48bd7 0x1ae464c84c712b1 0x270c35a87188d93 0xe14135879a8e9f) (w 0x1aa416385ed05c2 0x1de453389d314ae 0x7fc3bd86790b56 0x16aa3a9c5e30b42)) (q (w 0x1d4c11f47458e8a 0x7860f0859c8eb7 0xb1c1228a9f05c1 0x2f9a3aec6a503fe) (w 0x9c1f8476f8f16 0x16ec67385b88ee3 0x186c30b82550eeb 0x1dde18c89ba84ab))) (q (q (w 0x18644dd85f50b9d 0x131c64945cf8c36 0x9ac2d5461b8a5e 0xc6c4dd426784ce) (w 0xccc19f878a84d7 0x1e3651383b68f0b 0x1d6a12ac31304a9 0x178c10e81ff0d4a)) (q (w 0x1d6c189891a8eb7 0x23fc12a89a70f7f 0x95615185cf1362 0x1f3e16482cb1719) (w 0x9543f3c3091269 0x18a12ac9bb04d6 0x13e44c74063818a 0x96c12c83a70ae6))))) (q (q (q (q (w 0x30fc4dd40c58eee 0x31212ac2551386 0x1ad438b87190612 0x3164dd86190c3a) (w 0x95406289811375 0x9ae5e482f4818b 0x1c5c2b38309074d 0x26744dd86b50e32)) (q (w 0x96430c861d018a 0x1efa062c77704b6 0x1f9c2e789b10546 0x269c47f80c51386) (w 0x95430482550bfa 0xcc41a189be818b 0x4fa12ac6170c3a 0x26ea12cc4f518ce))) (q (q (w 0x14409540c5818a 0x327a095c2350466 0x1e2c412425b80a2 0x1dde028840e8b9f) (w 0x18741b7837b0e9d 0x1864332461d8c32 0x2cd2062c0c50c2e 0x3b42a045158a2a)) (q (w 0xb8230bc4d509b2 0x1a941704619943a 0xdec617474f83fe 0x1f9e51a83b68f7f) (w 0x18623f5c04b081d 0xb1c30cc1ff0d4a 0x1ac42f682551023 0x253449a891b0c3a)))) (q (q (q (w 0x269c18c83090626 0x17d42fe88ff1362 0xb82062c0c50c12 0x1ce440a42558592) (w 0x207639d8be88c3b 0x132c16b811f15f1 0x11561ba8454823f 0x20863c3821b0e69)) (q (w 0x233e1bf83750f11 0x20ea47fc02709b9 0x194677491b81ee 0x25363618b06926b) (w 0x1cd22e3c67d0b8d 0x8ec55a49818212 0x43ab423b876e 0x2064195400197fe))) (q (q (w 0x6f40ce432b8e6a 0x206602581a28eaf 0x1c72062c0c51375 0x263e32185670746) (w 0xb7a4cec6230ddd 0x2dfa4d3c1ff0682 0xb7a4d8cbe306ba 0x26724ddc33f0406)) (q (w 0xb343c4499d868e 0x270e00c8bd6937f 0x91257cc5f719c9 0x7e44ed4b6384ca) (w 0x8fa4edc1ff058e 0xdec178835104c6 0x190c2d18ce285e3 0x74c52043518bde)))))))) (q (q (q (q (q (q (q (w 0x2f2636082fe971b 0x1e1a12ac33b04a9 0xed25ebc37306fa 0xadc1504be382ca) (w 0xbd4190882897cf 0x2fa661e891e8643 0x13125f8c5371719 0x131635e85a30c86)) (q (w 0x16e25fac21d0b95 0x17bc2dc4bff8d26 0x2e560808b949827 0x1cfc010801b0481) (w 0x168c6094021970a 0xe3e062838e9827 0x29212ec0c504b9 0x3141c940a5818a))) (q (q (w 0x28fe0628a3e8727 0xd8a1adc0c506b5 0x3141a94363818a 0x2b360628acc86a7) (w 0x2dda1cdc0c50735 0x3141ac4b77818a 0x26062800886b3 0x4a007c0c5001d)) (q (w 0x3142ec4013818a 0x30460628c108bb3 0x300260bc0c5182d 0x31460a4c01818a) (w 0xaee06282ba982b 0x2f825b8c0c516e1 0x3146764be1818a 0x30be0628c589837)))) (q (q (q (w 0x2fda626c0c519b1 0x31425a4bf7818a 0x2fe60628bf8896b 0x344a542c0c51509) (w 0x3141dd4c59818a 0xc861668320818b 0xeee0fb82a3047d 0x1e22641c0091045)) (q (w 0x4c3f64c8586ee 0x12845fb80091923 0x3c40b4c9f895a 0x320a66cc0090026) (w 0xf62641c013001e 0x328266ec0090026 0x33961ac8ca1874a 0x972674c5a10b55))) (q (q (w 0x33c40d44ceb874a 0x1bda056c113015a 0x1a041704ced8686 0x240078c9099df) (w 0x31c13083b69923 0xd244384cf185c2 0x33be67786f099e7 0x16b267cc64b06b1)) (q (w 0x33945044d0b8b42 0xacc15c825c99cb 0xe7c1cc825c9a1f 0x2b8c24585788733) (w 0x1744209439f971e 0x3c00a45d180a2 0x2fe2689c0090026 0x80c1704d15829a))))) (q (q (q (q (w 0x3c66e4d17867e 0x346630f85aa99bb 0x3456008810d1a29 0x320a31fc28d0c7d) (w 0x97268dc55b0aca 0xeda569c39915a6 0x18a45ff4bc5978a 0x19525ffcc5f0c02)) (q (w 0xaec1e34d1d8946 0xe861d08c1a9a3f 0x25b2104c20915b9 0x23c256ec10d0226) (w 0x2b3c5a54d218a4a 0x14d44784b4b84ba 0x23c2691c5630ab2 0x19343344d258aca))) (q (q (w 0x34a62b688f09a4f 0x34ae31486010b75 0x13a23ecc7d909d1 0x13c40c4d2d87e6) (w 0x34be145870c9033 0x3482698c57f1365 0xf942e04d218a6a 0x158c47845c18c56)) (q (w 0x15d46944d338ab2 0x34d61ce8d0e9a53 0x104a5e2c37f1789 0x34de218843508fa) (w 0x34e63dd874919e1 0x1fc269dc68d0b79 0x10ba69ec113021a 0x18743124d3f8912)))) (q (q (q (w 0x350625388f08c3b 0x350e5b789f90125 0x22e42ad84b311e1 0x21b26a2c59d0b2e) (w 0x1acc4984d47858e 0x159c0e24d498d5e 0x60e0a88182838b 0x352e291853311e1)) (q (w 0x972668c2c719a1 0x8946944d4d8c62 0x1b6c5aa86431a9f 0x32161b88c849aa3) (w 0x34aa6a9c35b0e01 0x299c01c4d2b83de 0x276e0fe89da9aab 0xe144ed82f105c1))) (q (q (w 0x1e9c3c087490bda 0x17f44d242f1858e 0x1e046aa49db8bea 0x7fc2d588050ffa) (w 0xe3a6aac2c70b42 0x274c19046358c6a 0x1c642458b8e8643 0x29844174d578db6)) (q (w 0x19142bf482f85be 0x356e318838e9ab3 0x357e6848d5d9462 0xaec6b0c6450cd5) (w 0x1b7436f88f1180e 0xf946738cc911be 0x168c31485b90b76 0x140c4784cc98be6)))))) (q (q (q (q (q (w 0x358e08388a699cf 0x190c6848d5b0cc9 0x179c4d44d5b96e2 0x359e035896c9acb) (w 0xf9454284a30cd9 0x16ec2dc86dd0576 0x18a45a78c0f0d26 0x19463288d06950b)) (q (w 0x2d62683c6cd1559 0x356a5acc1710106 0xff42bf4d5b8bee 0x6842ad8a029ad3) (w 0xe3c3284d6b8352 0x26a2328cb7706be 0x17fc5424d6d83fe 0x35be1c98d1e950b))) (q (q (w 0x4c004800f0fa5 0x32ee2b28cba9ae3 0x3562607cc0f0575 0x128c6b04d5987fa) (w 0x23c41fe85d89ac3 0x1a2c46f86dd0df2 0x1be61ce825c8bb3 0x35ce2fa85f71305)) (q (w 0x35d631882710cc9 0x23c2593c2b7164d 0x6140c38151011e 0x359e0398d66811f) (w 0x30ba653c645194d 0x35de1ad83690c96 0x200c674c5e319d1 0x35ee32686629af3)))) (q (q (q (w 0x19ea6becc3f136d 0x2a641dc8d7f946a 0x339c38d4d8186f6 0x18bc617839b0c92) (w 0x237c51887010c62 0x30ba673c6c10db6 0x9dc5a74d838cae 0x17f4314868b0d1a)) (q (w 0x360e3188d8284ef 0x1c3c38583751669 0x33ae1ce8cea9b0b 0x4fa6c3c9f71465) (w 0x17bc63d4d89822a 0x10e4422861298f7 0x15b42ba8d708873 0x211654588688c27))) (q (q (w 0x1dd637e86930ee9 0xdaa6c5c1d30b39 0x7e41704325864a 0x35fe6bf8ac886d7) (w 0x17026c6c06512d9 0x17dc6ac45c18bfe 0x259e2f189669ab3 0x2e525c2c6b31709)) (q (w 0x1ab46684b958d66 0x34ae0fa8d2a99a3 0xc7a653c5f7194d 0x1ac42f6431f8d4a) (w 0x18e62b80628bdb 0x345a5fac6b117e9 0xd8c5a54d178d4a 0x2d2e3518c4e86c7))))) (q (q (q (q (w 0x9a2627c6a319d9 0x2c05642698d46 0x2b60df8bf88017 0x26c201ec5e30079) (w 0x178c6aa49b1872e 0xe60ff803897f3 0x361204ec1af0139 0x1acc0694ced8d52)) (q (w 0x1d4e352875281a7 0x3452005c4470015 0x1a945fc4d1581c2 0x2dd60d68b7497f3) (w 0x1c0438286df1a99 0x19aa6aac35b1a9b 0x363e2518d858c9a 0x198a6bccd790f2d))) (q (q (w 0x33a41ed861f19c2 0x364650e85ec99c3 0x364e533877f0071 0x2fd26cac31911d9) (w 0x1e7c40482f909ca 0x13942e44bf5843a 0x1abc3cf880905e6 0x36663d089ee9b2f)) (q (w 0x366e345869705fd 0x1c72692c55b1a49 0x34d632481731a6a 0x10ca6aacca11aa9) (w 0x2d845694d9d80d6 0x12840044ad38732 0x30642e444a1895a 0x339c67c8c2e895b)))) (q (q (q (w 0x35425b0cbdd11be 0xa441184cf98bee 0x35462fb8d591ac2 0x221a6bfcd7f0771) (w 0x1b409f4d9f8682 0x352c6928b409b43 0x35160e58d450a66 0x1dac3d98be3031d)) (q (w 0x2f8e0d887a513a6 0x1f7c3d3880d04d5 0xc44621426b8fc6 0x34d2188c37b0c7a) (w 0x353c38e47df9a52 0x1bfa1d2c64b074a 0x190c1cd86311aea 0x29723f1c6db1a12))) (q (q (w 0x18a463d84c5048e 0xd645cc825c848f 0x239c3218b5c94bb 0x20ba5aec1f103ea) (w 0x20be0ff8a570cf2 0x22ea57bc4cb15ed 0x1a944dd82df040a 0x1c0429e887c9177)) (q (w 0x33725ccc3310682 0x294a69ac5270a72 0x355a6a7c0e70996 0x14f466043918722) (w 0x368e01684dc9983 0x257e36d895f13e1 0x369604380f7030d 0x15946d3c0a90351))))))) (q (q (q (q (q (q (w 0x280e50181a09b53 0x23c26d5c47f017d 0x23c26d6c5270a72 0x36be34a86dd174e) (w 0x14f429385391a25 0xcd41a287889a27 0xce41a587889b63 0xc7c1ef8a4c9b67)) (q (w 0x11741f84a4d840a 0x2bb60738aec9b6b 0xb926dbc0e712d9 0x19446af42e58d4a) (w 0x357e64b89788ca3 0x135a6a9c53d1aa5 0xabc1224db98d32 0x3c00983d29b77))) (q (q (w 0x36f61f783eb089a 0x305400983d709b5 0x3056226800f0012 0x34e0ff81f901a5) (w 0x7541e18aef0725 0xcc16380d283ab 0x11042bc40d385de 0x14e46414393887a)) (q (w 0x9c05c4aef8a4e 0x1d5406f4dbf8056 0x2ad206fcc570e5e 0x35aa3aac387042e) (w 0x12342ca4d6b8146 0xfbc25a8c1515f6 0x132426e83ed0056 0x36244f24afb89ae)))) (q (q (q (w 0xbea6c4c02b004e 0xbfc38086fd05aa 0x28c05c42d59b36 0x2ebe0848bae85f7) (w 0x11341eb83d31929 0x12cc00780090026 0x29042ce88b91056 0x3645c44d9b8a5e)) (q (w 0xb7a5c4c82f11b6 0x35ba58ac8db162a 0x1c0438286df0c62 0x36c06e873a9adf) (w 0x32561f88c949b83 0x22f254fca9f05bd 0x37046d948bd806a 0x1e363c6874e9b67))) (q (q (w 0xb926e0c2c70e9d 0x2e6c3cf816514ae 0x41c16389ef1b87 0x24dc1c48a051b8b) (w 0xcc454289a90606 0x74444388df0d56 0x371e4a781c9114e 0x26a430cc61913dd)) (q (w 0xb1c16e82391992 0x372649b8389126e 0x7246e38303114e 0x6126e3ca05129e) (w 0x221c0a080ed0a7a 0xe240838dc51736 0xcc449b82c70d56 0xff46ce8d509b8b))))) (q (q (q (q (w 0x35462938dad180e 0xcc46e28d6f114d 0x15fa6e2c8df0606 0x108c1e9822d845a) (w 0x132426b84d501ca 0x363c112866b11e2 0xd545bb82bb0c8e 0x37146e488a71ade)) (q (w 0x371c1818d51092e 0x281411c8cc91352 0x237c4c1894f1ae6 0x162c27c8727019e) (w 0x1d3a112c2dd0b0a 0x30f438089a90662 0xb1c36d82391aa2 0x108e46f87e3126e))) (q (q (w 0x5cc1148dad1835 0xed40fb82a30496 0x34241b786db05c2 0x253c3f18937058e) (w 0x26a435288df1ab6 0x27343804229848e 0x8a4123c3310682 0x1ecc211890100f2)) (q (w 0xbdc3cf89d314ae 0x2e4449b8107058e 0xdbc3f188a7129e 0x34246b98cf91ab6) (w 0x1b6c4c188df09be 0x8942c584f9138e 0x32744b64225819e 0x92c0b9804d1b5a)))) (q (q (q (w 0xed45b381f70546 0x295c3d9813f05c2 0x2c443cf89d301b2 0x137c0c4837913de) (w 0x24dc16380790c16 0xc9c69481a4809b 0x306c56e825d0c5e 0x125c4af89f10e02)) (q (w 0x36b2114c6db11be 0x8a4211c5390fbe 0x1f7e30588df074a 0x13a44d483f3143d) (w 0x1e9433986a50fc2 0xde408389ef009a 0x1e430587df114e 0x132426b404d926e))) (q (q (w 0x23c43efc1390ce7 0x5cc6d689f10c5e 0x34a438e47e38c16 0x27c232dc62f0cb6) (w 0x78c1ce865b0846 0xafc1598d0f1aa6 0x182c36d88df0fc6 0x1b6c12383ab009a)) (q (w 0x7fc6bc874e809b 0x27c44d4861f0d4a 0x7fc3a2439d987a 0x26a435285e30b42) (w 0x198c151861f0c52 0x8fa211c64902e6 0x295c3bf8d970762 0x16840ff874f0f2e)))))) (q (q (q (q (q (w 0x108c2ef85ff1352 0xe742938dad180e 0xb1c0268901043a 0x13636d8247126e) (w 0xb141cf84c90f81 0xe741148c1b0b4a 0x1b6c4d988df187a 0x9c461742298d82)) (q (w 0x1bec60386490cd2 0x339c46f85271b5a 0x31b432c8432873f 0x30bc6c1813d05aa) (w 0x27c460d8229124e 0x24041cf849712be 0x339c6bb8463060e 0x1b6c123804d0d82))) (q (q (w 0x137c1d58727138e 0xb742c2858b0b06 0x26cc27c898311be 0x189a026c2250f5a) (w 0x295c5338bf5050a 0x26a40ff874f0f22 0x11c421185df0bfe 0xe742938dad180e)) (q (w 0x24dc10e82c7138e 0xf4534879a8453 0xd2c19c8a851352 0x1ba449b82290662) (w 0x271c640888711be 0x1f243de8a050606 0x1ba4395885310a2 0x363c6d6403d929e)))) (q (q (q (w 0x2a141af87748453 0x1c246cb42478c52 0x16843a78a5717ea 0xa1610e82c70bc6) (w 0xaec5bb8229048d 0x17fc46f8a8506aa 0x219402e8bf88453 0x371438281db0c3e)) (q (w 0x8740ff85e30482 0xb92123c3310ea6 0x1d243aa8baf1b66 0xce43cd880f0f4e) (w 0x98c123853d110e 0x24dc163875b050a 0x8a44d483031372 0x253c01e8a050472))) (q (q (w 0x315c2c2858b009a 0x26cc27c898305ba 0xe4201ec2250f5a 0xec455e404d8d82) (w 0x1e5c52b877f1b2e 0x2412114c5a1043a 0x91e50287270636 0x33a2131c31912a5)) (q (w 0x1bfc404861f0cf2 0xd2c19c83310f36 0x21dc35281ff050a 0xcb44a48923128e) (w 0x1a3c34582630632 0xa1636586bb0d4e 0x8a444583410e9d 0x26b419682c70bc6))))) (q (q (q (q (w 0xa143938d7d1276 0x1aec123823904ee 0x181c61f86cb0d1e 0x91e01e822505ba) (w 0x17f44bd82290e9d 0x30fc52d8b990bbe 0x250439389870db6 0xc2449482c70632)) (q (w 0x89401e824712fa 0x2a3c662403d89f2 0x89631483e70bfe 0x2f8c6cb876116b1) (w 0x229c083837915c2 0xadc24788650aea 0x11c433482a3052a 0x36b437d8429084a))) (q (q (w 0x221c4dc8a0b16a2 0xa0c5b08937149e 0x8a646f83590c96 0x10ac15780bb10c9) (w 0x125c26e83b5012a 0x19a44e986fb0f66 0x229c1b7829315c2 0x301c2bc8393091a)) (q (w 0x13244ef884715c6 0xd6432582290d1e 0x253c5ee8a4f09be 0x24dc10e88df0616) (w 0x26a42d085e316c2 0x8441764229844a 0x91e34786911402 0x189c0a282a90b9d)))) (q (q (q (w 0x63c1da8289050b 0x20343b587b30bae 0x2b843d187a513a6 0xdbc2ba88a7020e) (w 0x19241238ae31556 0x26e41148ba508e2 0x8e45ee8a4f110e 0x8944d4830b129e)) (q (w 0x271c5b08937043a 0x50c5a380628453 0x17240c7820107f2 0x20343b5823f0486) (w 0x2b843d187a50efe 0x2aac2ba88a7020e 0xd145d282470c92 0x315c19883af0766))) (q (q (w 0x293c44389831372 0x8e426f8b9117ba 0x178c5b08937043a 0xed2031c9a90b42) (w 0x175c23b818f050a 0x274c406876b0f66 0xde457087a30f4a 0xa0c1d288a7020e)) (q (w 0x63e10e89c71372 0xb0c242806f0421 0x19240b98aab05da 0x36b412382d1180e) (w 0x29741ac8c110a4e 0x315c0318229031e 0xc2c4a78a4f110e 0x24dc5ee86db11be)))))))))) (q (q (q (q (q (w 0x26a411c89c716c2 0x1752031c983044a 0x297426b82970d32 0x34243218d731aa2) (w 0x8e403189b30d7a 0x271c5b08bdd142e 0x291c185894f0e4e 0x160c46f891d1306)) (q (w 0x16142c584f90b0e 0xc4c4844063807a 0x1c9c490418f8632 0xc4c303818f187e) (w 0x894189890e844b 0xf627c803d00c6 0x1f12031c0dd063d 0x1352112c2df0596))) (q (q (w 0x37401c42298992 0x295c3bf880d05ca 0x91e163879f0f46 0x1b643cb877f0041) (w 0x2e1439980dd063e 0x178c2d08247175e 0x8610e82c703fe 0x19246d6851111e1)) (q (w 0x1b6c5c7871d0d1e 0x1c9c4a742859876 0xc9c1424289938e 0x1b6c4af8c1b04ba) (w 0xe3c062428591be 0x1ad46ae80c586be 0x18c4138866885ab 0x248c1a08874863f)))) (q (q (q (w 0xd7e23f831e8673 0xe3e1288253074d 0x1bf46498c4109a9 0xe4e12385ec8723) (w 0x1e043a489c305c9 0x7fc5fc8ce9100a 0x87416386a50bc6 0xac402e8734873b)) (q (w 0x1d5413283850f0e 0x2ad41208b85175e 0x1d6c2f18247073a 0xb1c359821d0ea6) (w 0xe7e0ff82ef0066 0x1b2a1d2c6bb15bd 0x1d3a1d8c5fd04ee 0xece163839d167a))) (q (q (w 0x1d242f683af0e9d 0x2baa1d7c2c70f4e 0xd821fccb09100e 0x1a3c1c843618a7a) (w 0x1b746de44238d16 0x235223bcc5f17fe 0x13722bcc1f51196 0x77c6cd458588ca)) (q (w 0x136c1ed85ae8b0f 0x267a2c5c6950c3e 0x346437e45af807a 0x2e243a786950d0a) (w 0x17260ff86790a5e 0xcc4646858b0e01 0x14bc41780d90b92 0x161c2d7458b8cf2))))) (q (w 0x5960b282e48b93 0x19a20f9c1f305bd 0xaec69345cf8916 0x2aaa32dc35516ee) (w 0x19243608c2f06be 0x6bf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(4,119860593524869),(5,8191286701821508419719),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(16,556767253001527639625914131648641593843741),(17,515044718053547161499015979150),(25,1491011),(27,4685909879624235917343),(28,7261835529744121302002566739337220),(29,14130782456952109105184),(30,139096878751831),(31,136904633532470),(33,8412679160296561352741),(34,128450951049373550557331463),(38,1148557007093506231),(41,64987179143083960426365063),(49,11363649242107862032389),(55,936859236700397701),(66,24483625863555102978187268),(71,5030582337589516297595698359279764),(73,115457101809195093984813111),(78,389300641935232441916208542080267184160785),(80,1071984268623061157),(82,4422080338314117699579800034803847),(86,549711874340248885204465402004),(88,549707643026093256057979797638),(94,871548476862227120909902413841),(98,9408979023550479835298),(99,419247151880939454853230208444748456411142),(101,14094540948),(103,2040039),(105,421967749017621098016838501415330152333316),(106,140202632405182),(111,126112335646474244),(113,118209647952019),(125,815243901531111464),(143,100615985537171),(149,1035946123473518759),(150,2596440602764017399259205999001622),(163,2150128559605231334346751075393563),(164,1148557009912447198),(169,8080475631340185878675),(172,7563957791726800871560),(173,13245334237813953413158),(175,981889732597473426),(178,762601591827481013987880181787),(185,1148545462221480112),(186,15348159470078624301064),(187,11363757332347545362452),(188,139102650998985),(193,66499000473372251483439244),(199,16710631476),(202,1148544913002610895),(203,62870636590030026458628232),(205,1148554808607236246),(206,96718788228421267012976657),(226,1148541614802854045),(234,515041394060900506934109675662),(236,123708548587677),(240,1013430876397641873),(242,14093426709),(243,127008023060627),(244,9372008966515296960686),(245,15101313169),(246,139103322169492),(249,1607818055877165076),(259,1008926177124515936),(260,9335097462319832473769),(262,810742502202318980),(263,136905708314825),(264,1026915284316102788),(265,1026919682362613892),(274,6247170346573896542368153249021958),(275,8377402724799867251619418779992086),(276,14765744324),(278,8781695141206178521223),(280,819750800968704134),(281,1035927981531660455),(282,1035923583082487942),(283,1035927981128999046),(285,435612939840078501487211919295455374417957),(291,93997782959210404992327709),(292,100067437764742),(295,1769972931565568044),(298,11363757363134139375652),(300,4990042279903893563866238705385620),(301,1108003719927357575),(302,102266259734690),(305,139654687866944),(307,107598678058756990325727277),(308,126035239624308495621701677),(309,849262534098836176721727119398),(310,126034501461787381667758092),(314,8449626707038779580580),(315,9335174033409303806120),(319,8744747577974843482260),(322,77078356169948675064701102),(324,1144050657679908961),(344,32038895664264827462058000),(349,106115355779234),(362,9408979025199747293346),(365,97020650924106379396956198),(367,1387141674136010772),(370,11363649242107862130708),(371,136905774579798),(372,8707908163813707849909),(376,178141737621808144947936958131935692049208634618337031781869568006),(377,1396149973036613654),(381,62870046294216368882516103),(382,128150822743997068924469279),(392,316951037252282768137432481839),(399,1139541561568633005),(400,1022574140041488761575365337126),(401,130870721258093759498174490),(402,7084410015749225414812),(405,307042075775561167789715668996),(406,16980263069),(407,75564874335441879278280851),(412,7084369465202650300469),(414,114852675792886372512522269),(424,140203236565190),(425,869298643609600157),(428,1139514621721690274),(429,1139514621251829917),(431,9408979002109734609058),(432,139104999710877),(433,77075699505508196780597405),(437,93091568025196665124528169),(455,864796144030818462),(456,9335178526562966978760),(457,31133566376633007601950749),(458,139101979844796),(460,860288145685758111),(461,1148522920622260386),(462,3984960646211910934569),(463,21103644623549703239168210948208271389),(464,77078356178954772861608098),(466,136905774383158),(468,5152281742740121736583994464714894),(471,1072095065679306068337877229609),(472,1139547610291798184),(473,762647537981720837778584281129),(477,10921269719486788083750),(484,124804368744580),(485,14765711517),(486,16712122537),(487,1044961021591625926),(488,1062977069301235887),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,756685010740740136),(494,136349979156614),(496,1139538263033618577),(504,1026932878649892996),(508,255046176679795866753950859272),(516,122060220784775),(518,963883583378350214),(519,1035941177416278150),(520,1035945575462789254),(521,1035945575865442438),(523,9224480048822248685746),(526,8154384229017440518280),(527,945868635180155013),(529,1139546510713389256),(539,1513259508011958288),(540,2596462901704984106054075324022820),(541,15053020595190753755202),(543,923326993851793540),(545,9408879921819226218658),(546,932334193106534532),(548,9408974512256620175567),(549,986377388634980484),(550,119860593524899),(552,139104060407987),(554,115457138711701987074252859),(557,126035128835749417312296977),(561,864795044384989340),(570,2596440602763943589762162969780246),(571,1139536614571753641),(587,14765596805),(591,9298167939327006572692),(592,1013429776953188485),(598,93998336375069806460190758),(602,1013429776952729733),(610,140203236565158),(632,122060220711062),(635,1013428127551529110),(647,14698111124),(650,21104030009139818081447655068085469228),(671,139101979771037),(675,115457138711701986202050622),(700,140204443983974),(701,1144037465621446814),(703,1071984270166769830),(706,130306893521044),(707,16980385985),(709,8458527452259806008968544403234857),(722,15436906723),(727,1139547060200022103),(728,2596457949942945162422234955120671),(730,1049450876786745509),(736,125907840344228),(738,711647912471830561),(739,108203399286036679835312166),(740,1139547058119647319),(742,1076488417469587590),(743,1062972121566273712),(744,1076477972511776935),(747,13208364209366676987945),(748,5132071150585739495916721929789628),(749,125357748822163),(756,89464348029142593159110664),(757,9076870068535266394247),(758,11437445230550093045801),(760,16711999717),(765,16980254925),(777,9408843892472384053320),(778,140203236507838),(779,9298167939327006965956),(780,2048738790276218430029222100934687),(781,139103322169477),(782,32947139744644019507281964),(786,1639370194458083372),(787,1648386740299874350),(794,9408979014204631015586),(795,1135037413527748780),(799,1648378493358686271),(800,936835043887792261),(808,1148557008704118946),(810,1144045712428351662),(813,76473265890690621108625570),(815,76473745600622027148517524),(825,14765744276),(826,1396180210076278806),(828,3416421),(829,14093889002891697963059),(835,103367511432038388318232598),(836,16980304029),(868,9187514498681872695496),(874,4685968444011913281567),(876,257522057164172478927826354196),(883,1144052860663316666),(886,14020102025498824892508),(892,9408699760789754757279),(897,1139548160517439645),(904,14093889002892771967038),(905,9335174023513095176360),(910,140203706269886),(911,16712007895),(919,1751936540138848260),(920,15348267565816805195808),(922,1787965337157812228),(923,15237542063728671211558),(924,1751958533056086060),(925,1823994134176776196),(926,3318039),(927,1842008532686258180),(928,7748447747163028619411),(929,1032480683002443303965184925716),(931,3514653),(932,3547445),(933,15237542059880044871702),(934,124826092160020613624643610),(935,11363649245956354228265),(936,1148557009711014095),(937,89767428043307229095829545),(938,93696437024583479422476329),(939,96718788372538105765634065),(940,262470492037476332793191841836),(941,38387195256937462955900969),(942,257522055762161382530610438152),(943,3318043),(944,3416349),(945,7933005284632488460420),(946,3547421),(947,3383583),(949,3514655),(950,3547423),(951,33551602663459632861003820),(952,1026932878649893001),(953,6198813155830516449320),(955,1035941177416278183),(958,3449129),(959,3481897),(960,3547433),(961,126035017979635242799349786),(962,15089914069593136472110),(963,1783483730447679532),(964,1819512527466643500),(965,1842030525603495980),(966,2596398512802681696328759917281321),(967,7261870196599025378302320429162534),(969,7674624745369370738828),(970,9371954918371362455710),(973,886396201694690895436865437737),(974,2596440602764017399259206200377376),(976,3137847),(979,3547447),(980,14942340130748496445506),(981,126035018231867610875183154),(982,136354877857879),(983,3219773),(984,1026900988382969956),(989,3547457),(991,21270224056100978138143382098443239432),(993,3318085),(995,3449161),(997,3252569),(998,14610298737421724516418),(999,2150190453584401461496005454520324),(1000,3318105),(1001,900800198816596040),(1003,140204712624301),(1004,124825944730198056974729238),(1006,3449175),(1007,14765744289),(1008,3514711),(1011,14130782456952109105200),(1012,864771401797632064),(1013,1035941177416278159),(1014,1134987379439861884),(1016,1143994578694602878),(1019,3514721),(1020,963850593599782998),(1023,1148536116574019782),(1024,3449189),(1025,3481957),(1029,3449191),(1030,3481959),(1032,11474329710398745780265),(1033,819735405523927094),(1035,1035908187637710950),(1036,8191250673024489439367),(1038,2150098845719447346883892655210500),(1040,17613609726801645310645872814238875652),(1041,810728206269186100),(1043,14093884498192089227295),(1044,124826092412252981700476978),(1045,16980336840),(1046,38388006850631808615448607),(1047,1032518465439133596883513319444),(1048,1148557008301211796),(1049,139103322128532),(1050,127008694149255),(1051,26296534901074886576562205),(1053,125908846542981),(1054,7221300425026880611667086758289449),(1058,76774205852801397890727952),(1062,139102986592444),(1067,86441664369572614550798343),(1078,11437373174605322534943),(1084,11437661434119002185778),(1085,1134992872366907445),(1094,139103321948308),(1100,16711868617),(1101,711649014467035166),(1102,7379517371482253041727),(1103,83021986971678),(1110,9187514494832574906515),(1112,14020097521897922011165),(1114,14093884498193632993367),(1116,123709823770784),(1117,51177428023221085793878941840464576518),(1118,419250309122047034703644909542538930888724),(1120,125908041670792),(1121,990891434696556676),(1122,125909182521480),(1123,37783433390982034291671069),(1127,14905541226988472623148),(1129,2596462899286652824451802586341417),(1131,14429691997),(1133,126034354072493372836585513),(1134,623989487800123290906336002184),(1136,314474553264218049226603929629),(1138,38388006895667805359087654),(1144,136354073264332),(1151,120956212289669),(1157,9150634525732254580777),(1158,887309742778802308),(1165,125908846616709),(1170,8560329696078257004680),(1171,136351724003460),(1178,716158662347989127),(1182,96718788372538105765789725),(1183,1108003719121903763),(1190,127008492937366),(1194,15369650309),(1195,1071984270032773325),(1196,609136020754357694537387278470),(1197,8560329692229227577479),(1199,140204712886445),(1200,140202162643145),(1201,1108007568822427783),(1202,9076622340864584368191),(1203,13134545706772720951337),(1204,1108007568822427798),(1206,136349240836228),(1207,14899929271),(1208,92368977051688),(1210,123708548628649),(1216,119989097627488584571437060),(1223,1148544913673478303),(1230,940873120095352198417305051181),(1235,93091014645392451370721300),(1240,77078097798422106008182941),(1245,11363649248705133256724),(1246,14020660473501886275644),(1247,14905446623357811671084),(1249,10920940888539839766533),(1253,96718788228420168440864797),(1255,115457138711705835902058558),(1256,21270224108092647469477738754936668191),(1257,3383607),(1258,14093884498192760234015),(1259,3416445),(1260,115154907121677145612091424),(1261,136904834859108),(1262,1071984270166614182),(1263,140203706269907),(1264,8486403092793753395252),(1265,837758051981418645),(1266,544759509646406076895413289100),(1267,7748648030109607269857580502409238),(1268,1116968033194614833),(1269,16846127252),(1270,139104060407956),(1271,11437373172956055117855),(1272,140204713017564),(1273,1148539965200285846),(1274,140202162667679),(1275,3383679),(1276,3137917),(1277,314474553190408551085539557407),(1278,703187724824897537175839735820),(1279,115462211010693),(1281,4422035766125953499335997233741966),(1282,524328),(1283,139104798736604),(1284,140204712886460),(1285,14765670581),(1286,3121473),(1287,16710631464),(1288,274854729019115366590001463342),(1289,123709958095049),(1290,716158662482231432),(1291,426024),(1292,1013397337400311944),(1293,6641503475754548494366),(1294,2548021),(1296,1139538264443338948),(1297,1139538264443338953),(1298,8707894651363880632489),(1299,2629941),(1300,125733008043305150890770464),(1301,1040449725517078678),(1302,1108009217821393055),(1303,123709152665801),(1304,140204713017532),(1305,115457138711704185023766583),(1306,3137857),(1307,2629943),(1308,9999646748),(1309,120960038019220),(1310,8191070527389791600782),(1311,9298230997419579277484),(1312,123709823721632),(1313,11363464595622852853780),(1314,92368976379944),(1315,16644218932),(1316,139103590645948),(1317,14765711508),(1318,7221300425026880611669835067326469),(1319,16980025501),(1320,139654620700759),(1321,139102315061396),(1322,1044947826982305928),(1323,3416373),(1324,1384502),(1326,9335043392732535292066),(1327,810736450055700532),(1328,139102985756733),(1329,1013396237888684168),(1330,1013428126947205270),(1331,3383655),(1333,107900983300638041969311782),(1334,9335052421375286984858),(1335,1139534415682732237),(1336,140202833739935),(1337,15033172008),(1338,123709756276891),(1339,1071984268623323333),(1340,138003609215111),(1341,9224371956933029240979),(1342,123708817047700),(1343,2596457951153752716569418014277668),(1344,107901352330105554903859260),(1345,2596457951153752716569418014162964),(1346,9335083936125573103778),(1347,9076816019291618558130),(1348,112713432014996),(1349,905310946343420049),(1350,114856106900799831187292220),(1352,2576175539735826751410799137669158),(1353,1459226207484157956),(1354,16710549556),(1355,11437553318590417354790),(1356,316951035850177090650282180640),(1357,314474553190408538990710325280),(1358,1108007568553951367),(1359,1337602078234935316),(1360,10957658747848140128288),(1361,93998336330025013019721750),(1362,1044961022799585444),(1363,127557107785864),(1364,316950433490362739825284775965),(1365,1148557009711120606),(1366,316951037953259041289128001574),(1367,139102986346669),(1368,140202833797265),(1369,11363716799950899028004),(1370,11437512784544503603238),(1371,11437553318590417379366),(1372,999917328669073543),(1373,9224480046622017282231),(1374,89464348029142593159110694),(1375,38388006895662307465281567),(1376,70126147164355531113824388),(1377,70126147096801536703266948),(1378,1144032512986611838),(1379,2596435651003860257737006890909728),(1380,2596435651003860257737006890876948),(1381,130857454665901),(1382,9298230997419579539660),(1383,1148555905367113890),(1384,316950433490412286018457042976),(1385,4503148070054836992469201363058833),(1386,6641476438213530296372),(1387,75566055071195379098968221),(1388,9408830389920510238877),(1389,1139538264443338916),(1390,136350113390724),(1392,11437373174605322436639),(1393,1148557009711120574),(1394,11437512780696078565398),(1395,14093623317),(1396,314474552304843223513463832608),(1397,89464237222577360865640456),(1398,8117414157133750182035),(1399,1139532215585505332),(1400,114852675792886372512530483),(1401,129359785628248726321930260),(1402,9371909852130196578344),(1403,6567757048903082606739),(1404,1148544912062988454),(1405,68010194821523219617554565),(1406,287228385538451353318900097044),(1407,66499000599473590939918484),(1408,9297807599670038765609),(1409,138555176222760),(1410,93696104744499372399837215),(1411,135254830145686),(1412,13208332683068834390054),(1413,41875144472763756836151099224833032332),(1414,96718788228420167501348881),(1415,7084252354570109820981),(1416,287228385649131817761157406740),(1417,316932297389270077608584019990),(1418,8458527442281703817503829112725540),(1419,8302025743298712887456),(1420,1108003719927685270),(1421,14430011540),(1422,3137895),(1423,11806641357087226445884),(1424,1144014365272825887),(1425,810733703222796349),(1426,1040449725382860936),(1427,7674633752569565028488),(1428,1121523316177813670),(1429,9076811512392852299974),(1430,1040455223679312073),(1431,255046176679795867854066466838),(1432,9150584977888808198276),(1433,9408965512753745215647),(1434,314470321470415540720478142508),(1435,108203214755541698256355366),(1436,103367511454560235886788630),(1437,1013430876196380832),(1438,139104999022653),(1439,1121524412534521910),(1440,123709957988512),(1441,1013428127618302111),(1442,123709488226464),(1443,389300641935207681905832873525591345864708),(1444,124828933210833736237334566),(1445,114852675792889672121196597),(1446,66497856896837421320347796),(1447,139105000005820),(1448,14094467253),(1449,77078097870501145153618086),(1450,140204511650014),(1451,14430011573),(1453,5030646720144367759429910676185127),(1454,127558852305022),(1455,1013430327111630998),(1457,89464532510089730620424200),(1458,1148541614467727510),(1459,963870386419851397),(1460,8301827554674377588872),(1461,66497856797758229383905413),(1462,123709958095055),(1463,114852638899398225093468220),(1464,1148544911525945506),(1465,140202833838287),(1466,123709822853153),(1467,1139516821281816738),(1468,9076870068535266418886),(1469,115458654150789),(1470,115457138711705835902189630),(1471,9408947485158747242658),(1472,9298059818841827450941),(1473,14093884498192558989367),(1474,1396163716931960851),(1475,139104060145821),(1477,11843278096073809510436),(1478,123709823721629),(1479,1148557009710989502),(1480,136353804632183),(1481,7932901679850289528979),(1482,1396163717401862163),(1483,9408956492909435797708),(1485,2393557084698662332589892580884502),(1486,120960373399709),(1487,139102315258013),(1488,96718788372538105295929375),(1489,1148536116574019785),(1491,139102315454665),(1492,1117015317564457119),(1493,9335169512215611367583),(1494,8228216242957416915008),(1496,1144034165945630846),(1497,62871559003799854209179781),(1498,9408708775685859311775),(1499,14765711541),(1500,106692426519482728196792342),(1501,125357748953229),(1502,968387732626989206),(1503,114852675792886372512571451),(1504,1117014218254172317),(1505,9150553446643297149060),(1506,7748672788910392995490671335276591),(1507,37480722203628425615786028),(1508,9408695262138332397718),(1509,940873120095352198416701071405),(1510,7708107969703015840630590578991136),(1511,1148545463832150192),(1512,107598678076773038438522948),(1513,108312969494662),(1514,96718788498638895130607647),(1515,14610298723676822274079),(1516,1148555359436914878),(1517,74356870862035935812698271),(1518,140204712566957),(1519,7637744768021773295756),(1520,65894390187793823386845316),(1522,269902968788186869195566759980),(1523,8781505959233355653262),(1524,9408870922864898834484),(1525,2596405940442917354560615908376584),(1526,968389382095954055),(1527,1148554258851373191),(1528,139103322054813),(1529,49186425787276915460773513362661474312),(1531,1013429776953188487),(1532,32644797613767974375989252),(1533,129660762420795607546511374),(1534,124826313813702166018711574),(1536,9408947485158948569250),(1537,31133566412661804285370376),(1538,124826313813717562738589758),(1539,136354073288905),(1540,1026936177184374916),(1541,122060220211335),(1542,11437553330685045162015),(1543,9335083931727190958242),(1544,9335178503470605254818),(1545,129757876101316),(1546,68916889267324277317238932),(1547,8412697197792869286036),(1548,2941239),(1549,9335178522162974015650),(1550,2109531549725444853037173026586632),(1551,15369576595),(1552,108202698242201285109932073),(1553,7932955736241568268438),(1554,262463237744553761983627837444),(1555,118210990350469),(1556,9076766473647598149791),(1557,1044949476249747589),(1558,2596403464562838815329111993745430),(1560,1396198901773951014),(1561,16712122569),(1562,8523395679379461947524),(1563,115457138711705835902189662),(1564,125909249630372),(1565,17114833101),(1566,140204712960220),(1567,17114800360),(1568,1067478469435760772),(1569,11437445232199360462895),(1570,93696104915636158038458375),(1571,7674638256168252850309),(1572,140202431144134),(1573,9408947490108965724358),(1574,77075699519013497903227025),(1575,114852675792881974466060341),(1576,1076486768202145926),(1577,905331838540906661),(1578,4219246330294658346999938901147780),(1579,67),(1580,77078319204407881946759340),(1581,756692158707171368),(1582,139103322013844),(1583,139105000005852),(1584,140202833797270),(1585,631424986976117399559463297158),(1586,125908846977205),(1587,1035941177416278153),(1588,6198754580444501057576),(1589,1108007568553951415),(1591,7785431311700773118084),(1592,1035950523265114246),(1593,74357424376962982666748038),(1594,136900472389672),(1595,6198822164130021056552),(1596,62870636653085369849487496),(1597,129757876101284),(1598,115457138711705834291388478),(1599,135254360244374),(1600,140204712665245),(1601,981897982156111924),(1602,14905446628856175190060),(1603,14765711556),(1604,1148557009912316094),(1605,125908847050953),(1606,139104060448956),(1607,123709957939360),(1608,1135026966690889852),(1609,14765670533),(1610,76472970819348285426827396),(1611,16711999689),(1612,136904097587335),(1613,1148541614803312848),(1614,14765162643),(1615,9298172442926567202940),(1616,140202632143007),(1617,120959769223301),(1618,1139534415682830555),(1619,1108012517094449353),(1620,123709823754400),(1621,17114521759),(1622,127008023060630),(1623,1013431976714690720),(1624,614079015092353729869428998292),(1625,1148548761964372158),(1626,140202833731774),(1627,1071986467646464175),(1628,314474553190408538990576066592),(1629,8301967182756507279510),(1630,1040449725517054102),(1631,140204713017569),(1632,139104060186781),(1633,9371954918370355814558),(1634,125908175888532),(1635,140201625632927),(1637,96716463925156081215733777),(1638,123709823385745),(1639,9408852908469007302810),(1640,11437553318590417379350),(1641,140201759989950),(1642,96718788498638895332106272),(1643,17114800329),(1644,1035947774888738918),(1645,139102650605716),(1646,981897982156013608),(1647,123709957996737),(1648,3969848465594599379602773812884663590067707940),(1649,9408911461862038323398),(1650,77078356052853982623973535),(1652,107598678076772488547999780),(1653,1148522919883980959),(1654,519972726879294638992658886025393591558188),(1655,7708078259142072991503992664530980),(1656,239480563594219354340567087726833666352938218430808070),(1657,6198808639032118452264),(1658,122060220711095),(1659,136904097587350),(1661,15975411822828426936342),(1662,96718788228421268288036893),(1663,125908511432852),(1664,1013406682913554568),(1665,140204712763580),(1666,139103322169525),(1667,621484590033384933308701753382),(1668,140204712976574),(1669,107598678058758090038738980),(1670,1026932878649892999),(1671,102266461036706),(1672,123709488013469),(1673,139103053660188),(1674,8191345248616664244371),(1675,11363649248705133297709),(1677,8302039248048468779060),(1678,9372022476213258363054),(1679,7121298999747663904928),(1680,1117016417478754461),(1681,9408956494009484419229),(1682,1117016417612955807),(1684,1148554259388268703),(1685,139103590228131),(1686,103370499912668569754288150),(1687,945824880326280696908633989159),(1688,9150657044827889516646),(1689,1148554259522642124),(1690,1139532215585407016),(1691,70126184003803232857030790),(1692,39553315465867901123831022353452373601292562612230),(1693,1112516666678870180),(1694,1144001726661034110),(1695,7674777890300112265352),(1696,1117016417277452492),(1697,2576175539736011340463570250334263),(1698,139104865755295),(1699,11437373174605322559519),(1700,126456051982423),(1701,1139547060267884750),(1702,1139531664621682850),(1703,16979828883),(1706,77078356052853981348880541),(1707,1148557009710866622),(1708,127007486189734),(1711,1121523315841433672),(1712,1044962121036144816),(1713,1116979574845399063),(1714,1117018058960478249),(1715,136352931922057),(1716,8781695141206782714022),(1717,37388391492415612455351320516559511687),(1718,1117018055470555173),(1720,981897982156275784),(1721,15638257736),(1722,1139541563179245741),(1723,9408978992213727133853),(1725,1062977069368598703),(1727,21270224085808818997929907575645798420),(1728,316951036920110767672687640608),(1730,1044949476652220591),(1731,124826313813717561127739447),(1732,4462669914206844764081977826623621),(1733,123709823778973),(1734,1116972981668618372),(1736,11400551742402673942569),(1737,8621046651157975999391358970568708),(1738,136900472471592),(1739,1029997548557217048855180664870),(1740,14130597807717649653791),(1741,16980385952),(1742,1044949476249747591),(1743,1116978473857425461),(1744,720658413684662405),(1745,120959433744517),(1746,8117414157133615865989),(1747,67103020796430335752716433),(1748,68009715161141307633746065),(1749,67405252188283597323616392),(1750,139104865722574),(1751,1139548711078707401),(1752,14905446628856040898589),(1753,262463237855265752723526688774),(1754,1026935627428962436),(1755,1116979029250982020),(1756,15235514516),(1757,89464347867006408698503176),(1758,125908712800453),(1759,7674732831760427630725),(1760,11363649245956488470569),(1761,232728608416365237878943967476881662255422138998824982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732223,get4 s2732223 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732223 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9e6cd81391065 0x2dca384c55916a9 0x35dc49b472b8a5e 0xa144d98463073a) (w 0x187c478855916aa 0x1b6c61d8cbf0e56 0x247448088df0a5e 0x132435342859352)) (q (w 0x295c2c5472b8b5e 0xe04665458b8d4a 0x7740d688a710ca 0x1ed4399cd9b1a8a) (w 0x247448083310b16 0xb0a3bac94f0e8b 0x35842198291016a 0x26cc5208d5907fa))) (q (q (w 0x177c2f385e31306 0x1cac47884a70eea 0x14bc2e4862f0c62 0x26a205ac9010b5e) (w 0xa144e3894f0e8a 0x26cc6538dae8e57 0x1cac2f385e31306 0x2d437e868b0d26)) (q (w 0x24044d48285138e 0x2d62d7852f0b92 0x1ed41968d9f0e65 0x17644c142859202) (w 0x33a42ef85e71366 0x7fc14286790b16 0x26a44a789c70d4a 0x18bc34a8901123a)))) (q (q (q (w 0x282464687010c3e 0x16bc29785c9016a 0x317c34a86a6816b 0x2d62d7852f016a) (w 0x3282142c21d1611 0xc2c05a45758aea 0xbcc10a8b5a8bb3 0xc0449b472b820e)) (q (w 0x274c2c984850e56 0x23c43d984a70c9a 0x18bc4e383810e66 0x1a3c34c84c90662) (w 0x22344f68831114e 0x24040798d451416 0x14bc55788df14ba 0x8041ef85ac8c9b))) (q (q (w 0x19344a745ad8bce 0x2d605a85af0bb2 0x331a2eccb771a99 0xf4412e472b872e) (w 0x1a4c36f82091a1e 0x3052104c6010c52 0xf4641589ed0c5e 0x20ac6b88c3b130d)) (q (w 0x1d1625985928e67 0x1dd60e587df0b01 0x5f42088d0d09b5 0x306c14e8325091e) (w 0x1a3c35e871d195e 0x1d44324895f0ac6 0x10f429786db1412 0x12144ba417d894e))))) (q (q (q (q (w 0x324c64a429d9426 0x20ac47844db8a5e 0x1d1447847bd9876 0x14bc6a2882b0b02) (w 0x1d162d784df0f7a 0x18bc47885590ee9 0x29045098daf0dfa 0x16bc29784df0e8a)) (q (w 0xa8c41b8a588e8b 0x2a8c66847758cd6 0xfd452c87bd820e 0x13043ba85f91366) (w 0x366c0e984db110e 0x229c48e8983129e 0x10f42a185650916 0x5f44e38a51094e))) (q (q (w 0x14bc2c984df11be 0x16bc2e48745094e 0xa7405a830f016a 0x16bc29780b50e8a) (w 0x317c104847682fb 0x16bc297817d1a56 0x77c45c40b5816a 0x1ad40628a0882fb)) (q (w 0x42408082f0818b 0x8741cf880f165e 0x1a9435582c7050a 0xa7606789988413) (w 0x244c182892d0412 0x257437488f7061a 0xc5c1d589971336 0x1ba439688530f5e)))) (q (q (q (w 0x268c1d5803d016a 0x25e446680b5018a 0x108c1e640c5807a 0xebc40782848413) (w 0xc4c06789131332 0xbc601e88f7016a 0x82401e8945132e 0xf44bc80b5018a)) (q (w 0xc36184892c818b 0x31601e80b5018a 0x23dc48980211331 0x257418d8313019e) (w 0x265c359885510a6 0x84182892c8043 0x2d437489450e5a 0xc6c1784021807a))) (q (q (w 0x2d4010830d016a 0xf429e8881132e 0x8601e8979018a 0x2924389869305d1) (w 0x3162fe862918be 0x2d401083130761 0x2ada010c0b50636 0x25144d183b3143a)) (q (w 0x30cc18c8c3f0d16 0x24b4489821d0c0e 0xc6c184831311ee 0x8464b8999132e) (w 0x2882174c03d016a 0xf9c30186cb0d1a 0x8605a802105d2 0xc6c47b85e50539)))))) (q (q (q (q (q (w 0x8405a803d053b 0xbc62f18a7285d3 0x1a341788a23132d 0x25e46af86cb1332) (w 0xf401085df05d2 0x20241424021816a 0xc6448489410b16 0x161c4a4403d940a)) (q (w 0xbc6184892285d3 0xc4c01e43058632 0xf618280cf05d2 0x1c04317869509b5) (w 0xf401042e9991a 0x1ef4448430f816a 0xc5e3598bf9120a 0x874142880d05f9))) (q (q (w 0xc5c47488931242 0xe74487431787ea 0xc5e18b83af91e6 0x22141e6c2af106d) (w 0x23ec48b88a510c6 0x164c00b8543062e 0x129c3a8861f1882 0xf444f68c5d0982)) (q (w 0x7740e981391066 0x14bc2118d9b0396 0x1ed41da4317819e 0x162c4188b21055e) (w 0xce445b889510ba 0x7740e9813911d6 0x366c18481ad0396 0xc5c54a83d18756)))) (q (q (q (w 0xc4c18780b50042 0xf34441430f816a 0x74c49788a310c2 0x366c18481cb03ba) (w 0xc4c48a8587128e 0x84187847791f2 0x108c3658609016a 0xc3e05a80210a5e)) (q (w 0x17f462f868b0d95 0x197c41944db8a5e 0x11341eb45af8a5e 0x8426d830e889b) (w 0x317c211430f816a 0xc3c2ef86cb0d16 0xc3e05a80210a5e 0x1a3c41981391481))) (q (q (w 0xc3c2e4cc330a5e 0xeca010c0b50042 0x2d6142880f0e92 0xc3e25385650b35) (w 0x18661bc82c70c31 0x1be232fcd910765 0x8a2baccc70aea 0xef237cc251056e)) (q (w 0x1846dd4713854a 0x4fc2658c6e8e5b 0xf4a3a2c49709ae 0x1d1426e8113021a) (w 0x3b429e8775892e 0x1ef62fb8d608f5f 0x972389c37f0e25 0x1dc21742b7856e))))) (q (q (q (q (w 0x1f1603b84348f83 0x236a3e4c36f1aad 0x8960ff874f044a 0xefa053c0a70df1) (w 0x1c2a37cc3450552 0x3b426e463f8c7e 0xe2e1c587108fbf 0x1eba3f1c1011301)) (q (w 0x330443e47af837e 0x3c456148079282 0x21462648ad8908f 0x33f2429c12505fd) (w 0x1f8c62248558682 0xdc464287870e76 0x15540838bfc90c7 0x128c2578008916f))) (q (q (w 0x19246ba83249197 0x8be1178852919b 0x26a44d9839d1239 0x25d618c894090a7) (w 0xe7448449819306 0x24024e6c949128e 0x2734507485390a6 0x36ca429c8530632)) (q (w 0x2af4172874f050e 0x1e043a4805b0bda 0x203c1fc88870f4e 0xa1410e82c71982) (w 0x26cc48e894f0bc6 0x2d24e6c9a91202 0x25244a389090d16 0x273418c86cb141e)))) (q (q (q (w 0x260a4c0cc571302 0x28064cf89cd89f2 0x214c307861f1301 0x214c1828a0090a7) (w 0xd040dd8ac690a7 0x25f41d7897a9303 0x261c1bd865e875f 0x25f44bd88f3121e)) (q (w 0x23dc05a8912941f 0x283c27c8999132e 0x280461f86cb0d16 0x13e4494485390a6) (w 0x287e1848a1d925a 0x2502429c8531402 0x63c4a48947016a 0x288636d8d950632))) (q (q (w 0x2512511c4f911ed 0x214c30684f90632 0xe7c30f88069493 0x25fc4798987075e) (w 0x2884524897d12f6 0x243a1cfc8530c1a 0x287c1cf891309f2 0x265a1cfc8530c1a)) (q (w 0x1b6c27c8999016a 0xebe27c8912816b 0x197a05aca23016a 0x23cc48787330f92) (w 0x1ad405a897d12f6 0x214c30687070db6 0xa1460c8ab6816b 0x26644cb89a3043a))))))) (q (q (q (q (q (q (w 0xe7c1d78a2309f2 0x152c68343af816a 0x283c10e82c706f6 0x25e4479890f130e) (w 0x8405a83af12fa 0x18341848a1d073e 0x13e447940b590a6 0xc5c2f083d0873f)) (q (w 0x161c48088f911da 0x253c01e8946875f 0xabc0308174807b 0x26a443281ff0b16) (w 0xf4618b83d082eb 0x179401e817508ee 0x161c6cd81dd075e 0xc5c01f43af816a))) (q (q (w 0x26cc4d285871292 0x25021d7c0b5075e 0x23cc2f1858707a2 0xebc4c1897d12f6) (w 0xc5c54a43af816a 0x247448a85871212 0x280218bc0b5075e 0xf21d7c3170626)) (q (w 0xebc18b864d0b0e 0x24044d989a90bc6 0x280201ec3170626 0x1d3a18bc03d019e) (w 0x6ec1a083bf144e 0xf4645b87b2875f 0x11de482837b11d5 0xf22c5c8db0e61)))) (q (q (q (w 0x5d448e403d819e 0x366c4a781dd0c9a 0x24044d485e70b0e 0x5d601e8983062e) (w 0x1c3a18bc21512c9 0x28aa1c2c6d7070a 0xc244dc460d823a 0x131c277464d9266)) (q (w 0x1cce3228b788e63 0xf4a3e4c129160d 0x85c41048079856 0x19dc3698ab51043) (w 0x1f3428b80de90a7 0xbca3e6cc570e6a 0x2054410872f0206 0x11640b386250e9a))) (q (q (w 0x3744298b4b0de2 0x21543d989d301b6 0x6c456381f903fe 0x2b244de82c70d46) (w 0x275c0d882c70d46 0xb82397c8550f6a 0xb1c3d3874901a6 0x156c29085948e9b)) (q (w 0x137442384d4902b 0x24141bc872e908f 0x6ec28e8cb91156 0x23144c2472f8d46) (w 0x972429c9a11356 0x68c6808329057a 0x129c5938da90152 0x15c4207432983ba))))) (q (q (q (q (w 0x3292462c4f309ea 0x14417f45238a46 0x25fe2ab852292cb 0x1772507c4870cd1) (w 0x287636184ef0d32 0x287e23e800f081d 0x2712510c4b31905 0x1bda511c0210e46)) (q (w 0x15f2379c6f30ce2 0x142627884f50a12 0x338a428c52910a1 0x19d2513c64f080e) (w 0x1c9454d83b9146e 0x2efc3c3467586f6 0x12f415e80c09493 0x29760c7891c94b7))) (q (q (w 0x29a642d8077121d 0xcbe36f8355065d 0x1461a880510989 0x57a1aac34d06d5) (w 0x57e2cb8a750a62 0x35a1b5c69d0195 0x48e26782d70246 0xda547cc050f65)) (q (w 0xd0c01b4aa38682 0x1845508244955f 0x15a46414245855e 0x96c4034aa18ade) (w 0x100436181e7085a 0x2b062fe8ac0900f 0x5242e6c5cd09e1 0x2b6661f8573022e)))) (q (q (q (w 0x197c56fc5fd11a1 0x30fc56c889b06f2 0xf6444c87e90db6 0x204c18988230636) (w 0x4400680070612 0x1d3c56f489b8af2 0xb1c582879f14ae 0x173438b4ad98686)) (q (w 0x227c4fa85730d2a 0x1ae426f8ad9111e 0xc4c411831b07b2 0x3400383091026) (w 0x226c4718c3f0022 0x204c2bc821d0d62 0x1fa418d830907b2 0x226400680070022))) (q (q (w 0x173618488128af3 0x223e00680070022 0x226e1bd8d911565 0x18243d883d903fe) (w 0x3400380110bfa 0x235244fc3430d46 0x22ca44fc89f0bea 0x1fa438f889f0626)) (q (w 0x239c00680070022 0x21ba44fc88f0af2 0x197c1238695065a 0x17f440b87b10bda) (w 0xc6c1ec871f019e 0x227c47183131046 0x15e4473888f06f6 0x3400380110fd2)))))) (q (q (q (q (q (w 0x17b460c82848af3 0xccc406879a90df 0x1d6c44d87a30552 0xc6c1ec81ff0bda) (w 0x3400380110d4a 0x1fa4473888f06f6 0x1c00683131046 0xd0c3a6489b8022)) (q (w 0xdc4407810100be 0x2cbc1fc88e306ee 0x1f4c01e886f050a 0x204c163821d1866) (w 0x1ad418d830907b2 0x23243f488d91136 0x208c35285a70af2 0x44003800d0626))) (q (q (w 0x235406788de80bf 0x103202fc8df00be 0x2ca42ea8645192e 0x17f40f8800d0d6e) (w 0x17f436546b783ea 0x17b41118cf08e9b 0x1e9c3a48ab7172a 0xb1c37788430f76)) (q (w 0x223c1bd86cf0e4a 0x205c3a686b511ce 0x238c35183430d6e 0x17f42dd861f0c52) (w 0x7d40f7805f11a2 0x15e446487e9117e 0x3446f83131046 0xfc2006c011000e)))) (q (q (q (w 0x31c427a40119b7a 0x131c363811d12de 0x15e636d8b4e80bf 0x13c405884890345) (w 0x7d40f78c388d6f 0x226e23e840e911f 0x237a44fc52d1675 0x1e5a45fc00d0632)) (q (w 0x232616387911b26 0x1372468c7530481 0x117c2cb48d58a62 0x237e290859691b3) (w 0x1ae42774ad98aae 0x299608b8a6495bf 0x2c2616383430259 0x1d62594c55f15bd))) (q (q (w 0x9bc13a4b3b8a92 0x15940e5800a84eb 0x2d6e2ae8a9c96b3 0x2712416c1b51059) (w 0x12fc0f04b618042 0x2de607884d883c3 0x2a7408889550791 0x255634c868d09e6)) (q (w 0x1bca033c06705f5 0x13625c4c7b513ae 0x33ba2dac0cb0b6a 0x2bc43a74b9993ae) (w 0x2c32578ca5713ae 0x295c5cc4b0d837a 0x181c27c89869733 0x2ebe1898920974b))))) (q (q (q (q (w 0x7a2399c4070e65 0x7a6128826f04f6 0x2b92137cbaf138d 0xc46d14ae5843a) (w 0x2b0e1f38ac2975f 0x33120f4c5fd03d1 0x17c40f44ac39586 0x7a616e820d0426)) (q (w 0x2b1a109c56b12d1 0x2722563c6a30686 0x1b2a5f1c0210e52 0x131c4ca868f174a) (w 0x7a401880f109b2 0x7a65d781e8974b 0x2ebe5d289a30a5e 0x14b4290830f1761))) (q (q (w 0x21b445581cb03d2 0xd0c559879113a6 0xb1c5d789c90d46 0x268c18c895303ee) (w 0xc2449d41e9974a 0x2fd606789b6861f 0x1e4459089d30bda 0x131c5168ab31156)) (q (w 0x265417386a30686 0xbbc5d781e91392 0x254c5d289a3061e 0x271c0fb89050632) (w 0xc3e18d89c683d3 0x210c62741e983d2 0x7a60f4826e974b 0x13d428184851b79)))) (q (q (q (w 0x2ebe36184c7186a 0x1b0c2e9848b09dd 0x121c24584f097f3 0x14ec294800897fb) (w 0x1b0c2038b2a97ff 0x30162968ca89657 0x345260ac50702c1 0x6e41df4c2f837e)) (q (w 0x155c4b44c358692 0x31162b58dbc9873 0x271a5bcc3e916f1 0x17fc552868d0d96) (w 0x3b44454aa583d2 0xabc26c83af189f 0x12bc5d888690992 0x26b421a84a3097a))) (q (q (w 0x2f8c18d8905154a 0xc2449d82c704c6 0x271c18989210c0e 0x31c629484d698db) (w 0xabc1d7888b01da 0x12f45d888690992 0x241455289ad0946 0xb1c1318be30636)) (q (w 0xc4c49083091276 0x34f44224c95938e 0x27241d7872f055e 0x14a4293888b10f6) (w 0x1cbe163890512e6 0x16844b3821d14d5 0x1cbc33948458bc6 0x10145d887f101ca)))))))) (q (q (q (q (q (q (q (w 0xfcc42289b707fa 0xfa41f18c950866 0x2a944d68c6d07b6 0x98c5f1831b120a) (w 0x24ec35983131242 0x19ce4e386070612 0xd0c5cc87b51619 0xebc445832d1392)) (q (w 0x1d1415784cb0a26 0x4dc09e88690fe2 0x1cc09d807700d6 0x1a940ff82c70ce6) (w 0x24145f189211276 0xc6c13183130612 0x2a944d688e7138e 0xeac44c831c826f))) (q (q (w 0xbbc16e8137132a 0x4dc13189c6826f 0xcb44e441378472 0xc244e346739116) (w 0x19ca09bc1371276 0x2412339c3430682 0x4de1378137061e 0x1d3c42283df1191)) (q (w 0x135a137c6b1058e 0x17f438f430f81da 0x26dc20587f08e5f 0x26b4604826f01ca) (w 0x2b1427a83f30e5e 0x2414184893b130e 0xc4c49086730636 0x23245fa4745898e)))) (q (q (q (w 0x13641f789ad0e9e 0x19cc3a2801701e2 0x24ec4828921058e 0xb9c184831b0626) (w 0x26544e384c704c6 0x4de09b898709f2 0x1652339c0ed11a9 0x11e438647458a62)) (q (w 0x1044fb87cd1706 0x147c3d9801d01b6 0xee45638ac9025a 0x1b3c1638a991972) (w 0x1a8c392837b0d5a 0x2cdc274474f8692 0x179417e826b101a 0x15543558903043a))) (q (q (w 0x269a17ec3f5020e 0x6d40ce486981b2 0x235608884f4833b 0x239e21e84470a81) (w 0x221e7c603079d 0x320a4b9cbe107f6 0x29ae281847f08be 0x144c28e8a3909ad)) (q (w 0x29f61f58a7c954b 0x165c25385211905 0x72c6028d1b0b36 0x2e0c4fc8b6e958b) (w 0x63c54a89f99646 0x209c3d08c0c9647 0x30fc38f89211222 0x87456285fd1126))))) (q (q (q (q (w 0xc24483831b11d2 0x13c259bc5f1122e 0x2cdc4844bb188fa 0xec448f4b378632) (w 0x4fa59bc31b166e 0x158c5a04be181d6 0x31b65c48c3497eb 0x243c0308c031529)) (q (w 0x17d4303891713c2 0xc6c4748b37122a 0x216c1578c3f0beb 0x167452f81dd13c3) (w 0x160c18d84b311d2 0x3296340812c992b 0x14b44888c951241 0x15642af85631906))) (q (q (w 0x1a845914c959242 0x24542978531123e 0x144c64a8543166e 0x33060ee8ccc997f) (w 0x2974664c2af1059 0x12cc64185571222 0x23a464a859d1172 0x216c56288930636)) (q (w 0x672665ccbf1982 0x297c3928b83146a 0x150c2c183891996 0x224c18d88e9192a) (w 0x32fc660885b158a 0x17d43654a35952a 0x292c26b89110d1e 0x216c1578d9b0272)))) (q (q (q (w 0x285c52e8cbf1982 0x208a2faca35123e 0x7ac4f04a358222 0x63c18d88e90bea) (w 0x14bc509817493c3 0x2784490882d123e 0xabc5628893166e 0x17d40f5885b031e)) (q (w 0x30c2416c31b11d2 0xfcc3bc84f113a6 0x8740308c030486 0x226448b85df121e) (w 0x20b448880cf0e3e 0x63c54a82af06f2 0x7ac474889310b6 0x2cdc48a831b158a))) (q (q (w 0x46c51a45f58bea 0x27865dc858c905b 0x1cc2528d3f0c81 0x1ecc5a48432894b) (w 0xa8c3df83bd00aa 0x149c64184a30cd6 0x6ec6c083310e02 0xcb446988730c72)) (q (w 0x1a2c347854b174e 0x335c3038c331242 0x63c01086af0b42 0x17d418d80b51226) (w 0x178c48f85a70b86 0x24821deca17043a 0x2d41de837b19ae 0x169c2fa831b031e)))))) (q (q (q (q (q (w 0x320a05ac91f0b86 0x195c29381490ade 0xc946818a310e02 0xc246558689071e) (w 0xb5448f871f0db6 0xe420c7c91f1166 0x15a464181790a72 0x1cbc0c78c891aae)) (q (w 0x247c36d86b5098e 0x335c304803c82f3 0x5e4488891f187e 0x2d3a0bccbe9007b) (w 0x355c31a85fd119a 0x22cc0bc853d15de 0xf448f86db0d6a 0x5e608b8892807b))) (q (q (w 0xec448880b51229 0x243c48f89171132 0x285a05ac0cf152a 0x2d605a818f8472) (w 0x5e467b42d589f2 0x320a0bcc5430a9e 0x168425643258956 0x87448a841905e6)) (q (w 0x245c1f7858d0bca 0x2c6c28986ad1772 0x324c4838b21019e 0x20b408e889301e2) (w 0x23a405a80fd022e 0x24240dd87270636 0x5e426388730632 0xf449082d51222)))) (q (q (q (w 0x11041d883f08723 0x247c2c184150afa 0x2d605a831b007a 0x2a54198821d1b01) (w 0x2d42b58c83072a 0x394411840b122e 0x2bbc52584d51926 0xe4467b84f51632)) (q (w 0xc6c47484c702f2 0x6ec01e89210e4e 0x1ae448f83191212 0xf643982d51222) (w 0x2d63d3880b0f1d 0xb5448886890079 0x129c510403d923e 0xf42fa891282f3))) (q (q (w 0x2b7c44d859a807b 0xb5635c855d16b6 0x1a8436585fd1229 0x17f461f4391807a) (w 0xec636387c8872b 0x26c21dec2cd1041 0xc6448e43f18ae6 0x213c05a884a895b)) (q (w 0x28fa05ac6ad0e1a 0x18d61a9835d0c8e 0x303a32bc5130de9 0x1a7a3c7c2b516ee) (w 0x32406684f30a16 0x142e068869e819b 0x135c26c8505175e 0x168c36184c7019a))))) (q (q (q (q (w 0x1a7e3618732819b 0x1cce6de862b1825 0x13d2066c0050199 0x1b0c411840b105a) (w 0x22ce55089f28f93 0x23366248963081d 0x1032469c6c718d5 0x5e21a8c35100a2)) (q (w 0x1b0c39841798a42 0x23a62a789d0881b 0x1ffa0bcc1791225 0x120423e896393be) (w 0x1ad432e87169363 0x29ac48e8505187e 0x2efc5e5876e8a0b 0x19bc354847b051e))) (q (q (w 0x27dc0c989cf0e22 0x1fd43f9876d13ae 0x153c1c0858d0ff6 0x2a52147c6cf0e52) (w 0x1fcc4fb803d0126 0x45c14788928cbb 0x246435c896901fa 0x19742c6428f807a)) (q (w 0x1ca414789110a96 0x45c4b4428f807a 0x14a4439466f8d72 0x1414490828f0376) (w 0x5e453585130922 0xa3e2568909123a 0x285a192c45f064a 0x2484669836f0eae)))) (q (q (q (w 0x1ca43fd865d0f76 0xa3c64184ad1212 0x247401e845f02f2 0x1b2c21486168a0b) (w 0x243c49086b513be 0x14142c684f90a96 0x29ac2898491037a 0x160c25689090e52)) (q (w 0x247401e86e902f2 0x117c1478c830902 0x5e4192885a82f3 0xc9635c873082f3) (w 0x247453581791222 0x117c1478c8308fa 0xa3e23e832482f3 0x10a622385570d91))) (q (q (w 0x31ba282c1171515 0x10f4661465d80e6 0x15bc35f8aaa8edb 0x17bc34f47f38c92) (w 0x18fe31f870e8d3f 0x32f217dc06505f5 0x3c45bd440b8816 0x23fe07888fe9233)) (q (w 0x20b409880271635 0x140c21380108263 0x3945258b1b0196 0x13d458c80491046) (w 0x247435c8cf71232 0x300a008c131098e 0x216c50b8061055e 0x103c47384890c82))))))) (q (q (q (q (q (q (w 0x474483811b07e6 0x5e406789170dd2 0x242401e84c71926 0xfbc48a85f5095a) (w 0x247458d83e9121e 0x2b52098c82d01e2 0x248424688e90c82 0x140c550857d0a82)) (q (w 0x6dc487813109de 0xfa428981790e52 0x242437480cb1226 0x1ae42fa8b1b1926) (w 0x131c48e84ad007a 0x45c449882d01e2 0x302098c11d120e 0x298a213c1db0582))) (q (q (w 0x28e450a482381da 0x168416d482d90e6 0x245435889cb043a 0x177c2fe8907142e) (w 0x13d41f98c3f0612 0x17d448987290d72 0x28e41a484df1436 0x245c2568909007a)) (q (w 0x32c07280f10f92 0x131c09889211166 0x1e5426b42db923a 0x2c8a3e4ca39105a) (w 0x1c1c3e481630722 0x150c4898aa505b6 0x1ae467b85f51632 0x44098891d007a)))) (q (q (q (w 0x181c21a4011898e 0x33dc06483d48263 0x2e4a064c3251932 0xa2c3c4415582aa) (w 0xb6e2948ad68517 0xfc20c1c5290305 0xa7c55543918d7e 0xfc636d871b1836)) (q (w 0x131c64980c91495 0x1f260eb85948193 0x2523abc37b0ead 0x2ee05d80bf039e) (w 0x1ce2033c4b100cd 0x2a1a258c37d06e6 0xd9417644d189a2 0x1b14117420b8416))) (q (q (w 0x217c0da88a0845f 0x394078844486cb 0x14842968cdc8e73 0x217e1578c34905b) (w 0x1bdc14384530eb1 0x2f345df83bf0772 0x10f422085768def 0x18a42ff85ba8aef)) (q (w 0x1bba0f7c1f503de 0x7d61a383b704ca 0xa3663e828d186d 0x1bbe290852d11e1) (w 0xd241db8a0d16dd 0x69a449c72506f6 0xe2455641a7829e 0x1c9c5f148b3858e))))) (q (q (q (q (w 0xec62b083b0922f 0x19ba4e8c5590a45 0xb640aa466f8ad6 0x28360e68da882ab) (w 0xe12197c38d065d 0x133c46a43858d5a 0x23562b789b0871b 0xb6a4d8c6c717b5)) (q (w 0x1a8c1aa42db8992 0x28562038bf886ab 0x258a422c6b11089 0x11fc14749638ade) (w 0x1846308876e851f 0x9aa01cc2c70071 0x704569426b8d62 0x7c60f888068edf))) (q (q (w 0x23a2403c6a31731 0x125c57d48e98e46 0x28863528a4c9437 0xca2092c1251ad5) (w 0x1a8457843298aca 0x28fe1a48c6c946b 0x362212ccb1904b1 0x295c112402f805e)) (q (w 0x218e3578862844b 0x323a376c6ed0ded 0x1b8438446f783be 0x54e16b81528e13) (w 0x2936360839b16fd 0x175252eca771599 0x1af43498acf0522 0x298e253848e94bf)))) (q (q (q (w 0x29ae36885010de1 0x712033c08b00cd 0x6436c408b8a62 0x2acc12088c90036) (w 0x1684163821d0ea6 0x157c54e401983fe 0x39c64e41c58d7e 0x158446c8b4281cf)) (q (w 0x29de2ae8b6c91b3 0x3f408a8ae51271 0x1b8422f8c90950f 0x159c5388b330b2e) (w 0xdec65d89c90d6a 0x26d2550c1cb06de 0x120423e85ed0bba 0x1a4c3708c911606))) (q (q (w 0x14846484aab8d6a 0x117c55587170902 0x1ad42b38a710b2e 0x2a8455a82150396) (w 0xc4c01e44818d66 0x237e2ad88de9543 0x2aae45c84b31921 0x4fc0af800500f5)) (q (w 0x32ec5ac87390346 0x117c64884830952 0x237c64f8aab0b1e 0x57e18d88e30396) (w 0x1484241c4a71921 0x333443344a988be 0x3b44448837055e 0x13242ab84d71326)))))) (q (q (q (q (q (w 0x2c0c2cb88b91922 0xc4c48f831912a2 0x163e45483091272 0x33dc43383cd1325) (w 0x4d40ee85911112 0x12a4259858f03a6 0x2c0c18489391152 0xc4c48f831912a2)) (q (w 0x32ac09a859b0953 0x166a2c7c55f19ee 0x117c2cd48d591aa 0xb1c56448e38b2e) (w 0x77458088369557 0x362c2ce8ac59112 0x324455084a90a5a 0x159c2b185591152))) (q (q (w 0x33c4da4acd9606 0x8e445482fd159f 0x2b344e4837b1606 0x17a62f385e895a7) (w 0xdec581886f159d 0x4cc0af859c959f 0x26ac1f58a7d0ce6 0x14b4189891f159e)) (q (w 0x72c2ad85651922 0x2b3656689c915a6 0x166c2cb852d0905 0xbf445481cb11be) (w 0x2b3c4d585f1136a 0xdec5668b030472 0x120217ec313123e 0x2c0c6a388a9150e)))) (q (q (q (w 0x57a240caa10d66 0x277a0afca710116 0x172c1f784d90c72 0x261409985df07ea) (w 0xe44d5820f187e 0x44c08687ed002e 0x2a84359856702be 0x1dfc581821d0d6a)) (q (w 0x5e24087a3101a 0x1564107c52d1921 0x12062cd859d0ac6 0x26aa2e5c4a9026a) (w 0x17c415780610eba 0x12d44c289b510ce 0x1fb464f887b002e 0x43446f808b12a2))) (q (q (w 0x4d42ef8a710226 0x1b2c2e589390632 0x1ad45508b030612 0x120200bc58f1326) (w 0x22e00b815f0952 0x254404581d31589 0x57c49c83191152 0x264c5508b030612)) (q (w 0x254200bc0170b1e 0xc2418c893905fa 0x237c25984828117 0x1594107415f8396) (w 0x57c2ce859b0ab6 0x4ec662415f8396 0x83e4c289ab10a6 0xb9401c85e31385))))) (q (q (q (q (w 0x874619868f041e 0x1dfc4068c97136a 0x26143cf87a314ae 0x160c4c9808b13de) (w 0x5c4e483891606 0x24e4163815f1152 0x5e189891f0612 0x22e52581390b39)) (q (w 0x2cac16a81351631 0x22c290852d1922 0x57c26384a91132 0x2f8200bc0170d72) (w 0xfbc58d408b80e6 0x544292851082bf 0x1e9c3dd823a841f 0xb560448a5a8477))) (q (q (w 0x2faa17ecc4310c5 0x15b438d4481855e 0xc4c4e244838dc2 0x12d62fb84128953) (w 0x144626485211415 0x18da2c7c2930585 0x163c334866b0b66 0x1c744ef838f09b2)) (q (w 0x129c2b1864903d6 0x172e1b7893c8b1f 0x1d040ab814d093d 0x232c21741578996) (w 0x1d061c489e68be3 0x133e08884cf16c9 0x214e4878cd71239 0xd1c3118b89077d)))) (q (q (q (w 0x12e453848638552 0xa04236863690cf 0xa362a5828c8503 0xb3619b82cd0259) (w 0xbda1f6c3ed09b9 0xaf415b446d8d0e 0xaf60a080d6856f 0x1d5a343c6070865)) (q (w 0x211a465c84f0f76 0xf9c21a81790636 0x3f423641798c06 0x73c219813f07e6) (w 0x28e43ab885b097a 0x1eec3d387dd10e6 0xdec427884b118e 0x1acc367854b0126))) (q (q (w 0xc2442989071242 0x17d448987290c0e 0x4448884ad1212 0x5e448a86a1082a) (w 0x232c0494179807a 0x214c49040938e52 0x243c0bc8a690126 0xf450b8a9509f2)) (q (w 0x17d448984ad1212 0x24f2008c0111222 0x2243c9403d86f6 0x101c2ae8cf482f3) (w 0x46008891c88db 0x1f22075c0eb1b41 0x12243f544ad8a62 0x17d63678aa88913))))))))) (q (q (q (q (q (q (q (q (w 0x9b232dc65b0dfd 0x99c0fd82ab0102 0x37a133c6790c46 0x4b400e80ff0206) (w 0xb1c5638ac901bf 0x1d418e426d86f2 0x14a457f42ab827e 0x1c3423c8be48f27)) (q (w 0x8ec55947c9939e 0x2c74610423b8e92 0x1fae2b78b968fbb 0x102a1f6c52d07d9) (w 0xb3c1de440b8236 0xef61898010859f 0x3472429c0f713fd 0xf0c332866d053e))) (q (q (w 0x18d61e28634853f 0x1d8a107c55b041d 0x216e370856914f6 0x21ce35f856912d1) (w 0x3cc465c52d1475 0x2426439849e920f 0x6960d2848d0341 0x18da487c4690c6d)) (q (w 0x155c509491184a2 0x245660880109227 0xad415d83531699 0x9422241c38386) (w 0xd4e09b89a2856b 0x268228ac5190a29 0x1c945684519802e 0x193c2038962923b)))) (q (q (q (w 0x248629b8704923f 0x258e0ff8a571629 0x270e4b185131469 0x2f124f3cc150301) (w 0x24443334a138e4a 0x28e65ff8c929223 0x28ee32284070afd 0x3a616980e905d9)) (q (w 0x296e16381ff0db1 0x4fc075806507ad 0x29ee5958c1694d3 0x3022543c67d0de1) (w 0xd0c0bb4a399472 0xb361b882cc952b 0x4b4564801d0fc5 0x1acc1778033158e))) (q (q (w 0x2b161a186a3058e 0x3644eb8a8d1495 0xee456486770f6a 0x1a8c16381b704da) (w 0x7439d426d8686 0xb8c68b8c850212 0x2ad417c8b8505c2 0xbbc01987a70e92)) (q (w 0x4b2546c6b3058e 0x4b2566c10706f2 0xb3c1794acf81fa 0xb3e177803305ee) (w 0x1892568c64f1965 0x206c12682a50f1a 0x116423c87a91422 0x2d2c5c1870d0a02))))) (q (q (q (q (w 0x210c4278b6f137a 0x1ab436787250476 0xd0c16382ef0066 0x45c5de424d8d46) (w 0x18962648c708a03 0xbea386cacb19d5 0xdec12642fb838e 0x206e0ff8ac6849b)) (q (w 0x2e924dec0ed10e1 0xb8c43887490a3a 0xd0c39480d901da 0x936374824c9423) (w 0x1132250c4a11855 0x284629444d8012 0x33cc48140a181d2 0x25256ac8ed15a7))) (q (q (w 0x25605f80b904e6 0x1132139c9d3059d 0x1c8c4a2444d801e 0xde45844ad78e4a) (w 0x2dbc0b582e295bf 0xd2435182c70e9e 0x2476367891c82d7 0x39a114c5210451)) (q (w 0x1c945844aef8a62 0xdec5644af186f6 0xc5614afb858e 0x136432e83131a6e) (w 0x307c1f38603019e 0x6ac39485ca8627 0x1ed4281850711ee 0x224452b800f105a)))) (q (q (q (w 0x117c23e804f0096 0x10d42188b1105c6 0x1a8c163884710e2 0x3cc076806b0686) (w 0xc4c06c8971148a 0x180c18483e711d6 0x2cea189c4df115e 0x1884311858d0da2)) (q (w 0x6ec28e833d0de2 0x23f447787291422 0x1e643fb80ed10e2 0x1a8417187491086) (w 0x2fda2e5c0d90686 0x12442e588f70452 0x310c4b8806b086a 0x1a84171879113a6))) (q (q (w 0x33c47d80d90686 0x8a618488eb058e 0x21c22e5c53d1945 0x318a301caa314a6) (w 0x284635c86db1132 0x166c471847d19b9 0x238e09a84ed12fe 0x2244471860311ed)) (q (w 0x281408b8aa10266 0x1b2c508890509d6 0x13b402786e90d72 0x13b62b48cdc89d7) (w 0x2812301cc9307b1 0x36f426a48e38756 0x20642094a11905a 0x1b6610286d88827)))))) (q (q (q (q (q (w 0x125a40cc0ed1511 0x1a5426c4aa197fe 0x2bfe18c89009587 0x166c2ce85631059) (w 0x33742ac85969603 0x301458084a7105a 0x2c0e1fd85009603 0x2bb66d28aed07b1)) (q (w 0x13b207bc0f70ee5 0x22bc3f983f11876 0xf9c42344ed8d7e 0x107c49f83d88ee7) (w 0x107220fc4c70196 0xf8c20f84d5008e 0x2e8c35f8cdd18fe 0x241220ecc49098e))) (q (q (w 0x3f40d886750b1e 0x14c45698b1910e2 0x23b40658513105a 0x240418c86b909ae) (w 0x224437484c705de 0x163e0d8874e883f 0x163c423caff11d9 0x3b40e28871120a)) (q (w 0x23f420f8a4512e2 0x2bea20fc891098e 0x36452286a30686 0x6c44de493f8e4a) (w 0x3444008493f927e 0x211e49f884695a7 0x2c4447a811b18c1 0x29144b886a30686)))) (q (q (q (w 0x2bfc476890501b2 0x3e40084847908e 0x1ba456a834301f3 0x295c0bb493f91da) (w 0x24fc1dc87b5148a 0x211c47b8729036e 0x36457f88ed06f2 0x2bfe09a8b00908f)) (q (w 0x2d1466e85331951 0x15442a9843a8a67 0x1dac111809d0e7e 0x1e9459782ad08b6) (w 0x20dc06e80db0f3e 0x2c446a38379020e 0x23e4448885910e2 0x23cc0e581dd03a6))) (q (q (w 0x1b2c6198b010bfa 0x33c47d88fd11de 0x23b41a186a30d6a 0x23ac50b82c70632) (w 0x1c94482809d8612 0x23b447a80211206 0x2bfc630443b8632 0x23b4392873f920a)) (q (w 0x7b257fc43b0632 0x240c4bf85330272 0x29ba21dc43b15fe 0x10ec4804a6f8966) (w 0x192c65b87188877 0x22643f986c88e33 0x1c9c4828569019e 0x10ec47b831911da))))) (q (q (q (q (w 0x3374480802111ea 0x241401088f50fe6 0x240418c88ed0e4e 0x241461d843b11ee) (w 0x240418c88ed0e4e 0x240a57fc43b11ee 0xc644768aff0e52 0x10ee21d88f71202)) (q (w 0x31d257fcc430f0d 0x15cc4488847908e 0x131c61986c90196 0x1b2635c843d019e) (w 0x321c4ce83eb11f1 0x2dbc38585130a2a 0x1aa44778843109e 0xdd436780cf11f6))) (q (q (w 0x4a467b85431afe 0x2abc4488afb11d6 0x32c06c86a30686 0xc64476843b098e) (w 0x170437384168e17 0x308c095877704ae 0xb7c17181f7058a 0x35fc1b7870b0e92)) (q (w 0x4a463f8cf70a86 0x33c21d8afb11d6 0xd0c35c8441087a 0x241455788910d46) (w 0xc6447689030d92 0x4a626380cb01b2 0x32c09481bb1379 0xef418c88ed098e)))) (q (q (q (w 0x4ae35187428253 0x132c32e845f0261 0xf8c45780cb09ba 0x4c430382288263) (w 0x23b418988f907c6 0x23d427c88f30632 0x4a60948903077a 0x2dbc098ccd71209)) (q (w 0xa1c45d87491086 0x4ac3da83b9077e 0x21c447c851d0376 0x3b43518313006a) (w 0x2914479893f12e2 0x10ec47e88ef09f2 0x36418c88ed1206 0x241455788908453))) (q (q (w 0x2c6466e85690ad6 0x131c4b88a9d0236 0x2c0c66e4257948a 0x1ae412b42878cde) (w 0x23b4094822911ea 0x962114c9030632 0x45c14388ad14d2 0x6f4448887110b2)) (q (w 0x22bc0d681b70376 0x1ae418c88ed019e 0xa1e0e38da084af 0xc4e663848319b9) (w 0x1b84439850b07b1 0x10742d28cdd0806 0x131c67f8ba307d2 0x111c2b488cc882f))))))) (q (q (q (q (q (q (w 0xde413683bc883b 0x45c08e889111d6 0x337424f819b02c6 0x240c21d8417083a) (w 0x160c18c88ed019e 0x2c6c26386b90252 0x2bc450b419b8452 0x33dc46980fd11d6)) (q (w 0x1aa4263831911da 0x23a2136c0cf11f6 0xf64475864118d2 0x44408d811d1122) (w 0x2c641478571091a 0x9b42818cdd093e 0x95c35c85831206 0x292c28984c70252))) (q (q (w 0x23cc0cd89050452 0x105e2b88cdc84db 0x34426844418a06 0x326419283d912e6) (w 0x34635c88af19ee 0x441ec83310141 0xe0455780471536 0x2c64147848b0866)) (q (w 0x110466e89731122 0x1a8430380d10a06 0x33fc1f488f90b4a 0x144c0cd890504da) (w 0x95c2638b1b1496 0x33c48188af0d72 0x8a4094831911da 0x160c62d857a808f)))) (q (q (q (w 0x197421740a199ae 0x284002885307d2 0x28623f8485115e 0x1a1a068c6071855) (w 0x11fc242819b80d6 0x9b6169801084af 0x23ac00883431a85 0x24142bd811f02ae)) (q (w 0x34412b83d919ae 0xf3c47c86a10142 0x8a418c88ed1206 0x1504289804711ea) (w 0x337423f84850b06 0x23d41cf81290a06 0x197434340a1808e 0x132c23f8485115e))) (q (q (w 0x132466e839f09ae 0x8a409480a109ae 0x4c2050c04711ea 0x23b44488a17155e) (w 0x23d2068c39f0632 0x66a098c047073e 0xf6466e83ff0946 0x4c4651862501ce)) (q (w 0x21c428982290252 0x2da073c9030a3a 0xf6447f802b1616 0x30bc26e8aed05ba) (w 0x34449a81ad142e 0x240c02388f50142 0x6f442c81bb10e2 0x4c6114831911da))))) (q (q (q (q (w 0x9c451e8c77016d 0x237205bc08902f6 0x6040a683d900da 0x24d42c18089016e) (w 0x2a409881bb10e2 0x8a448180a101a2 0x23b40de8859035a 0x22602388f50632)) (q (w 0x69c12e865317cd 0x350c482808919d6 0x39c45783430d46 0x24d411b88eb0152) (w 0x11c47a80a101a2 0xc240dd88711206 0x6f442c81ad0452 0x285c067831911da))) (q (q (w 0x2863128cdc8113 0x23b40dd88710112 0x22611481290632 0x128c303870d198d) (w 0x13e448288f30c92 0x285c1a186a31972 0x23b4457830911d6 0x4a405088f50632)) (q (w 0x8a402388f501a2 0x28604480e71206 0x1b4c56289d315fd 0x23ac12f87b30d02) (w 0xe8c675893d118e 0x23f435a831306de 0x33c47d843b115e 0x2de351831911da)))) (q (q (q (w 0x241457a89f918e9 0xef416e86a3016e 0x23d4068831911da 0x2240508ad510e2) (w 0x240c094804701ce 0x1a0456440898632 0x1a8c1a088c70376 0x2de3178c8c8143)) (q (w 0x42068c0f107d9 0x46c65640e78616 0x3ce07980108253 0x42098c2ed0021) (w 0x3bc00840f581ea 0x55e175801081df 0x420cdc3010021 0xd5c00841a785a2))) (q (q (w 0x8de16e831c8453 0xdb2106c2dd0419 0xd9c008425785ba 0xa3e505801084e3) (w 0x42168cb510021 0xd6400842d396ae 0xbb65cf801085d7 0x42180c8c30021)) (q (w 0x176c008430b97ba 0x3ee07d80108627 0x4218ecc650021 0x341400840e381c6) (w 0xd66613801086af 0x421b3cbb70021 0x293c008436d989a 0xf3e16e8462873f)))))) (q (q (q (q (q (w 0x421eccce50021 0xb7413b436386c6 0xfb616e8ac084ef 0x27e2220c2dd1961) (w 0x82c008446385ba 0x120e28880108417 0xaaa254c4a90021 0x3a400842ab85ba)) (q (w 0x142e483801081d3 0x1dca008cb9d0021 0x41c56f42dd85ba 0x108e21186ca8a23) (w 0x4c22a0c7b51869 0x572114c1a70452 0x299c610415d8a0e 0x170633b85c68af7))) (q (q (w 0x171e281845f11e1 0x1c8c28e89d91161 0x194e6518db68bb7 0x20ea343c21d15d1) (w 0x131c51746c981e2 0x13dc5af800e8dcf 0x13541e9811b0806 0x131c24b80e5117e)) (q (w 0x1b9e26384d70dce 0x1484009811109ed 0xad227bc6e70a5a 0xad6269842f1816) (w 0x131c15a89ff0889 0x157420488bf07f6 0x1bbc25c84f70dce 0x1d3215ac6e71132)))) (q (q (q (w 0x150c0f543fb84ee 0xbd43428c20885f 0x15a438b44f794ce 0x16b2373c6bf0dc2) (w 0x1c2e3cb88c91006 0x61a386c55f11a9 0xd76129835d13ce 0xbe23a1c18b1569)) (q (w 0xbe210dc21b0206 0x2d8a3a1c2c70e86 0x352c2ce41f983f2 0x17fc2dc4773968a) (w 0x4fa1f2c3e50c56 0x4b23bbc06b0236 0x83241dc2c70682 0x16e426c802d04f6))) (q (q (w 0xb6346868f1a76 0x24aa429c21d11c9 0x23d442988598612 0x33c4c848739322) (w 0x2652439c873131a 0x24844c948ad872a 0xcc41a0834310fe 0x90400d896690ff)) (q (w 0x23243bf88030037 0x187c43f8dc10f2e 0x21642f1821d073a 0x33c4c688f50086) (w 0xef44c8831b1316 0xc644a140439322 0x10e4c8804310b3 0x170243fc3191321))))) (q (q (q (q (w 0xdec05a868102b6 0x2d440685c082b7 0x28dc58245c18f46 0x144c5ba48c39396) (w 0x1c945488a99155a 0x1a8c456837b0d9e 0xb1c1fd89930686 0xc24495821d077a)) (q (w 0x250c47a80cf131a 0x8741bd80b4915b 0x10c43f88ac919b 0x10e4c8831b1322) (w 0x302243fc31b1321 0x335c4bb48ad8996 0xd0c3ce48d59322 0x237618489908f3b))) (q (q (w 0x1684352870b0765 0x1b6c46a83951316 0x2644067898d132a 0x2374495887f11ea) (w 0x259c00f80388767 0x262a01cc2c705ca 0x1dfc406803907f6 0x1e7c3d18a570cf2)) (q (w 0x24ac10e83b3156e 0x2644067898d11ba 0x1e6a172c87f11ea 0x274c5338ab506e2) (w 0xe746e086230f22 0x24ac1d9c6b1043a 0x33c4c6898b11ba 0x264c1a188f51322)))) (q (q (q (w 0x1d321fdc87f05ca 0xb944c9887305ce 0x21fc1fd80431312 0x26441de82e59322) (w 0x17b2173c99110b2 0x2bda1fdc21d0b82 0x3b466245c184da 0xc0c0bb89368e17)) (q (w 0x223c32e88c090b3 0x17fc16e4873983e 0x117c251844c85bb 0x307c264887310ff) (w 0xd3c28e812a9183 0xb7646082dc91ab 0x10c4230847d0899 0x1a641f38605144a))) (q (q (w 0x307c447865d0992 0xc7216ec2dd10e6 0x132443982dd10fe 0x17cc4ad42dd983e) (w 0x6cc2a68a28863b 0x221c4e288a711aa 0x1ac1ea4461933e 0xfb2216c435085a)) (q (w 0x25b41e4843100f2 0xb4460f888f07aa 0x17fc16e8b7907ce 0xc6c01686ca8be7) (w 0xf9c2ff82dd05a2 0x874083874a805b 0x216449b8791058e 0x1184394894f0606)))))))) (q (q (q (q (q (q (q (w 0x36409c8413114e 0xb9c3d689b3133e 0x104e44389c5069e 0x2402302c7290141) (w 0xdbc0d544138826 0x253c39480a108c2 0x221c4e28413062a 0x12c173802d133e)) (q (w 0x141c2938403009e 0x3c18e84310a06 0x1c2c16885f300d6 0x12442898cc501b2) (w 0x128c25c8c8b08be 0xb745bc85ff085a 0xb644783e7183e 0x28626584c90899))) (q (q (w 0x34c2027c04f12c9 0xbaa0d5c215043a 0x1b6c1d042dd9af6 0xc766de8db4862b) (w 0xe865a28c0519b9 0x2f7a1f3c1cd0b29 0x1e22209c36d010e 0x105a216c73b070a)) (q (w 0x1fcc69a44178ad6 0x2402226c90509da 0x34d430144619132 0x13d42b881270242) (w 0x240435c84c7064a 0x16a4165832a8243 0x1ff417189bb1442 0x13a093c6a50f22)))) (q (q (q (w 0x28cc38788eb06de 0x55c366812713ee 0x114438286fd0662 0x119447c85e10b42) (w 0xd406c83db1b7a 0x113c06586a909aa 0x105c4828d35081e 0x150c2b9856b0ae2)) (q (w 0x23b447d88ef0876 0x1ba435c84c70632 0x2404067812111e6 0x13ac279412788c2) (w 0x1ae42638121024e 0x2a8c1de41219202 0xc644768cdb10e2 0x49e48081211122))) (q (q (w 0x3dc07d8aa310e1 0x49c480831911da 0x20ca07bc1211122 0x113207dc4c712e2) (w 0x3de07d88f701ee 0x160c2be811b1631 0x131c35c80f7153a 0x240441581210e0e)) (q (w 0x4e429940fb88c2 0x20ac60480fb11ee 0x2404263871f0bfa 0x113423080f70006) (w 0x11c39f88f681ef 0x23aa07dc90101ee 0x13cc08b896f083e 0x23dc48186b9098e))))) (q (q (q (q (w 0x48648080f7008e 0x213c3dd8b1f0741 0x284460b89cf127e 0x157444883810aae) (w 0x10ec09085430ac2 0x240c263831911da 0x3dc02388f7056a 0x33c47d80fb0d52)) (q (w 0x72c2cb40479202 0x129c0e5859a81ef 0x20ea07bc0f7105a 0x31d407dc379020e) (w 0x6b450b81d310e2 0x1abc18c88ed0876 0x33c47d804711ea 0x165c07b88911202))) (q (q (w 0x209c1c0803a8243 0xc2428888ea8077 0xc64476843b077a 0x23ec02388f50d5e) (w 0x21c40d88901019e 0x48429785311206 0xc6447680f71122 0x192469a40f79202)) (q (w 0x22bc35a814907e2 0x240407b88f70112 0x1b2c2fe81748243 0x23d435d81279866) (w 0x23dc02389010112 0x80c216414981ee 0x2bec4c089f701ba 0x42418886a50f66)))) (q (q (q (w 0xb1c47c893d0202 0xef413b83411076 0x5244758477024e 0x6ec090890515ea) (w 0x23b4477843b11fa 0x11c47a86af0632 0x23dc04480cf11f6 0xcb2090c90101ee)) (q (w 0x5d40a4cc330d1e 0x21c40abc53d018a 0x3dc47b80890242 0x3de480804711ea) (w 0x198a090c6b507e1 0x31469a847f0916 0x240407b85fd0c52 0x1f8c1c28786818b))) (q (q (w 0x1ecc00e820313ee 0x24f44c0883b1592 0xb1c35283410376 0x9dc35388f684ef) (w 0x21c41de82c70622 0x241423b88eb02ae 0x30cc66b868f0d76 0x23f406288f902ea)) (q (w 0xc6447688ef0876 0x23ec02388f50d5e 0x3dc2a18901019e 0x1eac2708cd0818b) (w 0x31f442788490f4e 0x10ec48284770d9e 0x150c02388f50d5e 0x23ec2d086a101ee)))))) (q (q (q (q (q (w 0x240418c88ed019e 0x23ac16380c51206 0x23d418483bd013a 0x22447b8903008e) (w 0x27647c8901018a 0x88c3d38b951a71 0xb1c5c18aad109e 0x23ac23b86a30686)) (q (w 0x24143678309077a 0x33c47d88ef0876 0x23d4480831911da 0x240c07b8543008e) (w 0x11e04e85a7018a 0x20b46de884709b9 0x159c2b185591122 0x240c07b809d008e))) (q (q (w 0x2404062808911ee 0x187423c8454808f 0x33c214408997ca 0x14fc38c835a813b) (w 0x3362062c4af0c5e 0x23c207bc8f1019e 0x2dcc47841578aae 0x366a13bc52f1876)) (q (w 0x14bc17442cb8396 0xc4620a833105d3 0x14bc20a82091321 0xc6c16588a68413) (w 0x18945dd89e4864b 0x221c0d68c5d15de 0x2c4423a812d01b2 0x1acc01082c70d4a)))) (q (q (q (w 0xde40c489a90a5e 0x1054192818f020e 0x253c104831b0622 0x10a0c7c5870636) (w 0x10e0c7841502ea 0x18a44f680fb148d 0x253c29780210086 0x6b416588a70b0e)) (q (w 0x29446cd81d3110e 0x280426f882b04ee 0x29640ba418f882a 0x14bc0c789ed0c52) (w 0x366c09c84151402 0x3ea0c7c4151402 0x361a07dc6b30362 0x23c2104c7b30ce2))) (q (q (w 0x1dc0ba42778f26 0x34bc55a417580ea 0xe1c35689d313ee 0xc960448cec8623) (w 0x2c6a195c47f0b9d 0xb241914025804a 0xc8e57386f08593 0x270a1adc0610901)) (q (w 0x1a3436543878bce 0x1c9c01e43a18b76 0x103e0e38da6807b 0x25b220bcc191841) (w 0x25b220fc1110236 0x12ac47844298146 0x10ee33c8d0a885b 0x2c9c1b68c7906c5))))) (q (q (q (q (w 0x1136016897886c7 0x11a228c02d1351 0x1824023406980d2 0x118618d804688ab) (w 0x11963a3874302d9 0x295c4eb832302ed 0xb449443238d46 0x25bc1734477925e)) (q (w 0xb9a23cc5430a96 0x9bc441448189f2 0x9bc3d8448b90ea 0x9bc4cb44af9026) (w 0x2a7c2f444e1925a 0x147437944eb83fe 0x18b433444ed869e 0x1e644e984648a07))) (q (q (w 0x149c00744658f22 0xaa43c545078a72 0x1e141dc83bf06ea 0x2fec3d242a98e26) (w 0x14ce2a689ef020e 0x14fe6d68daf0e01 0x1ac45c880cf1319 0x2434339456785de)) (q (w 0x560878119002a 0x43e0dd81b710d5 0x1f0208cc5c506c9 0x22fc1e94365897a) (w 0x15ae18c896c87a7 0x4cc27a400d801a 0xf4c58d896d0d72 0x4ce00683d707aa)))) (q (q (q (w 0x8741238ab70fe1 0x204c3d886b51a26 0x11c1f6812709aa 0x23c407b831b0612) (w 0xf4c1e481330ff2 0x10fc225844507ae 0x15ac3f487ed001a 0x341eb83d305a2)) (q (w 0x3de3058046801b 0xb9a093c6b30acd 0xb6419741338042 0xc6e2b88ab885b3) (w 0x2a12197c47f0b8d 0x1ab43aa41ef83de 0x3ae0e780ea87db 0x952033c1c100cd))) (q (q (w 0x10f439941c18d46 0x107635f841c84ab 0xa32222c7270ead 0x183c30e428d8d56) (w 0x159e0ee8a1a89eb 0x17d2092c1cd0249 0x1a8c23141cd8e46 0xee392803a88c7)) (q (w 0x62002c005005d 0x1a9454640198bc6 0x15ae3678a12805f 0x99a2d4c1cf14d1) (w 0x1acc28842678d42 0x1e00384128a23 0x2162209c6ad0e81 0x1bec16e45c58632))))))) (w 0x34e0fe80d285bb 0x11a15cc2b9008d 0x5c78c02 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(2,66498963746530484617977989),(3,631411987850383259507547480116),(4,119860593524869),(5,8191286701821508419719),(6,80273342496892),(7,119860593524871),(8,120960373202996),(9,119860593524883),(10,8301859080971683397660),(11,138555177050236),(12,314471832627739589806016340009),(13,59156649663194098976360092661241380869),(16,16979599447),(17,515044718053547161499015979150),(18,118210654445701),(22,1876169),(23,8782545832198088765692615363829798),(25,1491011),(27,4685909879624235917343),(28,7261984144513478249273217291558953),(29,38388006850631809420754975),(30,96718751479049958212427805),(31,136904633532470),(33,9335079445721493610551),(34,128450951049373550557331463),(35,1376296),(38,1148557007093506231),(39,9076694405056833142919),(40,140203236565127),(41,64987179143083960426365063),(47,1035946125218472070),(49,11363649242107862032389),(51,7564070381167729320071),(52,9195020328),(55,936859236700397701),(66,24483625863555102978187268),(68,285858029665083915074058001847105062935877063497072684),(69,905311496569012357),(71,5030582337589516297595698359279764),(73,314474552489409746191140593681),(74,515044717463179285298995593348),(78,1121520016971981000),(80,14161658060),(82,4422080338314117699579800034803847),(83,62871669679760696973426833),(86,549711874340248885204465402004),(88,549707643026093256057979797638),(90,2596462902913688551228468728619046),(91,139103322087612),(93,515044718053547153251739172996),(94,871548476862227120909902413841),(98,631425893818114600570394525853),(99,419247151880939454853230208444748456411142),(100,1121518367771648162),(101,14094540948),(102,8523427206779433664659),(103,2040039),(104,15101173893),(105,51509734987502575441508606129801043986),(106,140202632405182),(111,1427408316784381687730337842280312315817721877),(113,118207835955252),(115,1581108),(116,103365100068916),(117,86321730297989),(119,10000310324),(121,1220660),(122,86321663090740),(123,15638011944),(124,10537312308),(125,38688836253901174958448669),(135,711654509541597217),(140,1008893187613794337),(143,100615985537171),(144,9408979025201693687970),(145,968374535534575763),(146,557130448407167381323044233351),(147,14362271799),(148,127008023060615),(149,126035239624308496091488276),(150,2596440602764017399259205999001622),(152,846774597487591476),(153,16980295809),(155,17046683745),(163,2150128559605231334346751075393563),(164,139104932667549),(169,8080498149338322731155),(170,968376734893375635),(171,9150598493086072553676),(172,7563957791726800871560),(173,316951037510582242057031966758),(174,995397782834741403),(175,125908510998661),(178,762601591827481013987880181787),(181,7708078258839841491549495354630173),(185,1148545462221480112),(186,1139536059782209623),(187,11363757332347545362452),(188,7674624745370176069774),(190,123709823770817),(193,8080394567646874599564),(199,139104864624713),(202,1148544913002610895),(203,62870636590030026458628232),(205,1499188),(206,96718788228421267012968465),(210,7637807818416556556438),(211,12550823988),(213,74962182511230063470780455),(224,1387177408666705956),(225,66498041319243261653786772),(226,1148541614467727495),(230,38388006895661207953637405),(234,515041394060900506934109675662),(236,123708548587677),(240,123709823656081),(242,14093426709),(243,127008023060627),(244,17047003262),(245,15101313169),(246,139103322169492),(247,1139536613296578748),(248,70126220901799928511668391),(249,1607818055877165076),(250,7708107969703015867665382482886701),(252,89464532510094128935411720),(259,1008926177124515936),(260,97021019962578341330427959),(261,9335083923479846879284),(262,774711505958502453),(263,9224385467181551575197),(264,1026915284316102788),(265,1108005919286091926),(269,93696104699460626541699079),(274,8458022326779099100543935393898502),(275,8377402724799867251619418779992086),(276,842263300809064500),(278,8781695141206178521223),(279,8523251546600273862791),(280,819750800968704134),(281,1035927981531660455),(282,1035923583082487942),(283,1116998272919339061),(285,71947061712476749553207377256276992041),(290,2109551357672841624852033526038545),(291,93997782959210404992327709),(292,100067437764742),(294,38388006918185803495940137),(295,1769972931565568044),(298,127008962724045),(299,9298023808194401632309),(300,609136020496080754006671147156),(301,1108003719927357575),(302,102266259734690),(305,139654687866944),(307,8458074321168365905515481684746257),(308,126035239624308495621701677),(309,103669226418631032005124134),(310,12013690932),(311,255046176163273525740431646761),(312,139100905775156),(313,8376927352196233098610075601387524),(314,1031448572636569773),(315,614080526692377116527507513492),(319,8744747577974843482260),(320,138554371768461),(322,108202661339699891323461673),(323,716154814057291909),(324,1144050657679908961),(325,14905469169393964777511),(326,115457138711705834492715055),(327,14765670452),(334,1121519459564781641),(335,76775497453693314379817151),(340,8296297848208988024850515218472992),(341,614076294640225619794312962101),(344,32038895664264827462058000),(346,15101255881),(347,102266460979345),(348,11879686184),(349,106115355779234),(350,7748434234164989026331),(356,130870721258093759498199066),(357,16980385951),(358,316950433342644675346402902038),(359,6287839163020111044943508718927876),(360,14094467124),(361,14430011444),(362,7416370328338242347144),(364,1139516821147476115),(365,1126021967331451037),(366,626467785730337810705343070260),(367,1387141674136010772),(370,117653516066869),(371,1753174),(372,1139536065151434940),(373,1139514621251829812),(374,139102315061300),(376,136902083084342),(377,1396149973036613654),(381,936836143399403655),(382,3456759802611396243640586916833859183545827332),(384,990880987457028148),(386,16710631478),(389,140204712501300),(390,136904230830134),(391,14765670557),(392,124826313813717558510395439),(393,125357748543540),(394,9408979009256694407330),(395,9076622340863509913639),(397,118211392823431),(398,8043721781722605985924),(399,1139541561568633005),(400,1022574140041488761575365337126),(401,1032505466092466417194844479541),(402,2341748979016412046027744003744239460510766531348294647852),(404,68009715035039967707537544),(405,129757339050160),(406,16980263069),(407,136354408931537),(412,7084369465202650300469),(414,114852675792886372512522269),(424,9408879935014238273736),(425,17047486590),(426,11363757328498919055401),(427,139103322169396),(428,118210989957172),(429,2596405942860879737304711298285585),(430,477897147109524877472645136524),(431,9408979002109734609058),(432,139104999710877),(433,5172529480954918044955637892317236),(434,110514207752337),(435,14765711412),(437,13758783636),(438,77075551877505264414498868),(450,14093889002891697938487),(451,1032480683002375739525413904425),(453,115457138711697587953852447),(454,135254360244371),(455,864796144030818462),(456,9408807857625500999837),(457,31133566376633007601950749),(458,17114800357),(460,860288145685758111),(461,1148522920622260386),(462,3984960646211910934569),(463,16979828788),(464,1121526065158463652),(466,136905774383158),(468,5152281742740121736583994464714894),(471,2596398522474198902183388778930205),(472,123709488029855),(473,309516143387735215280178503721),(477,10921269719486788083750),(478,2039860),(484,124804368744580),(485,14765711517),(486,215421213909605466986906886161),(487,864795044049289269),(488,97021019962561846709772319),(489,108311694327940),(490,896305396087570564),(491,950348591616016516),(492,77078356052853981348880436),(494,136349979156614),(496,1139538263033618577),(498,125909249663177),(499,8302034753246813479057),(502,11437553313092724973609),(504,9408979023552426246306),(508,255046176679795866753950859272),(509,2596462899286689726929556604362793),(516,122060220784775),(517,127008023134343),(518,127008492937414),(519,8191286718314182787217),(520,1035945575462789254),(521,945879886487989155487029649430),(523,93997819861729392307134505),(526,1148544363515273416),(527,136353871487108),(529,9335174025162899816648),(531,936854835097075848),(532,9150301213174770294916),(534,1117012568382734481),(535,15100682335),(539,1513259508011958288),(540,2596462901704984106054075324022820),(541,126034796807881184953008164),(543,923326993851793540),(544,614079015092353718873641615413),(545,9408879921819226218658),(546,96718751479049957876768785),(548,9408974512256620175567),(549,986377388634980484),(550,125909114552392),(552,16644644964),(554,16712015912),(557,126035128835749417312296977),(560,2039848),(561,386275680263920817619081814069),(562,420608613493348021315209816303284129079316),(566,1040455223410811063),(570,2596440602763943589762162969780246),(571,100062269603894),(572,100613837561951),(576,14362091593),(577,15101288500),(580,126457260597391),(581,37886689664686391772209301811915726876),(587,14765596805),(591,9298167939327006572692),(592,8560302679977648242821),(594,7637857377803532640389),(596,16912449588),(598,1013431975908974737),(599,310367761530363595476730972761572304658473),(600,14352044306644888551455),(602,8597146621932096512134),(610,140203236565158),(615,140202833797267),(616,9076816019291618295955),(621,139104932896993),(624,37887541590262628033770625578773684265),(629,250085953045702788528489005064),(630,114852675792881974801506333),(632,122060220711062),(634,4021840609816753848364),(635,68627683121558699099494753616242483238),(640,118211393142943),(641,1071982619355644077),(642,968384431474770065),(643,139103053660295),(644,628947897159989211547749826710),(645,123708817088564),(647,14698111124),(648,316950432198946540577253228575),(650,2576175538225075449395465035399212),(652,138555176222816),(657,139103322226907),(665,240186664045584383773675610126),(671,1139547058992652476),(672,125733008169389994585333777),(675,115457138711701986202050622),(691,1013430872370716805),(693,945882908765635709908103430191),(698,1148531715977003167),(699,1144037465621446861),(700,140204712960188),(701,124825428261902436262141993),(703,1071984270166769830),(706,130306893521044),(707,16980385985),(709,21269757553241875813112242404375994400),(711,314474552821352054828417933341),(722,15436906723),(724,63776814436899185663033489),(726,107598678045244540498288645),(727,1139547610292166804),(728,2596457949942945162422234955120671),(730,1049454175321366676),(736,5866771763054439981108),(738,11364063612856670003220),(739,15638241320),(740,139104932864201),(741,139101711081605),(742,1121476580557750326),(744,1076477972511776935),(747,13208364209366676987945),(748,1139531664957227170),(749,314474552489441279634735104029),(756,89464237222577361335427080),(757,9076870068535266394247),(758,11437445230550093045801),(760,8043685748527271575685),(765,16980254925),(770,37782510824075525559132180),(774,1040449725517078711),(776,4095636594410358423596),(777,9408843892472384053320),(778,140203236507838),(779,9298167939327006965956),(780,250090184470570409514183761951),(781,139103322169477),(786,14698127508),(787,1648386740299874350),(794,623991906020791995925701869725),(795,1135037413527748780),(799,7748786679394007250475964538011726),(800,936835043887792261),(806,876598),(808,1148557008704118946),(809,9150575962989415014534),(810,1144045712428351662),(811,114856106887287382635020348),(813,76473782525626025237815458),(814,950370033166598281),(815,626473221542612510257459929129),(823,136903896260767),(825,15101100189),(826,314474552304843223513463783446),(828,3416421),(829,14093889002891697963059),(835,2576175535806817837663254319800352),(836,16980304029),(847,127008962699471),(859,549710363109187388973622886534),(868,15369732229),(874,4685968444011913281567),(876,257522057164172478927826223109),(883,140203706245335),(886,34714232180086052610982115290339210779670706880544),(887,136354543149262),(891,123709957939393),(892,96718788228411921164140573),(897,1139548160517439645),(900,140203236532443),(902,1148541614467702944),(904,14093889002892771967038),(905,96718788507646093580116000),(908,9408965512754483560623),(910,140203706269886),(911,16712007895),(917,140201625657503),(918,89464347903048400192700433),(919,16711983319),(920,135254830145734),(922,1787965337157812228),(923,15237542063728671211558),(924,113810326331526),(925,1823994134176776196),(926,3318039),(930,1013431975908999325),(931,3514653),(932,3547445),(934,16712122597),(935,314474552821352054828417941533),(936,1148557009711014095),(937,89767428043307229095829545),(940,262470492037476332793191841836),(941,38387195256937462955900969),(942,257522055762161382530610438152),(943,3318043),(944,3416349),(945,7933005284632488460420),(946,3547421),(947,3383583),(949,3514655),(950,1144037465621373086),(951,549700692145365843257385468049),(952,1026932878649893001),(953,9335169517714109235360),(954,8117472705028484751508),(955,968384431541878919),(958,3449129),(959,3481897),(960,3547433),(961,126035017979635242799349786),(963,1783483730447679532),(964,1819512527466643500),(965,1842030525603495980),(966,2596398512802681696328759917281321),(967,1139536612759576738),(969,8080520668986331078804),(970,9371954918371362455710),(973,886396201694690895436865437737),(974,2596457949942945193948532865024032),(976,3137847),(979,3547447),(980,14942340130748496445506),(982,136354877857879),(983,1139521217516265629),(984,1026900988382969956),(989,3547457),(990,127007486189744),(991,21270224056100978138143382098443239432),(993,3318085),(994,1044949476249731217),(995,3449161),(996,285858029665093445140570692476059773077381537992261676),(997,3252569),(998,2535563671855190644012429787316228),(999,2150190453584401461496005454520324),(1000,3318105),(1001,900800198816596040),(1003,140204712624301),(1004,124825944730198056974729238),(1006,115758484614792717451845673),(1007,14765555869),(1008,3514711),(1009,14647106643980540108804),(1011,14130782456952109105200),(1012,864771401797632064),(1013,1148554259388358860),(1016,1143994578694602878),(1017,140204712845519),(1019,3514721),(1023,1148536116574019782),(1024,3449189),(1025,3481957),(1027,126035239624308496091488292),(1029,3449191),(1030,3481959),(1032,11474329710398745780265),(1033,819735405523927094),(1034,1013430326641557663),(1035,1035908187637710950),(1036,13758963869),(1037,2596457944805010460585259159592992),(1038,2150098845719447346883892655210500),(1040,2150098843603716459575852614696964),(1041,123705595445384),(1043,14093884498192089227295),(1044,124826092412252981700476978),(1045,16980336840),(1047,1032518465439133596883513319444),(1048,1148557008301211796),(1049,139103322128532),(1050,127008694149255),(1051,26296534901074886576562205),(1053,2596440602764017376740107142537238),(1054,7221300425026880611667086758289449),(1058,31133566412668951580811305),(1062,139102986592444),(1064,140202430685341),(1065,314474552710815711071929016361),(1066,96718788228421267818274845),(1067,86441664369572614550798343),(1069,5172559208745083154613084496306308),(1071,96718788498638893922623505),(1073,316950432715576977328081018912),(1075,140202833682591),(1076,93092785694959711948185629),(1078,11437373174605322534943),(1079,255046176679795871702692831273),(1084,11437661434119002185778),(1085,1134992872366907445),(1094,139103321948308),(1097,314474553190408538990240464925),(1100,16711868617),(1101,1035942826683719814),(1102,7379517371482253041727),(1103,123708817088672),(1110,1026930676136566916),(1112,14020097521897922011165),(1113,316951037953259037440702988319),(1114,14093884498193632993367),(1115,124826313813698317728014367),(1116,123709823770784),(1117,51177428023221085793878941840464576518),(1118,419250309122047034703644909542538930888724),(1119,163),(1121,2596440602763943589763812707000349),(1122,609136020496080754006604038278),(1123,37783433390982034291671069),(1124,93393320049403090404974596),(1125,123708817088660),(1126,2596462902913688551228468929945641),(1127,14905541226988472623148),(1128,21103604058730494755186195042805252104),(1129,122060220809399),(1130,126035239624311244400599060),(1131,14429691997),(1132,1013428127416975519),(1133,126034354072493372836585513),(1135,123709756276895),(1136,314474553264218049226603929629),(1137,1581096),(1139,1135030266232430748),(1140,314474552489432272435614580767),(1144,136354073264332),(1156,631425590627289396237514752148),(1157,9150634525732254580777),(1159,1135037413527888044),(1160,623993719446414914264226988207),(1161,1013430877136019657),(1162,9335178503470135394356),(1163,1143985230362370113),(1164,14093983877),(1165,125908846616709),(1166,38388006945207401125904416),(1167,140203236450511),(1170,8560329696078257004680),(1171,136351724003460),(1182,96718788372538105765789725),(1190,127008492937366),(1194,125909316911319),(1195,1071984270032773325),(1196,609136020754357694537387278470),(1199,140204712886445),(1200,140202162643145),(1201,126038633730647414276530217),(1203,13134545706772720951337),(1204,1108007568822427798),(1206,136349240836228),(1207,14899929271),(1210,136902620020800),(1215,139103322202327),(1216,2596435660675377504125681800609821),(1223,1148544913673478303),(1235,93091014645392451370721300),(1240,7932955736241568268447),(1247,14905446623357811671084),(1249,1032480683002389265717458804777),(1253,96718788228420168440864797),(1254,136352864411735),(1255,115457138711705835902058558),(1256,140204712927451),(1257,3383607),(1258,14093884498192760234015),(1259,3416445),(1261,136904834859108),(1262,1071984270166614182),(1263,140203706269907),(1264,21270224038767098501290703002733379606),(1265,837758051981418645),(1268,1116968033194614833),(1269,16846127252),(1270,139104060407956),(1271,11437373172956055117855),(1272,140204713017564),(1273,1148539965200285846),(1274,140202162667679),(1275,3383679),(1277,314474553190408551085539557407),(1278,703187724824897537175839735820),(1280,136354475868247),(1281,4422035766125953499335997233741966),(1282,524328),(1283,139104798736604),(1284,140204712886460),(1286,8301967182756440096913),(1287,1062963875161890992),(1290,8560329705974398599375),(1291,426024),(1292,1013397337400311944),(1294,8781690632659889864870),(1295,8486484173537817460935),(1297,1116963634611494999),(1299,9408884439714182652111),(1301,1040449725517078678),(1302,1108009217821393055),(1304,140204713017532),(1305,115457138711704185023766583),(1306,1032480683002375749970774368297),(1308,8412661166796424061076),(1309,1044962121573064870),(1311,316950432973831394360215969809),(1312,123709823721632),(1313,11363464595622852853780),(1315,16644218932),(1316,65804493423953156612541914218265690156),(1317,14765711508),(1318,1148539963052490914),(1320,139654620700759),(1321,139102315061396),(1322,1044947826982305928),(1323,3416373),(1325,257522057164172480027539349524),(1326,9298230997419579539653),(1327,631425288912419899384035377314),(1328,139102985756733),(1329,8781663611061588770958),(1330,123709488152735),(1331,3383655),(1333,114852675792886372714111036),(1334,9335052421375286984858),(1335,139103322226893),(1336,140202833739935),(1337,15033172008),(1338,123709756276891),(1339,123709823836367),(1340,138003609215111),(1341,571997215223580456966013124756),(1342,125909182554260),(1343,2596457951153752716569418014277668),(1344,107901352330105554903859260),(1345,2596457951153752716569418014162964),(1347,114852675792886372982554684),(1348,112713432014996),(1349,905310946343420049),(1351,97021019962581091720347710),(1352,2576175539735826751410799137669158),(1353,1459226207484157956),(1354,11363757335096324431892),(1355,11437553318590417354790),(1356,316951035850177090650282180640),(1357,314474553190408538990710325280),(1358,1108007568553951367),(1360,113263187828869),(1361,4685909879623765975069),(1362,945824647734861876),(1363,127557107785864),(1364,316950433490362739825284775965),(1365,2596435651003860257738106603831316),(1366,316951037953259041289128001574),(1367,4686035998006323879967),(1368,140202833797265),(1369,11363716799950899028004),(1373,9224480046622017282231),(1374,89464348029142593159110694),(1375,38388006895662307465281567),(1377,16845930644),(1379,316950431387276289435437924384),(1380,2596435651003860257737006890876948),(1381,130857454665901),(1382,2596440609413220087604108717195295),(1383,3062960798467169325983717952733216),(1384,1148544913673674942),(1385,123709487816756),(1387,1008911878305341565),(1388,123709756727456),(1389,1139538264443338916),(1390,136350113390724),(1392,11437373174605322436639),(1393,1148557009711120574),(1394,93696104915636158239940630),(1397,89464237222577360865640456),(1399,15100780691),(1401,129359785628248726321930260),(1404,1148544912062988454),(1405,2596462901098639416655118619377684),(1406,287228385538451353318900097044),(1409,118211393167519),(1410,93696104744499372399837215),(1411,135254830145686),(1412,2596457949942945193948532864974870),(1414,96718788372538105631416337),(1415,7084252354570109820981),(1416,287228385649131817761157406740),(1417,316932297389270077608584019990),(1419,8302025743298712887456),(1420,1108003719927685270),(1421,14430011540),(1424,1144014365272825887),(1426,1040449725382860936),(1428,9408960997608574828742),(1430,1040455223679312073),(1432,9150584977888808198276),(1434,314470321470415540720478142508),(1436,103367511454560235886788630),(1438,139104999022653),(1439,1121524412534521910),(1440,123709957988512),(1441,1013428127618302111),(1442,123709488226464),(1443,389300641935207681905832873525591345864708),(1445,114852675792889672121196597),(1447,139105000005820),(1449,77078097870501145153618086),(1450,140204511650014),(1452,1013423726283423879),(1454,127558852305022),(1456,136348099903575),(1459,963870386419851397),(1460,8301827554674377588872),(1461,66497856797758229383905413),(1462,123709958095055),(1463,114852638899398225093468220),(1464,1148544911525945506),(1465,140202833838287),(1466,123709822853153),(1467,1139516821281816738),(1468,14094508165),(1470,115457138711705835902189630),(1472,9298059818841827450941),(1473,14093884498192558989367),(1474,1396163716931960851),(1475,139104060145821),(1477,11843278096073809510436),(1478,123709823721629),(1479,1148557009710989502),(1480,136353804632183),(1481,7932901679850289528979),(1485,2393557084698662332589892580884502),(1488,96718788372538105295929375),(1489,1148536116574019785),(1491,139102315454665),(1492,1117015317564457119),(1493,9335169512215611367583),(1494,8228216242957416915008),(1496,999917328803684502),(1497,62871559003799854209179781),(1498,9408708775685859311775),(1504,1117014218254172317),(1505,9150553446643297149060),(1507,37480722203628425615786028),(1508,9408695262138332397718),(1511,1148545463832150192),(1512,107598678076773038438522948),(1513,108312969494662),(1514,96718788498638895130607647),(1515,14610298723676822274079),(1516,1148555359436914878),(1526,968389382095954055),(1527,1148554258851373191),(1528,139103322054813),(1529,49186425787276915460773513362661474312),(1530,140202833731744),(1534,131406069620886),(1536,9408947485158948569250),(1538,15101173920),(1539,136354073288905),(1540,1026936177184374916),(1542,11437553330685045162015),(1547,8412697197792869286036),(1548,2941239),(1549,9335178522162974015650),(1550,2109531549725444853037173026586632),(1552,108202698242201285109932073),(1554,262463237744553761983627837444),(1556,9076766473647598149791),(1557,1044949476249747589),(1558,2596403464562838815329111993745430),(1561,16712122569),(1564,1108009218089869462),(1565,17114833101),(1566,140204712960220),(1567,17114800360),(1568,1067478469435760772),(1569,11437445232199360462895),(1570,8449613206687204286623),(1571,7674638256168252850309),(1572,140202431144134),(1573,9408947490108965724358),(1575,139647976980508),(1576,1076486768202145926),(1578,4219246330294658346999938901147780),(1579,67),(1580,77078319204407881946759340),(1583,139105000005852),(1584,140202833797270),(1587,1035941177416278153),(1593,74357424376962982666748038),(1597,129757876101284),(1598,115457138711705834291388478),(1599,135254360244374),(1600,140204712665245),(1602,14905446628856175190060),(1603,14765711556),(1607,123709957939360),(1609,14765670533),(1613,1148541614803312848),(1616,140202632143007),(1618,2596452998182788052430182181765142),(1619,1108012517094449353),(1620,123709823754400),(1621,17114521759),(1623,1013431976714690720),(1626,140202833731774),(1628,314474553190408538990576066592),(1632,15101296785),(1635,140201625632927),(1636,38388006850631808145678353),(1639,9408852908469007302810),(1642,96718788498638895332106272),(1643,17114800329),(1647,123709957996737),(1648,3969848465594599379602773812884663590067707940),(1652,107598678076772488547999780),(1659,136904097587350),(1661,15975411822828426936342),(1664,1013406682913554568),(1665,140204712763580),(1668,140204712976574),(1669,107598678058758090038738980),(1679,7121298999747663904928),(1680,1117016417478754461),(1681,9408956494009484419229),(1682,1117016417612955807),(1684,1148554259388268703),(1686,103370499912668569754288150),(1689,1148554259522642124),(1696,1117016417277452492),(1697,2576175539736011340463570250334263),(1699,11437373174605322559519),(1700,126456051982423),(1701,1139547060267884750),(1703,16979828883),(1706,77078356052853981348880541),(1707,1148557009710866622),(1708,127007486189734),(1713,1116979574845399063),(1714,1117018058960478249),(1715,136352931922057),(1716,8781695141206782714022),(1718,1117018055470555173),(1721,15638257736),(1727,21270224085808818997929907575645798420),(1728,316951036920110767672687640608),(1730,1044949476652220591),(1733,123709823778973),(1734,1116972981668618372),(1739,1029997548557217048855180664870),(1740,14130597807717649653791),(1741,16980385952),(1742,1044949476249747591),(1749,67405252188283597323616392),(1750,139104865722574),(1752,14905446628856040898589),(1754,1026935627428962436),(1756,15235514516),(1758,125908712800453),(1759,7674732831760427630725),(1760,11363649245956488470569),(1761,232728608416365237878943967476881662255422138998824982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732223 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a2e7c5f9008d 0xacc02342bf857e 0x1d603a80468567 0x11a03cc079008d) (w 0xc1c023407180e2 0x8ae1158046860f 0x8ca023c24b008d 0x8e411842338472)) (q (w 0x8d611c82348463 0x832108c2390421 0x8e4161420d8472 0x1ee11c807a8497) (w 0x1f2211bc239046d 0x9ec10642398c1e 0x250213dc5b90b7a 0x312a161c947005a))) (q (q (w 0xa5c11845bd8d7a 0x178602d881c852f 0x1ec22f9c46112d9 0x204c13d83430766) (w 0xf4c0068309077a 0x1fa406788170792 0x9ee2f9896d0632 0x22fc1eb83d305a1)) (q (w 0x205c00c85cc8767 0x17f43d886a1019e 0xecc006834304f6 0x25b418c87e90be6) (w 0xfd418484ae8b9b 0x181c3e980cf102e 0xc643f4800d0686 0x9ec2fe85f30766)))) (q (q (q (w 0x2ca430b427b92da 0x17343f8827b05ca 0xf5421f844b0766 0xc6445f87e907ae) (w 0x3437483d312da 0x2d741ea85d2801b 0x173c3f883c90c86 0xafc0eb8b6884f7)) (q (w 0xc644a44087810e 0xacc12e41d7819e 0x178455e42b38572 0x10ca172c5e715d6) (w 0x55a1d9c07901ee 0x1ab417b41578aba 0xa410643c986f6 0x18ac2df846f04f2))) (q (q (w 0x39400640298966 0x3124294885a87a7 0x321eac9611542 0xd721ebc113021a) (w 0xde4555408d811a 0x10ce406803886bb 0x1e8c52b86790efe 0x11542f6843f8f3e)) (q (w 0x33c4cc83790e3e 0x265c1868319128a 0x27d445083bd072a 0x267a225c99f098e) (w 0xe544cb44af99ae 0xbe42728c208b7f 0x87435789d314ce 0xcc42d984e08b9b))))) (q (q (q (q (w 0xc2423083bd09ba 0x30fc29e8a0913e2 0x3b406789990a32 0xd0c18484e08b67) (w 0xc644a28455077a 0x112c4c483f50b66 0x12bc4bc80cf1332 0x112e4cf8395133e)) (q (w 0x12be29d83eb09b9 0x112e4cf844b187d 0xb1c6e085cd0f21 0x267a270c5e30b42) (w 0xc344cf45b3987e 0x17362fe899e861b 0x32ac40185ad1139 0x1e5c46482f519ae))) (q (q (w 0x13846e082471312 0x1a8c2e689970b42 0xc644a288810682 0x87416386b105de) (w 0x266422585b3061a 0xb9a2d9c99f019e 0x265c10384e10fe6 0x335c1ca8c3b1056)) (q (w 0x22041a080cf1332 0xc342d985190896 0x81e4cf8319128a 0x81c186c3bd133d) (w 0x210c5438c20840f 0x112e3c8874914ce 0x81c4cf8455187d 0x1014115857e840f)))) (q (q (q (w 0x9ec08680d68457 0x1a6424f8b790a1e 0x1af438385d513ba 0x267a086c6430456) (w 0x281a115c9450632 0x131c54e84090a0e 0x9ec195857c84f7 0x17b213dc6290f1e)) (q (w 0xfbc169432b882e 0x4fc11b80ee882f 0x2684344888081df 0x26642f184608a1f) (w 0x1e7a2bec99f019e 0xa7422643238646 0xa764cf857d132e 0x1a2c1bd865f132d))) (q (q (w 0x1b2c1de892d005a 0x81c4d186070612 0x268406789990456 0xeec332444d933e) (w 0x17f4314877f15b6 0x265c31c87a30b3e 0x21bc1fd85ed0656 0x262409983f5077a)) (q (w 0x81c4d1837b12f2 0xc24496821d0456 0x10ca099c0cf1332 0x1e8c3a98a570cf2) (w 0x17f42f689970f3e 0xdec099871f077a 0x81c4d18309125a 0x113406789990456)))))) (q (q (q (q (q (w 0x11844cf89a1053a 0xc244cf4133933e 0x7d422c80888777 0x213c53587b31696) (w 0x2ab454889d31086 0xb1c2f680190476 0x18f418683430d46 0x24b41bd821d119a)) (q (w 0x2b5c3678a730776 0x266c4ae829d0266 0x2664354822b0756 0x81c4d1899f019e) (w 0x4ce2638c728113 0x131c462804918fd 0x92024c6b9019e 0x1e0455e4025804e))) (q (q (w 0xa1413783ad101e 0xfd42f2821d10de 0xdfc31e8b7c804f 0x188c10185aa8457) (w 0xd343118a810d46 0x2ddc37f423b8d46 0x283a142c6590c8e 0x117c38c429d88fa)) (q (w 0x18bc68186fd05d6 0x14ac1f8430d8db6 0x3a1d6c6bf0ad2 0x30ec28383f10ad2) (w 0x321ddc7f30d7e 0x26004800f0026 0x299450e8299015d 0x101c53181eb0812)))) (q (q (q (w 0x92c33440138aba 0xaca057c655063e 0xace33186691216 0xf4a18fc0310419) (w 0xae433643d38816 0x256215cc5c70c5a 0xfee35f855f038a 0xa4c1f7890f0539)) (q (w 0x341c783a71636 0x714267896f025e 0x32d40cc8b73098e 0x1c5c371870d18c2) (w 0x157c35f8731090e 0xa415c412f87f6 0x11bc07986990122 0x36f453e862b09aa))) (q (q (w 0x74c25980d11982 0x79416f4029980a 0x203c404874911b6 0xa54125409183fe) (w 0x7162f789568333 0x190c5e78acb14bd 0x19ac281890a83cb 0x22125c4a70c92)) (q (w 0x15642cc429397ea 0x129c00442958a42 0x12cc31986688573 0xfbe6028008874f) (w 0x165c25385210011 0xfee0ef8cdf180a 0xfbe5a28ad907dd 0x10ce46f85650011))))) (q (q (q (q (w 0xa542cd85630011 0x32226c89f0972 0x13ba038c06900e2 0x1c7434a8a7918a2) (w 0x2222cc6bf0e36 0x29bc004445f82b2 0x11f6317800888df 0x22267c5350011)) (q (w 0x1b6c3f983ad018a 0x12cc00440c58d7e 0x1a4c0f28a27075b 0x13be384855f16aa) (w 0x1fcc18686e70011 0x2f2414d8234861b 0x13e34e804f0e42 0x3d607a8b6b0261))) (q (q (w 0x1afc469804f09e1 0x14414b404f823a 0xb1c1aa4051898a 0x1d44291846e846b) (w 0xbaa14bc55f0d7e 0x1afc2bc830d0c96 0xbae1a18a7e8537 0x117a186c525099d)) (q (w 0x22003c00700da 0x7163218709038a 0x13ba1aac5270011 0x3222fc8bf0b9e) (w 0x30ec004446f81e2 0x5660e78158898b 0x133e26380f30195 0x143a291c0ed0195)))) (q (q (q (w 0x2a9a287c3430682 0x2c3a292c0f700f2 0x6cc44b452b8686 0x10d22bcc10f10ee) (w 0x12ac004457d81ee 0x2cd41c587588aff 0x166622a871e8717 0x1afc1f88c3b0fd5)) (q (w 0xc1c49b459f917e 0x26a43528afb0b57 0x2b6a2d9cba907d6 0x26a452185c703ee) (w 0x2bec3da86a514ae 0x2cc43468937007a 0x39400685b3153a 0x229c26381bb0682))) (q (q (w 0x13542d9c0d91546 0xa242638c9309ae 0x221c2cf89c70756 0xf4e26383d28b9b) (w 0x173634485130b99 0x27c4090856908f9 0x2bea090c8bf0fe6 0x8261a0803d0412)) (q (w 0x2b1a23ec5990b99 0xd741bc86b101be 0x37e3518343058e 0x221a2b4c9b30b56) (w 0x23c2187c4c7061e 0x2e8c1ea86531512 0x173645f84c717de 0x271428e8513061d))))))) (q (q (q (q (q (q (w 0x23c223ec59908fa 0x259a2e9c69f04aa 0x22120f9c1ff03e6 0x3b444145d581da) (w 0x15c62b88c448bc3 0x2abc2b880ed10d5 0x7cc2f08395189e 0x292c1ed80d90baa)) (q (w 0x33c1a180c9190e 0x6dc06f45d5917e 0x175418740df8e52 0x175623e85130a3a) (w 0x17862f385d31351 0x2a62062c8bf0189 0x24dc16385f3843a 0x2a8c453857111a6))) (q (q (w 0x6ec263859f138e 0xd041ed81f31352 0x17d64e28689110e 0x342fa83bb0511) (w 0x3641e980e51366 0x131c26b8c9309aa 0x271423e83ab0a26 0xfa1ddc8bf0baa)) (q (w 0x1bf442486cd1466 0x17f44ed8c41105e 0x1c7c2a180d90bbe 0x3246438a4b1926) (w 0x4844db8899098e 0x26dc39388bf019e 0x11f428989b50242 0xfe1dd80cf0baa)))) (q (q (q (w 0x16e2148c2910465 0x317c3498adb063e 0x16e606c8a4a863f 0xd040dd87271531) (w 0x220c4d682c7043a 0x1c7c18485fd167e 0x1cbc4d545f58242 0xce40f945f58bea)) (q (w 0x292c1ed80d914b6 0x17e62d085e3190e 0x235c2fa83ab0612 0xeec2ea847d0a26) (w 0x18a418f403f807e 0x16fc4d1431f8bfa 0x11f6489809c8777 0x29dc6c585bf875a))) (q (q (w 0x17d60f989ac8bab 0xe9a2ffca8f0771 0x1b7c12e8655056e 0x2dc37e83cf015e) (w 0x29dc004862f0966 0x22fc4bf8121019e 0x164c5b685be8243 0x1cbc4cb43a78abe)) (q (w 0x33c4cc81f30b7f 0x3642cc83db0a1e 0x482300cc871496 0xc2444a46038756) (w 0x35fa304c37b0702 0x15840d686090b72 0x12cc2c9859d0a86 0x1c9453b847d0012))))) (q (q (q (q (w 0x180c28c887b0d46 0x36f42fa447d8c02 0x15742ab83db01b2 0xd040648c871496) (w 0x33c23e888b136e 0x118445f8601074e 0x11f61c085fe8193 0xfc28988d70191)) (q (w 0x30e4345820e8193 0x165458b83ad099a 0x74c2b08a65022e 0x165c2598156841f) (w 0x29dc00444cd8ee6 0xaca2dcca6f12fe 0x1bf41e986df0caa 0xad40f6861b0052))) (q (q (w 0x13342c885570aba 0x22fc2dc81570c5e 0x16e40ab80b7079e 0x7b638380b78756) (w 0x3244cf88d70a26 0x11ec3e642b3807e 0x27dc0c888570e22 0x3740b387b30ece)) (q (w 0xe046bf885501b6 0x150c2b088a70362 0xd044dc803f133e 0x2714392851f0d46) (w 0x32446b88870566 0x165425f886482cf 0x24dc3a781ad0372 0x26e4289816712de)))) (q (q (q (w 0xacc4e2803f133e 0x59e06488d7110e 0x12cc00487090839 0x64664d8b730972) (w 0x3244cf8167138e 0x2e201fc513007e 0x62064c4891136 0x59e352839d14c2)) (q (w 0x2c62159c48d1b55 0x324c26a8dbd083e 0x317c50386950dba 0x24da23dc5130c52) (w 0xc0c2d085e314b6 0x3641e983db1366 0x131c26b8c9309aa 0x155e01f894f0a26))) (q (q (w 0x2c64279850d11e1 0x11ec2ab89a88ac3 0xfc4a789c511c6 0x11ec28e830e88f7) (w 0xfba187c513133e 0xfc4a7847b83be 0x155e230830f861e 0x17e44a3882b1b79)) (q (w 0x31fc58c84030612 0x324c072800d0236 0x25442638c871496 0x1ae428988770a3a) (w 0xc6401f894503ae 0x251a201c557061e 0xf2c201455782ce 0x6417844038a26)))))) (q (q (q (q (q (w 0x251c00b86a50a56 0x254c0eb872f0242 0x118418c8513074e 0xfc18784030baa) (w 0x14a400440178a26 0xd343c3403f8a76 0x14ec00441218676 0x22fc2e6896107aa)) (q (w 0x1db45508b30861f 0x167a1d3c4c7087a 0x32e21eac7f31b5a 0x167a201c3430d46) (w 0x12542c6443d8a7a 0x30a4550800c8b23 0x131c363811f17da 0x194c091800c8b3f))) (q (q (w 0x2c642b087951542 0x2fb41d386c7160e 0x15bc06a4123898e 0x97645f825c81ab) (w 0x20c21cdc8bf0735 0x22fc48a43a7917e 0x110e45f84428ac3 0xaea2b7c8bf1801)) (q (w 0x22fc5b842bb917e 0x173645f8c1a8b73 0x2b21b6c8bf06d9 0x22fc1ec40ad917e) (w 0xe6645f839887b3 0x1dba2eac8bf0ca1 0x22fc2ec45f5917e 0x75645f81d48bb3)))) (q (q (q (w 0x1eba1afc8bf06bd 0x22fc3ba45f9917e 0xca645f83288c03 0x1972066c8bf0199) (w 0x22fc1f84603917e 0x182645f878e87e3 0x2932305c8bf0e71 0x22fc68f460f917e)) (q (w 0xade45f82b68c2f 0x16a20e1c8bf0385 0x22fc32d45a9917e 0x187645f86348c37) (w 0xc52180c8bf0601 0x22fc16e4315917e 0x18ae45f876285bb 0x355200ac8bf0029))) (q (q (w 0x22fc1b1462d917e 0x15d645f857486c7 0xa121c8c8bf0721 0x22fc0f24285917e) (w 0x13be45f84ee83cb 0xa6a13dc8bf04f5 0x334006429b917e 0x305c64983d28c67)) (q (w 0x57e078815e87a7 0xe8c4fa8695009d 0x1f2c3c3404f8ae6 0x26a41e08b4e8747) (w 0x1224345826f0352 0x260c27884f307e6 0x72408b84c71366 0x13541f589a884df))))) (q (q (q (q (w 0x1dc21e0c53902ce 0xcc458d813f169e 0x9bc005860b0d16 0x45c0e48ba909e6) (w 0x10642c6400b898e 0x874459867d0656 0x1e943fb854f0bca 0x19a2137c3890bda)) (q (w 0x27b45fe84f1065e 0x18a4305841f053a 0x26a413d815f0c12 0x229c1c485ed048e) (w 0x28141e088f10016 0x24dc4a788871056 0x2e26387071366 0x4fc5e188e718cd))) (q (q (w 0x3640af80cb09ae 0x281400c81771352 0x275445381170392 0x210c41c874913ee) (w 0x2714351834f1162 0x253c44384c70016 0x2e4d98937133e 0x17120bbc8e3129d)) (q (w 0x5c24f80d908ca 0x107426389b30d62 0x6cc1ea89c5069e 0x221c4cf8cab114e) (w 0x26cc4a78177043a 0x2e00589c7126e 0x9ee2638dad07a5 0x1e7c52b816511b5)))) (q (q (q (w 0x6cc1c48b9b05ee 0x2c6c2a188a707b6 0x182c206850101fa 0x1ab413d84071632) (w 0x102c4e385e11352 0x131c1ea882b0ba6 0x1b0c1638983110e 0x174c0af863282cb)) (q (w 0x20820afc4c70816 0x161203fc08100fe 0x304334813b08d2 0x2baa040c1db096e) (w 0x219203fc06100fe 0x50c0a2807f0102 0x26e44fe816d00fa 0x1d1c3cb877f12d6))) (q (q (w 0x6cc1a78dc10f32 0x20606c849e80ff 0x1b9c453800900fe 0x190c2dc8cab032a) (w 0x26a40ff81cd138e 0x221c00b84c702be 0x5944e282c7133e 0x260c49b800b140a)) (q (w 0x253c181899f129e 0x2b6a005c94f08f6 0xb7c2a181f712aa 0x1ed452b81bb0412) (w 0x203fc341007a 0x616380db01ba 0x22ec4d485c700fd 0x8844e98a570002)))))))) (q (q (q (q (q (q (q (w 0x2a643d987b50446 0xa24551837b007a 0x26e426f83d5138e 0xb1c1a083ab12d6) (w 0x1fe44381bb0d62 0x37436982691849 0x40c07f82210f6a 0x230c4e5835d118e)) (q (w 0x32ac453837908ea 0x1ca4351874f138e 0xd044b589b9002e 0x3060dd86b1058e) (w 0x1fc4e382890be5 0xeac06089c507aa 0x221c0dd82c70682 0x2da060c00b00ff))) (q (q (w 0x2a5205bc2970a5e 0x88c3d387490002 0x2dbc54881b11086 0xb1c1a0837b0e9e) (w 0x271a000c6a30d62 0x2dc4e28001025e 0x26e400b84df098e 0x2c1d5888712d6)) (q (w 0x64d980c1133e 0x229c2b881f31351 0x2a8c06c83db0b66 0x271c14484d709aa) (w 0xd041d583d50a0e 0xc26388870016 0x26c40e38a028183 0x1274109836f10ca)))) (q (q (q (w 0x1aa42ed88a711c2 0x221c0dd89831546 0x31fc025825b0016 0x2c6406089c50a86) (w 0x25bc363811d098e 0x26cc000893700be 0x1be42498146825f 0x1ed41be816d0b1a)) (q (w 0x235430287470fee 0x1ca40dd834115e6 0x113c18380810287 0x32ac20e87eb114e) (w 0x3044e2812f138e 0x17c4b78b190a86 0x25ac4dc8017098e 0x26cc0058983110e))) (q (q (w 0x449b811d0d8e 0x42d5405f933e 0x28ec109827a8103 0x229c10a811702be) (w 0x271c14480371532 0xf5416386c30756 0x267c0dd805f0682 0x2422060c00b110e)) (q (w 0x36433b812d01fa 0x229c1bc835d118e 0xb1c1a08cab098e 0x1d3c4e386a30e52) (w 0x267c0dd89b9138a 0x30600580c1110e 0x4be02f85cf0b56 0x229c4e287291395))))) (q (q (q (q (w 0xf44e38cab07aa 0x26a46e08a570f6a 0x221c1a080c10bde 0x2c097805f133e) (w 0x84c242827a8183 0x229c4b7815f18fe 0x2c1a089c7006e 0x17c361899f110e)) (q (w 0xf540608937023a 0x178420d883c828b 0x57c109858d1352 0x1d2440087f708f2) (w 0x210c41f8841114e 0x260c00b8b6f006e 0x1b0c44381bb0682 0x24dc08e812f00be))) (q (q (w 0x267c00587290182 0x5960a289c50d46 0x2f541b5831705c9 0x36406d80dd0772) (w 0x28d40a187b50ef6 0x150c3f589a9089e 0x32ac4b7815f114e 0x260c4dc896b002e)) (q (w 0x1b0c44381bb0682 0x24dc08e812f00be 0x5144e287290182 0x5944e3899f0016) (w 0x27142c788a680bf 0x26e426380b7145a 0x24dc361800b110e 0x20422f89c7060e)))) (q (q (q (w 0x1a8c54d408180be 0x271c4e281b10702 0xec463080b7114e 0x17c4438341002e) (w 0x2de49b811d0016 0x191400940018002 0xa5c4e381ed1a96 0x4e000805f0016)) (q (w 0x2c040824d016d 0x4c4e280010b86 0x26a43ae89368027 0x17bc4698061055e) (w 0x13bc4ef88650bbe 0x271c321855f1562 0x17c04080010026 0x221c4c1800b0682))) (q (q (w 0xe2458188a68003 0x91c0b385ed1b5a 0x4443802d1352 0x28144d989c7126e) (w 0x1a8c00c84508017 0x24dc00589c5069e 0x28144d98001110e 0x2e4a78303138e)) (q (w 0x8941c188090f35 0x188431185ed0436 0xe7412385e3069e 0xf544d488a7138a) (w 0x1054443802d1956 0x24dc35882c70002 0x253c502800b0606 0x1ed4154400b9366)))))) (q (q (q (q (q (w 0x13ec4e28a350fde 0x137c0168bab1352 0x420a89b9002e 0xd0401b88a70376) (w 0x1fc49b8307110e 0xeac4d989c70512 0x26cc03f85aa8027 0x1f9202fc99f0016)) (q (w 0x1ed427d88550962 0x7fc394880710c6 0xb41ea89a9138a 0x10544dc801709be) (w 0x221c0dd83410002 0x1fc49b804f114e 0x26cc005801300be 0x180c592400b933e))) (q (q (w 0x45c1098a2b180e 0x25b2009c1e70d86 0x79c09484c716f2 0x329a005c0010016) (w 0x1834284804f8d32 0x17e20086c3023a 0x312434c8c0703e1 0x2a03fc5bd15f2)) (q (w 0x2712000c001056a 0x40b186890ad2 0x754207400b836e 0xc6c03d8489143e) (w 0x23c45d489190a02 0xf2c09f85290a76 0x271455f88a7022e 0x74434480ed098e)))) (q (q (q (w 0x26cc1818937043a 0xc0c49b8a05058e 0x15ba03dc94f0002 0x1fac088841f011a) (w 0x3b4263852304b2 0x271c1c886bf03a2 0x1ee000894f00f6 0x1a45d4814d0d6d)) (q (w 0x4fc29d82ab00e2 0x6fc08b83cb060e 0x3b44e28aaf114e 0x1a61d580010d12) (w 0x6fc08b86c704b1 0x2abc42988a7126e 0x1a2407684c7138a 0x271c03489b30002))) (q (q (w 0x1ca44e2406980f6 0x4005843d0103 0x1ec0348cab114e 0xabc1ed858a8017) (w 0x12bc43284dd1352 0x9643f581cf0a76 0x6dc49b811d12de 0x229c394834301be)) (q (w 0x3b42638cab138a 0x1ec0008163087a 0x2c2f280690d7e 0x2e4cf89831366) (w 0x4034c6891389 0x236076800080f7 0x26a40ff85e311a1 0x2c434d8ba907ca))))) (q (q (q (q (w 0x25b402a814d1726 0x2345458777027e 0x229c08b8b030116 0x267c4e3807b157e) (w 0x24dc10e82c703a2 0x2814000894f0606 0x418789b30016 0x29545e1407b8016)) (q (w 0x110404580e10c56 0x22e00081bf022e 0x23608180ff0e69 0x22c4538aaf00d1) (w 0x3dc03c8001060e 0x2c64cf89c70756 0x2344eb82691491 0x2b2400e82210f6a))) (q (q (w 0x2b1c3ce8b0919aa 0x271439483430d46 0x6dc0588379018a 0xb1c358808b114e) (w 0x3dc03c8307126e 0x44dc896b002e 0x8da00ec3ab133e 0x2045c3ab05de)) (q (w 0x7404589370b3e 0x2364d9800b00f6 0x1fdc2a380bd0715 0x1ecc3dc863b13ee) (w 0x1aa4157819d0daa 0x2c61c0854f036e 0x24dc08e808d0245 0x2c00e80010116)))) (q (q (q (w 0x16c200ec07b1366 0x7203dc6b1043a 0x2e000800b061e 0x133200ec8230001) (w 0x107c00e408b8a6e 0x6d44328075010e 0xc1c49b80170806 0x74c04589c5140a)) (q (w 0x14c41e5401d8002 0x2e000800b010f 0x278200ec01d138d 0x1a24000408b8a9e) (w 0xf2c58c8bc0811b 0x43618213098e 0x23c205bc1170016 0x190c0ca85230dce))) (q (q (w 0x1e5427940bd898e 0xbdc07e84d71632 0xe24356884f0f4e 0x2f416389c713aa) (w 0xc0c49b80ed098e 0x44a7808d138a 0x229c4cf800b0d86 0x65451c408d816e)) (q (w 0x271455789c7017b 0x1a2407684c702be 0x267c05b88a7011a 0x3482046c00b0002) (w 0x41078a65080e 0x117c00e40b78016 0x23405b88a70016 0x287414c8230803b))))))) (q (q (q (q (q (q (w 0x101c2ae840914c6 0xf2c690846d0c8a 0x2c000808d003a 0x1e9c43c8508803b) (w 0x275410a884f1ab2 0x1ab420086c3157e 0x24dc16380690712 0x229c00089c700be)) (q (w 0x267c00e800b0026 0x17dc200807e8003 0x20d4250896c8027 0x17dc0098001165a) (w 0x2c00e81e70802 0x2e1c4808a8003 0x29945a188d9143d 0xd0401e401d8396))) (q (q (w 0x1a60db807a80bf 0x1b6203dc6d30f35 0x1fcc262407f87be 0x1fe03f88c88117) (w 0x155a046cb19182d 0x252438f85070bfa 0x112c17140b7819e 0x254435187230a56)) (q (w 0x33c4a482c7016e 0x32c06c80ed05e2 0x4cc58c8bad07e6 0x1ae42638cf718fe) (w 0x25244a085990bca 0x2de08b8319019e 0x20342fe8039128d 0x1c7c52b86790efe)))) (q (q (q (w 0xe2417a879f0f46 0x252435482c7043a 0x2dc44b82f1019e 0x2de18c89530b32) (w 0x119c1e780b9015d 0x17ec09c84d50e0a 0xc6406785070c5e 0x822057c0cb01da)) (q (w 0x24e444487270376 0x1f417d40b99392 0x21740dd8171096e 0x1794225407d90ea) (w 0x118c54a89b7130e 0x1ed43a38b0d00fa 0x1a8c394812b15e6 0x2bc184887b0172))) (q (q (w 0x3c06580d901da 0x2c642a183f30912 0x33dc63f81330092 0x2dc35c80cf098e) (w 0x3e33781170b32 0x126195867d1559 0x221203ec24d1369 0x220a057c8a51546)) (q (w 0xccc1a0880d0f36 0x17b454c87a3067e 0x2e6163837b043a 0x2e444a8aa310e9) (w 0x2e60878727015e 0x1ac410e82471609 0x24ec45589ad1116 0xc242fe80b9136e))))) (q (q (q (q (w 0x131c067832d0e3e 0x30603e89308173 0x22a44c281b704dd 0x24e2062c72710a6) (w 0x3040628895155e 0x22ac39480688183 0x3044db89c91276 0x2dc06780b90612)) (q (w 0x72007c00f0b32 0x3c044866f019e 0x4d409c808c803b 0x1ae404e872f07de) (w 0x37042df408d898e 0x24b42f6879f14ae 0x251418483810a1e 0x2344d189991142))) (q (q (w 0x742cc8319019e 0xfcc422400f801e 0x28e458d87ff07b6 0x33c4a484c701da) (w 0xc2418c8923128e 0x36403f82e0803b 0xb1c00e849f0a56 0x254435281ff0b42)) (q (w 0x25044a489471246 0x131c067841d0632 0x6dc40d401d8612 0x269416383790e52) (w 0x1fe49889b5114a 0x22a44d5843f1609 0x1ea04ec6b1043a 0xe7404882eb0c46)))) (q (q (q (w 0x1ca403488a303fe 0xb1c04e86a30686 0x3b40a1887480d3 0x305c2a1844f01b2) (w 0xdbc06a84590012 0x6dc4e187b50772 0x225449783430e52 0x1a432689391252)) (q (w 0x177c22a801d00fe 0x32ac184871f0116 0x10741ca8c57098e 0x762c180cf001e) (w 0xde41a188110bd9 0x26641dd8945125a 0x22c04688a10a32 0x107438383191956))) (q (q (w 0x741848461019e 0x5c0008899001e 0x3e69283e68003 0x23c12e401780ce) (w 0xa0433386450c8e 0x6140c38c07029e 0xb420a8d730f26 0x19e24686ee803b)) (q (w 0x95a034cd290c59 0x60c3c986e504fa 0x28044c8407b85b6 0x3203fc0010b06) (w 0x39415081ab0096 0x125c30083c50c8e 0x7246d6853f0bb2 0xdbc10a88a71ab2)))))) (q (q (q (q (q (w 0x35cc17b82f90826 0x1e444d989d313ee 0x841638dc10032 0x1a9420a89910d56) (w 0x12e000802d1352 0x13042648d2d0be1 0x24da045cb7907d2 0x1fc025808d8606)) (q (w 0x12e00089910a96 0x26a4047c02d1401 0xc0c49b8ae5048e 0x175444389b30f5a) (w 0x281402589c71902 0x160c0008991138a 0x34a430a404b929e 0x9da048c3970886))) (q (q (w 0x221c30e881901da 0x72404889c7039a 0x24dc163802d0dd2 0x27620a8d730606) (w 0x271c32186bd16a5 0x356404e88a713aa 0xbe417b821506de 0x26cc4e989f71ae6)) (q (w 0xb1c6e084e10f22 0x105418189371722 0x264401689a903fe 0x12c502807f0002) (w 0x874024404b929e 0x12616383f50bca 0x1b742ec82850459 0x36742188c0709a6)))) (q (q (q (w 0x394078800d080a 0x27620a8d73027e 0xb646d682bb0f79 0x1ac09d896d0c02) (w 0x2760e4809d00e6 0x8742f1801b1191 0x1dfc401809d1366 0x26a40ff8dc10f2e)) (q (w 0x3f44e2807f005a 0x24dc08388a7140a 0x2644025894f0606 0x187400e409d8002) (w 0x4fc00c842b1366 0x1f7c07681c31352 0x144c28e8887005a 0x1ba40e48303126e))) (q (q (w 0xe14069401d8d46 0x1d244fb83111566 0x1bc442188390f4e 0x152c51186cf003a) (w 0x24dc00089911372 0x23c200ec6a30606 0x1474443881910a2 0x37042f1844a816f)) (q (w 0xc843cd40b98d46 0x1e44404862309ce 0x28d41ce85a10172 0x114410e86a31b82) (w 0x2dc04889b31722 0x40400e89c70e56 0x24dc08388a701fa 0x2de00089910606))))) (q (q (q (q (w 0x299c41484e71841 0x16842f187910dd6 0x1a8c1638dc1073a 0x2444d980b708a2) (w 0x27403f801d138e 0x2e440838101114e 0x44c88303126e 0x281402580fd129e)) (q (w 0xa343d083ec803b 0x39407884288097 0x2e6a048ca8b0352 0x41c1c4800b02d2) (w 0x26c0a3409d858e 0x2745cd85330936 0x219408383890696 0x7440ed88a7110e))) (q (q (w 0x26e44b581ad0392 0x14fc2388021129e 0x271403f801d0662 0x26444e3854b14a2) (w 0x26ca04dc2c70002 0x186c3ad8661124a 0xb6436f82a31ace 0x7bc4d48617078e)) (q (w 0x26ca04ec53f0946 0xdbc1e187bd0726 0x7bc4d4853f013a 0x6cc6e182f6813b) (w 0x27445381070712 0x1fc4e281ef1352 0x29444a7801d0662 0x44c889c70a96)))) (q (q (q (w 0x26e04d8a05058e 0x14f407689eb06c1 0x221c04d808c813b 0x26e4a789c5013a) (w 0x187c4d9839d126d 0x26c51885d5009a 0x7bc29f89a9140a 0x74198894f138a)) (q (w 0x3064572404d80fe 0x85467d409b8f36 0x26cc31f8d59109e 0x27623882c70136) (w 0x1364653842b053d 0x694348869b0502 0x53426580d70302 0x27407e813f1ace))) (q (q (w 0x20644d4879311e2 0x271c0e8802d01da 0x253c000899114a2 0x221c374807f0662) (w 0x2094367854b069e 0x288c502804b0f16 0xd340008991138e 0x74026833b1372)) (q (w 0xe246cc89d4813b 0x44c8809d114e 0x253c04689c7009a 0x1cac01f81c2811b) (w 0xfc13f409d976a 0x16e462c866502e6 0x26c4d98d730c86 0x26a404e88a7020e))))))))) (q (q (q (q (q (q (q (q (w 0x10544c8802d01da 0xc0c5c8893711c6 0x221c046800103a2 0x1ba41a7833b069a) (w 0x74198807f009a 0xa2c388401d929e 0x10436b89f70e76 0x1ecc102820301b6)) (q (w 0x8246c0883b0bfe 0x6ec1a0805f1302 0x106352837b058e 0x149405083ff1b39) (w 0x329c4d9404d81ee 0x28419f83330136 0xdc083804d1032 0x25b43478699180e))) (q (q (w 0xcb46a78625114e 0x221c2fc80ed0b96 0x1fc01689a90082 0x29444dc896b138a) (w 0x152c00e83ab0512 0x1360008991138e 0x1b3c6a185890bfd 0xdec02686a30686)) (q (w 0x741d5828914a2 0x44c889c70a96 0x236072846e809b 0x10b404a409d8146) (w 0x6a40d085770a1a 0x394078896d0146 0x1b46c64095838e 0x28e6b3813e80db)))) (q (q (q (w 0x6fc08a811f01da 0x2e602685aa816f 0x125c5bc804f1b59 0x13e362822f001a) (w 0x8fc22b821f0449 0x1a942f1896719d2 0x1632060c67903fe 0x8f4289816f0166)) (q (w 0x35c10a84d70282 0x1b1402782ff0996 0x3644e280c11366 0x17fc4d388b106de) (w 0x295c4eb877d0fee 0x1ee416286810ec2 0x2c341d787b50f6e 0xeac1448a51055e))) (q (q (w 0xd040dd84150a96 0x271c55188a7022a 0x7fc00e804d126e 0x264401689a90172) (w 0x252027c07f0002 0x2a2c06c8d7f06de 0x454027886500ee 0x6ec1a08aa3114e)) (q (w 0xeac144858302c6 0x24dc4e3854b003a 0xb44d486a5009a 0x13e03f80011322) (w 0xcc429e884d0659 0x2abc01b89c5012b 0x13c44380b7114e 0x271c026893700fe))))) (q (q (q (q (w 0xc9c536404d803a 0x1a3c663825d11e2 0x28241f885cd12be 0x13e6508c3b0db6) (w 0x972040c0210101 0x30f44af85a51576 0x2b8c6d680a10c96 0x1b6c3608d091aae)) (q (w 0x2b3445340b39876 0x30ec504833100d2 0x15d2034c9910a7a 0x36b432484a31596) (w 0x1b4c463404f809e 0x2e63d48759190a 0xb8c0b780db0295 0x13b442187490eca))) (q (q (w 0x321431080830ebe 0xd0435282c70172 0x1502041c3770a3a 0x20c05cc269055a) (w 0x2b72041c51d058e 0x2440cb87c50056 0x21940e382bf097a 0xb341b780830123)) (q (w 0x15142a484e31076 0x264404089b912d6 0x7449b80011722 0x1e40c4802d1352) (w 0x1494694804f138a 0x306026807f01ee 0x4343c48c431365 0x364369873b13a6)))) (q (q (q (w 0x1ecc10a8203040a 0x181446381010212 0x20ec49e879d158e 0x2042c189b912d6) (w 0xb1c0008b911322 0xb44d486a5126e 0x271400e88870682 0x3dc2928d29009e)) (q (w 0x1f62062c04d00fe 0x81441c83f30fc6 0x301c55486f10766 0x25ac27f86d10986) (w 0x45c889910102 0x26a43528937058e 0x741a0807f005a 0x36c17e40cb8a3a))) (q (q (w 0x1d2409589b300c6 0x1fec3fa8bd90f4e 0x1254478858d0dc2 0x1e1c065808308e2) (w 0x20402689b912d6 0x26a416380011322 0x1fc2928341005a 0xddc1b789c50a3a)) (q (w 0x2e400e893706e2 0xb1c00089910102 0x271428e801d126e 0x304062836f0122) (w 0x149407b8d29009e 0x62403f804d00f2 0x741d58237110e 0xfa411b857c809f)))))) (q (q (q (q (q (w 0x11046038add00e6 0x13c07681bf10a2 0x1fc026801d0756 0x221c03489c4809f) (w 0x13c45380fb0a22 0x2e444c88081009a 0x7449b82c70002 0x2b741f484a4809f)) (q (w 0x2064428844111e2 0x219444388a701da 0x6b40de81bb036e 0x13400e83ab009e) (w 0x18e183804f80fe 0xc543eb835f1b59 0x2fa034c0b30736 0x4540e3813f013a))) (q (q (w 0x62c23984e880e7 0x19fc421816d0dda 0x2a0c3a487470cee 0x1ed435289a715e6) (w 0xd040ff88070fb6 0x239c25a87c48107 0x12f424b83e900de 0x210c3b2816e80df)) (q (w 0x63404f86ed010a 0x21449382bc810b 0x1bc00684cb05ae 0x37439a8035020a) (w 0x10dc04180d901b6 0x2f5c258858d0faa 0x12f403988a70a9a 0xefc43282a300ee)))) (q (q (q (w 0x1da43fa885f127a 0x147443188070f6a 0x25ac44381bb0682 0x264404085831372) (w 0x7435284150002 0xb44d4806303fe 0x13c03489c500fe 0x54c0064035809a)) (q (w 0x1ce1fe840511e2 0x249c0398db90b79 0x144c2f184971366 0x26440408a351386) (w 0x18c01689a90002 0x13c03489c50686 0x2064076801d009a 0x4fa039c07f006a))) (q (q (w 0x1dc25e8bb3124e 0xefc43282a3039e 0x6dc03987b5161a 0xd0c07680b7114e) (w 0x18c03489c5006a 0x264400e8081009a 0x76027807f0002 0x165c2ce845d1a65)) (q (w 0x1363278d68806b 0x1d4680809d0555 0x3502027c1cb057e 0x72c5388c0511be) (w 0x2a4377859480c7 0x1d4680804f033e 0x6e443284bf057e 0x271403189c70e9e))))) (q (q (q (q (w 0x24dc4dc81cb0596 0x744cf81770756 0x16410a8044809f 0x31c02383f70132) (w 0x1e0a022c5a70b8e 0x116c3ac81470da6 0x15442a980451352 0x7744328b47054e)) (q (w 0x267c4dc896b027e 0x41c1bc82c7003a 0x1e943b582a30f46 0x2a5406e80db01b2) (w 0x295c559826103ee 0x27143518d470f3e 0x20dc1a080fb0042 0x44c8893702ee))) (q (q (w 0x4f45a086ee808b 0x21945a3854309ae 0x25ac03880750996 0xde400e899f1372) (w 0x3643d2876b020e 0x2acc1308a9501ba 0x1a8c6a3879f14ae 0xd0407d8021138a)) (q (w 0x5dc02788a7106e 0x1660008991126e 0x166c2cb84a70ddd 0x11409a8c051a66) (w 0x271439289c700b2 0x13c45380fb0042 0x24dc0bb80011322 0x11600e899f1306)))) (q (q (q (w 0x34940c18d410b29 0x14c40e980d10056 0x1c202cc0ed0ce6 0x16456e882315de) (w 0x271a038c01d133e 0x1e9c4278827006a 0x271403888a71a8e 0x74c29886731b36)) (q (w 0x44c88045110e 0x5dc49b801d133e 0x1ce0a880ac808b 0x13e0278071110d) (w 0x297402384870ba1 0x2acc01082a303ee 0x295c1a080fb106e 0x271a023cd470f3e))) (q (q (w 0x1d144e28d33104e 0x11c44381d317e2 0xb429289a90d4a 0x1e425c84350766) (w 0x744cf804501ee 0x229c6a387a7109e 0x264449b8177009e 0x19ca022c3070002)) (q (w 0x8a01ac531006a 0x12fc0f0850300ce 0x26a443286390582 0x370411a8b470e2a) (w 0x37452b876b109e 0x2bf43cf87a50f4e 0x229c083838913de 0x1b3c1a785431a4a))))))) (q (q (q (q (q (q (w 0x30144e283fb0d46 0x26e44b581df0b0e 0x267c02280011322 0x2192011c887003a) (w 0x72c0ee88a7079a 0x744cf80011322 0x8c11b4047808a 0x45c88937008a)) (q (w 0x5f405084d6809f 0x14c40768237180a 0x267c022804f03a6 0x275c0b5404f803a) (w 0x366c3cf89c514ae 0x8c4a780470792 0x744cf89b9110e 0x34cc1fd4067858e))) (q (q (w 0x2192038c1df180a 0x30141578d3303d6 0x44c88047106e 0x253c03188a7008a) (w 0x11e00e899f00e2 0x11c44381d30069 0x744cf804f138e 0x1cc4784035926e)) (q (w 0x63c4e240479a4a 0x253c45388651992 0x26440ef81cb03ba 0x744cf80450002) (w 0x1ce1818034809f 0x7e428b851f0649 0x270c3be822b16de 0x1ed43db89f713ae)))) (q (q (q (w 0x6e442f891d0f66 0x1b3c039894f055e 0x366c4e286a3069e 0x744cf89b912d6) (w 0x1794000899114a2 0x221c4e389b3009e 0x1d64c1804500c2 0x27143928303129d)) (q (w 0x264443280750042 0x1d64e380350002 0x1d400e8cc1133d 0xee0d8803a80f3) (w 0x27dc247863916f9 0x2a441c841106de 0x2dbc5ac8565141a 0x45403c85130dde))) (q (q (w 0x1a8c1a7803b114e 0x26445288d9b138a 0x221c4e3804f0002 0xc0c4a784bf1306) (w 0x744cf803500ea 0x13c3928b60809f 0x44c88303129e 0x8e2027c9c7006a)) (q (w 0x70412f84f506fe 0x1b2463d81f7041a 0x26a428985170a3e 0x295c4eb838716de) (w 0x1ecc3da861f13ee 0x6e4392885f123a 0x2194039894f055e 0x1a8c528804512d6))))) (q (q (q (q (w 0x63c4e286cf069e 0x271c00089911306 0x1d6092822e80e7 0x4fc1b5805517e5) (w 0x1c3c1b78075011a 0x179c1c3877b1092 0x9542a189a903fe 0x1b14528800f0b2a)) (q (w 0x229c40a81150d9e 0x1c9425f834f0076 0x271c01a8303129e 0x260c022818f138a) (w 0x1cc0ee80011322 0x744cf8887009e 0x15ac1648610801f 0x27dc5be825f0282))) (q (q (w 0xdbc1cc81a30f76 0x283405488431072 0x1bbc5b784710aca 0x229c08a800f0a26) (w 0xc0c4a787250076 0xd3c367807303ba 0x170c0c789c50d46 0x26444e38a51009e)) (q (w 0x260c00e899f0002 0x267a007c887006a 0x1dea027c01d00e2 0xa202ac5e912c6) (w 0x165a014cd330ab2 0x28466784d713c6 0x183c259825311e2 0x1544d480290b26)))) (q (q (q (w 0x221c1a0803500c6 0x114157898300c2 0x3c5b9804f129e 0x1794014c01d133e) (w 0x1e0a038c0451306 0x8643e784f5028e 0x1bd421082430932 0xf6c4eb87c70efa)) (q (w 0x1ed43db81ff03fa 0x1a4c366890b04ea 0x97c12583b5048a 0x183c1b787171596) (w 0x158c2538cb50c92 0x18c37788a708e2 0xd436089b912d6 0x17944c883f50682))) (q (q (w 0x114157898300c2 0x3c027894f0372 0x27143518513110e 0x267c4d980710a5e) (w 0x7aa038c001003a 0x21940ee8c051a66 0x744cf807100e7 0x7144d44071801e)) (q (w 0x1140148b730bce 0x267c038800f1306 0x35b41224029803a 0xdbc0f285df0bde) (w 0x158c2538cb516aa 0x6c41a08983008a 0xd4038898f114e 0x13c4a7801d133e)))))) (q (q (q (q (q (w 0xa2027c887001e 0x744cf804f0dde 0x744cf800f00e6 0x34946578046801f) (w 0x229c4d4811507d6 0x27141a18cc900aa 0x366c298867301da 0x1840e980011322)) (q (w 0x253c02282af1306 0x744cf800f0606 0x17944e38029806a 0x11e4c180451366) (w 0x5457785a909ad 0x74c0b18447000a 0x208a002c0ed0ce6 0x5608a811f00da))) (q (q (w 0x1400a86250b01 0x3c01a84ad01da 0x744cf84bf0002 0x560238865000b) (w 0x349405481790be9 0x34844fd88a7022a 0x54027c5130a6a 0x26440238865097e)) (q (w 0x366c4e283430d46 0xc0c4a7800103a6 0xd400e899f001e 0x129c18e4015938e) (w 0x3b402c859500f6 0x366c01a83030ce6 0x744cf800f03a6 0x26444328cc9114e)))) (q (q (q (w 0x40e98d9b138a 0x1140078303129e 0xd44e3801d133e 0xa412a8d64808f) (w 0x34942ad80151306 0x27144c88cc9114e 0x253c00081d31b36 0x11401a800f0606)) (q (w 0x21944e3801d133e 0x542988046802b 0x5600e899f001e 0x5425f804f000a) (w 0xd0c3518991138e 0x40e98d9b138a 0x267c0078303129e 0x34ca002c035003a))) (q (q (w 0x74c00285971952 0x14c400e899f001e 0x1600e899f001e 0x1d3a007c8691351) (w 0x8c4a740158372 0x264452889b9002a 0x366c4e2888710ca 0x400e899f0396)) (q (w 0x3c4654015938e 0xefc3da8a57005a 0x253c15781b90e4a 0x24dc6478d250606) (w 0x366c4e2834f002a 0x267c00280450396 0x221c43289c7003a 0x1e3434085fe801f))))) (q (q (q (q (w 0x26a41a082af0702 0x842c3802d129e 0x1400e899f008a 0x26444e3855514a2) (w 0x3c45381af0002 0x24da00ac865110e 0x33244a783030046 0x3c4538015138a)) (q (w 0x264452889c7008a 0x323a007c8650002 0x1400e899f03a6 0x5440c8d24802b) (w 0x1400e899f001e 0x33240ec894e802b 0x2fc44e28015114e 0x267c0228865001e))) (q (q (w 0x26444e38005003a 0x11ac692400f8002 0x12ec37b81e1084e 0x11411b801580ee) (w 0x744cf800f000a 0x229c08380668047 0x29444e389370046 0x1bba011c0011322)) (q (w 0xec45381150652 0x27141a78303129e 0x264444389c71b36 0x1403b80230002) (w 0x744cf800f03ba 0x77400284bb0b3a 0x8e00e899f001e 0x4fc690801707b9)))) (q (q (q (w 0x5411b81150652 0x1403b84bb008a 0x744cf800f03ba 0xacc69040158046) (w 0x253c6478a410582 0x27bc3d3884f1706 0x271400280770712 0x267c00781dd1b36)) (q (w 0x229c2aa8023003a 0x44c889c7002a 0x36445e83dc802f 0xa945d98927027e) (w 0x275c1db81f50546 0x213c42487bb0e92 0xd0c39288270702 0x5c49b8303129e))) (q (q (w 0x1b3c0118015114e 0x7746cd89c50d46 0x271c00784bb00ee 0x44c889b912d6) (w 0x744cf8005008a 0x253c0ef844c801f 0x44c88937106e 0x3c002801d133e)) (q (w 0x5e0168004802b 0x26cc3da83db0875 0x177c2fb83b51586 0x1924224836f0e2e) (w 0x12e42c986ef196a 0x5c4d481ff1352 0x1b041a081af0272 0x5403489c50d46)))))))) (q (q (q (q (w 0x1140ef894f055e 0x3c4438867114e 0x5600e899f000a 0x5469981391195) (w 0x744cf8005001e 0x267c002800f089a 0x267c0078073003a 0x348c6474015803a)) (q (w 0x3c00a81d3171a 0x1600e899f000a 0x75c01680411349 0x352401989af136e) (w 0x252a007c005019e 0xc644a840158632 0x7618c8946802f 0x225a011c02d1355))) (q (q (w 0x184c5c740298632 0x22019c36f113a 0x301446f84331682 0x261c01689ac806b) (w 0x2e1c1b4831e8083 0x21f431480050a7a 0x30cc4bd404592f6 0x1d344d640478e9a)) (q (w 0x1924565839a809f 0x30cc4be4055996a 0x338446d4067819e 0x14f442640698cf2) (w 0x3b44da833114a6 0x22940578aaf006e 0x21d2038c005019e 0x22545518037012a)))) (q (w 0xe8201bc0050612 0x9c4d685fd0c52 0xb9c4e483091276 0x7a406789b70002) (w 0x27800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(2,2031669),(3,5172554243986944121212337986248756),(4,14631420108),(5,2596462895357237987737601493426198),(6,9798992004),(7,345760285336783066235943875721380984430621),(8,120960373202996),(9,1148554259925229769),(10,16710983744),(11,138555176222784),(12,314471832627739589806016340009),(13,59156649663194098976360092661241380869),(14,136904499298368),(16,16979599447),(17,138551954997348),(18,14429528197),(19,76771438683522017731715113),(20,136899801382942),(22,1876169),(23,8782545832198088765692615363829798),(25,5172640920947519439227401640878143),(26,15100805279),(27,76470387833763070870994997),(28,7261984144513478249273217291558953),(29,38388006850631809420746781),(30,96718751479049958212427805),(31,14832746653),(32,139646433263688),(33,9335079445721493610551),(34,76471937238654327833567260),(35,136905707257928),(36,21270224053622378788216300367035932713),(37,2596462903819903224005941612896297),(38,9408884439712907468966),(39,1144051211059576932),(40,9408879935012694573097),(41,64987179143083960426365063),(42,9408884436414439743671),(44,1117016413317603461),(47,96718751479049957876867101),(49,140204377383071),(51,136905707274312),(52,312057639915315408841584406527335593207505234828795940),(54,136349240926345),(55,623989487541841850627370565765),(56,5829743140526497472565),(62,623991297720391897348741439529),(67,15101255837),(68,1835104),(69,846811740411749174823963254806),(70,1220742),(71,136354811609175),(73,314474552489409746191140593681),(77,2393579379406506913671461357297686),(80,14161658060),(81,9150490372056036835474),(82,4422080338314117699579800034803847),(83,62871669679760696973426833),(88,11693429340264169392744137951289950092572754173969),(90,2596462902913688551228468728619046),(93,515044718053547153251739172996),(94,631419243914310372026976805012),(100,569512871704780454913102643334),(102,1040457422702567571),(103,2040039),(113,118207835955252),(115,1581108),(116,103365100068916),(117,86321730297989),(119,614076294640225619793507557417),(121,1220660),(122,66497856856305024539598900),(124,10537312308),(140,1008893187613794337),(144,14610384314609596538926),(147,14362271799),(150,2596440602764017399259205999001622),(152,846774597487591476),(153,9076834030390317596806),(155,17046683745),(164,139104932667549),(170,968376734893375635),(171,1117016417613045964),(172,923334691171475592),(173,316951037510582242057031966758),(174,995397782834741403),(175,136354945867991),(186,1139536059782209623),(199,139104864624713),(200,140202833838295),(202,1148544913002610895),(204,7084346956006177234985),(205,1499188),(206,96718788228421267012968465),(211,12550823988),(235,16710942784),(244,17047003262),(245,15101313169),(250,7708107969703015867665382482886701),(259,17114595424),(261,9335083923479846879284),(264,1026915284114505769),(275,8377402724799867251619418779992086),(276,842263300809064500),(280,819750800901324841),(281,1035927981531652137),(285,316950433490394291414176800813),(290,2109551357672841624852033526038545),(292,100067437764742),(295,1769972931565568044),(302,12483674284),(305,139654687866944),(307,8458074321168365905515481684746257),(309,103669226418631032005124134),(310,12013690932),(312,139100905775156),(313,8376927352196233098610075601387524),(323,716154814057291909),(324,1144050657679908961),(327,14765670452),(328,1035927981732978729),(329,1148541614669004960),(330,1148541614736146592),(331,140204712927447),(333,1148557008570081332),(344,32038895664264827462058000),(346,15101255881),(347,12483698833),(348,123709689569484),(353,105559827742784),(357,16980385951),(358,316950433342644675346402902038),(359,6287839163020111044943508718927876),(360,14094467124),(361,14430011444),(362,7416370328338242347144),(366,76473118375285377283366964),(371,1753174),(372,1139536065151434940),(374,139102315061300),(376,136902083084342),(377,1396149973036613654),(384,120955272724532),(386,16710631478),(389,140204712501300),(390,123709890871453),(393,125357748543540),(397,118211392823431),(401,770062177763965798916230144053),(405,257522661627091298389806456873),(407,136354408931537),(412,7084369465202650300469),(414,114852675792886372512522269),(424,9408879935014238273736),(425,17047486590),(426,139103053660364),(427,139103322169396),(428,118210989957172),(429,2596405942860879737304711298285585),(433,631412290081838163164841181236),(434,110514207752337),(435,14765711412),(438,9408636702147627589684),(454,135254360244371),(455,864796144030818462),(458,17114800357),(462,3984960646211910934569),(463,16979828788),(465,1553800149451784236),(466,136905774383158),(467,140204712927380),(468,5152281742740121736583994464714894),(470,123709689569486),(478,2039860),(485,14765711517),(488,97021019962561846709772319),(490,140204713115863),(491,10671546500),(492,9408979010358151995444),(496,1139538263033618577),(508,255046176679795866753950859272),(516,122060220784775),(517,127008023134343),(518,127008492937414),(520,1035945575462789254),(523,125908510875700),(526,1148544363515273416),(527,136353871487108),(529,9335174025162899816648),(535,15100682335),(540,2596462901704984106054075324022820),(546,96718751479049957876768785),(548,9408974512256620175567),(560,2039848),(571,100062269603894),(574,2596462902913983654076760952406047),(576,14362091593),(577,15101288500),(580,126457260597391),(581,37886689664686391772209301811915726876),(591,9298167939327006572692),(596,16912449588),(615,14430085172),(616,9076816019291618295955),(621,139104932896993),(624,31133566489225747199598633),(629,250085953045702788528489005064),(632,122060220711062),(635,68627683121558699099494753616242483238),(642,968384431474770065),(645,123708817088564),(650,2576175538225075449395465035399212),(652,138555176222816),(661,864776898751209525),(675,115457138711701986202050622),(688,1139548157161881652),(691,1013430872370716805),(698,140201625485471),(700,864778000343506977),(701,124825428261902436262141993),(703,119860794851473),(712,871548476862227120910036631569),(722,15436906723),(726,107598678045244540498288645),(727,1139547610292166804),(730,1049454175321366676),(736,5866771763054439981108),(740,139104932864201),(747,13208364209366676987945),(757,9076870068535266394247),(758,11437445230550093045801),(764,139101711098013),(767,2596462902913983654076761086853152),(768,990902429678821524),(780,250090184470570409514183761951),(786,14698127508),(787,1648386740299874350),(795,1135037413527748780),(800,936835043887792261),(811,114856106887287382635020348),(815,626473221542612510257459929129),(825,15101100189),(826,314474552304843223513463783446),(828,3416421),(829,14093889002891697963059),(835,2576175535806817837663254319800352),(836,16980304029),(887,136354543149262),(897,1139548160517439645),(905,96718788507646093580116000),(918,89464347903048400192700433),(920,135254830145734),(923,15237542063728671211558),(925,1823994134176776196),(926,3318039),(936,1148557009711014095),(937,89767428043307229095829545),(940,262470492037476332793191841836),(941,38387195256937462955900969),(949,3514655),(955,968384431541878919),(959,3481897),(974,2596457949942945193948532865024032),(979,3547447),(989,3547457),(991,21270224056100978138143382098443239432),(993,3318085),(1000,3318105),(1006,115758484614792717451845673),(1008,3514711),(1009,14647106643980540108804),(1011,14130782456952109105200),(1013,1148554259388358860),(1019,3514721),(1023,1148536116574019782),(1024,3449189),(1029,3449191),(1030,3481959),(1036,13758963869),(1041,123705595445384),(1043,14093884498192089227295),(1049,139103322128532),(1051,26296534901074886576562205),(1064,140202430685341),(1065,314474552710815711071929016361),(1071,96718788498638893922623505),(1073,316950432715576977328081018912),(1075,140202833682591),(1078,11437373174605322534943),(1085,1134992872366907445),(1094,139103321948308),(1097,314474553190408538990240464925),(1101,1035942826683719814),(1110,1026930676136566916),(1114,14093884498193632993367),(1115,124826313813698317728014367),(1116,123709823770784),(1123,37783433390982034291671069),(1124,93393320049403090404974596),(1126,2596462902913688551228468929945641),(1127,14905541226988472623148),(1135,123709756276895),(1140,314474552489432272435614580767),(1144,136354073264332),(1157,9150634525732254580777),(1160,623993719446414914264226988207),(1163,1143985230362370113),(1164,14093983877),(1165,125908846616709),(1167,140203236450511),(1190,127008492937366),(1200,140202162643145),(1201,126038633730647414276530217),(1203,13134545706772720951337),(1204,1108007568822427798),(1206,136349240836228),(1210,136902620020800),(1247,14905446623357811671084),(1249,1032480683002389265717458804777),(1254,136352864411735),(1255,115457138711705835902058558),(1256,140204712927451),(1257,3383607),(1259,3416445),(1263,140203706269907),(1268,1116968033194614833),(1269,16846127252),(1270,139104060407956),(1273,1148539965200285846),(1277,314474553190408551085539557407),(1280,136354475868247),(1290,8560329705974398599375),(1291,426024),(1292,1013397337400311944),(1295,8486484173537817460935),(1297,1116963634611494999),(1305,115457138711704185023766583),(1308,8412661166796424061076),(1311,316950432973831394360215969809),(1315,16644218932),(1323,3416373),(1329,8781663611061588770958),(1338,123709756276891),(1341,571997215223580456966013124756),(1342,125909182554260),(1345,2596457951153752716569418014162964),(1349,905310946343420049),(1352,2576175539735826751410799137669158),(1353,1459226207484157956),(1355,11437553318590417354790),(1356,316951035850177090650282180640),(1362,945824647734861876),(1383,3062960798467169325983717952733216),(1384,1148544913673674942),(1385,123709487816756),(1390,136350113390724),(1392,11437373174605322436639),(1414,96718788372538105631416337),(1416,287228385649131817761157406740),(1417,316932297389270077608584019990),(1420,1108003719927685270),(1424,1144014365272825887),(1436,103367511454560235886788630),(1438,139104999022653),(1452,1013423726283423879),(1459,963870386419851397),(1463,114852638899398225093468220),(1466,123709822853153),(1468,14094508165),(1472,9298059818841827450941),(1473,14093884498192558989367),(1474,1396163716931960851),(1477,11843278096073809510436),(1480,136353804632183),(1488,96718788372538105295929375),(1491,139102315454665),(1492,1117015317564457119),(1496,999917328803684502),(1505,9150553446643297149060),(1507,37480722203628425615786028),(1512,107598678076773038438522948),(1513,108312969494662),(1527,1148554258851373191),(1530,140202833731744),(1534,131406069620886),(1538,15101173920),(1539,136354073288905),(1540,1026936177184374916),(1542,11437553330685045162015),(1550,2109531549725444853037173026586632),(1552,108202698242201285109932073),(1554,262463237744553761983627837444),(1557,1044949476249747589),(1558,2596403464562838815329111993745430),(1561,16712122569),(1565,17114833101),(1571,7674638256168252850309),(1578,4219246330294658346999938901147780),(1579,67),(1598,115457138711705834291388478),(1602,14905446628856175190060),(1607,123709957939360),(1618,2596452998182788052430182181765142),(1619,1108012517094449353),(1621,17114521759),(1626,140202833731774),(1632,15101296785),(1636,38388006850631808145678353),(1639,9408852908469007302810),(1652,107598678076772488547999780),(1669,107598678058758090038738980),(1682,1117016417612955807),(1689,1148554259522642124),(1697,2576175539736011340463570250334263),(1699,11437373174605322559519),(1700,126456051982423),(1708,127007486189734),(1713,1116979574845399063),(1721,15638257736),(1728,316951036920110767672687640608),(1730,1044949476652220591),(1733,123709823778973),(1739,1029997548557217048855180664870),(1741,16980385952),(1742,1044949476249747591),(1750,139104865722574),(1752,14905446628856040898589),(1754,1026935627428962436),(1758,125908712800453),(1759,7674732831760427630725),(1760,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732223 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x62039c8ad0019 0x1a941ce868b167a 0x5c16186070d96 0xc644ba81d704c6) (w 0x17e44424017800a 0x26dc4da800f00e2 0xbbc00280cf12fa 0x3e00082e7122e)) (q (w 0x33c4be83a51865 0x26c02e87e280e3 0x90419d81210562 0x7fc2f1839d04ca) (w 0x1d4c391804b0032 0x98c161821d0eb6 0xb9c62b801503ae 0xc6400081270d46))) (q (q (w 0x1f44db4015800a 0x6a00cc005019e 0x270c46488050ef6 0x7fc2f18dc1005e) (w 0x87442989c10082 0x5448b83430032 0x6e374800105ce 0x197a017c30908ed)) (q (w 0x24a436d8c3b0066 0xe040ff82448067 0x225442e892f035a 0xb2c66083091b36) (w 0xcc42ef82f1004e 0x136c17484230086 0x1428c83190a5e 0x9e0008089082a)))) (q (q (q (w 0x1242898b750f39 0x1a8c1bd8a910e4a 0x10e10e8343058e 0x229201ac1cb0069) (w 0x1406789a50c32 0x22024c00105ce 0x12e61d875113a2 0x36c06e82671849)) (q (w 0x1dec1be8373043e 0x1cb412283f909d6 0x122c42e8061055e 0x315c0d681d303ba) (w 0xb9c1fa89330686 0x24bc2d081ff0002 0x17600280cf1262 0x2842908a75199d))) (q (q (w 0x1746028bf50012 0x1184002405d912a 0x11c1ce804880eb 0x2234347861f0662) (w 0x366c09c883313da 0x14bc26d82cb002e 0x1d400280890a32 0x2a5c347832280f3)) (q (w 0x10402387250d9e 0x8741a182c7000a 0x10603a86e90032 0x1c9441389c31091) (w 0x22e41d6407b8686 0x74c2cb85591b16 0x1f60e98bf5061a 0x181c067800100d1))))) (q (q (q (q (w 0x1a62f181ff000a 0xe24195826b1671 0x41c10e86af0aaa 0xc1400a801680ff) (w 0x4173800509f2 0x179403f401580ea 0x203401c82c307ea 0x1e8c52b86790efe)) (q (w 0x8740148c0d0f3e 0x75c17382f1006a 0x22400282630632 0x5603a8001002a) (w 0x5e27c8c3312e9 0x12c270852b0a31 0x118418c81d705e2 0x22403e8395003a))) (q (q (w 0x417386b5002e 0x2a4a00ac005002a 0x20044b38ce9003e 0x1f0c5b78a83107e) (w 0x31f41ba88cf0a2a 0x270c11d8849116a 0x760228984802f 0xb401181491105)) (q (w 0x1ecc01c805f003a 0x295c33c877f101a 0x17b43cf87a313a6 0x13e403a8005001e) (w 0xdec00082e70a96 0x24a2007c137002a 0x128c1aa401d8612 0x178c352806912c6)))) (q (q (q (w 0x14619868f174e 0xf840e38c54803f 0x21741518077097a 0x7c3da8b0d077e) (w 0x2e9c19c88750376 0xdc34785f916f2 0x181c18489391866 0x3c038802f003a)) (q (w 0x4dc27c80750756 0x41738015122e 0x10e400b400f800a 0xbc0ff85a10bc6) (w 0x1b3c00d834300e2 0x152c355800f0d46 0x1427c8137122e 0x1d400082e718ae))) (q (q (w 0x9c03a400f802a 0x195c26b4017801e 0xcac06c89d70cfa 0xde4588861f0f3e) (w 0x1a3c2fe85bb1a8e 0x26b40f488ab0d1a 0xfd42f28043009e 0x352403a801909c2)) (q (w 0x1ba406782e70612 0xd400a83430d46 0x40078089002e 0x330442e401b800a) (w 0x22544fd8cc90a26 0xd0c01a801b1276 0x1d417380170d46 0x3c0448309002a)))))) (q (q (q (q (q (w 0x1e400bc0050002 0x1724494401b801e 0x22418485190036 0x6e00b8005001e) (w 0xb9c00c84e10081 0x1ba400b800100ea 0x6600a801b0686 0xd42f1807b1129)) (q (w 0x6449d8071005e 0x22418480170036 0x41738005001e 0x2612007c01500ea) (w 0x54619897b0066 0x19c1848461072a 0x417384f90d6a 0x25ea00bc005001e))) (q (q (w 0x11841ca892909c2 0x13e435a80670612 0x14007800105ce 0x30cc00a80170686) (w 0x5e002800f0d6a 0x2184341842f09d1 0xde4157832b04d6 0x122c4518837020e)) (q (w 0x1241fa84e1043a 0xc246a48461072a 0x177c01a80cf05ce 0x1ad4025887b0d96) (w 0x5c044807d002a 0x174002800f0002 0x1b2c02585df0a32 0xe5435a8015006a)))) (q (q (q (w 0xc2400b808908c2 0x138200cc005001e 0x12c03389291702 0xb9c02383091866) (w 0x1f423086b5002a 0x3c00080170112 0xae2000c019000a 0x14e41aa40058966)) (q (w 0x2b4402a8050801f 0x561a885ef094e 0x72c46f8c050525 0x66032800c802f) (w 0x2fd460282950011 0x760ee84bf0037 0x285a00fc0a70751 0xe3400640238002))) (q (q (w 0x9e361840b080e 0x2e82014c0010779 0x12ac33382a31716 0x2c40fb85b510ca) (w 0xcc41a283350262 0x8744dc854f1b02 0x40dd89830bca 0x1efc02d810a805f)) (q (w 0x16d433382a31626 0xcc46d881310e7a 0x41bd85e5043a 0x1a142bd87b28067) (w 0xa0c0198a99007a 0x25b4061815504ba 0x2f0c18d83f31136 0x315c0dd802f114e))))) (q (q (q (q (w 0x8744dc84c709be 0x253c4d989830bca 0x2c645fe86910416 0x271c20f89370512) (w 0x18a414d8029110e 0x133c01680e701e6 0x9c01185130d12 0x131c20b8367001e)) (q (w 0xa41ab899f0002 0x107c58c86c70002 0xd9c20b800f0052 0xbe00084a9098e) (w 0xce00082710e05 0xd600083bd1305 0xde173802d09f2 0x2242d7818f1305))) (q (q (w 0xb9c01680f3006e 0x4254802f0002 0xbb434e8130805f 0xde00080f904e2) (w 0x3e429e89eb0065 0x1b443240338002 0x1a1c09f80d7037a 0x4c4198817f02f6)) (q (w 0x3cc01f8b190d22 0x42638aa506ce 0xd240dd86868073 0x198c1978bb0807b) (w 0xfc01c85b50b6e 0x2d431c803d110e 0x57c4d9821d0bca 0x3cc3678983083e)))) (q (q (q (w 0xd9c1bd8723005a 0x131c552841705a6 0x8c1738001005e 0x9c6de4039929e) (w 0x131c205800d019a 0xf6000841705a6 0x6c4432801f114d 0xd2434381ad0372)) (q (w 0x13c44438a1f0912 0x107c4d98ad30906 0x144c01e899f02ae 0xbbc1b384cf082e) (w 0x4017802d0e0e 0x253c01c802305ce 0xe600085c0803f 0x17aa01ec02d1399))) (q (q (w 0x358c27440418d1e 0x165426085431a4a 0x40e98531051e 0x2a40dc88648087) (w 0x10442898a630d0e 0x72c6928b590b2a 0x221c1a4803b114e 0x233413586390086)) (q (w 0x1b3c4d983f5043a 0xdec39284df0d5a 0x120c00484a71306 0x10418040438002) (w 0x168c298891b051e 0x34942cd40418002 0xd2401d88a70396 0x17bc01dc041110e))))))) (q (q (q (q (q (q (w 0xb401780430c8a 0x29f42418009094e 0x401e808901e6 0x26cc322803a8083) (w 0x129c02085df0bca 0x29f42418009005e 0x260c01e808901e6 0x22e201dc001005a)) (q (w 0x253a01ec1d30a62 0x39c011801f0076 0x5642bf401f8002 0xe4006806506c6) (w 0x3cc1b6800707ae 0x1e0008851037e 0x105c3f5841f13e5 0x417384c7099e))) (q (q (w 0x8742f28c1c8077 0x26cc1a48061055e 0x544438865035a 0x34cc01e81eb17ea) (w 0x28042418a7d11e2 0x260c079802f06f2 0x271c073894f005a 0x13da00ac00109be)) (q (w 0x18c047402d93a6 0x271c01d8015114e 0x26fa00ac01f0046 0x7e17982f7042e) (w 0x24da017c0010335 0x5600080150336 0x4201dc54f08f9 0x52008c0010a62)))) (q (q (q (w 0x274c11340158052 0x1060de835a807b 0xee43d986810e6d 0x6ec1a48729118e) (w 0x11600081308087 0x9b2023c00101f1 0x40d340498002 0x13e000828e8097)) (q (w 0xb42028c001148d 0x416940558002 0x176000830a80b7 0xc4a02fc0010ac1) (w 0x407140618002 0x196000835880c7 0xe7a033c00106cd 0x407340698002))) (q (q (w 0x1d600083d880e3 0x3a203cc0010951 0x4285407b8002 0x1fe000835680fb) (w 0x3ca040c0010905 0x411440838002 0x23e00082dc810b 0x133a048c00101e9)) (q (w 0x3ac00c40018002 0xb200cc047027e 0x292016c21d0d62 0x78c119829104a2) (w 0x14e3bb806b00a6 0x94c193821100f5 0x54033806302ba 0x1024246805280c7))))) (q (q (q (q (w 0x128c031800d0236 0x14e000808300ca 0x78c02284ab011d 0x242c09980ef0d22) (w 0x9402d80310006 0x149c00780531812 0x5404184c700ce 0x124400589368007)) (q (w 0xa8c61689368017 0x946c2805e804b 0x23c02286970096 0x144c3838b210016) (w 0x229c00a85c31216 0x3024018800301fa 0x8c293800f00a6 0xa24041806700b6))) (q (q (w 0x170c26385790e0e 0xd6c4324003802a 0x17742ef8215006a 0x1943228023142a) (w 0x2c6409a848d1b7e 0x131c013805b0d86 0x3c203840d08fe 0x4b449b400b80ce)) (q (w 0x114198803b0d02 0x2f4c041800b0d36 0x3f402d838d0816 0x101c26386c31632) (w 0x1c1c5908067001e 0x9635689368017 0x1c4c4dc83a309f5 0xd1c19b884f0f76)))) (q (q (q (w 0x2c842a7803b139e 0x1b3c0128707036e 0x168420c8c208097 0x24dc4d4880b11d2) (w 0x12c4e785e51096 0x229c0db8b210a9e 0x253c00a80250e0e 0x12e4d987070512)) (q (w 0x253c08c8675126d 0x19040b081810662 0x4d4246847f010a 0x1cc45e9802b01fa) (w 0x9c2038b19071a 0x1e402586c30816 0x131c29e8625007e 0x144c011805b0106))) (q (q (w 0xc4a7402780ce 0x229c012800a8007 0x15e438382891366 0x221a001c003129e) (w 0x229c367803b0692 0xc03c894f004a 0x1c1c14480270af2 0x2e65380088007)) (q (w 0xe044800305cd 0x219428282871811 0x178c01687b3088a 0x253427889b307e6) (w 0x408b8ba90046 0x26a41bd84c70106 0x253c1738015126e 0xe01780890006)))))) (q (q (q (q (q (w 0xa012c0310421 0x56a001c02900e2 0x544d44027843a 0x13943ee867a805b) (w 0x8741bd82f3152e 0x114c0dd858c8063 0xdc5e388870a36 0x342c5e881f703f6)) (q (w 0x2194338836507b6 0x1114519854707e6 0x1fdc3d9884f1842 0x1e944e987a7101a) (w 0x18ec33c80310f46 0x16842f180271b2e 0x288c2a586ab043a 0x9e00a837b1352))) (q (q (w 0x8c402282510421 0x128c018cd9d011e 0x2de40078d5907fa 0x54347869109ae) (w 0x13241f1800a8077 0x2e02784dd0d32 0x128c34d8c2b0061 0x3c6ac83fd194e)) (q (w 0x2e00a803b0016 0x280401389b31ae6 0xbbc001805109f2 0x13743188024804f) (w 0x5429e8033006e 0xc60178936804b 0x315c03c894f004e 0x35644d940278046)))) (q (q (q (w 0x3f41798215043a 0x73c03b87a7027e 0x2e0c1bd8865109e 0x24018854b0126) (w 0xce02886251032 0x14741a48d430061 0x26a43508033110e 0x253c00a80031402)) (q (w 0x1c401480270046 0x9e03f80038112 0xad4041808114f5 0x26a2019c015098e) (w 0x1e201bc0150052 0x6c43434027804e 0x221c28989b30692 0xc04380670066))) (q (q (w 0x246460440338052 0x14426382b5027e 0x229c0e58117002a 0x9c00180290066) (w 0xa401840278046 0x253a013c2e7004e 0x9c018c0710052 0xce0418a18804f)) (q (w 0x24402282790421 0xee00a8047030e 0xe040ce83d1126d 0x33044538865005e) (w 0xc29780210596 0x13f2022c071129e 0x7c34287d10b5a 0x1e9c0fa886d059e))))) (q (q (q (q (w 0x213c3d988390ffa 0x160c41388b7020e 0x1b3c01386ab0006 0xdec39280370d42) (w 0x1f46928c8e803f 0x1f9a025c0030396 0xec4f489cf0662 0x165434e88230a86)) (q (w 0x4456e8db5001a 0x1c9402c85310ce6 0x1840e58071129e 0x2b72008c0150006) (w 0x1b428980330ace 0x6e44eb886516de 0xc4e785ff1092 0xd2404187250d9e))) (q (q (w 0x311a019c071129e 0xabc03988650152 0x1bbc4498b590546 0xcc2a185950a26) (w 0x1840088887000a 0x7c45381cb0096 0x1aac00180830102 0x11403c86a11372)) (q (w 0xdec01b80270046 0x24dc00a8071129e 0x253a001c029005e 0xf544e3401180e2) (w 0x28200fc00305ce 0x36b402784dd07c6 0x2ac05d402780a2 0x242b680748067)))) (q (q (q (w 0x30ec02e8575001e 0xde01f83ca801f 0x135c24f804909a1 0x231a006c08d001a) (w 0xee3948349194a 0xd4a01bc961006d 0x137c00f403f8006 0x128c04580ba808b)) (q (w 0x540ba8a01004e 0x1f844328193012e 0x1e9415182af0ed6 0x2b84083854d185a) (w 0x30ec0dd88a706f2 0x84443805d001e 0x8743588991129e 0x1e4022808900e2))) (q (q (w 0x17dc005400f8046 0x3c01a89b30106 0x8c01f807900d2 0x260a005c029126e) (w 0x864c8800f806e 0x2e1410080570e75 0x1de43d3823f0486 0x189c2eb803d101e)) (q (w 0x218c642824f103e 0x229c0df86010a26 0x2c4c166837706f2 0x26e410e85e3008e) (w 0x9e0018023055e 0x229c0df80390145 0xde02380fd020e 0x9e39481bd004d)))))))) (q (q (q (q (q (w 0x21412e82b70065 0xb5409f8b670422 0x21940e78077000e 0x242388037004e) (w 0x260c3128819180e 0x2e440238c570022 0x8c0168021001e 0x9244884007802a)) (q (w 0x1341fe8d9d0462 0x190c2fb8c070012 0x260c4d986251032 0x5402386e9000e) (w 0x169400640078046 0x131c35f8bef00ca 0x1ba44c189910026 0x1ba006c015007e))) (q (q (w 0x3e54583d70226 0x8c1bb82170085 0x1d642a485908027 0x188419e86f10da2) (w 0x1ee451f89d70fee 0x1a8442f82af0f6a 0x14740dd88630692 0xea010c0230e52)) (q (w 0x6ec3598379020e 0x9c00788a6804f 0x221c009802110ca 0x20c4dc80111306) (w 0xb435086e918ae 0x3435984df0112 0x22401f800b000e 0x1e0178029126e)))) (q (q (q (w 0xe0018029138d 0x10943348199091d 0x277c1c780550c6e 0x219c65a86490892) (w 0x158c25c8071003a 0x8c040807d0012 0xbc04183a7002a 0x1e0018007006a)) (q (w 0xde410e87290081 0x21944d980790bce 0x944d48937114e 0x8c02382070052) (w 0x131c05e400b802a 0xa40058a0105ce 0x2e00a8047082a 0x46c3ff81950191))) (q (q (w 0x302451c89190056 0x131c02d80610032 0xa40e78a0105ce 0x540058047082a) (w 0x131c20e849e8017 0x105427c82e7003e 0x19dc567400d8112 0xd2446389690d02)) (q (w 0x127c3f587290d42 0x7c263800100f2 0x3435e84f905ce 0x229c443857906f2) (w 0xa404489a9126e 0x5400583ab0106 0x32ac24080888003 0xbc01f80070002))))) (q (q (w 0xa448540018062 0x1484004891f0892 0xb9c14b81910a5a 0x9ca004c0150046) (w 0x9143d981fb0402 0xde44438349076a 0x74c2f382af020e 0x271443288a7035a)) (q (w 0x26e44d489371722 0x5c1d380050036 0x20c0408029003a 0x2400a802309be) (w 0x400384150006 0x31005e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h76 h92 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732223 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,Z1799,(R u120 Z2686 120)⟩,⟨⟨Z261,Z3952,Z261,Z261⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z528,(R Z4031 u60 60),Z528,Z528⟩,(R u92 (R u76 Z1423 76) 92),(R u37 Z2278 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z718,Z4109,Z718,Z718⟩,Z1563,Z2434,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,Z1841,Z2770⟩,⟨⟨(R Z323 u5 5),Z3972,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,Z2042,(R u57 Z2951 57)⟩,⟨⟨Z551,Z4049,Z551,Z551⟩,(R u21 Z1462 21),(R u106 Z2356 106),Z3263⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,Z1597,(R u57 Z2490 57),Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R Z2830 u56 56)⟩,⟨⟨Z405,Z3992,Z405,Z405⟩,(R u120 Z1228 120),Z2064,(R u121 Z3038 121)⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,Z1512,Z2379,Z3328⟩,⟨⟨Z805,Z4160,Z805,Z805⟩,(R u92 Z1633 92),(R Z2593 u122 122),Z3635⟩⟩,⟨⟨⟨Z160,Z3910,Z160,Z160⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R u120 Z2898 120)⟩,⟨⟨(R u76 Z486 76),Z4013,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1310 u28 28),(R u44 Z2174 44),(R u121 Z3143 121)⟩,⟨⟨(R Z670 u69 69),Z4087,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1542,Z2415,Z3452⟩,⟨Z823,(R Z1734 u42 42),Z2650,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,Z1809,(R u120 Z2691 120)⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R u57 Z2929 57)⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,(R u92 (R u76 Z1430 76) 92),(R u101 Z2313 101),Z3220⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1572,(R u44 Z2448 44),Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1856,(R u120 Z2790 120)⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,Z1193,Z2046,(R u57 Z3010 57)⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,(R u85 Z1487 85),(R u106 Z2362 106),Z3280⟩,⟨⟨Z775,(R Z4145 u60 60),Z775,Z775⟩,Z1601,Z2562,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1020 92),(R u101 Z1896 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z434 65),Z3998,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),(R u121 (R u106 Z2096 106) 121),(R u92 Z3087 92)⟩,⟨⟨(R Z643 u5 5),Z4072,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1516,Z2387,Z3339⟩,⟨⟨(R u76 Z809 76),Z4167,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1659,Z2618,Z3661⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3917,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1083 21),(R u101 Z1939 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u106 Z495 106),Z4017,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u92 Z1325 92),Z2196,Z3158⟩,⟨⟨Z681,Z4092,Z681,Z681⟩,Z1546,Z2420,Z3462⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1753 106),(R (R Z2668 u56 56) u60 60),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,Z1815,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z294 u69 69),Z3963,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1156 85),Z2011,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z542 76),Z4040,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u92 Z1435 92),Z2325,Z3235⟩,⟨⟨Z748,(R Z4130 u60 60),Z748,Z748⟩,Z1586,Z2470,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,(R Z1868 u108 108),(R u120 Z2794 120)⟩,⟨⟨(R Z349 u69 69),Z3983,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1206 u56 56),Z2050,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z593 76),Z4058,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1500,(R u106 Z2368 106),Z3318⟩,⟨⟨Z780,Z4149,Z780,Z780⟩,Z1615,Z2570,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3887,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2850⟩,⟨⟨(R u65 Z446 65),Z4002,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨Z648,Z4077,Z648,Z648⟩,Z1524,Z2395,Z3380⟩,⟨(R u76 Z815 76),(R u37 (R u1 Z1678 1) 37),Z2639,Z3670⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3943,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1104 85),Z1958,(R u57 Z2915 57)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4021,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1358,(R Z2218 u108 108),Z3181⟩,⟨⟨Z697,Z4100,Z697,Z697⟩,Z1554,Z2426,Z3489⟩,⟨(R u85 (R u65 Z868 65) 85),Z1761,Z2675,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,(R u44 Z1823 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z305,Z3967,Z305,Z305⟩,(R u85 Z1167 85),Z2024,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z546 76),Z4044,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u92 (R u76 Z1439 76) 92),Z2343,(R Z3259 u128 128)⟩,⟨⟨Z756,Z4134,Z756,Z756⟩,Z1591,(R Z2485 u128 128),Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R u37 Z1879 37),Z2806⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R u120 Z1221 120),(R u120 Z2054 120),(R u121 Z3028 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4063,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1506,(R u106 Z2372 106),Z3323⟩,⟨⟨Z791,(R Z4156 u60 60),Z791,Z791⟩,(R Z1629 u28 28),(R Z2588 u122 122),Z3618⟩⟩,⟨⟨⟨Z148,Z3900,Z148,Z148⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,(R u121 Z1280 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R Z665 u69 69),Z4083,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1533,Z2411,Z3428⟩,⟨Z819,(R u101 (R u65 Z1704 65) 101),Z2644,Z3716⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3947,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u57 Z2921 57)⟩,⟨⟨(R u106 Z504 106),Z4026,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1365 u28 28),(R u44 Z2228 44),Z3192⟩,⟨⟨Z703,Z4105,Z703,Z703⟩,Z1559,Z2430,Z3508⟩,⟨Z894,Z1785,(R u120 Z2680 120),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1800,Z2687⟩,⟨⟨Z262,Z3953,Z262,Z262⟩,Z1129,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z529,Z4032,Z529,Z529⟩,(R u92 (R u76 Z1426 76) 92),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨Z719,(R Z4111 u60 60),Z719,Z719⟩,Z1565,Z2435,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,Z1845,Z2771⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,Z1182,(R u120 Z2043 120),(R u57 Z2953 57)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,Z1470,Z2358,Z3267⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,Z1598,(R u121 Z2516 121),Z3577⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1014 u28 28),(R u101 Z1892 101),(R u120 Z2837 120)⟩,⟨⟨Z406,Z3993,Z406,Z406⟩,Z1229,(R u57 Z2076 57),(R u121 Z3039 121)⟩,⟨⟨Z619,Z4069,Z619,Z619⟩,Z1513,Z2382,Z3331⟩,⟨⟨Z806,Z4161,Z806,Z806⟩,(R u92 Z1637 92),Z2594,Z3639⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3911,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u76 Z488 76),Z4014,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1311 u28 28),(R u44 Z2177 44),(R u121 Z3144 121)⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,Z1543,Z2416,Z3456⟩,⟨Z827,(R u106 Z1749 106),Z2651,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,Z1811,(R u120 Z2692 120)⟩,⟨⟨Z288,Z3960,Z288,Z288⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨⟨(R Z534 u12 12),Z4036,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 (R u76 Z1432 76) 92),(R u101 Z2316 101),Z3232⟩,⟨⟨Z736,Z4125,Z736,Z736⟩,Z1573,(R u44 Z2454 44),Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1860,(R u120 Z2791 120)⟩,⟨⟨Z336,Z3980,Z336,Z336⟩,Z1194,(R u120 Z2047 120),(R u57 Z3011 57)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R u85 Z1490 85),Z2365,(R (R Z3286 u56 56) u60 60)⟩,⟨⟨Z776,Z4146,Z776,Z776⟩,Z1606,Z2563,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u101 Z1898 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z437 65),Z3999,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4073,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2388,Z3341⟩,⟨(R u76 Z810 76),(R u37 (R u1 Z1666 1) 37),Z2619,Z3663⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3940,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1085 21),(R u101 Z1940 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u76 Z496 76),Z4018,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1326 92),Z2211,Z3160⟩,⟨⟨Z684,(R Z4097 u60 60),Z684,Z684⟩,Z1547,Z2421,Z3465⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1755 106),(R (R Z2672 u56 56) u60 60),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,Z1817,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3964,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1157 85),Z2016,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z543 76),Z4041,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2329,Z3236⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,Z1587,(R (R Z2482 u108 108) u128 128),Z3564⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,Z984,(R Z1869 u108 108),(R u120 Z2795 120)⟩,⟨⟨Z366,Z3984,Z366,Z366⟩,(R u120 Z1215 120),(R u120 Z2051 120),(R u57 Z3015 57)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4059,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1501,Z2369,Z3319⟩,⟨⟨Z781,(R Z4151 u60 60),Z781,Z781⟩,Z1621,Z2579,Z3614⟩⟩,⟨⟨⟨Z139,Z3888,Z139,Z139⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2852⟩,⟨⟨(R u65 Z449 65),Z4003,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),(R u106 Z2161 106),(R u57 Z3112 57)⟩,⟨⟨Z651,Z4078,Z651,Z651⟩,Z1529,Z2400,Z3385⟩,⟨(R u76 Z816 76),(R u101 (R u65 Z1692 65) 101),Z2641,Z3672⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3944,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u57 Z2917 57)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4022,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R Z1362 u28 28),(R Z2219 u108 108),Z3182⟩,⟨⟨Z698,Z4101,Z698,Z698⟩,Z1556,Z2427,Z3491⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2676,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,(R u44 Z1829 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z308,Z3968,Z308,Z308⟩,(R u85 Z1168 85),Z2026,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z547 76),Z4045,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 (R u76 Z1440 76) 92),Z2344,(R Z3260 u128 128)⟩,⟨⟨Z762,Z4135,Z762,Z762⟩,Z1592,(R (R Z2486 u108 108) u128 128),Z3570⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,Z990,(R u37 (R Z1888 u5 5) 37),Z2823⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R u120 Z1223 120),Z2055,(R u121 Z3029 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4064,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1507,(R u106 Z2373 106),Z3325⟩,⟨⟨Z793,(R Z4157 u60 60),Z793,Z793⟩,Z1630,(R Z2589 u122 122),Z3619⟩⟩,⟨⟨⟨Z151,Z3901,Z151,Z151⟩,(R u85 Z1073 85),Z1931,(R u120 Z2889 120)⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,Z1282,(R (R u106 Z2168 106) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R Z666 u69 69),Z4084,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1536,Z2412,Z3441⟩,⟨(R u76 Z820 76),Z1712,Z2645,Z3718⟩⟩,⟨⟨⟨Z190,Z3948,Z190,Z190⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z505 106),Z4027,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1366 u28 28),(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),Z3204⟩,⟨⟨Z707,Z4106,Z707,Z707⟩,Z1560,Z2431,Z3509⟩,⟨Z896,Z1796,Z2681,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1801,Z2689⟩,⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨Z530,Z4033,Z530,Z530⟩,(R u92 Z1427 92),(R u101 Z2310 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z720,Z4112,Z720,Z720⟩,Z1566,(R u44 Z2441 44),Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z957,Z1847,(R Z2776 u56 56)⟩,⟨⟨Z333,Z3974,Z333,Z333⟩,Z1187,Z2044,(R u57 Z2955 57)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,(R u85 Z1475 85),Z2359,Z3268⟩,⟨⟨Z773,Z4141,Z773,Z773⟩,Z1599,Z2537,Z3578⟩⟩,⟨⟨⟨Z113,Z3880,Z113,Z113⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),Z3994,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u57 Z2083 57),(R u121 Z3040 121)⟩,⟨⟨Z621,Z4070,Z621,Z621⟩,Z1514,Z2383,Z3333⟩,⟨⟨Z807,(R Z4165 u60 60),Z807,Z807⟩,(R u92 Z1643 92),Z2615,Z3641⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3915 u60 60),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4015,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R Z1312 u28 28),(R u44 Z2179 44),(R u121 Z3150 121)⟩,⟨⟨Z677,Z4089,Z677,Z677⟩,Z1544,Z2417,Z3458⟩,⟨Z830,Z1750,Z2657,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,Z1813,Z2697⟩,⟨⟨Z290,Z3961,Z290,Z290⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z539 76),Z4037,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u92 Z1433 92),(R u101 Z2317 101),Z3233⟩,⟨⟨Z746,Z4126,Z746,Z746⟩,Z1582,Z2459,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,(R Z1865 u108 108),(R u120 Z2792 120)⟩,⟨⟨Z344,Z3981,Z344,Z344⟩,Z1196,Z2048,(R u57 Z3012 57)⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,(R u85 Z1493 85),(R u106 Z2366 106),(R (R Z3290 u56 56) u60 60)⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1608,Z2565,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z440 65),Z4000,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1248 57),(R u121 Z2102 121),Z3105⟩,⟨⟨Z645,Z4074,Z645,Z645⟩,Z1518,Z2389,Z3345⟩,⟨Z812,(R u37 (R u1 Z1672 1) 37),Z2626,Z3665⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3941,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1102,(R u101 Z1941 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4019,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1339 u122 122),Z2214,Z3179⟩,⟨⟨Z694,(R Z4098 u60 60),Z694,Z694⟩,Z1548,Z2424,Z3467⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1756 106),(R (R Z2673 u56 56) u60 60),Z3730⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3810,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1818,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3965,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1158 85),Z2020,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z544 76),Z4042,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u92 (R u76 Z1437 76) 92),Z2332,Z3237⟩,⟨⟨Z754,Z4132,Z754,Z754⟩,Z1588,(R Z2483 u108 108),Z3566⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z985,(R Z1870 u108 108),Z2797⟩,⟨⟨Z396,Z3985,Z396,Z396⟩,(R u120 Z1217 120),Z2052,(R u121 Z3026 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4060,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1503,Z2370,Z3321⟩,⟨⟨Z785,Z4152,Z785,Z785⟩,(R Z1627 u28 28),Z2583,Z3615⟩⟩,⟨⟨⟨Z141,Z3892,Z141,Z141⟩,(R u85 Z1064 85),(R u37 Z1909 37),Z2858⟩,⟨⟨(R u65 Z450 65),Z4004,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z656,Z4079,Z656,Z656⟩,Z1530,Z2401,Z3412⟩,⟨Z817,(R u101 (R u65 Z1698 65) 101),Z2642,Z3689⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3945,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u57 Z2918 57)⟩,⟨⟨Z502,Z4024,Z502,Z502⟩,(R Z1363 u28 28),(R Z2220 u108 108),Z3183⟩,⟨⟨Z700,Z4102,Z700,Z700⟩,Z1557,Z2428,Z3495⟩,⟨(R u85 (R u65 Z875 65) 85),Z1773,(R u120 Z2678 120),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u44 Z1835 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z309,Z3969,Z309,Z309⟩,(R u85 Z1169 85),Z2029,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z548 76),(R Z4047 u60 60),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 Z1442 92),Z2345,(R Z3261 u128 128)⟩,⟨⟨Z763,Z4136,Z763,Z763⟩,Z1595,(R (R Z2487 u108 108) u128 128),Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1010 u28 28),(R u101 Z1889 101),Z2824⟩,⟨⟨Z403,Z3990,Z403,Z403⟩,(R u120 Z1224 120),(R u120 Z2056 120),(R u121 Z3036 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4065,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1510,(R u106 Z2374 106),Z3326⟩,⟨⟨Z797,Z4158,Z797,Z797⟩,(R Z1631 u28 28),(R Z2591 u122 122),Z3620⟩⟩,⟨⟨⟨Z153,Z3902,Z153,Z153⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u120 Z2891 120)⟩,⟨⟨Z476,(R Z4011 u60 60),Z476,Z476⟩,Z1288,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z668 u69 69),Z4085,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1540,Z2413,Z3445⟩,⟨(R u76 Z821 76),Z1724,Z2646,Z3719⟩⟩,⟨⟨⟨Z247,Z3949,Z247,Z247⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,Z1367,(R (R u44 (R (R Z2249 u12 12) u42 42) 44) u60 60),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z709,Z4107,Z709,Z709⟩,Z1561,Z2432,Z3510⟩,⟨Z897,Z1797,(R u120 Z2684 120),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1808,(R u120 Z2690 120)⟩,⟨⟨Z284,(R Z3958 u60 60),Z284,Z284⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2311 101),Z3211⟩,⟨⟨Z723,Z4113,Z723,Z723⟩,Z1571,(R u44 Z2447 44),Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1848,(R Z2777 u56 56)⟩,⟨⟨Z334,(R Z3978 u60 60),Z334,Z334⟩,Z1190,(R u120 Z2045 120),Z2999⟩,⟨⟨Z556,Z4052,Z556,Z556⟩,(R u85 Z1481 85),(R u106 Z2361 106),Z3274⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,Z1600,Z2541,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1016,(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z411 1),Z3997,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1239 57),(R u121 (R u106 Z2093 106) 121),(R u121 Z3041 121)⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1515,Z2385,Z3337⟩,⟨⟨(R u76 Z808 76),(R Z4166 u60 60),(R u76 Z808 76),(R u76 Z808 76)⟩,(R Z1656 u128 128),Z2616,Z3654⟩⟩,⟨⟨⟨Z174,Z3916,Z174,Z174⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u120 Z2908 120)⟩,⟨⟨(R u106 Z492 106),Z4016,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1314 u28 28),Z2185,Z3155⟩,⟨⟨Z678,Z4090,Z678,Z678⟩,Z1545,Z2418,Z3460⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1752 106),Z2663,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z931,Z1814,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z293,Z3962,Z293,Z293⟩,(R u21 Z1145 21),Z2009,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z541 76),Z4038,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u92 (R u76 Z1434 76) 92),(R u101 Z2320 101),Z3234⟩,⟨⟨Z747,Z4128,Z747,Z747⟩,Z1583,Z2463,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R Z1866 u108 108),(R u120 Z2793 120)⟩,⟨⟨(R Z347 u69 69),Z3982,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1199,(R u120 Z2049 120),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z592 76),Z4057,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1496,(R u106 Z2367 106),Z3317⟩,⟨⟨Z779,Z4148,Z779,Z779⟩,Z1610,Z2567,Z3599⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1905,Z2849⟩,⟨⟨(R u65 Z443 65),Z4001,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨Z647,(R Z4076 u60 60),Z647,Z647⟩,Z1519,Z2392,Z3351⟩,⟨(R u76 Z814 76),(R u37 (R u1 Z1677 1) 37),Z2630,Z3668⟩⟩,⟨⟨⟨Z180,Z3942,Z180,Z180⟩,(R u85 Z1103 85),Z1957,(R u57 Z2914 57)⟩,⟨⟨(R u76 Z499 76),Z4020,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1341,(R Z2217 u108 108),Z3180⟩,⟨⟨Z695,Z4099,Z695,Z695⟩,Z1553,Z2425,Z3488⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),(R u120 Z2674 120),Z3732⟩⟩⟩,⟨⟨⟨⟨Z35,Z3811,Z35,Z35⟩,Z941,Z1822,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z300,Z3966,Z300,Z300⟩,(R u85 Z1166 85),Z2022,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z545 76),Z4043,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u92 Z1438 92),Z2339,(R Z3258 u128 128)⟩,⟨⟨Z755,Z4133,Z755,Z755⟩,Z1589,(R (R Z2484 u108 108) u128 128),Z3568⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,Z986,(R u37 Z1875 37),Z2804⟩,⟨⟨Z400,Z3986,Z400,Z400⟩,(R u120 Z1218 120),(R u120 Z2053 120),(R u121 Z3027 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4062 u60 60),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1504,Z2371,Z3322⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,(R Z1628 u28 28),Z2586,Z3616⟩⟩,⟨⟨⟨Z147,Z3897,Z147,Z147⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u120 Z2886 120)⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,(R u121 Z1277 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z657,Z4080,Z657,Z657⟩,Z1532,Z2409,Z3427⟩,⟨Z818,(R u101 (R u65 Z1703 65) 101),Z2643,Z3696⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3946,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u57 Z2919 57)⟩,⟨⟨(R u106 Z503 106),Z4025,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1364 u28 28),(R Z2221 u108 108),Z3184⟩,⟨⟨Z701,Z4104,Z701,Z701⟩,Z1558,Z2429,Z3505⟩,⟨Z883,Z1774,(R u120 Z2679 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,(R u44 Z1836 44),Z2753⟩,⟨⟨Z318,Z3971,Z318,Z318⟩,(R u85 Z1170 85),(R Z2034 u56 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z550,Z4048,Z550,Z550⟩,(R u21 Z1449 21),Z2349,(R Z3262 u128 128)⟩,⟨⟨Z768,(R Z4138 u60 60),Z768,Z768⟩,Z1596,Z2488,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R Z2829 u56 56)⟩,⟨⟨Z404,Z3991,Z404,Z404⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R u121 Z3037 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4066,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1511,Z2375,Z3327⟩,⟨⟨(R u76 Z804 76),Z4159,(R u76 Z804 76),(R u76 Z804 76)⟩,(R Z1632 u28 28),(R Z2592 u122 122),Z3632⟩⟩,⟨⟨⟨Z157,Z3909,Z157,Z157⟩,Z1076,(R u101 Z1933 101),(R u120 Z2897 120)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4012 u60 60),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1309 u28 28),Z2170,(R u121 Z3138 121)⟩,⟨⟨(R Z669 u69 69),Z4086,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1541,Z2414,Z3447⟩,⟨(R u76 Z822 76),Z1728,Z2647,Z3721⟩⟩,⟨⟨⟨Z258,Z3951,Z258,Z258⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z524,Z4029,Z524,Z524⟩,Z1393,Z2276,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z713,Z4108,Z713,Z713⟩,Z1562,Z2433,Z3512⟩,⟨Z898,Z1798,(R u120 Z2685 120),Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
