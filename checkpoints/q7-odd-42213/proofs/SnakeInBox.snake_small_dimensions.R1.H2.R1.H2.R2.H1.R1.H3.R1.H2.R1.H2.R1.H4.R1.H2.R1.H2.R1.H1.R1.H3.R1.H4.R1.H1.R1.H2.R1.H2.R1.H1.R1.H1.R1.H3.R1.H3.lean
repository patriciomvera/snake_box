import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2755770 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16980091053) (lf 9003074085041038983332) (lf 139648446742556)) (node (lf 86321931657349) (lf 99135754491495030974873608) (lf 17114718415) (lf 126457259802696)) (node (lf 8264866511433774596240) (lf 15101206673) (lf 16980599003) (lf 8264866511433774596240)) (node (lf 15906349229) (lf 68725987057693) (lf 3375461) (lf 15906349229))) (node (node (lf 11208351879) (lf 140200551768223) (lf 57731273498697) (lf 15435874339)) (node (lf 1253401) (lf 1925325) (lf 111830139851395718072385586) (lf 136353804124246)) (node (lf 125906229502117) (lf 1098999269653364932) (lf 115457138711704186634747998) (lf 125906229502117)) (node (lf 1450159) (lf 9298154428528259072156) (lf 3252619) (lf 1450159))) (node (node (lf 110511187435657) (lf 1728707) (lf 15638241481) (lf 12080144436)) (node (lf 981886983952621714) (lf 15906611405) (lf 8389566565) (lf 16644923512)) (node (lf 1035923583082487942) (lf 6510272597) (lf 3440913) (lf 1035923583082487942)) (node (lf 93091568025196665124454420) (lf 122610245099679) (lf 85771570872336) (lf 93091568025196665124454420))) (node (node (lf 82209907429036952849072136) (lf 1630279) (lf 16980484325) (lf 14362001475)) (node (lf 18144022470673) (lf 1712209) (lf 8121147495) (lf 18144022470673)) (node (lf 1044931881915941000) (lf 8120967241) (lf 3424585) (lf 1044931881915941000)) (node (lf 12819341499) (lf 123709958095056) (lf 123155503644696) (lf 12819341499)))) (node (node (node (lf 1204359) (lf 1564735) (lf 108203214755541699262988326) (lf 109961766567966)) (node (lf 117108257235077) (lf 128106595147913) (lf 140203773452463) (lf 139651399532616)) (node (lf 811043) (lf 14430150867) (lf 9372081034554964132026) (lf 811043)) (node (lf 7449600047) (lf 123709890977949) (lf 3506533) (lf 7449600047))) (node (node (lf 40134926016521) (lf 12685025441) (lf 66527500738601) (lf 17046683683)) (node (lf 10738671764) (lf 1794243) (lf 2007219) (lf 15033262176)) (node (lf 1026919682362613892) (lf 9003002017000365523092) (lf 140204511707358) (lf 1026919682362613892)) (node (lf 1450157) (lf 69825498701903) (lf 3375485) (lf 1450157))) (node (node (lf 7379454313395251101828) (lf 117111747322053) (lf 16712016073) (lf 117659824472116)) (node (lf 121508719763613) (lf 5436465223) (lf 7852433461) (lf 139654620758136)) (node (lf 7046832169) (lf 6510272585) (lf 3375401) (lf 7046832169)) (node (lf 1098977826827436180) (lf 140202699579551) (lf 15771762704) (lf 1098977826827436180))) (node (node (lf 10403094675) (lf 113812943986823) (lf 16980484269) (lf 15301640259)) (node (lf 53328528777233) (lf 123709085573321) (lf 7986798679) (lf 53328528777233)) (node (lf 1925293) (lf 1794139) (lf 3293515) (lf 1925293)) (node (lf 9224227824150620029082) (lf 6913040483) (lf 15771828248) (lf 9224227824150620029082)))) (node (node (node (lf 10000343173) (lf 17114325179) (lf 131407143297191) (lf 11274616867)) (node (lf 117110136348821) (lf 8560226109437932765320) (lf 130857723297968) (lf 136353669906516)) (node (lf 55528894341157) (lf 14430134419) (lf 114852675792889672658288700) (lf 55528894341157)) (node (lf 12819226791) (lf 139103322218709) (lf 3424615) (lf 12819226791))) (node (node (lf 92919001325703) (lf 12752126112) (lf 128108608659625) (lf 109962437656616)) (node (lf 17044376608787) (lf 6241787981) (lf 1859795) (lf 139653010145376)) (node (lf 11745435815) (lf 5839052823) (lf 70927023841401) (lf 11745435815)) (node (lf 1482931) (lf 140202833862875) (lf 3506557) (lf 1482931))) (node (node (lf 112711552966797) (lf 117111478853765) (lf 909419) (lf 15772057652)) (node (lf 17044242358287) (lf 14966989007) (lf 16712114357) (lf 17044242358287)) (node (lf 97318121808009) (lf 5839069209) (lf 3326251) (lf 97318121808009)) (node (lf 1556658) (lf 9371950412022486253726) (lf 10200834072) (lf 1556658))) (node (node (lf 1220629) (lf 127008023109831) (lf 9298226494919463764140) (lf 16644595832)) (node (lf 15100813471) (lf 123709085556937) (lf 1056889) (lf 15100813471)) (node (lf 1417261) (lf 14832853147) (lf 3490133) (lf 1417261)) (node (lf 12685107381) (lf 107598678076773038304280644) (lf 86871887822876) (lf 12685107381)))) (node (node (node (lf 13221666949) (lf 17114325167) (lf 1071984270166769830) (lf 14227767331)) (node (lf 7822230220957885309074) (lf 12175328519692063703106) (lf 129757943038128) (lf 125358687682646)) (node (lf 99517145063557) (lf 117112149942421) (lf 1139548161054572732) (lf 99517145063557)) (node (lf 16040452239) (lf 139103053717709) (lf 3211631) (lf 16040452239))) (node (node (lf 110510650499205) (lf 680003) (lf 136904835915977) (lf 15771959336)) (node (lf 120407060603027) (lf 14832771277) (lf 2007157) (lf 15772467302)) (node (lf 127004935774343) (lf 14899929298) (lf 3227907) (lf 127004935774343)) (node (lf 1466515) (lf 123710025162911) (lf 3408255) (lf 1466515))) (node (node (lf 43432789811215) (lf 125908377182341) (lf 2056427) (lf 13422362691)) (node (lf 855771900802187406) (lf 16040714439) (lf 16443547861) (lf 855771900802187406)) (node (lf 792726454291169416) (lf 6510256153) (lf 3506485) (lf 792726454291169416)) (node (lf 8120606761) (lf 123710025212113) (lf 13087473688) (lf 8120606761))) (node (node (lf 99516071190675) (lf 7896134315035445444742) (lf 13503516619794991923246) (lf 17047249022)) (node (lf 10805780625) (lf 14027432081) (lf 2040040) (lf 10805780625)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 3375457) (lf 12684992677)) (node (lf 12685058221) (lf 9003074085041039229124) (lf 109961632350236) (lf 12685058221))))) (node (node (node (node (lf 1106053) (lf 16980091037) (lf 1892455) (lf 10603487262)) (node (lf 99516339658901) (lf 128106595147973) (lf 17114718383) (lf 15772221512)) (node (lf 303139) (lf 8265082710607389065360) (lf 16980598971) (lf 303139)) (node (lf 15906218125) (lf 68725718556701) (lf 3391845) (lf 15906218125))) (node (node (lf 13356032135) (lf 12819341489) (lf 57731273498665) (lf 1925155)) (node (lf 204809) (lf 1695939) (lf 2056437) (lf 138552827412566)) (node (lf 125906229436549) (lf 990909030104334484) (lf 115457138711704186634747966) (lf 125906229436549)) (node (lf 11879686313) (lf 1826911) (lf 3449251) (lf 11879686313))) (node (node (lf 110512261177481) (lf 1859779) (lf 15638241449) (lf 13087703092)) (node (lf 85837127663781805736280084) (lf 15906480269) (lf 8389566549) (lf 16913358972)) (node (lf 1384489) (lf 5839167561) (lf 3522845) (lf 1384489)) (node (lf 846776247694688404) (lf 140202699612319) (lf 86871082516496) (lf 846776247694688404))) (node (node (lf 82209907429036952849055752) (lf 56630687899719) (lf 15906676941) (lf 14362894422)) (node (lf 53328528793629) (lf 53331750412305) (lf 8121147479) (lf 53328528793629)) (node (lf 10994736881380318609442) (lf 6510157849) (lf 3490121) (lf 10994736881380318609442)) (node (lf 12685107379) (lf 123709958095008) (lf 125354526933016) (lf 12685107379)))) (node (node (node (lf 1597575) (lf 69823216705567) (lf 131407277777063) (lf 117658348077086)) (node (lf 117110136316053) (lf 128107132035209) (lf 9372022478413690945710) (lf 117661971955796)) (node (lf 1351717) (lf 14698586323) (lf 2072701) (lf 1351717)) (node (lf 11879702695) (lf 139103053766869) (lf 3539301) (lf 11879702695))) (node (node (lf 84122371432583) (lf 104466222547104) (lf 57731139051561) (lf 98967321215016)) (node (lf 10268868744) (lf 1925339) (lf 2056419) (lf 15772418144)) (node (lf 1026919682631049348) (lf 1098999269653250196) (lf 140204511707326) (lf 1026919682631049348)) (node (lf 1450153) (lf 69825498701855) (lf 3391869) (lf 1450153))) (node (node (lf 24740957921293) (lf 125907840344261) (lf 16712016041) (lf 123157382692916)) (node (lf 8117414157133615939724) (lf 7449747535) (lf 16980582645) (lf 139654889193596)) (node (lf 89464347790445215167578120) (lf 8120967255) (lf 3522857) (lf 89464347790445215167578120)) (node (lf 1098981675319459988) (lf 140202699514015) (lf 136349106503696) (lf 1098981675319459988))) (node (node (lf 12013707411) (lf 127008023060679) (lf 15906480301) (lf 1925187)) (node (lf 10805829789) (lf 14027448521) (lf 2039929) (lf 10805829789)) (node (lf 1532079) (lf 104576584825608357357961242) (lf 3178833) (lf 1532079)) (node (lf 1548349) (lf 15504023779) (lf 136349643374616) (lf 1548349)))) (node (node (node (lf 11074084997) (lf 1564847) (lf 1071984270166999238) (lf 12080021539)) (node (lf 117110136283269) (lf 1044945627757707400) (lf 1071986469257216176) (lf 138552693194836)) (node (lf 99517413531813) (lf 14698569875) (lf 139104127525053) (lf 99517413531813)) (node (lf 11745419407) (lf 123709890928797) (lf 3457383) (lf 11745419407))) (node (node (lf 110511187370119) (lf 12617908384) (lf 16712016103) (lf 116559507521576)) (node (lf 32437673631771) (lf 5436448781) (lf 1859763) (lf 15772450916)) (node (lf 96218610196615) (lf 103367511432038389123694614) (lf 70927023841377) (lf 96218610196615)) (node (lf 12550840499) (lf 123710025195679) (lf 3539325) (lf 12550840499))) (node (node (lf 918820095555379332) (lf 125907571875973) (lf 1941739) (lf 136351522422836)) (node (lf 34636696870935) (lf 16040730831) (lf 16980549861) (lf 34636696870935)) (node (lf 128104984289445) (lf 8120885273) (lf 3375413) (lf 128104984289445)) (node (lf 1458342) (lf 1843297) (lf 92369177608216) (lf 1458342))) (node (node (lf 29139004497941) (lf 118211393151111) (lf 1957999) (lf 16912449603)) (node (lf 10805813401) (lf 14027432137) (lf 16712106216) (lf 10805813401)) (node (lf 11879686309) (lf 14967070931) (lf 3359063) (lf 11879686309)) (node (lf 12685107357) (lf 107598678076773038304280612) (lf 10469269532) (lf 12685107357)))) (node (node (node (lf 13221798021) (lf 17114325151) (lf 1071983720075411622) (lf 14362001443)) (node (lf 7822230220957683957892) (lf 1695949) (lf 974899) (lf 126458199326806)) (node (lf 125906229469349) (lf 134705007206597) (lf 1139548160517701820) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 121510330736797) (lf 3342703) (lf 8781505959783715618958))) (node (node (lf 92919001325701) (lf 811075) (lf 136904835915945) (lf 136350717116456)) (node (lf 837756402579759250) (lf 15906513101) (lf 8389599349) (lf 136354877866086)) (node (lf 11745419399) (lf 14430126278) (lf 3350935) (lf 11745419399)) (node (lf 12550824083) (lf 140202833862863) (lf 3441023) (lf 12550824083))) (node (node (lf 927837190414786694) (lf 8412634141899923931268) (lf 1941613) (lf 13423370312)) (node (lf 999903581619609754) (lf 16040845519) (lf 16443547829) (lf 999903581619609754)) (node (lf 1044931881915957412) (lf 8120868937) (lf 3522869) (lf 1044931881915957412)) (node (lf 8120606745) (lf 123710025212065) (lf 109961363914776) (lf 8120606745))) (node (node (lf 117108257235091) (lf 8486430125394151096454) (lf 17114718439) (lf 116561655005256)) (node (lf 123705863905425) (lf 15101206729) (lf 2056315) (lf 123705863905425)) (node (lf 11611185293) (lf 1810525) (lf 3408225) (lf 11611185293)) (node (lf 12685058205) (lf 9003074085041039229092) (lf 117658213859356) (lf 12685058205))))) (node (node (node (node (lf 1204357) (lf 139100905971885) (lf 108203214782563847118798918) (lf 92369580261406)) (node (lf 117108525703317) (lf 110514274869385) (lf 16040714415) (lf 136352864600136)) (node (lf 319523) (lf 1728595) (lf 17114816731) (lf 319523)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 3424613) (lf 8707709976289488437388))) (node (node (lf 891803995215036551) (lf 12819341473) (lf 66527500754985) (lf 16643981347)) (node (lf 88520954912905) (lf 1794255) (lf 2007267) (lf 139652339056726)) (node (lf 810742502202318980) (lf 1098999269653364884) (lf 115457138711704186634616894) (lf 810742502202318980)) (node (lf 11879686313) (lf 69825498701911) (lf 3187075) (lf 11879686313))) (node (node (lf 110512261243017) (lf 1613893) (lf 136904835899593) (lf 109963242962996)) (node (lf 85837127663781805736230924) (lf 8707854109071898083468) (lf 8389566517) (lf 17047576702)) (node (lf 3288670247) (lf 8120885333) (lf 3440927) (lf 3288670247)) (node (lf 1098981675319574692) (lf 140202699579599) (lf 13087408144) (lf 1098981675319574692))) (node (node (lf 7674638247921714299016) (lf 118211393167559) (lf 15906676909) (lf 15033172035)) (node (lf 53328528793617) (lf 53331750395921) (lf 8523800679) (lf 53328528793617)) (node (lf 1433773) (lf 8120967193) (lf 3162443) (lf 1433773)) (node (lf 12685107355) (lf 123709957996704) (lf 126454038577176) (lf 12685107355)))) (node (node (node (lf 1597587) (lf 69823216607263) (lf 128108608413863) (lf 123155906297886)) (node (lf 99516339626117) (lf 1044949476249747652) (lf 16040960177) (lf 123159530176596)) (node (lf 29139809902597) (lf 14295916691) (lf 114852675792889672658419804) (lf 29139809902597)) (node (lf 12819243183) (lf 121510733455517) (lf 3359079) (lf 12819243183))) (node (node (lf 92918464454791) (lf 12752224432) (lf 15638257893) (lf 11274838056)) (node (lf 10738671752) (lf 1053962173398220994) (lf 2056403) (lf 136354475212896)) (node (lf 1368103) (lf 1761367) (lf 140204511576254) (lf 1368103)) (node (lf 1450129) (lf 69825364418591) (lf 3416479) (lf 1450129))) (node (node (lf 42333143965709) (lf 112713432342661) (lf 15638012073) (lf 125356405981236)) (node (lf 8117414157133615890572) (lf 6375989319) (lf 16712114405) (lf 8117414157133615890572)) (node (lf 92919941079177) (lf 6510272537) (lf 3244331) (lf 92919941079177)) (node (lf 12819259559) (lf 8265145767599913156766) (lf 85772107743256) (lf 12819259559))) (node (node (lf 14161191059) (lf 118210990497927) (lf 139104127590573) (lf 1925315)) (node (lf 10805829785) (lf 15101206735) (lf 991351) (lf 10805829785)) (node (lf 1925295) (lf 14967087323) (lf 3391829) (lf 1925295)) (node (lf 68723570810925) (lf 1053968771944571074) (lf 138548666662936) (lf 68723570810925)))) (node (node (node (lf 13221568645) (lf 1564831) (lf 1071984270166999206) (lf 1597475)) (node (lf 6641530511650192507012) (lf 1044949476249747592) (lf 130857723101360) (lf 139652204838996)) (node (lf 95119098552453) (lf 1744981) (lf 1139548161054703836) (lf 95119098552453)) (node (lf 16040452263) (lf 139103322218701) (lf 3506535) (lf 16040452263))) (node (node (lf 110512261111943) (lf 1597507) (lf 15638257865) (lf 117659019165736)) (node (lf 50029859676187) (lf 7315497029) (lf 1728691) (lf 136354743648356)) (node (lf 11342766215) (lf 122609976631495) (lf 70927023808609) (lf 11342766215)) (node (lf 12148170899) (lf 123710025162959) (lf 3359103) (lf 12148170899))) (node (node (lf 17043571204103) (lf 125908377247941) (lf 1958123) (lf 138550545711156)) (node (lf 86441664369572614550798358) (lf 14027448463) (lf 16980549845) (lf 86441664369572614550798358)) (node (lf 128104447385737) (lf 6510256201) (lf 3391797) (lf 128104447385737)) (node (lf 1556646) (lf 8657838175) (lf 98966247473176) (lf 1556646))) (node (node (lf 46732801187861) (lf 127007486173319) (lf 69826438291535) (lf 16913031292)) (node (lf 123705863938201) (lf 15101206733) (lf 2040052) (lf 123705863938201)) (node (lf 12685025453) (lf 16846151899) (lf 3490139) (lf 12685025453)) (node (lf 16980091067) (lf 107598678058756990325784612) (lf 92369446043676) (lf 16980091067)))) (node (node (node (lf 11208302727) (lf 140200551866527) (lf 1908841) (lf 15033172003)) (node (lf 7822230220957885309060) (lf 1679555) (lf 1007667) (lf 14362173526)) (node (lf 125905424130181) (lf 121510330671253) (lf 1139544861982818492) (lf 125905424130181)) (node (lf 1450033) (lf 8265136760400524181660) (lf 3482023) (lf 1450033))) (node (node (lf 110511187370117) (lf 1614019) (lf 128108608430249) (lf 138549740404776)) (node (lf 981871590655615122) (lf 14832738501) (lf 8121131109) (lf 139653412798566)) (node (lf 15503581351) (lf 14899929286) (lf 3416479) (lf 15503581351)) (node (lf 1482805) (lf 123710025097375) (lf 3473791) (lf 1482805))) (node (node (lf 927837191354318991) (lf 8412670170696942895236) (lf 68726792429645) (lf 14227767363)) (node (lf 1318945) (lf 14966972559) (lf 16443416757) (lf 1318945)) (node (lf 1044928033423917192) (lf 5704851481) (lf 3440955) (lf 1044928033423917192)) (node (lf 8120508441) (lf 123710025113761) (lf 116558433779736) (lf 8120508441))) (node (node (lf 117108525670547) (lf 8486466157489704943750) (lf 16040911055) (lf 117661166649416)) (node (lf 15100813465) (lf 123709085524113) (lf 8523849851) (lf 15100813465)) (node (lf 15906218149) (lf 68725987057749) (lf 3490145) (lf 15906218149)) (node (lf 16980091061) (lf 8707908163813707907236) (lf 123155772080156) (lf 16980091061))))) (node (node (node (node (lf 1597573) (lf 9298010295745849426076) (lf 108203214782563847118798886) (lf 10603749406)) (node (lf 99516071190661) (lf 114912455614601) (lf 140203773452495) (lf 138551887888456)) (node (lf 417827) (lf 6107619411) (lf 17114816699) (lf 417827)) (node (lf 4228243495) (lf 139103322218715) (lf 3457381) (lf 4228243495))) (node (node (lf 1122313) (lf 12819243169) (lf 66527500738633) (lf 16912449571)) (node (lf 87971199090824) (lf 1925327) (lf 2007251) (lf 126458870415456)) (node (lf 1026915284316102788) (lf 1098995421161226388) (lf 115457101795695841518534718) (lf 1026915284316102788)) (node (lf 11879686289) (lf 53332690001951) (lf 3219847) (lf 11879686289))) (node (node (lf 6198790635083801870468) (lf 55531042054213) (lf 128108474212521) (lf 116560312827956)) (node (lf 88521223397525) (lf 1695823) (lf 7852564533) (lf 138555109113976)) (node (lf 3288670245) (lf 5839167513) (lf 3522847) (lf 3288670245)) (node (lf 1098981675319574676) (lf 122609976598687) (lf 123154966773776) (lf 1098981675319574676))) (node (node (lf 7674638256168252850316) (lf 127007486189767) (lf 16980484301) (lf 15033983072)) (node (lf 53328528777241) (lf 12396576851988690042896) (lf 8523800663) (lf 53328528777241)) (node (lf 1532077) (lf 8120770585) (lf 3195211) (lf 1532077)) (node (lf 16845889723) (lf 123709823778976) (lf 10201423896) (lf 16845889723)))) (node (node (node (lf 106662426886276) (lf 1564859) (lf 127008828350631) (lf 136350046027806)) (node (lf 117108525670533) (lf 936859236700815496) (lf 130857723298000) (lf 15772319828)) (node (lf 55528894308389) (lf 14698602707) (lf 114852675792889672658419772) (lf 55528894308389)) (node (lf 16040468655) (lf 123709890928845) (lf 3408231) (lf 16040468655))) (node (node (lf 110510650499207) (lf 12752224416) (lf 128108608659657) (lf 13087604776)) (node (lf 87971199090824) (lf 5436448837) (lf 2056371) (lf 138553498501216)) (node (lf 56628003282983) (lf 5839151127) (lf 140203706269886) (lf 56628003282983)) (node (lf 1466419) (lf 123710025195735) (lf 3441021) (lf 1466419))) (node (node (lf 112711552868493) (lf 125908377215173) (lf 136904835670185) (lf 126455917625396)) (node (lf 1302559) (lf 14027448519) (lf 16712114389) (lf 1302559)) (node (lf 128104447402149) (lf 8120885321) (lf 3309867) (lf 128104447402149)) (node (lf 12752142502) (lf 9371954918371161129118) (lf 86871619387416) (lf 12752142502))) (node (node (lf 945853788618653843) (lf 127007083520135) (lf 139104127393965) (lf 16643981379)) (node (lf 123705863954585) (lf 14027448465) (lf 8658034793) (lf 123705863954585)) (node (lf 128655344124076) (lf 16846135515) (lf 3473749) (lf 128655344124076)) (node (lf 68723570810909) (lf 1876069) (lf 139648178307096) (lf 68723570810909)))) (node (node (node (lf 11074183301) (lf 2089151) (lf 1044962122311188646) (lf 13422362659)) (node (lf 7822122132367603810436) (lf 1044949476249731208) (lf 130857454665904) (lf 123159664394326)) (node (lf 125905692598437) (lf 102762974726246480931749908) (lf 1139548161054703804) (lf 125905692598437)) (node (lf 16040583343) (lf 123709890863261) (lf 3539303) (lf 16040583343))) (node (node (lf 84122371432581) (lf 565315) (lf 15638257833) (lf 123156577386536)) (node (lf 102814874558611) (lf 14027432133) (lf 1126034062429536434) (lf 139653278580836)) (node (lf 15503532199) (lf 122060220809414) (lf 70926889590881) (lf 15503532199)) (node (lf 1532083) (lf 140202833862871) (lf 3383707) (lf 1532083))) (node (node (lf 25840603766799) (lf 117111747289221) (lf 1925347) (lf 139650057355316)) (node (lf 86441664369572614550765582) (lf 14966972615) (lf 16980549813) (lf 86441664369572614550765582)) (node (lf 128104984289417) (lf 8120967253) (lf 3473717) (lf 128104984289417)) (node (lf 3557105689) (lf 106390194929471084095471648) (lf 10201096216) (lf 3557105689))) (node (node (lf 86321931657363) (lf 127008023044231) (lf 69826438291503) (lf 17046683715)) (node (lf 15100813469) (lf 123709085556881) (lf 16712106216) (lf 15100813469)) (node (lf 15906250925) (lf 14967070875) (lf 3318163) (lf 15906250925)) (node (lf 139100906021045) (lf 128108474179749) (lf 10469531676) (lf 139100906021045)))) (node (node (node (lf 13355786375) (lf 17114325167) (lf 66527500755045) (lf 15301640227)) (node (lf 47830836387863) (lf 1794253) (lf 679987) (lf 15772336214)) (node (lf 99517413499013) (lf 134704470204565) (lf 2089087) (lf 99517413499013)) (node (lf 11879702697) (lf 9298167940976811278492) (lf 3391859) (lf 11879702697))) (node (node (lf 110512261111941) (lf 1630403) (lf 16712016101) (lf 139649252048936)) (node (lf 981886983952629915) (lf 15906480325) (lf 8121131061) (lf 16643981419)) (node (lf 15503515783) (lf 122060220809414) (lf 3547567) (lf 15503515783)) (node (lf 3557072917) (lf 140202699612375) (lf 3539327) (lf 3557072917))) (node (node (lf 927837191354310790) (lf 8412670172895966150788) (lf 68726792429613) (lf 14228676692)) (node (lf 18144022470681) (lf 16040714383) (lf 8523817079) (lf 18144022470681)) (node (lf 1044931881915957384) (lf 8120868889) (lf 3547567) (lf 1044931881915957384)) (node (lf 94905178124558541550665754) (lf 123709890896033) (lf 117657945423896) (lf 94905178124558541550665754))) (node (node (lf 117110136283283) (lf 1646665) (lf 16040911023) (lf 123158724870216)) (node (lf 15100813457) (lf 14027399313) (lf 17114833147) (lf 15100813457)) (node (lf 12684992653) (lf 53332555767837) (lf 3514795) (lf 12684992653)) (node (lf 12684992669) (lf 9003056068993060733092) (lf 136349911810076) (lf 12684992669))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b361b083570cf5 0x1b3e345834b0d19 0x1b3c1ab83450d2d 0xac01b800e8d9f) (w 0x70c25481ca806f 0x72e0d881d08387 0x5ba368c4fd0a49 0x3a108c2110432)) (q (w 0x160a369c033007a 0x128c28d45838b5a 0xf1419b451b8a3a 0x15ce2db85728a3b) (w 0x15ec36ac5ad0b55 0xff425284008daf 0x1006259841487fb 0x2ea36cc4ad0a51))) (q (q (w 0xc8a05dc0c700d2 0x3a063c32b094e 0x16d2191c079010e 0x14942d4832b8b6e) (w 0x139c1d686db8a22 0x99419e46dd89fa 0x94419346df876a 0x3bc05646e18126)) (q (w 0x1b9607680ac8dc7 0x1462373c3e90809 0x22c19246e989fe 0x159e2d385668dd7) (w 0x169e07e80ed0c19 0x1ba2306c21b01b1 0x13da374c1fd09ae 0x11ec29546ed899e)))) (q (q (q (w 0x1bc622784f88ddf 0xfe22b6c5ad0ad9 0x4dc20b46f3888e 0x15f62bf857c8deb) (w 0x13d237bc26b0675 0x3b430646f98996 0x1bee12483208c1b 0xcf237ec4ff0a2d)) (q (w 0x137437546ff84da 0x1c0622484f88dd7 0x31a381c1a302dd 0x6ac11947058492) (w 0x1c2617d83e68e0f 0x1912028c0510195 0x13da385c67b0116 0x22c348470d889e))) (q (q (w 0x22c055470f8ca6 0x132c26a86908e23 0x195c04586948e27 0x192437b864e8e2b) (w 0x153c2bb85688e2f 0x74a2a7c1630532 0x6d40e34569826a 0x1fc007457780fe)) (q (w 0x1c6e0d5822c8e33 0x74238ec26d001d 0x7f428c471f8412 0x86c118472189ae) (w 0x14ec2a8472381da 0x129c19d453b82c6 0x1c9618483248aa3 0x752393c21703a1))))) (q (q (q (q (w 0x6e40e84729826a 0x1cb6234816e8e57 0x74a397c4e70d91 0x6c40e347318952) (w 0xa4c15b82948e67 0x1cde0b9816e8e6b 0x3a2aac5ad0aa9 0x1f406347398ce2)) (q (w 0xf3a39dc2490736 0x6e4007473d86ee 0x1d0609881d48e7f 0x127e0e0849f062d) (w 0x192a2b8c57f0ae1 0x8fc38e474381fa 0x1d1607e868c8e3b 0x5823a3c0fd0d2d))) (q (q (w 0xebc37f47498356 0xe3c1c282ac8e97 0x16362db858c8e9b 0x12d40e9474f8b02) (w 0x10f409c815e8ea3 0x1d4e16c848a8273 0x4dc137873f03a5 0xdb415e82ac8e7f)) (q (w 0x1d561f283e705ae 0xde618980b906f1 0x1d5e0d1811302c1 0x12623acc1ab0461) (w 0x2ba0d2c469034a 0x57a3adc0f30106 0x1d7e226875d8356 0x1d8607982030465)))) (q (q (q (w 0x1c623b1c5a30b5d 0xe0428847198126 0x1d9e1cd87048ecb 0x13e23b4c0410159) (w 0xd54323476b881a 0xd542ee476d8c8a 0x18ca3b8c5db0edf 0x2aa3b9c63106aa)) (q (w 0x204057477580e2 0x1de612783fe8eef 0x9243bdc2f3052d 0xa642b385988efb) (w 0x168429c456788f2 0x5ba000c0010a9a 0x142229cc1f7040a 0x6e425b81d103ce))) (q (q (w 0x14f42d5851083cf 0x15360d881c88a7b 0x1ba2ccc10f07e9 0x6dc0b745a1836a) (w 0x43c21583f48b57 0x1dfe107822e8857 0xab23c0c4cb09e5 0x125c24882cf08d6)) (q (w 0x5dc2474783847e 0x141c0b74785892e 0x1e2626683f88f0f 0x1e2e0c8818b0459) (w 0x11c23c6c303091d 0x1e3e24884970576 0x1e4609e85ab03a1 0x19423c9c1b10389)))))) (q (q (q (q (q (w 0x14fc2a547958362 0x14fe29f855a8a97 0x1e4a000c00102c5 0x7c40b741638242) (w 0x1e5e00b81c68ab7 0xfea3ccc179038d 0x1274292479b88da 0x1e1e22c8786893b)) (q (w 0xffa3cec4ff0a55 0x12a40e8479f84b2 0x1e8e0d380668f43 0x12da3d2c259018d) (w 0x2a23d3c30d0372 0xc2419c47a981e6 0x1eb60c9805a8f57 0x156a3d7c045015d))) (q (q (w 0xd1c324455b83f2 0xc9a3d8c5d50c8e 0xaec24847b38612 0x64c02f47b5892e) (w 0x2340b981268327 0x7ec0e381c50466 0x112427b408d81ee 0x1ee60d881d28f6f)) (q (w 0x13d2398c73109e9 0x10fc27947bb89a2 0x1efe0d082308f7b 0x12523e0c1b1039d) (w 0x153a3e1c47305f6 0xad43e2c0b3016a 0xfd41f980d5025e 0x15242c085470296)))) (q (q (q (w 0x16d42df85b70abe 0x1b1c27e84c10a4e 0xb1c16d83e10722 0x19bc36086bf0916) (w 0x108c1f486c90c4a 0xbec35a84950d76 0xd4405186850f86 0x5f40b98121075a)) (q (w 0x85c0b786c902e2 0x1b04104820f0426 0x42c04f86bb09d2 0x2442ff80df0f26) (w 0x194c26e81b1038e 0xa3a04fc1dd03ae 0x1ee432940a385f6 0x37e0ee873103ae))) (q (q (w 0x13d2097c5a30b75 0x10cc27942c7899e 0x1f2625481ce8f8f 0x143c3b1c7630b09) (w 0x134419d86488f97 0x152c0a547cd894e 0x1e5e3cb87928a97 0x1f3427a47cf8362)) (q (w 0x6440e847cd83ae 0x1b040e387d18ab6 0xebc19b47d38362 0xba417882ad061e) (w 0x1f443c947d5851e 0x1f4c0d886c1002e 0xc4419d47d18ca6 0x3dc1cb80508faf))))) (q (q (q (q (w 0x25c06082ad02de 0xc6418783b9041e 0xcf40e586df0ab6 0x7409d87d50676) (w 0x19c436087d70e72 0x3dc1cb80ca80a3 0xed404b80c1055a 0xcec19e8309061e)) (q (w 0x1e4c0bd80c18fae 0x854107855b02de 0x19c436081cb0322 0x194c05087d30fa2) (w 0x125420584988197 0x85c1db852c8817 0x1a842a880ca8fa3 0x37c0ee81d70f9a))) (q (q (w 0x15461a386908197 0x4fc38c47cd89ba 0x1f340e38671013e 0x156c0d882150c1e) (w 0x1b040eb86530322 0x72c0ee855103ba 0x37c0ee81d70ca6 0x1b0c2ad409f8196)) (q (w 0x133c3d840df83fa 0x75c19680a109ea 0x7cc0ff816e8f63 0x7fe3dd87b083e7) (w 0x8ca3d8c1a902dd 0x111427b47d38352 0x32c0ff809e888b 0x6cc09381c4813f)))) (q (q (q (w 0x85c0e540cb82ce 0x1f5638c81c683ff 0x1c643ecc35d0d21 0x8c09e855b038e) (w 0x1b040d8823f0f72 0x8c0e947db8f76 0x1f6c26e87d88fbb 0x84c0e547db8f76)) (q (w 0x1ee43f0c1410fbf 0x50c3ed81b10fba 0x11dc2a747db83ba 0x13743ea447788ea) (w 0x156c35083470d22 0x1b0411f813d04d6 0xa5a3eac1b10fba 0x1f543f047e385f6))) (q (q (w 0x1a140d887dd0286 0x1ee40ee87bb0fb6 0xd74323409f813e 0x19140ee8653099e) (w 0x194c38084f503ae 0x27e0ee81d7013e 0x5023eac43309f1 0x1d440e887db8322)) (q (w 0x1f743ed47e1896a 0x1f6e19d81d303a2 0x2b405580f50135 0x5040048003003a) (w 0x1f960e981d10322 0x21c05780130391 0x91c22485da8fcf 0x127a3f4c41d07ea))))))) (q (q (q (q (q (q (w 0x127e03a81ef0706 0x8c4119821303e5 0x5bc0f9877e8fd7 0x1dfe3f581a90342) (w 0x91c24f85cd01ee 0x155c2f484490bb6 0x1fa42c3859d0ade 0x17742ea83e9021e)) (q (w 0x133c26885ed0bc6 0x13e425c84cb099a 0x7e43e944b989ea 0xe5417883e68fa7) (w 0x16162d185848fd3 0x16423f6c4490d05 0x164a097c527025e 0xed41f245938b3a))) (q (q (w 0xe241f147ef85da 0x50c3f24389875e 0x13d426884cf0952 0x12e604f84b90fe3) (w 0x1f123bbc03d0eed 0xe0c36e47f380ae 0x15c00046dd83de 0x35c05980b100aa)) (q (w 0x1792000c0e101aa 0x15604f84b90fe2 0x15e2b78557093d 0x2c619d840d03a5) (w 0x74c00e80110091 0x161a059c0ad0152 0x44054449f8b3a 0x133427b44b9815a)))) (q (q (q (w 0x2a403c80368aaf 0x15207dc0fb015a 0x62c11840558faa 0x83c10987b08adf) (w 0x73a2c3c22f0466 0x1f7c2ad459d827a 0x7642ea85e90f63 0x98420447f18bd6)) (q (w 0x1e2c0e747f587d2 0x7642ea81b10426 0x1fe6107816e8fef 0x6c4046822f0242) (w 0x1fee04b80f70f26 0x1ff60ec87b90ba9 0xce23ffc217039d 0x177c1d18801894e))) (q (q (w 0x173c10b85ef075a 0x10442484803842a 0x3c188833f081a 0x1fea208c5d90282) (w 0xe8c0a184110012 0x85c2f783ad0bbe 0x6c40e382150b9e 0x1e4c08f817d02e6)) (q (w 0x83c0b787fd1006 0x7642ea87f70bd2 0x1eac2ee4411862a 0xe8c1d685df0822) (w 0x85c2f782150b9e 0x1b43ee800e8823 0xfd23fdc339067a 0x28c1f48803848a))))) (q (q (q (q (w 0x1c6409f80230bca 0xd3c1a285db0bba 0x17ac2f184bd0bb2 0x3c20781e6900b) (w 0x1f741d783350282 0x3062ef80c10ff6 0x16040a58027100a 0x1b442da85b70a92)) (q (w 0x17640a1850b0a62 0x71c2f784df025a 0x47c0bd810b0362 0x1e4c09085e30852) (w 0x52e2f585e902de 0x25c004840b0281 0x8cc1c883df012f 0x52c2f6851b011a))) (q (q (w 0x4840b9817d023e 0x6c40a18793038e 0x502046c5e902de 0xcec0a5c7dd04d6) (w 0xd141ad85df0bb6 0x129c26e81e78bba 0x85c1078411011a 0x6c40a18209042a)) (q (w 0x1ff43fb81d90baa 0x70a046c5eb0fe2 0x175219ac0110026 0x2342f581d90396) (w 0x145a046c055013e 0x74056409f88c2 0x5bc33683238646 0x1ccc3c9823302e6)))) (q (q (q (w 0xc8c054440f81fa 0x3f4207855b0cda 0x1ee40e58191041e 0x103e0c687368647) (w 0x1efa208c08b064d 0x12cc0e245498422 0x11ec2944737894a 0x137418484108fe3)) (q (w 0x31402587c48fef 0x73a025c0e10186 0x161a2b7c2130ade 0x1ff60d8856f0ab6) (w 0x8cc0e1820f081d 0x3f42b7855b045e 0xf441f148078362 0xa74154833b0742))) (q (q (w 0x2cc36982a3047e 0x83c0b781a7015a 0x8bc1198217042a 0x201c2ad808300f2) (w 0x1374253850b0286 0x3f40d883230ade 0x2cc03c86d28107 0x19b405480ad01f6)) (q (w 0x6c407e81430106 0x3ee00e81d28107 0x161a0d3c13f03a5 0x135c2b786c301be) (w 0x3f404181b10646 0x8c4109855a8107 0x4c09343238466 0x15be1c185108743)))))) (q (q (q (q (q (w 0x722403c3e9080d 0xedc19c47998f32 0x202e1f484089013 0x74a406c4e904c6) (w 0x146c1c883df012e 0x83c109816f02fa 0x71411680f7002e 0x135c0fe8323038e)) (q (w 0x6c42f4819d0286 0x17a43d881c6812f 0x1f7c0f343238362 0x50c25384dd03a6) (w 0x7440241e78362 0x16dc2ee85810e32 0xeb436885b5068a 0x14c426f85d909d6))) (q (q (w 0x5ec090811f0182 0x156c2e7816f038a 0x1f7c1048215041e 0x17a42ec81cb03a6) (w 0x17b4191851f0362 0xc8e0ce822c8183 0x25c0a181e70181 0x25c0ff85ee812f)) (q (w 0x2340a4814703ba 0x1e1c29540978106 0x79e12781268183 0xfd22dac1c9064e) (w 0x4bc40345b78e9e 0x10d414a412f8f86 0x67409786bb05f6 0x1f0e36087b0825f)))) (q (q (q (w 0x4bc18c84fb096d 0x1a12051c6b50146 0xfb4051812f86a2 0x1c6400e87dd027e) (w 0x5f409083470d22 0xeb43e681c7038a 0x82433881b109ce 0x83c0b782150c1e)) (q (w 0x28e36083230426 0x71c0e2801700a1 0x74c0a5833b094e 0xd742f540518362) (w 0x84c02881218d0a 0x1c62028c1430646 0xc240e3833b0fba 0x1a84028869109ba))) (q (q (w 0x17ac0d881d30146 0x7fc36487c30ce2 0x2340a281490f76 0x1642028c0970106) (w 0x84c3df40838b46 0x8040fa816f011b 0x1b4c1a7870a812f 0x190c05480ad00f6)) (q (w 0x7400740a38c8e 0x1d0c1a280a2828b 0x28e0ec805107a6 0x52610081f502dd) (w 0x6e419d801f001d 0xbdc033414b896a 0x5fc20187170092 0x74328816f0282))))) (q (q (q (q (w 0x64c007806d0426 0x83c111801d055a 0x74c1dc83af076a 0x12e40a587fb03a2) (w 0x28c32480a9015a 0x190c1e987430286 0x19e02881d90ca2 0x19441e987430b0d)) (q (w 0x19e033805103b2 0x28e05684b90289 0x12402782f70f45 0xab40c9826b009f) (w 0xed40b787d70282 0x84c051801d075e 0x74c3fd8215041e 0x2b425c814b03a2))) (q (q (w 0x5ac10341458152 0x63c3ce414b82ca 0x12bc295418f8292 0x83c0c0816e8327) (w 0x104a17bc231092a 0xbec059431987d6 0x5bc0c0840b0602 0x74c3f2820f0446)) (q (w 0xc5404d81b903a2 0x2a4360808d03e6 0x702059c0fd0972 0x15142ac8001021a) (w 0x15842b185a30afe 0x98c21686ba8003 0x91412d828107f6 0xf9c19082e105ea)))) (q (q (q (w 0xbda086c6850ce2 0xa0617683e505b6 0x13406881df08ed 0x7040a3806300c2) (w 0x15742dd85590a4e 0x42d1857f0a82 0x43435d85610ac6 0x96c1fd841d085a)) (q (w 0xf4417082f506d2 0x1d341f183e70642 0x19bc33886bf0502 0x139c28f832d0c4a) (w 0x1b1c27e84c503d6 0x183c07083ad0292 0x194c36081f30bfe 0x5c40bc818100a2))) (q (q (w 0x6bc25484b302de 0x82410a820f0446 0x7540e987510b96 0x1ec05180370da6) (w 0x1c401380b30d22 0x50c05480ad0972 0x1b0407e808d0ce2 0x81a000c06700a2)) (q (w 0x1b72013c175036e 0x42c34037898a 0x603380fd0d82 0x7440f98149004d) (w 0x1b2410b822f0462 0x3f4360808d0002 0xc9a000c06700a2 0x5143504027802a)))))))) (q (q (q (q (q (q (q (w 0x1b0433880fd0002 0x1f92000c0670286 0x13d425484cf0faa 0x600080510286) (w 0x1f6a030c55f0a8d 0x77432940638162 0x75c2f540678baa 0x19e033808d83b2)) (q (w 0x191c380835d0c89 0x502051c051058e 0x1752059c33b0046 0x14400080670146) (w 0x15c24f842a8147 0x176c2f2824707d2 0x173402bc7010faa 0x15a068c4c901ee))) (q (q (w 0x3443f585cd0992 0x132c26685ed0bc6 0x51c16385dd09ea 0x75c02a85e9033a) (w 0x14400080670146 0x146271872e8003 0x14bc29684830f0d 0x5bc10e852c80ab)) (q (w 0xeb436840578f0e 0x8601087ac8147 0x122a068c4590a11 0x8fc13e410d88aa) (w 0x51e11f827a828b 0x9e20efc24307d9 0x8f412f421d847e 0x96e11e825a84bf)))) (q (q (q (w 0x11c212ec23d04b9 0x11543a9427988a6 0x9f6268854c84f7 0x4e2140c45108f1) (w 0x13643bc4139806a 0xc06269879a85ef 0x1042191c4d90f3d 0x1084406435189ba)) (q (w 0x28e27380a286d3 0x1e0a1d6c23d0ea9 0x8fc39f43ed82d2 0x108622884768823) (w 0xdaa14cc5650531 0x167c250436b8aea 0x15fc1b5442b8b5a 0x11c62af854286d7))) (q (q (w 0x3a14cc5a50531 0xa8c00744778cda 0x906120800e8547 0x3a11ec23d001d) (w 0x8d400744798c2a 0x8fe11f800e846b 0x3a121c243001d 0xaa4007429d853a)) (q (w 0x122e317800e8553 0x3a24fc65b001d 0x19d400744a18cbe 0x150633c800e8a13) (w 0x3a2a1c663001d 0x199c00745458bb2 0x1536321800e8a8f 0xab2007c5c5001d))))) (q (q (q (q (w 0x1c156400d801a 0x2e00582ac800f 0x752156c4d10f9d 0x88c0c745598f22) (w 0x11041278296831f 0xe822afc2fb0abb 0x1ce21d0c1c90f32 0x1b04003800b001a)) (q (w 0x158e10881d08ac3 0x159603d80890915 0x15d617d844d0529 0x15fe1a2834f0cf5) (w 0x6c42c8c1190391 0x4d4120459f89ae 0xc3411e45a38ea2 0x35a2d2c0c70dd6))) (q (q (w 0x35c02c80d50fe6 0x63c10c823080b3 0x84c11840d58292 0x63e1ac869081af) (w 0x71206ac0d5045d 0x32e06581b3002e 0x71a2d6c4ff0a59 0xcea065c1b30196)) (q (w 0xc4403745c5895a 0x8540e845d9836a 0xa3a317c1b10c2b 0x99428e464384d2) (w 0x197e1cc86fa8cb7 0x1b14003800b0a81 0x199e26e86e08cc7 0xa6617382990ad5)))) (q (q (q (w 0x85c11681f900a9 0x135c0fe873285cf 0x19b623d84968ad7 0x19c626b81fd0f25) (w 0x104a33ac2170459 0x1384405467984d6 0x1b7600d823c8da7 0x201a370c3090ded)) (q (w 0x24c284471789c2 0x106623d84188e33 0xcf2397c2090a49 0xe7a39fc2610746) (w 0x1bf23a6c327057a 0x81626b820508d2 0xc9a3a9c00d047d 0x166c14047558506))) (q (q (w 0x11fc09e84148503 0xb9c0d480548b37 0x2c2a142e7842e 0x1de634f800d000e) (w 0x16d23c1c2130459 0x13740da807f0f32 0x9b419d45b58cce 0x1e4610880548f0f)) (q (w 0x6a40d082110181 0x14343b183f08183 0xabe260845d055e 0xfc621a826b0529) (w 0x117617582f30ac1 0xc9419382bd04b5 0x1e6e002807f0a1b 0x49a3cfc5030a2d)))))) (q (q (q (q (q (w 0xab62688793055a 0x14e43d1c4690a2d 0x2c36e47bf82de 0x15611080548f87) (w 0x886362800d0cc5 0x198e0d481a102dd 0x7223e6c2050421 0x9dc19d47cf895e)) (q (w 0x99413687528fe7 0x1fee03f823e8ea7 0xa5a402c3090ccd 0xf1c19b424d849a) (w 0x97c14943c784ca 0x115c0ef47358e6a 0xa5400a828c83bf 0x203603f83269017))) (q (q (w 0xc241368283047e 0xc441204283900a 0x204627e8520901f 0x1bb2409c4830a55) (w 0xd8c34248158892 0xafc12d481786ca 0xb2c16484049033 0x206e09881ce8593)) (q (w 0x104a40ec3bf066d 0x105240fc47b086a 0xf9a20ac4130ed6 0xf92145c4f90516) (w 0xef61de876b85d2 0xc9a410c2d70289 0x5242c34823899e 0x122a412c6390426)))) (q (q (q (w 0x2b403c88278066 0x1dc41348298152 0x1dde3bb80a9015a 0x1f6c413c26b0fad) (w 0x1b431980370c6a 0xcc24585650372 0x17d425c80a9015a 0x85c31f85310eee)) (q (w 0x21c05740378412 0x18ac414803d0eef 0x18ec412863d006e 0x122a01bc6050e02) (w 0x12e405680330e56 0xb743d64037806e 0x85406c81d501b6 0xcc020848b00d2))) (q (q (w 0xdc25c80a9015a 0x1a637b87da806f 0xda06cc3db0a31 0x118428a403781fa) (w 0x85c06a40db89a6 0xcec00f856481ab 0xb7618480a9015a 0x3f404bc0970b0d)) (q (w 0x1eb603186348e57 0x209601b83430c61 0x742060c47b0181 0x85c11841e383c6) (w 0x20ae07e80ac9053 0xcec1da801f028d 0x1f543ed482d8672 0x20be27a84a9094e))))) (q (q (q (q (w 0x18ea412c8250c6a 0xdc318882506b6 0x20c62318498904b 0xdc318834f0c69) (w 0x18cc07e82dd0c76 0x14fc0e04037904a 0x18cc16380369067 0xd243184037904a)) (q (w 0xb7431a80ad0066 0x2a42b280370c6e 0x1b5e36b83d685bb 0x20960e9801d0155) (w 0x1e1c19d85650ea9 0xd2c1b086350c62 0xc241a586348eab 0x1eb23aac755106b))) (q (q (w 0x1eb625384a90696 0x1d5241bc4b503a1 0x123437e47558f5a 0x12362418149045a) (w 0x18f410b879d09aa 0x18e429a85370c7e 0x1236246879c8f5b 0x6e419382510915)) (q (w 0x18c43c381d10aca 0x15961a583610c6a 0x159241cc13b03a9 0x16e22b2c7a1106a) (w 0x7bc36884fd0a7a 0x11a424c453d8702 0x13ec3d147a185c2 0xf5c2bc832b0a4a)))) (q (q (q (w 0x12fc26f853d0c7a 0x20d6234851a8af3 0x13543d0857906f6 0x137c1d5853d0c7a) (w 0x83c10b816f0c7e 0x82411282270426 0x1eb43aa86390aca 0x3cc2fa80ed0c0a)) (q (w 0x374163863b097e 0xb7601b863705ba 0x18cc01b83570c6d 0x18d421c87da8acb) (w 0x13e431983410ee6 0xb7427a84a9094e 0x18ea21cc0370c6e 0xdc31b843906ae))) (q (q (w 0xcea16ec2dd0c66 0xcc12044398ea2 0x17d616b81468af3 0x18163e98211045d) (w 0x18ac2b287bb0c75 0x22c399456585ba 0x13d41b0863a8eab 0xb74315856509ba)) (q (w 0x2aa01bc0370c6e 0x16d424587738066 0x18ac2b2808b0cce 0x1e8601b863105ba) (w 0x2aa0f3c25103cd 0x7243b9848b0026 0x18c43d084b5061a 0x159404584dd006e))))))) (q (q (q (q (q (q (w 0x49a01bc2dd0c56 0x15960e482dd8f32 0x73a3b9c4dd038d 0x139c36847a18802) (w 0x20ee184833a8f5b 0x122a41ec1e7018d 0x1232245c09300fe 0x64c3ff483f842e)) (q (w 0x122609e84890327 0x20fa3ffc4cd0f79 0x132c3de483f89ae 0x2106109816e8f7b) (w 0x894109872d0a35 0x132c3db472d841e 0x210e18483208f6f 0x8b2422c4af0e4d))) (q (q (w 0x12d419c48478342 0xd7c319484983a2 0x174c26884dd0c76 0x93c190484b806e) (w 0x20f641e81c8909b 0x174a3d8c6390f61 0x18ec319803706be 0x1c04318484f8f76)) (q (w 0x214e17d849890a3 0x18c442ac3090f0d 0x18ec1a983670c6a 0x174c399848b0f76) (w 0x213c3d8884b006e 0xe0c0f786da8917 0x18ca36dc4c909fa 0x76c31d82c706ba)))) (q (q (q (w 0xdc2e9848b0c56 0x18ac0ed863b10a2 0xde01b85d30916 0x1fe2245c13703a5) (w 0x12da2e9c22d0f06 0x64192462b87d6 0x10ec0a346338642 0x6d436e444f889e)) (q (w 0x31a3d8c1c3038e 0x104a425c08f04a2 0x1c1432c484f84ce 0x1c161a2834f0cba) (w 0xeee24083bb0a5d 0x214600680070469 0x2f204fc4d3013d 0x49205ec0f301da))) (q (q (w 0x3b4054485782fa 0x216e02280aa90b3 0x202a42ec24f064d 0x14ba42fc26b05f6) (w 0x16621e5c4810796 0xcea11dc23b046e 0x2a22ccc33905ae 0xb5c1e7486181fa)) (q (w 0xaf419348638676 0x1d341924865864a 0x219e000862c8e9b 0xf9a434c44b0c59) (w 0x11ec20a486b85ea 0x21b621984f3094a 0x2172437c03102bd 0x135432f485d89b2))))) (q (q (q (q (w 0xa5a438c3090cbf 0x3f41f1487385d6 0xbc4125828e90eb 0x22c12780c690ef) (w 0x176603c85d890f3 0x1d2e36f874b0015 0x214243dc30d0649 0x11843cf48518016)) (q (w 0x214633588508f3f 0xcc13688770e95 0x21de186885c8e97 0x214243ec3eb07fd) (w 0x14ba43fc3af076a 0xf9a440c2d105a6 0x112c27c488381fa 0x221e1878338910b))) (q (q (w 0xc94444c07b0469 0x222e1c2830b0c66 0x102211dc4c70475 0x224444488d8b1a) (w 0x224602283a0911f 0x1242449c2eb092d 0xa3244ac49905a6 0x9941758441049e)) (q (w 0xcc168828e912f 0xcc1514899867a 0x227604587249137 0x21443eb889b0525) (w 0x1f6a335c66b0ea6 0x227e37b889b808a 0x14cc33787bd0ce5 0xa5c17083d706ae)))) (q (q (q (w 0xc5c2b6857b113e 0x19741bf80e30992 0x1c403b807b0bee 0x6e42ec806f0c82) (w 0x8d433286770c0e 0xddc43f83bf0782 0xc3c19c87870746 0x1dec11b82390cd6)) (q (w 0x6e418880688adb 0x15b40228033046a 0x214443f888680d3 0xd5c32e42f185e2) (w 0xbc433280ab0112 0xf414b8293059e 0x1a62ab866f00d2 0xffc11a811d0fc1))) (q (q (w 0x12c4188827304e2 0x9ce19c833d094e 0x21fc178c3610cc9 0x155c33782730adb) (w 0xce2139c0690cb2 0x9cc428830f0ada 0x155c33780690cb2 0xc841c782f084e7)) (q (w 0xfe2178c30909b2 0xd6c32e456d8962 0x19bc13982f10af7 0x1a603486590aae) (w 0xfe2139c1b903a5 0x129c25883ff10ae 0x19ae17482968c0f 0xd2c1a786650cb2)))))) (q (q (q (q (q (w 0x19841a586648cef 0x168c303477b80d2 0x31c43c830d0112 0xa8a3dec4d9109a) (w 0xf4052803310ee 0xe141c7829710a2 0xa8a1efc7bd07be 0xf401980a900f6)) (q (w 0xd3c32c83df0cee 0x1a433083450cba 0x1ec43b46778ef6 0x21de01980ac8f7b) (w 0x2144044838f0e09 0x1ef443b888b046a 0x196426c83df0cee 0x1dec1a2834f0cba))) (q (q (w 0x19ba034c0690cc2 0x10fc034c0690aae 0xdb416b885087bf 0xbc4190833b0672) (w 0xf7c337857b0612 0xbc4220865885e3 0x110403442f180d2 0x155c1a786588aaf)) (q (w 0xbc433083df0cde 0x764221862c85e3 0x19bc17884db0c82 0xff2034c06907be) (w 0x205432c42f188ca 0x19bc1a083490cba 0x12a444d43df8696 0x1bdc44783270156)))) (q (q (q (w 0x197432c83090f0e 0xf7c330835706c2 0x15ee10b81d48aaf 0x155c316c2c70cdd) (w 0x1c1627a866e8cef 0x1bc43ed477b8aae 0x1dec25384a90dee 0x19dc32e83550cb2)) (q (w 0xf7c33085570cde 0x13e4227806287bf 0xce419d83b50fba 0xf7c33284a70952) (w 0xa2c056455789ea 0xd0c2fb865901ea 0x8e418b837b0706 0x8de37c8673046e))) (q (q (w 0x1074334823b10d1 0x2a407a85f68473 0x15c411b807100ea 0x19cc26082390b12) (w 0x19a41ef86650df2 0x19042ab866100d2 0x13d4267865d09a2 0x114433406989f2)) (q (w 0x202211bc3df0cca 0x222211cc217106e 0xcec25c80a9003e 0xd3c32e86610612) (w 0x2b411b865906b6 0x19bc1ef866501fa 0x13740e4406980d2 0x3f443b42378116))))) (q (q (q (q (w 0x5400c80aa8477 0xaf415b88828517 0x8d4188833910fe 0x10e211ac0690516) (w 0x20ac18bc01d003e 0x218211ac23507bf 0x196432e823b111e 0x8d4330834f068a)) (q (w 0xa1444780aa846b 0x1964184833b0f0e 0xd5c1b086610cba 0x1a411a86650696) (w 0x8ee14f83ce846b 0x18b22abc4a709e9 0x8d43824571846a 0x1334380825c8b13))) (q (q (w 0x1a414585710b12 0x15aa034c2350cde 0x10cc3c042358116 0x15ae02280ac84bb) (w 0x2244055457181fa 0xc4c05c806e8b13 0xc4e23283fa8173 0x17de03c80870941)) (q (w 0xcf419c8277101d 0x46c0d981c48c5b 0x19660cf87028c83 0xa5c16c801f0289) (w 0xc7412f465d851a 0x6c09240198032 0x2c00685448cc3 0x1682334c5e9000e)))) (q (q (q (w 0x7522d0c30d00fe 0xc3c40e40218042 0x13f40f787648ce7 0x12ac10185168cef) (w 0xe3c37d44a5894a 0x1c0e109881a8df7 0x1022382c1ff0c51 0x42408284e904c6)) (q (w 0x1374045858884c7 0xd5c30b86190882 0x1eec31281b106c2 0xc240a780628ecb) (w 0x53e0d881d3046e 0x14923bdc44d0fb5 0x163c2dc84090e7e 0x18843bd83050856))) (q (q (w 0x10740848107020a 0x11e404385888a4b 0x4fc21784a70622 0xd6c30b85250162) (w 0x74c104814f0c32 0x189426f81b10396 0x4308414f8f76 0xd3c30b844d0a4b)) (q (w 0x1d9430e814f0c36 0x189425d853109fa 0xd7c312414f8f76 0x186c141883a8b13) (w 0x186426e862506a6 0x1eec0a785d10b12 0x137404985908507 0xa0c1b386168b23))))))))) (q (q (q (q (q (q (q (q (w 0x1eec312814f0ba2 0xa0e0ee85d0829f 0x424081824707e9 0x53e0a787048e7f) (w 0x19c408981530ba5 0x53c313862303fa 0x7743b285d0829f 0x1eec312814f0c22)) (q (w 0x18740a7852482a7 0x21c2cf414f82a6 0x188c2ad81c282a7 0x44c3fc45258fbe) (w 0x72c3ef86230a4a 0x1e404384788a4b 0x74c09a85250b3f 0x1eec2c445258362))) (q (q (w 0x174403f85898c32 0x16442c445d38a4a 0x74c09a85d308f2 0x149629285d10362) (w 0x72a2c4c2130e81 0x70c089816f041e 0x1c0c29286230ab6 0x4fc2cf45258362)) (q (w 0x17442ad873303a6 0x188430f84db03ba 0x6c431184250852 0x149430887bb0c4a) (w 0x1b4c31045d38fbe 0x16dc082826104d6 0x40c14b8295048a 0x18622dbc4bd0212)))) (q (q (q (w 0xd941ab85d10e22 0x18942db82fd0c3a 0xbf62e9814f0f76 0x189417e80410505) (w 0xbf629286110f76 0x20141848787008d 0x18942e8835f0c32 0x5022dbc5250f76)) (q (w 0x74c23c85d3904e 0x6c42db803d0066 0x1cd22dbc7df0a4a 0x167c04580870fba) (w 0xa0c0a781b10156 0x189430f82fd0b6e 0xa0e29286110f76 0x93c42683d9052d))) (q (q (w 0x187430c83090f56 0x1eec312836506be 0xbf614184db029e 0x1d2c30c83570c39) (w 0x1744055859f0116 0x1eec312862305fa 0x203430c42fd8506 0xc443eb835f050a)) (q (w 0xe402084790ba2 0x136c17e85b7005e 0xbe3dd86250506 0x1bac19c83db0151) (w 0x174430c83090116 0xd841b3835b0c3a 0x1eec312802f0c2e 0xf43358006805f))))) (q (q (q (q (w 0xd44186882508f2 0x20f40f38385071e 0x137404582370f32 0x174430e86190c2e) (w 0xd4c1a58345069e 0x6c4311802f0c36 0x14940a787bb0c4a 0xe618b80ac805f)) (q (w 0x11e2020c4f90c49 0x53e003800b001a 0x1e720f3c30910b9 0x112c279428388f6) (w 0xf6607e823085fb 0x149607e808b0f5d 0x1e3a2cfc30d0b69 0x7c432045b588f6))) (q (q (w 0x15242ad45b789b6 0x17ca2a4c6050fa6 0x1c404281c103de 0x184c2628103020e) (w 0x1bb43124605805e 0x102214c41d0852 0x216a277c41d09de 0x200a335c5550c0a)) (q (w 0x76431288230852 0x217430f866b0c22 0x131408481030c2e 0x18142c1802f0c26) (w 0x187a214c6190aaa 0x13bc27c83f5087e 0xc94122837b0a22 0x42408184cf1046)))) (q (q (q (w 0x160c0178613098a 0x13be2aa86050daa 0x144407e85370c39 0x1364192837b0152) (w 0x19ae0178613098a 0x19ac30f842707e9 0x13140848103048a 0x1b542c1802f0c26)) (q (w 0x1d62081c5550c0a 0x18a407e866b842e 0x1bae29b85310c3a 0x15543028103018d) (w 0x1844375851106f6 0x1864277862503b2 0x10ac18284290daa 0x4240178613098a))) (q (q (w 0x6e423c4103820e 0x17ca083c1d30076 0x181408181ef0f52 0xbc30986190aaa) (w 0x75c17e86108207 0x426267802f0c26 0x424214c1db0c49 0x174401786130c32)) (q (w 0x120444941038206 0x10ae0ed85d08213 0xec277c11502c1 0x4c432c847902de) (w 0x7540dc81b7026a 0x155610b862303a2 0x7640ed86110ba2 0x13f4314802f0c26)))))) (q (q (q (q (q (w 0x186408182c70c4a 0xd3c22686168207 0xbc30981d90c22 0x40c30c82c70c4a) (w 0x18a405186028207 0x28e1048217042a 0x28c1a583d90c39 0x18442e881ab0dd6)) (q (w 0xbc30981d903b6 0x1882051c1030b72 0x205430b82630f8e 0x189426781030b1e) (w 0x1862081c6190146 0x107405186250dda 0x1d3c39f40a38206 0x185c30f862106d2))) (q (q (w 0x414224843f0866 0xd140514103883a 0x184c2628102820b 0x4140204103805e) (w 0x41431280a30206 0x28e2be85948083 0x40e02086f90c4d 0x1caa082c4830291)) (q (w 0x1ec23c42638c46 0x57c437810688f3 0x41e0d58437026e 0x1744131834b0c39) (w 0x189c081862503b6 0x10601786130082 0x18a4274886d0c41 0x104271862509ce)))) (q (q (q (w 0x129c25487da8083 0x104417861a8207 0xec0574263910a 0x53e311814e8b2b) (w 0x124424c82d30219 0x83c0b784690c07 0x522302c6230426 0x181411681d50262)) (q (w 0x18442aa81ab020e 0xbc309862303b2 0x10a2083c2630c4a 0x10a6017861304c6) (w 0x98c31281070855 0x168a083c02f0c26 0x3f419c84b90622 0x145a2aac0410c36))) (q (q (w 0x3cc112839d08ce 0x188c04b81d10e5a 0x129c25a8309061e 0x10430d8339095a) (w 0x7642aa861088cf 0x98c312802f0c26 0x189421584670aab 0x10ae017861304c6)) (q (w 0x184422683610c2d 0x1894017861303b2 0x41e313810704c6 0xe54233c2f51105) (w 0x18741da83af029e 0x10ac21485d1020e 0x41e020861b0c4e 0x10a61c78385029d))))) (q (q (q (q (w 0xf9c1d782f5029d 0x10430d87ef07c6 0x82436d8618829f 0x8c431484290be6) (w 0xedc1da814f0fd6 0x188c2aa80fd0746 0x13b408380410c36 0x6ac0ed85d109e2)) (q (w 0x98c31281d90c22 0x11e2083c02f0c26 0x1e1c0b080ab002e 0x185c184844d008a) (w 0x18741ab83610c32 0x18442e881ab020e 0xbc30981d903b6 0x98c31280410c36))) (q (q (w 0x10603485d6805f 0x1c9200cc2bd0031 0x22c2fb4069899e 0x53e26e889c820f) (w 0x1c5a131c41f0da5 0x13644264429883e 0x11e6269879e8857 0x1e6a276c4db0c81)) (q (w 0x131433b44f189ba 0x168e04585a48aab 0x1efa157c2b1055d 0x14cc29e42b189ae) (w 0x264002809c8a7b 0x27618684f08133 0x1222278c5330aa9 0x131429e4489843e)))) (q (q (q (w 0x155608986708a7b 0xfa408784c707e9 0x174600687c28b4b 0x9022ebc44b0f01) (w 0x12d400983a10062 0x138c27486ba8743 0x17ce17d83e089d3 0xcec19c82d70e79)) (q (w 0x24001809a8bef 0x184604987fa8c0b 0x8da309c0790151 0xb7604584dd05ba) (w 0x2ba2c8c1b10b21 0xe7c194461781fa 0xca614e82a9047a 0xe8604584dd0742))) (q (q (w 0x2aa099c13302b1 0xe8230cc08b0062 0x7f42c8815f10de 0x2ba1d0c11b03f6) (w 0x27230dc22902a2 0x46c0af83a1008a 0x5ba1d0c08b0c36 0xaac01886590266)) (q (w 0x12d40da874d0652 0x7e40fe81f103f6 0x22c26e81c30392 0x90419441338b22) (w 0x4cc0a680aa8653 0xc43af414d8116 0x2194193823d04b6 0x13740e384b5036a))))))) (q (q (q (q (q (q (w 0x4cc08d85910116 0xd8433e461b829a 0xca43af809c8c3b 0x7ec1d081550c32) (w 0x46c0a6861b03fa 0x22c26e85910266 0x170c07485f08267 0x38c07285c0829b)) (q (w 0xd2c30e40e5829a 0x556254848a829b 0x2c003800d001d 0x7c19e400f8b92) (w 0xe862b580368653 0xbc3e245918002 0x12e017804a8b83 0x162210c02f0841))) (q (q (w 0xbc29d4059805e 0xbe017854e8a77 0x12722a7c36d0799 0x4d40af449b8936) (w 0x112c01b449d8062 0x1dc04087388b87 0x17c620081d28b93 0x218a30cc36d079d)) (q (w 0x5cc249461b8716 0x2c2a3461f82fa 0x1886355800d000e 0x1e741b682db0cd1) (w 0x1bf437482c10f22 0x17a43e681fd09ae 0xc4419c4205840a 0x146c280839c8c47)))) (q (q (q (w 0x4143ce46258a2e 0x57c01f8544820b 0x56a09cc43d0272 0xda313c15f0026) (w 0xd9c3ec406780ce 0x158c09885aa8c53 0xd6c34545ab83aa 0x31a2bfc57f0cfa)) (q (w 0x18e2320c2510112 0x1b04338c1d90356 0x18e2369c7d50cef 0x2c433c46eb83b2) (w 0xa8422a83450ef2 0x129c22b82ab054e 0xbec24740b18952 0x87233cc45308aa))) (q (q (w 0x1d542f4421d803e 0x18e426e86c103ba 0x88c36986510356 0x1f7420d47038faa) (w 0x1c1622b8455027e 0x12dc036c06d08ed 0x115c22c8797038e 0xd6c05886828e23)) (q (w 0x1b0411187050e22 0x1a3c36986510faa 0x1b4c3ca40b18e06 0xcd43bb40b18162) (w 0x1b4e1a2868e866b 0x1c0e11380a90116 0x1de4309803908ed 0xcd43dd86c10e06))))) (q (q (q (q (w 0x89c15582a70542 0x19c432843358446 0x55c0a04335866a 0x12a405681d3003a) (w 0xcd436084f909ea 0x2c6058822702da 0x145a0abc1d90d81 0x6b43c643358996)) (q (w 0x114c15382a108aa 0x1c0e0ee86388ce3 0xa9c15580b10cd2 0xfe2382c1ab0542) (w 0x115c229824f09b2 0x114c22c83348e23 0xab40eb8650866b 0x6ac31c83ef02d2))) (q (q (w 0xa9c15580b10cd2 0x88c38286c10542 0x2c43ff86b28163 0x19c2058c7050d82) (w 0xd5c34741698002 0x19e438886210447 0xaac153863902d2 0x5a63ff86c10542)) (q (w 0xa8415383610c41 0x1a0c00086c10556 0x1ffc31c81690882 0x1ec05441698d66) (w 0x20dc05981d4855b 0xa9c150877902da 0x2ce20180b10556 0x19420b6c0b10395)))) (q (q (q (w 0x19e60b686718dd6 0x152a375c0890c2d 0xda400785970052 0xa840ce87ed035a) (w 0x5a421182ab054e 0x4b427980b30c72 0x1b040e884a903aa 0x194408780b10cf2)) (q (w 0x3e0b4863902da 0x115c22c8309096d 0x4ca014c4dd0362 0x6ac00740b18a4a) (w 0x3c21986b8801f 0x5a629d82808167 0x114c22c84cb0a29 0xa060dc8476833b))) (q (q (w 0xda61fd866107f1 0x3c35c84150ced 0x55a007c45508ae 0x6ac00786390166) (w 0x3c0b68650801f 0x2ce0008036801f 0x2aa0abc07b047d 0x6c416e416d80f6)) (q (w 0x10563a8833885bb 0x1b0a22bc0450dc5 0x91c2d2419d833a 0xdec1be819c848f) (w 0x13ce011833a833b 0x51a292c1470675 0x13f4287453b8046 0x114c22a84908a1f)))))) (q (q (q (q (q (w 0x1986219854b801e 0x145410182c70739 0x116436184cb066a 0x2cc22982ab0542) (w 0x20a2155c54b0896 0x115424a830301f2 0x112c05982a708a6 0x3c2a584490542)) (q (w 0x91c3b18510866b 0x13443478651033a 0x1ae420e84f5058e 0x130431c87ed0cc2) (w 0x8cc0f5843f0d66 0x115424a830301f2 0x112415082a708a6 0x1b1429984fd001e))) (q (q (w 0x112c05986ab066a 0x17a20cec2ab0a96 0x2cc355819d06c6 0x6762a587ed0896) (w 0x2b2123c0850151 0xd9c341402b8056 0x1c0a150c19d0d82 0x114c22a8491089a)) (q (w 0xa840ce86c1001e 0x11d4290400f8bd2 0x1c92153c3a90543 0x85411842ab89aa) (w 0xc5c036882c866b 0x3c05684b90152 0x5600a80c680db 0xff21d4c08f0f49)))) (q (q (q (w 0x1b4a144c289050a 0x2b4018847700f6 0x3f405980a90972 0x1076007819d0d82) (w 0x1b418b82810915 0x1a7c2c884b9015a 0x3c05980fd083a 0x1142ba406d8d56)) (q (w 0x6741a586c08503 0x624203441d80da 0x2240554187830e 0x1e1c044847688a7) (w 0x11418480ab02da 0xd841ab86830d1e 0x1b04014822288ab 0x107434f806d033a))) (q (q (w 0xa60ce86c10ce2 0x1b40ce84550d81 0xa420e869f001e 0xa60798246801f) (w 0x17ba036c1dd006d 0x6762ea85ed040a 0x742102c13f082d 0x2102111c4fb0e5e)) (q (w 0x107600781d1041e 0x161a20cc4350831 0x8541174455801e 0x25e0078096845f) (w 0x3c108445981fa 0x118422083fc8423 0x1ac40ff864a88eb 0x1306007883e88ef))))) (q (q (q (q (w 0x14b2265c2170b59 0xb642474521842e 0x152e21683f8891f 0x152a236c46d0249) (w 0x3c0b7454b87d6 0xeb600783ac82df 0x156a2acc00f0ab1 0x3c0f9455b801e)) (q (w 0x161e00787ea83e7 0x103a2f4c00f0ff9 0x3c0a4440f801e 0x14e600785388293) (w 0x158a02bc00f00ad 0x3c0034563801e 0x2e007800a800f 0xac2006c00f0019))) (q (q (w 0x3c3c842b1801e 0x1236007848c8c73 0x1522328c00f0cc5 0x3c0604549801e) (w 0x35600780d48183 0x1d4a330c00f0efd 0x3c32c4663801e 0x174600785d08cb3)) (q (w 0x4122dac00f0b69 0x3c2d54105801e 0x16ae3cc841c801f 0x173a338c1ff0d61) (w 0x169e2d385e101e2 0x142233bc0070a99 0x6ac19a4679801a 0x76c2f7468381e2)))) (q (q (q (w 0x7ca34fc6570d1f 0x11343f146ab833e 0x2c33b46b3808a 0x45c1894677801a) (w 0x45c17843138886 0x7d432c42f18886 0x1b0607680968d73 0x7d40a4865901ad)) (q (w 0xfa41f940d78e0e 0x10c6218887c8d87 0x19e6003800b0cf1 0x3a362c44d10a5) (w 0x76c2f046d38422 0x1ae635c83348dc7 0x85c0e884a90919 0x8b40d1800e8e07))) (q (q (w 0x8040074705842e 0x1982007c2170e0a 0x113424b471181e6 0x6e4245471785f6) (w 0x1cae107816e8e4b 0x6ac396c22d0f06 0x1bd22aac55503fa 0x1cbe24584b3086e)) (q (w 0x10f424584b30de9 0x1cf625981ce8deb 0x6ac226865d0e2d 0x3c435c87068e7f) (w 0x111c32c816081e3 0x1caa2dbc11b0b6e 0x76c2a246b98426 0x198607b86608e57)))))))) (q (q (q (q (q (q (q (w 0x4b409b84290bc9 0x104620886f48853 0x161a37ac2eb0219 0x16aa2c3c7070d56) (w 0x3dc2c345ab8362 0x156c35c87408b0f 0x8740af46ab83f2 0x10ee21d84f68e97)) (q (w 0x1a1217ec4d105f9 0x121424a445788ae 0xc06180816e89a3 0x97c16b829f07a1) (w 0x1acc14082fb07c2 0xcce13083328503 0x1acc140839504bd 0x13b439b83008503))) (q (q (w 0x5740b0818b0a72 0xc0608d8045088e 0x5ba1cac0310a81 0x71c0e181b30226) (w 0xf8638085da8367 0xff202ac05500ad 0xe7202bc4630496 0x19643a543fd86da)) (q (w 0x1cbc0db840105b2 0x512276c1370916 0x14e61498297059e 0x1e82397c7dd047d) (w 0x6fc1f94737826e 0x87616c821c837f 0x126219ac0ed0669 0xbb4086474b85e6)))) (q (q (q (w 0x13b621b84ec8e9f 0xf8c1de83870ac1 0x1a123a8c6850fd2 0x15823a9c6ad0fd2) (w 0x5ba1d9c3bd0766 0x1d5628d83bd88d2 0x1ab42f580ef0ea1 0x1d443a983b28ea3)) (q (w 0x1ab42f580ef0d0a 0x6960d286d281df 0xece0d584690e59 0x16b2244c4890291) (w 0x13fe27f852b05b6 0x12322d6c1d7006d 0x11a4108448d842e 0x1d4e28085188ea3))) (q (q (w 0x1bf23afc1430b59 0x125a141c2830ea2 0x1ae42ac476388fa 0xfe423683fe8ab3) (w 0x1143ab446d89a6 0x1d9601987388eaf 0x48e129812307fd 0x12623bbc7250271)) (q (w 0x194412585d105d6 0xfee1fd83f90a02 0xfea3bdc1d9006d 0x134c04f84790956) (w 0x474218409f88c2 0x134025425384a6 0x2cc356404b818a 0xfee10a860e809b))))) (q (q (q (q (w 0x27a218c6b9039d 0x2c24f409f8882 0x19423bfc00d000e 0x85c082447988f2) (w 0x1d8e1758762820b 0x12ac281859b0ea9 0x10d434247558a32 0xf43b244338866)) (q (w 0x1e0623e884e8ecb 0x1b0a0c5c18b0921 0x6540c546c38846 0x145425583688317) (w 0x15e2208056832b 0x48a1b4c4230b49 0x10d43c0412389b6 0xa9e27282a68a2b))) (q (q (w 0x162111c4af0445 0x140c1de405981c2 0x125a1dec5190a36 0x154a2d2c2eb090a) (w 0xcc42044553911a 0x1e0600085e08813 0xd0c3c6c7010cfd 0x1e3e2eb80b30682)) (q (w 0xa3a0d2c2fb0349 0x1323c8c0af0032 0xa02026c78f0682 0xcb407786b30516) (w 0x1341a086ad062a 0xd1c2f583430d0a 0x132077c3ef0f1e 0x17ac1a186850ad6)))) (q (q (q (w 0x10422b5c78f068e 0x123c0a2425384a6 0x111c2ba82fb08c2 0x3d442d860504a6) (w 0x3bc35a84d30ad6 0xd043568315065a 0xd0c342804d008a 0x3be3c783470bd6)) (q (w 0xc0422b81530501 0x17ac18a832d01de 0x1a141a086ad068e 0x3be026878f0686) (w 0x1a14026844d0349 0xd04356834301de 0xd0c33f404d8f1e 0x7dc06540ef8682))) (q (q (w 0x11bc003415389ae 0x7de25981d0834b 0x8fa026c3450099 0x107c35e425384de) (w 0x107c2f242818d6e 0x1c12143018bc6 0x13fa22bc00b001a 0x11fc24b446f842e)) (q (w 0x134e00b80c6891f 0x123a27fc2590646 0x10d43aa81490452 0x123e1c882fb0e12) (w 0x1d5212ec25d00cd 0x10bc17b456b886a 0x5f4095442f87d6 0x15822bac15b0c4e)))))) (q (q (q (q (q (w 0x5ba313c38b0732 0x197c2b0418d831a 0x126232fc4ad0a02 0x1ab2359c1ab0766) (w 0x134389843b069a 0x1d5424784ec8eab 0x1c4c196843b0d22 0xc8a21dc25d009a)) (q (w 0x96a191c3eb023a 0xd4c21d448f856e 0x196409c84ec8877 0x7540e9820f0372) (w 0x97421d8137065a 0x97603e87388273 0x4ba141c4890505 0x3411e412f86a6))) (q (q (w 0x95612c82550016 0xf3221dc1db0d59 0x19da244c29b053e 0x92276c38b0732) (w 0x9d613a841b05be 0xb7e03d80890a8d 0x117423e87850ab1 0x13542b5838b0c4e)) (q (w 0x4f4010819a8ad7 0x8a40a4876308fe 0x17ac07c856b044a 0x1f1c3428433012e) (w 0xd241a5834d09aa 0x11fe24686c88043 0x1694313456b89aa 0x145c280845c8b4b)))) (q (q (q (w 0x4c40a483b30d66 0x11340d5804502be 0x18ee2f584d50c76 0x118404f82010329) (w 0x19440a484d50b4a 0x656220809f03ea 0x1f842d2c07b0649 0x89441c47558e72)) (q (w 0x12bc20e47858292 0x1e1428d851908d2 0x25c26a86410eaa 0x144c11484d08eab) (w 0x11a435c45138292 0x7523c7c22d0932 0x7a405e80090282 0x19441138503036e))) (q (q (w 0x16205ec0970342 0x1b0c20282b50662 0x1842c1808306d2 0x149c2df85b90b76) (w 0x145c24a84fb08e6 0x82435c817108d2 0x117428980bd045a 0x183c3aa838b0c4e)) (q (w 0x3e407685ff0b96 0xfa4087809701e6 0x65435a84c70846 0x13542b5863b0286) (w 0x17ac0de804107aa 0xd2434286bf069a 0x84274834b0d76 0x16626a84f48043))))) (q (q (q (q (w 0x59409340218042 0x12bc25a82b10cce 0x27c0e181c702a6 0x18626a813303fa) (w 0x93c220856d10b9 0x18205ec4d508c2 0x17ac32986850e1e 0xd2c1a683d3009a)) (q (w 0x8616380210692 0x13541c5830b0641 0x1bf43a8822c80c3 0x6563a0814882a7) (w 0x19a0e3c2010d72 0x44c0e241e9837a 0x1ab40ec86368563 0x1dec32b42b58c96))) (q (q (w 0xf561a7867e8663 0xad605980210569 0x1342202c2db0929 0x7d60fa81490ca2) (w 0xad40ee82350bc1 0x2cc01086370d5a 0xef60a483bc856b 0x13ee26a84d18b12)) (q (w 0x1c6c0cd82d50a25 0x6ac06b81310d72 0xe2c310848502ca 0x9ec24b419b8732) (w 0x1141758763052a 0x54c1a7867f089a 0x188426a819b0292 0x54e0d583990716)))) (q (q (q (w 0x1b8a0cdc21b0795 0x1554010864b02a6 0x8435682b509f6 0xb5617582948043) (w 0xe4626a839109a1 0x8602c82b50042 0x8433d83490d19 0xad60598059809a)) (q (w 0x17740ed85550c8d 0xad4026802108b2 0x16402680210d22 0x1642eb82b480b3) (w 0x14d4381869480b3 0xad602680210d1a 0x16415a87b70d21 0x2cc15ac021009a))) (q (q (w 0x13460ed85dc8797 0x134432381fd0f1d 0x15c40d5844d05f6 0x8402c82b50796) (w 0x76c32342b5809a 0xad437886908a07 0xf2c02c8021009a 0x1661a583d48043)) (q (w 0x192a15ac0f9012d 0x8d63bd85e1046a 0x8d21e5c4350ec5 0x16aa11ac34b06a6) (w 0x1ec2a043d58116 0x149e04485408a27 0xa46223824f0521 0x1ef412782530525))))))) (q (q (q (q (q (q (w 0x1692129c323008a 0xadc1fc4323861a 0x2cc11a42b78576 0x15ae0448606846b) (w 0x15b614b801f0519 0x13ea2d2c7150bdd 0xd2c2f0834b02a6 0xe4411a4153846a)) (q (w 0x192a0a9c15309f7 0x54c11a855503b6 0x15120a9c4fb0696 0x1ec1ca42358126) (w 0x13ee25c80ad072b 0x16e617582f3000d 0x1a122dfc1370f81 0x5ba31dc6ad0692))) (q (q (w 0x141c2cd841307da 0x30429584ab0a0a 0x13d21f6c21708f6 0x14ec0ea459b8952) (w 0x114e01e84528de3 0xb5c2068449028d 0x13dc19c833b09e6 0x10360e884a9096a)) (q (w 0xcec27982d7089d 0x13e425380630672 0x1cc420681cd09ea 0x1126188882c881b) (w 0x2ca227c8850165 0x11f418c46fd889a 0x11f6405823c8633 0xa6c179810d0c3d)))) (q (q (q (w 0x15ac190471582ca 0xd6c2ed456b818e 0xecc059473186be 0x113c35047418a36) (w 0x65611281948ea3 0x1922100c2011069 0x1a823aac647009a 0x1d023b1c5df03b6)) (q (w 0xe1e0598195070e 0x25a3a0c3b10a41 0xe440594387870e 0x1e3e13283368723) (w 0x155437c85030d21 0xe4605983910bba 0x744037820f017d 0x146a281c1b90622))) (q (q (w 0xcec1ed823f034a 0xce20d2c6df0672 0x69419d853b076a 0x145a0d2c0d7070e) (w 0x69425684a70766 0x74420e81d3044a 0x140c06b85690916 0x3c61c3858701e2)) (q (w 0x12d40ca80d90671 0x35c07884af0952 0xc542c385550132 0xb6424a40998722) (w 0x3c63b1864881b3 0xe4402685d70aaa 0x1e3a04cc0b30132 0x202c1204195876a))))) (q (q (q (q (w 0x9940ca86ff0c46 0x1daa0cac3b505d2 0x116404c41a5876a 0xba617a86768133) (w 0xe1e14a844104bd 0xe4601085330d8d 0xcf419d8373079d 0x121c13884128767)) (q (w 0x63e1b2818e87b7 0x95422cc38f0641 0x12a425a8864890f 0xc440dc806e8a07) (w 0x15560db86508a77 0x1f922ebc1d10462 0x188e44284f50952 0x1a341a487010cf5))) (q (q (w 0x188e3dd87d50c46 0x2214311882f0d15 0x1d8e08a81588c47 0x1ca424e822710ed) (w 0x111c12782530a72 0xac435c4253808a 0x12760e581b10d56 0x11f20d9c55b0365)) (q (w 0x9ac413828d09e6 0x19240a9875488fb 0xffc42b87888eab 0x96a1ffc43f099a) (w 0x17d419d443f84aa 0xba266c3090f56 0xedc1f2402f859a 0xebc1c283e2859b)))) (q (q (q (w 0x17d626e832087c7 0xe4e26783930641 0xc9a3b5c3af0671 0x22c3b947898112) (w 0xc401d85428ee7 0x1e5616386948f1f 0x180a138c2710631 0x5ce0b2817302fa)) (q (w 0xc6634a82c70d91 0x181a269c01b09a5 0x221a301c85d049e 0x16e414b43c18782) (w 0x2b41ca80a88f33 0x7040f78600872b 0x208a300c071010a 0x5c411479b8612))) (q (q (w 0x5ba3cec3090036 0x8823cfc41d036e 0xed41d7825508b2 0x1502110c4d90612) (w 0x1a5418487bd0f0e 0x195c08d863e88b3 0x11642f781db03ba 0x1a5418c81e7002e)) (q (w 0x8841b086b083cf 0x1a2418c86950f56 0xd8434441e783ce 0xdb416b82548443) (w 0xb5e184862d0676 0x11661cd838d000d 0x134c1c78385000d 0x77416e85ee8c5b)))))) (q (q (q (q (q (w 0xc640f3863f0252 0x1fdc2f742dd8d2a 0xb7400d833103ba 0xb7634a83190c7e) (w 0x1daa198c6df0ba1 0x3d434746df8612 0x150403780bf019a 0x76c05585ee819b)) (q (w 0x5e40bd80cd003e 0x195c09583b902ce 0x137418d833b0672 0x1b7c184801b0952) (w 0x2194198850c819b 0x6c18486df019a 0x3d6132833a819b 0xce20bdc06f0a81))) (q (q (w 0xddc0bd433186da 0x12a419d833904da 0x3d42e88331064a 0x88400d83090492) (w 0x1a7a066c0cd0d62 0x9dc2a0861100f6 0x33400d83090676 0x6bc30086ca81eb)) (q (w 0x5f40bc85690a36 0x53c03d812b0a82 0x12f408585ef0b4a 0x33418e801b0d6e) (w 0x1a5418c81e705ba 0x76c24e86568037 0xfd42c5853f0036 0x3d435e828107d2)))) (q (q (q (w 0x91435b84bd0216 0x79c16e80cd063e 0x203200dc6950632 0xe3c43540cd89ba) (w 0x18b407e839481eb 0x79e27d80a882f7 0x134c06387870a25 0xf3c1b0836d0d12)) (q (w 0x5ec35881e701da 0x5ee18487ab0b32 0x195c110c4dd0939 0x6c0bd85ef03b6) (w 0x6e18c869505ba 0x73c2bb81350a81 0x1ae40d884dd0d56 0x18fc32b81130232))) (q (q (w 0xc6434a81dd03b6 0x33618680cc82f7 0x79a140c34b0d61 0xc6434a828101fa) (w 0x5ec2f7801b0d4a 0xc641a586a482f7 0x194200dc6b10036 0x2cc00d40cb8196)) (q (w 0xebc443401b82f6 0x79e0d5815a82f7 0xd5c34487010d91 0x9443c4428186aa) (w 0x40c0dc854105bb 0xc243c386f70fb6 0x216c0b685268633 0xc243c38319008a))))) (q (q (q (q (w 0xd2c2f786890d4a 0x1e54364836506c2 0xc92140c2810d2a 0x1fc1924319871a) (w 0x8fa18ec4dd061a 0x1d2a198c01700d6 0xa941cf439588d6 0x99400343f58536)) (q (w 0x99c16a449d8cc6 0x65e0cb816e85ab 0x195225ec0030129 0xbb417444fb8df2) (w 0x125c0c0819685d3 0x2b20cbc1e10932 0x175432280450e86 0xbb61e98353069e))) (q (q (w 0x192c13f84cf0ed9 0x144e32984f5089e 0x194c28987010c89 0x146e2aa822c8a27) (w 0xb32293c2151091 0x20c22aac64b0e86 0x52423c458b85e6 0x6ec03744798342)) (q (w 0x136424386768377 0xce41ba84b6890f 0xb5c19345a580d6 0x136418485a5064a) (w 0x118c2a542d787d6 0xb5a2d2c2550a97 0x136412d42d7800a 0xb3c36c851c8ba3)))) (w 0xf42bc42d385a6 0xc241ab86468a3b 0xaac03d854c8af3 0x2ab8c82)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1843241),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,17114833065),(10,990909025943101573),(12,125359158239381),(13,139649050722388),(16,16979599447),(19,9002970490149545255045),(20,14295474329),(21,87971199066247),(23,2150170653798176453410861072367660),(27,1376296),(28,118208238657671),(32,548888),(37,3166850113202627106908418604445470220431294481),(38,16979255381),(39,37388695770647815472533588209663262852),(40,139654620700759),(42,140202632118431),(43,125907840344228),(44,123158725075031),(48,139102919499972),(49,1049456924771631272),(51,136351522816152),(52,1121517267924459668),(54,11275280409),(65,3449191),(70,136349642825769),(75,2072736),(76,2072801),(78,1026937826452086931),(79,139103590490300),(81,2941281),(88,959377233696596121),(89,1843368),(92,986386185466314899),(93,837758051981418645),(94,1139536614101950612),(96,17114652849),(99,120960574849172),(101,9003038032051542827176),(102,117111143178387),(104,1144052860663316666),(106,17114833056),(107,16979927200),(108,1062963875161890992),(109,139105000005852),(111,103915996954748),(114,711654512695975969),(119,123158724796501),(120,1117010367412895830),(122,123709353992352),(125,11946500231),(129,134705611202728),(130,17114833085),(131,815235655193903188),(132,1148545462221480112),(134,1144045712428351662),(144,1117002668952191061),(145,8560320698774204096645),(151,136352864329753),(153,1008923426667438233),(156,1139537711398584407),(162,1035945575865442438),(163,1035941177416278150),(164,16980091054),(165,1135011022027219100),(166,117661166936161),(167,990910129817165977),(169,139102516093015),(170,16443564201),(171,7859209275848755560580),(177,1099004215777730733),(180,33551602663459632861003820),(182,117108257218696),(183,12483674284),(185,1144041864137384101),(189,15101288663),(195,108203214755541699262930991),(197,129757942767783),(198,105015844151468),(199,136353669718041),(201,140203706007718),(202,1044958823038181577),(203,1044949475578585264),(205,17114456223),(206,684616420914790424),(210,1013428127551529120),(211,15503605895),(217,1098977826559041684),(221,945858736420978835),(223,881448370804924729788666912789),(225,103366241058964),(227,16980091049),(229,1556661),(239,15436906723),(241,12752232635),(243,127554691580068),(244,136350717378613),(249,12685000861),(250,1139540462057152701),(251,1859774),(255,2089141),(256,16980345005),(258,1044962122311188615),(264,17114325164),(270,1076477972109123721),(272,14295670953),(273,14094442946197835399262),(279,12617777311),(282,64381978300462753186365464),(283,959366238378950809),(284,17114603735),(285,9371954918370355814558),(286,108311694327940),(287,109411205955716),(288,116008275722372),(289,124804368744580),(291,117108727062681),(294,8560226111637156855941),(297,8449572673190710550681),(298,1031444175731146949),(301,1026932878649892996),(302,74961259836229473207877752),(303,1026937276964839556),(305,13208413748962578186278),(312,1044962122512654543),(313,1360019),(314,8523413689380193239175),(316,1135037413527748780),(317,1144045712428294318),(318,136901345706132),(320,17046683745),(321,140204713083111),(324,8707894637619850805385),(325,13221699717),(328,69218862422772157221511304),(332,262470492148165809933201719312),(334,112709740839044),(336,945824880326280696911385837647),(337,113809252466820),(339,115457138711704185628008527),(340,120406322233476),(341,5131994388328780207163820016189492),(342,117108727029907),(343,316950433490394291414177030221),(344,9002857884217955950761),(346,16979796113),(347,9003056068993060839629),(355,2040021),(356,108203214755541699263078479),(358,1148541614467711136),(361,1148539965200277711),(362,1044962121036144776),(363,8523427206779434082451),(366,9002970490153102155909),(367,8265100695865148883040),(371,17114579125),(372,1013429776953016372),(374,8301845574019078348852),(376,125907236135081),(379,8560320698775009566884),(382,16711590057),(384,8486529178192438960152),(393,1099004218327802025),(395,14429528199),(396,9002997513400737833108),(398,120960574726291),(401,1098999269652897939),(404,122060220211335),(405,3383679),(408,896314743211597958),(409,103370499912668569754288150),(410,11812462745),(424,959382182505652377),(436,13134545706772720951337),(437,129661795582611912733114394),(444,9224371956933029240979),(451,524949448326798111737784631428),(452,1013430327111319709),(456,9150166094738910617687),(457,9187491975735597891741),(458,1044947826982125741),(464,110511657263144),(468,1031445275242373253),(470,1013424278723928224),(473,9371954913972309246110),(477,140202833731774),(478,139104597278894),(480,14698602655),(483,968389382498754719),(485,127007486189744),(490,134154714259609),(492,123707810250905),(493,9408884439714182652111),(495,123709487784071),(496,136899398795288),(497,1013430327111753888),(502,17114661095),(504,1040449725382860936),(506,1135030266232430748),(509,136352260620318),(510,8265145769249046364316),(511,75264081897717705106325636),(512,1071984270166614182),(514,1062972121566273712),(516,886400735277397600363541217303),(517,1062976519612530855),(518,2040023),(519,105015844151461),(520,127007083274372),(522,14899929254),(524,1148544912062988454),(526,1458348),(528,314470321470415540720478142508),(532,886416151406108129200591118360),(533,1031445275242807497),(535,1040457422299799716),(536,11946786982),(537,128108607766600),(540,14430027942),(541,1117015859333079065),(543,65894316409826377138217092),(546,136905574097097),(548,8486515702033475068041),(551,2040033),(553,117111478493317),(554,1540256),(555,124809201172684),(556,995412629462950021),(558,1117012568382709880),(563,123709823754393),(566,626467786025566774630070681732),(567,17114833103),(568,3547421),(570,1139536613296603300),(571,123153758814260),(572,16980418737),(574,70126220901799928511668391),(575,1139547061542174840),(579,567044548113797287115417354292),(580,1008928926440464542),(581,15503605929),(582,17114833140),(583,1026935627428962436),(589,14093889002891697963059),(590,981902929958609095),(591,900800198816596040),(592,954843394345042004),(594,139104060465309),(604,10738671749),(606,6641530511650192507015),(608,17114833077),(613,17114833118),(614,1035946126091026566),(616,954846692007116853),(617,120960574595205),(628,136354877857879),(630,9335047913926496256052),(631,8560081978854747472005),(632,14020097521897922011165),(633,118211594215559),(637,136901278269492),(639,8560320698775479427205),(641,117111747141780),(644,1134987379439861884),(646,73752887671172173986431108),(647,114852675801898521180602428),(649,12080578612),(650,127008761307337),(653,12752224435),(654,950370032562618505),(656,17114808542),(658,8486470663288825380998),(659,14899929247),(668,70126184003803232857030790),(669,118207835963539),(670,314474553264218049226603929629),(671,3547445),(672,1143994578694602878),(673,963850593599782998),(674,684627416702812184),(675,1008886589873487968),(676,17114243232),(677,1099005318041018564),(678,810728206269186100),(679,8265145769249180598430),(680,1117009263874203673),(681,93393873465262491872837670),(682,77076954037231993802719284),(683,2040019),(684,1892524),(685,12685058222),(686,1031441426616492168),(687,1031448024021803144),(688,1117012568181407864),(689,17114218668),(690,73752887527039391577047172),(691,274854729019115366590001463342),(692,11946762375),(693,4949482416688356699595119812477081),(694,1044949476249731207),(695,940873120095352198416231268381),(696,123708548391065),(697,3383639),(698,71637415128336662732808358),(699,1098995419684708499),(700,7933050310180649836596),(701,2089126),(702,3514721),(703,117661972889721),(705,3416421),(706,3449189),(707,15100879005),(708,1433769),(709,1044961021390299312),(710,3383655),(712,123708548317337),(713,3481959),(714,761196308224704645),(716,14430126287),(717,2039987),(718,127006345150639),(719,959377233696587923),(720,117110136324243),(721,8117526758668903694468),(722,73752998423698609201070285),(723,88517128732696),(725,16376045716),(726,11274723353),(730,77078319204407881946759340),(731,1031434827734524040),(732,119860794826885),(735,127006345175209),(736,2150128559605231334346751075393563),(737,16712015912),(738,16846086342),(740,9150292209824074612856),(744,9039863975001919627396),(745,64987179179122654727790726),(747,1556640),(748,968373436022988947),(756,1482912),(760,130857454854310),(761,123709958095049),(762,990909030104334517),(763,9371954913972577353883),(769,574473397090807682966138028164),(770,954862087519248519),(771,70126147096801536703266948),(774,1148505326489903246),(777,99516540985491),(778,1458335),(779,123705326993544),(780,9371954918371362455710),(781,5152358504695476831791538471846046),(782,963880279541030998),(783,1071984268623061157),(784,1008926177124515936),(785,136903425990740),(786,626471413061271037147977580700),(787,9335169515514951745656),(788,136353669521433),(789,9224471042172816867506),(791,1482911),(793,1098999269653364869),(796,17114579116),(797,1117015866312949847),(800,990909029500002437),(801,7674777890300112208007),(808,1523889),(812,12483698857),(813,1148536116574019785),(814,72241878047169870420320452),(815,76473819473160116897390712),(816,1843357),(819,959382182841196677),(820,981897982155882520),(821,17114144928),(822,1148545463832150192),(824,123157450047584),(825,140202431144134),(826,17114300592),(827,981897982156111924),(828,1135026966690889852),(833,15100879007),(853,12685058217),(857,1139538263033741481),(860,1564844),(864,16979845273),(865,107598678076772488547999780),(866,1062973220607885481),(870,116561655308385),(871,123159665344633),(872,115457138711705835902058558),(873,17114169513),(874,3416445),(875,115154907121677145612091424),(877,2596462903820678018798728084103197),(878,108312969494662),(879,123709756727509),(880,127008023158985),(881,1008889887535661109),(882,10671562888),(883,108203214782563847118823494),(884,140204712886453),(885,1013427024415490181),(886,16712007893),(887,140204511649982),(888,1035941177416278206),(889,73753182891143743537709225),(890,9372022476213258363054),(891,127008023134409),(892,2072825),(893,9003024534998502449353),(894,15638208713),(895,122060220735623),(896,2040009),(897,2089213),(898,17114300585),(899,12617851040),(900,123709823721632),(901,7379386762146062336052),(902,136905573867689),(903,9150274193224595308596),(904,1286297),(905,139104663568468),(906,76775349870719781553152165),(907,1071980419862626473),(908,76170185763930494244798588),(909,12752224425),(910,968384434159108228),(911,1458239),(912,139104999932085),(913,140199545004185),(914,15503532179),(915,2089138),(916,12752068743),(917,5608467797629438206005),(918,12617908396),(919,109413353537668),(920,109961364316245),(921,134153036538004),(922,70126110207819738898301060),(923,1071984270166704297),(924,1116972980930379896),(925,959379434061930643),(926,15235268774),(927,69521536626559029800894633),(928,140204511600859),(929,810736453881167924),(930,954851641957023828),(931,963858841211764822),(932,127554691563656),(934,623995532539951397781544075412),(935,9372022476214332170414),(936,123709420404822),(937,1139544860909068476),(938,1139528365549494324),(939,8560194573243746951321),(940,12752068768),(941,99516339658888),(942,127554691580040),(943,3557105689),(944,139100033360025),(945,6494033129601170997381),(946,9150490368207477612664),(947,959379434061930644),(948,110511657263249),(951,954846690396413976),(952,954873082366664728),(953,959370086871089305),(954,10268770325),(955,69822882466588920370102296),(956,981902380337037398),(957,11275280437),(958,1044952225297277064),(959,981897982156275784),(960,83569326497816),(961,12617908399),(962,139100905808007),(963,118211594494087),(965,12617900199),(966,136904230830152),(967,7895967656007152246870),(968,564567458740417980666567925896),(969,134153036538020),(971,1098981675319574661),(972,8560271145434071761029),(973,1121514519011033236),(974,1121514519010779269),(975,1425580),(977,1139548161054310573),(979,1126034062429560979),(981,14899929301),(982,115457138711705834291388478),(984,9002898420463094104198),(985,1098996520874180756),(986,130857454641328),(988,1482918),(989,2039989),(990,1031441426146336915),(996,16443228326),(997,107901352330105554903859260),(999,1130537659036631188),(1000,140204511600855),(1002,2040039),(1003,14430027923),(1005,1035946125889519784),(1006,13356122247),(1007,1482927),(1009,1044958822098567304),(1011,9002826357370088792197),(1015,123709488226464),(1016,140204511650014),(1017,127008023134343),(1018,108206203191132585085149222),(1019,968391031027835033),(1023,2040037),(1024,16443490519),(1026,968391031363379333),(1027,108203214782563847118823462),(1032,115457138711705835902189662),(1033,140204511314095),(1034,16711852233),(1035,136352864411673),(1036,1067478469435760772),(1039,1148544913740734662),(1040,1035950524204638342),(1042,97866803740807),(1043,127008023060627),(1044,17114202272),(1046,8486515702034146590857),(1049,130870499888153826834022420),(1051,1728702),(1053,14430150854),(1057,1098999269787607236),(1058,2089211),(1059,12752224431),(1060,14899929278),(1061,990909029500035205),(1065,1062977070509400240),(1066,118211795820679),(1068,10671562900),(1069,110512261243028),(1070,1031441426750709908),(1071,8560329705424642711685),(1074,1098995421161300116),(1080,1139528917520589001),(1081,1044948926493917320),(1082,123709958095001),(1083,110511657263239),(1084,8449599694788474871961),(1085,1098999269652856979),(1088,140201759989950),(1090,2039977),(1091,14899962071),(1098,129757943029936),(1099,1031442526463713481),(1100,64987400661665223802036359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755770,get4 s2755770 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755770 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175211dc29b0475 0xd5c1b286470556 0x142c27d86530eaa 0x180604c864a8557) (w 0xc2427687870555 0x194c3aa83570c8e 0xaae300850b09f6 0x13ec32985990ea9)) (q (w 0x18042bc82ab0a16 0x142c27d86530eaa 0x9c621682708557 0xa4601a82690521) (w 0x1eac03783770939 0x12a406382490676 0x1912216c309064a 0x22401344ed90aa))) (q (q (w 0x560448014804f 0x143441681550165 0xe3c00a854d00f6 0xed41d784870cee) (w 0x2ca0aac3090f56 0x5560aa84fb8062 0x1bdc2a681b90fb5 0x19142768045007a)) (q (w 0x7c41d45798612 0x15e61b085788c03 0x1b7c3eb838f0939 0xf42a6807b085a) (w 0x15e432581550066 0xdb4142843e82ab 0x1ec034879b10ca 0xcec2cc801f0a9a)))) (q (q (q (w 0x194c26787ab004e 0x1d0a034c30902aa 0x22411f84ed06c2 0x1a40b680ab015a) (w 0x1a628983090676 0x17520aac4eb0a25 0x554329806906ca 0x10b61b38644850b)) (q (w 0x1a42ea83650c95 0x98a21fc1550ca6 0x16ec0e98083025a 0x1c7c29884df0da2) (w 0x193c13083390746 0x1bdc41d86550952 0x121c32682ab0df6 0xa7c184829b087e))) (q (q (w 0x175421681550ca6 0x98e0aa865300d2 0x19da155c0090979 0x192c3d583af076a) (w 0x143a131c263050a 0x5d40c642858976 0x18a42ee417583c2 0x78621b8736831b)) (q (w 0x58a102c2770409 0x58e26d86b90ab6 0x95626c825507f1 0x9de348804d0d41) (w 0xc9c190838d0555 0x224151443f8616 0x6dc207448780f6 0x8d603f8234881f))))) (q (q (q (q (w 0x18aa1eac4dd07a9 0x122c29244bb89b2 0x624408448b8ad2 0xe3c2b041898f5a) (w 0x16431d44bd870a 0x136e26e8576899f 0xac211ac08b0469 0x3f416642b183f2)) (q (w 0x13b62828740859b 0xb4a287c4410b15 0x14c414242d3878a 0x58e1098162850b) (w 0x5a20bac175032d 0x13642b5416988a2 0x12e070804a832f 0x16fc35c811303cd))) (q (q (w 0x15c405940e1826e 0x152e125854a8a4b 0x19b205cc1b90171 0x90419d454d8182) (w 0x21c0e14569847e 0x15de03e887a8ad7 0x12cc0db831302dd 0x4442863c8af3)) (q (w 0xeb61d687e28b17 0x16fe18583850855 0x1b1a277c03f09dd 0x1422308c58b068a) (w 0x582284c08700f2 0x52c3c5411d823a 0x18441a086ae8c57 0x18b60eb85ec8c23)))) (q (q (q (w 0xf0e28283c30a59 0x17b231dc01d03a9 0xa3a31fc63d03ba 0xdb43d545b98b72) (w 0x1e4397464d8e9a 0x1f3a327c1b1010e 0xddc05f46558946 0xf541ad86928cc7)) (q (w 0x2a2347c8770d0e 0x1b1a284c68f0a12 0x1426284868f8f76 0x1a3c07e83570d5d) (w 0x14261ea86930a12 0x19240ee87bb0d41 0x11043c8468f8ebe 0x1ade09b875c8d3f))) (q (q (w 0x83c35c86590ec5 0x1b6604280ae8d7b 0x60e0c182c304f1 0x175432380690c91) (w 0x144c1b283570696 0xb0e07c876880d3 0x932289c257018d 0x4c17b424d807e)) (q (w 0x15e236fc4b10c0e 0x15e62c481d10952 0x15e208ec03f0239 0xbb432946fb8d72) (w 0x2cc0aa80690c96 0x194a176c0690c96 0x98c323815506b6 0x175239bc2ed0c92)))))) (q (q (q (q (q (w 0x1cdc322857106be 0x194c13186470166 0x1924034864b02aa 0x1bf424c426385da) (w 0x14bc240867708d6 0x19441db8639042e 0xbb432487d10a0e 0x98c32b84ed05d2)) (q (w 0x175421680690c96 0x195c27682e90aaa 0x192c176864904c6 0x1a60aa865300d2) (w 0x32a0aac66b0165 0x6ac0fe84d708f2 0x7d60fa85168197 0x1a2131c1db0bbd))) (q (q (w 0xec443a42e98a92 0x156c03442ed870a 0xec60ed8068870b 0x1a5c29b80d50d45) (w 0x26435140d582aa 0x1a9429a85310d2e 0x3c3bd40d581aa 0x14d435286e900d2)) (q (w 0x19a0aac0990d2e 0x132c2a780ed0396 0x55410b800f08de 0x26434b85350d4a) (w 0x1532007c0d509d6 0x1cfa033c2fb086a 0x1aac078415585f6 0x13ac05981ab0cea)))) (q (q (q (w 0x1a5c3a385310d4a 0x35400786a30a6e 0x3560fe8068801f 0x156c0d984db0e31) (w 0xac421840f189ba 0x3c20d9c4dd0362 0x54c0d98131026a 0x6ce03f871881e3)) (q (w 0x1aba216c5090c7d 0x17b4363858b069a 0x18a216c42d0a12 0x1a8c37683090362) (w 0x774363442d885a 0x14242f6863d085a 0x1a140a9867c885b 0x8de0d8823682a7))) (q (q (w 0x19f41a080010cfd 0xb1c31184f50206 0x13e422586310faa 0x184434941038e02) (w 0x32c119444b8d46 0x17a403441fd83fa 0x13d644285ac8997 0x141e24c874f0921)) (q (w 0x12421f0c4f507c1 0x19d228bc4990dea 0x40c1f0452f82f2 0x15263dd806887c3) (w 0xde438e43e187c2 0x221a1bcc505077e 0x9a4146454d877e 0x13743d887b28aab))))) (q (q (q (q (w 0x175603c885a8b17 0x76011801d051d 0x47412684ef04f1 0x2cc0d5844d10a6) (w 0x18ac3cf411d85f6 0x93635c81cb03aa 0xa12277c51b03a1 0x472142c5ef0daa)) (q (w 0x138434d411d8132 0x6a41ca44e389c6 0x17741a285de8a37 0xd4c1af868a8bd3) (w 0xf941b683e68c57 0x1a941a286948c63 0x6c426e85648c7b 0x9e412781548acb))) (q (q (w 0x6c426e82b101c2 0x6ac362844d0132 0x1974133866881c3 0x18fe12785bf051a) (w 0x10a433a82850b1d 0x9e42ba85e30302 0x17b42e681ef0c7e 0x264070806903b6)) (q (w 0x11342c3857105f6 0x1b1422d871708e6 0x17a2070c0b30356 0x2cc2b880e10c56) (w 0x3411e828c81c3 0x6540bd849d0016 0x1f5c0bd849c850b 0xbec37e82848853)))) (q (q (q (w 0x932070c11d01c2 0x8e408642858a36 0xe542358435092a 0x198412681650352) (w 0x8e614d82fb0132 0x432173c2e700d1 0x162438b851b0da6 0xa6c0d5844d0822)) (q (w 0x38608e80e10166 0xec2208c6830165 0x8862ed80b30442 0x5e435c457181fa) (w 0x1c1c09b823103ce 0x8820f3c1ab086e 0x13ec24f422181c2 0x12e405680a900f6))) (q (q (w 0x88607085710442 0x19ea118c6ab0761 0x38411083b18e62 0xbd4205882c89f7) (w 0x6a40c0831104e6 0x5ec12685690efe 0x1fbc22a84b9015a 0x13ec07e86610072)) (q (w 0x88433d83450cfa 0x19fa205c09901c2 0x1dea22ac40b06ae 0xf5403441e783ce) (w 0x79e22a867b03ce 0x89429e87a30d0d 0x75425784a90412 0x127c2ac813f034e))))))) (q (q (q (q (q (q (w 0x18241d580f30bf2 0x9c05544fb81da 0x22426a81530612 0xa2c25487b28ae3) (w 0x14f40a6820903a2 0x137c04485710d0e 0x137c27d828b8756 0x3cc2fc80ed0c12)) (q (w 0x12bc031814c89f7 0xfb40f0852b095a 0x13ec344821708f6 0x156c112859c80c7) (w 0x5b20f0c1b10ee6 0x1400487250092 0x3e40f0806900c6 0x102c33f83e103ce))) (q (q (w 0x1eaa002c4550cf6 0x54c1de83090c36 0xeac29e868709aa 0x82410b82130d12) (w 0x17e407686090cfe 0x1ca43bd400981e6 0xa2c0e881b9093e 0x3cc2fc80ed0c12)) (q (w 0x54e279857a80c7 0x1a240a68309099a 0x138433f800900c6 0x8940e540098d02) (w 0x2403481b10ee6 0x1c2c05440098cf6 0xf84004877b00c7 0x7862058455000a)))) (q (q (q (w 0x79e39484cd0299 0xeac29e82470bf1 0x79c10482150c12 0x18c0f0866b0d12) (w 0x138400480970d0e 0x115433d80050d02 0x16205867f07c2 0x19fc00283650bb5)) (q (w 0x134c12040058816 0x2626e8325063a 0x1a8c22580f10859 0x3c61ab85dc80c7) (w 0x1a40f0c1630395 0x1e1c11a85aa83cf 0xd5c2ee84dd0612 0x8d6034834b0bbe))) (q (q (w 0x41c2b4885b0ba5 0x7411d825e820f 0x74c3ef81070dfe 0x47c2b542478362) (w 0x9b417583b2823f 0x74c3ef8107048e 0x1dcc08f83570362 0x72c3cf855b02c6)) (q (w 0x147c0d8862f0fbe 0x41c1ea86ce820f 0x102c0028069046a 0x114c2b2410786ca) (w 0x7841a2868d0116 0x2c41a2868c83c3 0x11343ab41e183c2 0x91e2e98568846b))))) (q (q (q (q (w 0x8ec175825f0039 0x91c13686ff0766 0x156c08f8773046a 0x1ee43ef879f02c6) (w 0x78434b862f0396 0x77431b401d8362 0x13741af868c823f 0x47c0d8841d0562)) (q (w 0x147c083801d0bc2 0x7603480050816 0x7fc20582810ce1 0x3c200ec069003a) (w 0x1dec00e40f186ca 0x105c2528100820f 0x1adc09b8045050e 0x35c359851705fe))) (q (q (w 0x19442348107089a 0x83c002840b0d72 0x84c0a48213042a 0x7438d877a800b) (w 0x71c0834005800a 0x84c2ce40d7800a 0x47e17d83ac820f 0x9e20b1c4b3034d)) (q (w 0x116428941818302 0x162c03441c7800e 0x8d6185831883c3 0x19ea143c0070481) (w 0xa1a145c35906c6 0x1c342ed42878016 0xc6612885388563 0x1a20fdc1fb00d1)))) (q (q (q (w 0x12b4193431d8f2e 0x99444c43278946 0x65e127819686b3 0x152048c09100d1) (w 0x72c03440558792 0x6d60da80688397 0x1a321d6c4d90b49 0x50c05986970f56)) (q (w 0x10b616982cc87ab 0x1a2089c11300d1 0x72403441c5838a 0x7c60f880688393) (w 0x1a20fcc1f900d1 0x70c034408b8116 0x2560de80948387 0x1a204dc1bd0135))) (q (q (w 0x1fc034407980f2 0x21e043806880ff 0x1a2049c09300d1 0x1374034445589ae) (w 0x46608c80688947 0x81a0d8c1b100d1 0x46c0344207837a 0x4960de81248237)) (q (w 0x4aa094c1bd0251 0x1d6c034412b837a 0x12b63c98068894b 0x1a213ec27d00d1) (w 0xd4403441ff83fe 0x134e3fb806886a3 0x1a226bc7df00d1 0x6f40a544dd8fce)))))) (q (q (q (q (q (w 0x13862d180688297 0x1a227dc73300d1 0x27403440df81be 0x144e2cf8068813b) (w 0x1a22adc66700d1 0x21e403444c18982 0x15ae3d880688acb 0x1a22b8c72100d1)) (q (w 0x168403445758bb2 0x162e0de86068b13 0x1a22cec80500d1 0x4cc034414f829e) (w 0x167e30980688267 0x1a22d0c1bd0c09 0x1ee403440b18162 0x16962d580688b47))) (q (q (w 0x11b22d5c5b700d1 0x48c034446d837a 0x16de3b980688247 0xffa09cc1bd0271) (w 0x17d403443ff837a 0x33606680688ba7 0x1a226dc4db00d1 0x6f421f42fd85fa)) (q (w 0xaae0de82aa887f 0x1a2284c50900d1 0x6f436f45d98caa 0x17d632780688bd3) (w 0x1a211bc23700d1 0x18c03441fd83fa 0x6ce0d9806880c7 0x1a2004c00900d1)))) (q (q (q (w 0x6f430140cb8196 0x1a62ea80688bf3 0xa520cbc1bd032d 0x3f417d87090d3e) (w 0x17561ad840a837b 0x1ec3c746038d16 0x180c07e80ad0152 0x8841b385df0166)) (q (w 0x1d4434b86058c06 0x3dc2ff46078d2e 0xdc61b880be8c13 0x14cc1c086d709e1) (w 0x976425825c8c27 0x1ce230dc3090cb5 0xc243c380e1023a 0x8e421440e1858e))) (q (q (w 0x19040ab40e181c2 0x14141df8528823b 0x8e6144833682af 0x15ba026c04d0c21) (w 0x132a144c4c303de 0x12e439c433781fa 0x17ac07e859f0072 0xc541aa86290d5a)) (q (w 0x1582261c3430d42 0x107402f848b009e 0x6e42cc882d027a 0x5ec39c831104e6) (w 0x3f405680390972 0xd5431486ad0bd6 0x29a027c27f062a 0x33c027413d8b92))))) (q (q (q (q (w 0x21d2027c3430d42 0x33e1db82cd0572 0x92c231844107f1 0x20403b829c8497) (w 0xb3630186ce8103 0x1e621fcc3610e8d 0xd541f044638882 0x1a5c163868b0997)) (q (w 0x1dec294c6a10ea2 0x3b4174821b0eb2 0xfb421a861c85d3 0x18d22b7c6070a52) (w 0xf5a2e4c44d03b2 0x4b417084070146 0x6042bd83e90932 0x14ac21584730d32))) (q (q (w 0xf342a7850506e6 0x3c1d18489059a 0x1a6c10b860705d2 0x414294856f09c6) (w 0x146c3bc400f8212 0x3c29086390a0a 0x19f400e85c90212 0x41435183f90702)) (q (w 0x14a430286070452 0x3e07985fb01ba 0x107c31a85790d31 0x1a6c294800f084a) (w 0x175c10b856f09de 0x77431a400f842e 0x1c12051c00f0bbe 0x3c2ef80a30462)))) (q (q (q (w 0x221434786348147 0x3c05186a10bbe 0x28e042885c801f 0x8a63de851d0ab9) (w 0xa1a0cbc441032d 0x8a4118c2b905d6 0x65e0cb87bd0616 0xa4c15d82cf050d)) (q (w 0x93c26c84470de6 0x1ef428e830b0962 0x15920cbc1970452 0xc2c11481970462) (w 0xcc11f41978f7a 0xffa114c297051a 0x1ce41218293008a 0x93c1a887bd047e))) (q (q (w 0x110426c819705ba 0x110426c84f68463 0x184c2bd86c88577 0x172c074860f074e) (w 0x14a437285ff0d5a 0x9b401182bb0d8e 0xcc00582930716 0xb8405183510462)) (q (w 0xbfc17d842b0572 0xb74220822905d6 0x93c3de84d9032e 0xa4c13682528463) (w 0x1dec12780330882 0x93c0cb83510462 0xe7c022846c8463 0x8fc15482430526)))))))) (q (q (q (q (q (q (q (w 0x8a415c82fb0462 0x28c21582dd0882 0x13643de819706a2 0x118412a40a3849e) (w 0x17aa0cbc39f08ae 0x136413f834d0562 0x13dc35042298146 0x1c34356423189b2)) (q (w 0x110426c82310452 0xd2c131422985f6 0x11c19e82290dc6 0xc2c1b6885d0022) (w 0xbec17f82eb032e 0x93c149828d0572 0x12ea114c4410146 0xc2c1b7885d0662))) (q (q (w 0x7a417886fa8463 0x94e27580a3049e 0x93c4388061032d 0x11a12ac8970882) (w 0x17a407f885d0022 0x93c410815507ca 0x157c17d84410146 0x442f4885c808f)) (q (w 0x492008c24f007e 0x1c5420e40ff82a2 0x49602b84410a3e 0x6c2d682f10ac5) (w 0x92c2598315024a 0xdb41cf805709b2 0x17ac12780e104aa 0x136413587ab088a)))) (q (q (q (w 0x15e12982290146 0x49614d854b0289 0x11e0a2804707e9 0x65a0a8c0570452) (w 0x54413384bd0462 0x136411481250882 0x124a092c05704a6 0xb6429c861f01fe)) (q (w 0x189c09c845d002e 0x49403080bd08c2 0x28c1148441049e 0x5e02b82530d42) (w 0x5c2178475008d 0x205402b8229049e 0x92c2af839e802f 0x2f42fc84b1006a))) (q (q (w 0xc155843f10ba 0x28c12784d9002e 0x13fc04a40178882 0xc8406384b1061a) (w 0x28c12784d9002e 0x21cc00540178882 0x162c120824b006a 0xea42bb84b10616)) (q (w 0x110412784d90642 0xbac1484047802e 0xc34143858b0482 0x155202bc441049e) (w 0x1ce205ec00b05d6 0x151440a80ff83b6 0x28c02b885d00fa 0x11c1cd838d017a))))) (q (q (q (q (w 0x15e1278441002e 0xe3402b801108c5 0x11041278017008e 0x2f409182a28023) (w 0x217411a84b1050e 0x110426c80910ece 0x5e1278011019a 0xa342e982fb032d)) (q (w 0x8fc14e82a30482 0x93c00880cd0882 0xbcc2b64017802e 0x12c42ad4047817a) (w 0x11c00b40578246 0x11040088057049e 0x15c259872e802f 0x93c00880cd0882))) (q (q (w 0x177c1a585e0808f 0x1abc29886b0817b 0x14d429b86ca8247 0x1b405e41238246) (w 0x11c07d829280db 0x15c00b82a90966 0x93c2208011019a 0x2f61a685ea808f)) (q (w 0x3ee13683290525 0x1ab405ec0bd0d41 0x46c40a80fb00da 0x174c1b6804705ee) (w 0x5c2df830b0552 0x93c00880cd00ae 0x722008c4410146 0xebc2b0401780fe)))) (q (q (q (w 0x13ac1ad818c808f 0x1a82036c3b100af 0x1cc409040fb8c0a 0x48637f86848237) (w 0x12092c3610bb5 0x1604c85e106c2 0x52400286f90bd5 0x252002c213042e)) (q (w 0x6c40dc85030c66 0x2cc2c3848b0952 0x5ec2cc8669071e 0x88209cc0e10612) (w 0x4e609c85df069e 0x109c09b87770bb5 0x1af20a8c5e30602 0x5561398545007e))) (q (q (w 0x4dc19d87f50bc9 0x176c3c38155025a 0x177c184815106c2 0x178c10786590696) (w 0xeac36885bb0106 0x8542e781390bc2 0x142f685310412 0x1610b85ef09be)) (q (w 0x167418487870a89 0x176c2ef838509b6 0x141b0834b03d2 0x84c2f581390bc2) (w 0x440924005858e 0x4963ea80838bd6 0x4942f083130165 0x141a092c4d907d6)))))) (q (q (q (q (q (w 0x194423280b30886 0x83c35c8005024a 0x20a092c2170426 0x1409285e10ffe) (w 0x20e07885ea800b 0x113c2f585d50bb9 0x17842658082824b 0x1600285dd024a)) (q (w 0xe72041c0fd0b29 0x14a2092c29b054a 0x3c352413989d6 0x14a41b0801c801f) (w 0x215411e41518c0e 0x134c05885130ab6 0xdb41ea40b18612 0x185c25280d5073e))) (q (q (w 0x143400180270ad6 0xc2404584a3062a 0x2c40a784d3057a 0xdc42ba40b182a2) (w 0x15ac11e81fb03e2 0x2164269814f0946 0x180405541558116 0x4cc01b418d8116)) (q (w 0x9c12c86170162 0x134c184818d02aa 0x9e0a884a30116 0xda058c0870155) (w 0x9f4356416182c2 0x4c01e867f06b6 0x9c34680870162 0x2c404180b28163)))) (q (q (q (w 0xd6c2504083810e 0x3f42cf85490e72 0x2c42c8849e8163 0x151a058c0fd0b3e) (w 0x9c04180b10b3e 0xc4428f85f68167 0x151c2ba80b301da 0x54401380830162)) (q (w 0x20c01380b108ee 0x2c61ad867e8107 0x19fc019838706b1 0xc1d982d106b6) (w 0x147c19e823b0d1a 0xa541fb825e8167 0xcf400182d106b2 0x3b405941978066))) (q (q (w 0x168a059c5490d5a 0x15c2011c0b30046 0xcf42e2823b07fa 0x20c01184768167) (w 0x172011c02702a2 0x9413a841b0332 0x1760d58036804b 0x1ab401188770161)) (q (w 0x20c013868d0a92 0x8e0a8808307be 0x1ae40fc85b70d99 0x91a013c1b10396) (w 0xcc2d181cb0426 0x8c0a88027007a 0x20e13f801c804f 0x20c011808b0d99))))) (q (q (q (q (w 0x6661b0867a8163 0x53c18484a50c99 0x142c1e981990946 0x9c04180b106ae) (w 0x2ca013c02302a2 0x115406a84fb0bea 0x782058c0ed07a6 0x2c2059c08b031a)) (q (w 0x8c06581fd0ec2 0x9c28480d50166 0x9c28484c102a2 0x46438e8734804f) (w 0x11422687490b56 0x544366806980d2 0x8c1e980270266 0x29e07980a6804f))) (q (q (w 0xf4c09984c30d21 0x54403482fd0d0a 0x8c1e98133004e 0x21dc2cf873880d3) (w 0x32e0c681548163 0x35601381e70d69 0xe12099c03d0155 0x4cc342414f89ae)) (q (w 0x53c05986910986 0x21e043802702a2 0x2ce342871d0675 0x2cc25384b50389) (w 0x8c0e1807906aa 0x9c0a880cb0d22 0x8ec0cb83b28167 0x1a14090871d0dca)))) (q (q (q (w 0xf4c03c873906aa 0x54406586910046 0x2cc0558027010e 0x198c19c4079810e) (w 0x3b405d412190b2 0x1ce418885750242 0x1a14058803301e6 0x49c0b3807906aa)) (q (w 0x21c06586910166 0x1a406a83ef02a2 0x15240a780270046 0x3e4015402383fe) (w 0x10740898048804f 0x70c00981b1104a 0xae05480f90156 0x1ab4034c3410d21))) (q (q (w 0x8c0d8801d0b6e 0xcdc015870104fe 0x3b443b402b829e 0x1ab41a0870e80f3) (w 0x40c0158023003a 0x1c2a043c27f066e 0x22c34680870692 0x3bc01183370056)) (q (w 0x8e19b8023010e 0x40a015c031006d 0xeac30940318686 0x2c61cb8466810f) (w 0x13ac018840d0a51 0x15a2018c2c70c46 0x119424a40b382a6 0x1ae4109822704f6))))))) (q (q (q (q (q (q (w 0xc8412d80ad03aa 0x8ec38e86190606 0xce4279883b0b32 0x2b407e80270166) (w 0x9e372816d0ad2 0x12a4059c72f1075 0x5b42b487f3004e 0x2ee0ae8036804f)) (q (w 0x764065c759006d 0xf6c25587f081ab 0x41c1c24103878a 0x14ac257877b045a) (w 0x220431041078182 0x141406087b50cda 0x30623d82170a56 0x1ab423d8217020d))) (q (q (w 0x30606084370faa 0x1462083c1a90309 0x1772090c6270cbe 0x18643a94133868a) (w 0x113401b414f879e 0x54e145877082a3 0xe420aac0230339 0x23c0e3415d8a6a)) (q (w 0x5b614d83ac811f 0x204a0c2c219108d 0x139c0c4418d8432 0x65e0d884308313) (w 0xda0ccc4510acd 0x45401b419d8346 0x44e0898036822b 0xda0cfc19f006d)))) (q (q (q (w 0x10dc01b41a38886 0x70e21e80368357 0xda021c043006d 0xec01b4045808a) (w 0xb601680368077 0xda01ac035006d 0x4c401b41198232 0x4de09b80368263)) (q (w 0xda08bc117006d 0x4d401b403f807e 0x56e0ad8036826b 0xda0acc159006d) (w 0x50c0a0403782be 0x49e0a181268283 0x122094c1430251 0x17401b40498286))) (q (q (w 0x57e09b84168287 0x71602281510525 0x15a424f834f0a85 0x71611f823d038a) (w 0x13ba0e3c5c30dd9 0x7640e241e1842e 0x7a60d885b6838b 0x1ce20e2c1c50045)) (q (w 0x104a0e2c1c50062 0x1504121847b047e 0x8660e2872a83fb 0x86439c835d07c1) (w 0x25210cc1c50a8a 0xd9c39c879b0726 0x151411e80e1093e 0x8642508309038a))))) (q (q (q (q (w 0xd8c1f087388443 0x1514110854706ca 0x75c0e34221838a 0x86425081c50a8a) (w 0x8ac09881f2838f 0x7f210cc21503aa 0x71c07f41fd8356 0x13e207fc1c50a8a)) (q (w 0x3fc2a441c78b86 0xd4c2a242298e72 0x15a42a18229038a 0x4c13985688457) (w 0x73c08a86b88027 0x4d411542318176 0x6740cf816e847b 0x9060018318847f))) (q (q (w 0x90e02281510529 0x1baa023c3b5008d 0xac11542478076 0x1dc115424b815a) (w 0x3cc05484b90072 0x93e03e822a80ef 0x12e405580890e89 0xac01342538076)) (q (w 0xc24266825304ab 0x20ec2cc86f084a7 0x93c063425b8612 0x151a127c3090f0e) (w 0x1e1c0ed859d019a 0x1a3418483670cfe 0xd4c1b2869706be 0x12dc18f853a84bf)))) (q (q (q (w 0x6e424e837506ee 0xce42a3883b03be 0x1e1c12882490dc2 0x4412f82638612) (w 0xd4c34b83670cfe 0x97e1b2835f0d1a 0x1882133c4591095 0x128c0488767046a)) (q (w 0x19cc1c683788123 0x24211ac61b04ce 0x1a5c33f861b03b6 0xd7c1a983670d1a) (w 0x76407983a084eb 0x11405340918122 0x138213dc1d9010a 0x9a4128856b0192))) (q (q (w 0x5441218297015e 0xbac2518085008a 0x2406484dc815f 0x6c40bc8825024e) (w 0x28c057823703d2 0x9ec2518091010a 0x502004c2750bc2 0x6e413981d1043e)) (q (w 0x114019822b104e 0x6ea048c0ab007a 0x20404840af816e 0x1dc367408184da) (w 0x2613a85e10012 0x153431083c50671 0x24634686970612 0xc2443281d90945)))))) (q (q (q (q (q (w 0x8fc24940b7810a 0x1fcc0fe81ab015e 0x29a057c51f08f6 0x2dc05781470056) (w 0x31c40c848f1076 0x21941cd808f09b2 0xc24048829b053e 0x1a342f08697010a)) (q (w 0x2433f805906b6 0x166c3ee400984ea 0x16643ea833b028e 0x21600486ad0aae) (w 0x153419d80810c41 0x21435685570cb6 0x1c0435640818012 0xb1c35640858012))) (q (q (w 0x19fc1ae868d011f 0x2404085e1010a 0x246163868c8103 0x214040869701de) (w 0x1ab2004c0090d5a 0x20601181d90062 0x21623d81370be1 0x15ea053c71d1075)) (q (w 0x14bc09540af826a 0x5441208161016f 0x28c02280c100ba 0x8c34b86cf099e) (w 0x32601886ad0102 0x4140bc81e3040d 0x5440b08217045a 0x3be02e8023008a)))) (q (q (q (w 0x19fc1ad82530d19 0x324040800901de 0x2601886ad0182 0x20633f8367011d) (w 0x23e40a80090bc2 0x1ab4004825f0bc1 0x1e34356408f811e 0x1a34060c35f06ba)) (q (w 0x2600485e1011e 0x242047c2590f65 0xd9c00e40918182 0x10ea048c0910d5a) (w 0x204048827f07c2 0x1252040c0c10d1a 0x4340d482f308d6 0x221c10986b9093a))) (q (q (w 0x246132826b1092 0x28c131811d018d 0xa8402540a384da 0x16a410684710656) (w 0xa241c186db0b66 0x1864051868d00ea 0x1aa433280ed0b4e 0x48c16185c709be)) (q (w 0x1abc0f786b109fa 0xc4356827f01ae 0x99401180770bfa 0x2441d1826b0d4e) (w 0x24600480810bc2 0x2b4051c1d90089 0x8c01886ad0122 0x1b6a048c0810bc2))))) (q (q (q (q (w 0xe8c41b868d0412 0x24419e833b1076 0x9fc06b86af0246 0xc435684df0046) (w 0x1dc2fe80090d62 0x9a048c0810bc2 0x9e1848003062e 0xc9406380150ba1)) (q (w 0x2ac42c823b0c32 0x1eac2cc802705be 0x19fc1ad868d0612 0xc435680090122) (w 0x952048c0810bc2 0x8a060c0030612 0x24434b80590146 0x2042f080310d5a))) (q (q (w 0x5bc0db82308147 0x2ec0ce819f0256 0x2ee0e18137006e 0x50c09a82df0155) (w 0x16436780a302a2 0xc435680910d2e 0x1ab40ec80810bc2 0x2042f080230062)) (q (w 0x24c3ce827c8103 0x28e13085528123 0x9cc0e881910281 0x103c01b40c78372) (w 0x5ba064c1d503a6 0x8440db81d50262 0x12405540ef8ac6 0x12611582ad01f2)))) (q (q (q (w 0x168a07cc1350285 0x4d42d14105826e 0x4dc0d58036823b 0x49e0dc87268247) (w 0x2120b7c03b0456 0x162411540858356 0x4d401a81428323 0x20440c3802e833b)) (q (w 0xfa421085230dce 0xfca017c4fd09ca 0x1f2c262845f0222 0x44626281ed08be) (w 0xcfa06cc2cf01b1 0x36606c82ef080a 0x7e41c28131032d 0x54401f8296830f))) (q (q (w 0x7740ec8154832f 0xd40a880f882ab 0x2bc0ec81fe81f3 0x14dc29a8154815f) (w 0x11ec0a041558102 0x1c9c257818d0a56 0x125a0dbc21703aa 0x7820ddc48105a6)) (q (w 0x1ed424181db070a 0x1742a681bb0cf2 0x1a1a0ddc3150896 0x6ee0dd815106c6) (w 0x64e24181310325 0x176405f81190321 0x15431c818d077e 0x7c40fd81f901be))))))))) (q (q (q (q (q (q (q (q (w 0x76c0d980630cea 0x2bc29b81bb0d26 0x204381815500ba 0x2fe0a5818480c7) (w 0x37e0aa805d0ce9 0x14dc0a883610d0d 0x52c0b781608297 0x5e4077414b80ba)) (q (w 0x18c2f6814b02df 0x1c0c06f80af02aa 0x14d414080810a6e 0x2be04c80638102) (w 0x3fa06fc0fd0465 0x52e003800d0016 0x33e067842d0a9a 0x3f407a82ed0295))) (q (q (w 0x2c003822a8297 0x3f406a4007801a 0x2e0368063042e 0x360dc80950a05) (w 0x5fc162825703a2 0x198417a80ef08d6 0xeec003838f0296 0x8b403184ed042e)) (q (w 0x76410b81ff0016 0x402e400b83fe 0x112a005c0630016 0x1b6057863d0a62) (w 0x2bc34485310d0d 0x14c42f740958016 0x1a06ac0af0bda 0x76c06a40f581ea)))) (q (q (q (w 0x51c3eb809a8297 0xe43f780a90972 0x1984005806d01fa 0xe6005814b00c6) (w 0x3f415682470495 0x17b40a3c0010137 0x2be057803900c6 0x3d63f783e301e9)) (q (w 0x17ba057c1db015d 0x14c401c8063028e 0xe60ed800b015e 0x8c06a83670129) (w 0x1ae201cc00b0072 0x61c11684ad0226 0x18ec0ac409580ba 0xbd40bd8006815f))) (q (q (w 0x17406f83d902ea 0x1b401c80630356 0x37e3f781d90016 0x1fbc1c480b1000d) (w 0x37c03640b181fa 0x18c00580d501fa 0x2c03180d5028e 0x41401c400b83b6)) (q (w 0x2e03180010016 0x2c13f840b00c5 0xf9c16080068017 0x3fa01cc1a50c62) (w 0x582015c02b0076 0x2201dc17702fa 0x45411e40638d9a 0x3bc0b0806d8192))))) (q (q (q (q (w 0x7840c981f28193 0x175403140d5842e 0x18c06784d081bf 0x18c1db82e701be) (w 0xd5c00440638afe 0x119411c81608013 0xefc1878639022e 0x174084850f000e)) (q (w 0xe5400340cf82a2 0x42410d80550786 0x11409380c880ab 0x1140b781608193) (w 0x126206fc05d02a2 0xbfc02180650306 0x154067805f0202 0x1560a8805d0212))) (q (q (w 0x18c13f840b0011 0x3f408f81bc8013 0x177202fc151008a 0x240f081db01be) (w 0x26031808300c6 0x11ec0ab8103000d 0x17423d81ab0f6a 0x240ec81ca80c7)) (q (w 0x20dc3c34009842e 0x1272032c217036e 0x99c11a871d0e76 0x1eac00440838c36) (w 0x23e26c808e819f 0x20206fc0890389 0x133207fc0cf076e 0xd8407f4085810a)))) (q (q (q (w 0xc24045886481ff 0x1143be408b8946 0x24060808502a2 0x33c1e283bf000e) (w 0x20c0808828810b 0xbcc3be828d0086 0x2142ed81510492 0xf241db800900ba)) (q (w 0x33c1e283bf000e 0x29a021c1d901fe 0x176c2ce8249019a 0x1c00480430116) (w 0x3fc06783c5077e 0x10e07f801d03b6 0x4dc0a182730055 0x3ac10c40838356))) (q (q (w 0x4c40a4408580ba 0x121415b80068117 0x1e24c84910956 0x29e138816d0ac1) (w 0x1772066c75f0bc1 0x332067c2c709ea 0x33c0e3862d06fa 0x118400340cd8df2)) (q (w 0x4c40ea400781b6 0x3ae066808c819f 0x1a07fc19f0f05 0x17406d81a30a02) (w 0x1ae40674007877a 0xdec0758201077a 0x17439640cf89aa 0xdec04682010406)))))) (q (q (q (q (q (w 0x33c348837f0bfe 0x50a067c0cd0d5a 0x158200fc135003e 0x97412485990172) (w 0x212c3c3824f0442 0xe042ff837b102e 0x1b1c1be86910612 0x3342f580cf0d5a)) (q (w 0xe0c3d58690819b 0x33404c86c70bfe 0x1f72067c0cd0cc2 0x133441d8003001a) (w 0x1a440678047001b 0x26436385ff0706 0x1f2206dc27f019a 0xafc42181370d72))) (q (q (w 0x36c0d5849908d6 0xdec2ff83830d22 0xbd402e80990d8e 0x198406680cf008e) (w 0xe0c30440cf819a 0x38417d869107ce 0x36e04c86c706f6 0x36c342808d019d)) (q (w 0x336066844f019a 0x18cc03d80270451 0x1a443898309064a 0x1582067c0cd06f6) (w 0x36e2cc833906ee 0x33c1bf87110bfd 0x33e35680cd0d8e 0x33c1c080770bfd)))) (q (q (q (w 0x1a42067c0cd0d5a 0x1b1c07e838301ea 0x38606780cd0132 0x33c07080b10bfd) (w 0x2c60668031019a 0x68c23088950c4d 0x1e26a805d000e 0x22e0ea808b0459)) (q (w 0x36431340cd842a 0x22c35c820108d2 0x1892067c30900ba 0x1864400849505f2) (w 0x8042348125021a 0x22c35c8213044a 0x1740668101019e 0x65a045c703012e))) (q (q (w 0x158422e871d0492 0xf1c1e0883b0372 0xa62067c3090c2a 0xa9c05a82b30096) (w 0xcac10680c3018a 0x16a4309853d08e2 0x13f427283ab0b66 0x12e0f7853309e2)) (q (w 0x1b2441480bf00a9 0x3e4067860f0096 0x1b1c40b8363031e 0x1afc05886bb0116) (w 0x1ab4073805d0cde 0x1562f585ff00e6 0x4a045c05d0199 0x25c0ad8101005a))))) (q (q (q (q (w 0x6ac02e81370246 0x69a016c0550116 0x42c00981c1035e 0x14fc09b812302b6) (w 0x13140f784f10b66 0x6ac364802d0d8e 0x17fc039805500c6 0xb602e86ad0bd6)) (q (w 0x156184823b0671 0x94415282650b71 0x14ea031c267007e 0x18c11480db00fa) (w 0x63c07c830900aa 0xb404280d5102e 0xb604686ad0bd6 0x126202ac3b90a4d))) (q (q (w 0xf74006846b0356 0x3d419c824d008e 0x198404c805d0612 0x17ac3428629005a) (w 0x58436e87e2801b 0x11e0a8822b007e 0x3e402382850851 0x544429803901ee)) (q (w 0x26402e800d05f6 0x8a2006c08d005a 0x1ec015402d85ae 0x1ce07180868073) (w 0x8aa042c089011d 0x21e07680790972 0x1fcc05380850059 0x9c266402d8612)))) (q (q (q (w 0x2141aa8690810b 0x802042c00d0d0a 0x1c7c24d408b8c4e 0x186400a408f835e) (w 0x1c402488590156 0x14fc195808f0382 0x14cc27885b30b52 0x166401386ad0d92)) (q (w 0x343d583a30612 0x22c36381b703de 0x166435a84c7021e 0x17fc1848027005a) (w 0x1ab404285590106 0xcd43074015801a 0x6a400a8691009e 0x3435680850ab2))) (q (q (w 0x13c30740158d0a 0x3f407a869100aa 0x56342800d002a 0x58409881730f3d) (w 0x1140a8805d006e 0x3240068015005b 0x3400a815100ba 0x114c0638738806f)) (q (w 0x62c0ea4027804e 0x118404f8517044a 0x12604b844108f2 0x6bc19d80a30381) (w 0x594109841d106e 0x1bfc092861880ab 0x1543cf81410402 0x53a02ac6c1025a))))))) (q (q (q (q (q (q (w 0x105413282250952 0x21621c81d503a6 0x7340a085a11049 0x1540f584ef0f16) (w 0x43c21183e9010a 0x25c36080490d6a 0x1d435d86c909ca 0x9c34884c90bfe)) (q (w 0x1260068015006e 0x1854043806b10b1 0x124363804b0c1e 0x3a4013869100ea) (w 0x2c436482c30b96 0x9fc2ff86bf0cde 0xdc35d800d002a 0x5401b80650d5a))) (q (q (w 0x117428e83f0804f 0xde41383c10dee 0x1bdc1d984b10a29 0x54013803704d6) (w 0x117423e4037801a 0x207c20c86730962 0x9c21a826b006e 0x14940064027802a)) (q (w 0x3200ac015004e 0x71c006c01500ee 0x9e163800c802b 0x5401381d70edd) (w 0x1e02013c00d07c2 0xc400a802703ae 0x1044356400d801a 0x6ac39e815e802b)))) (q (q (q (w 0x3405e4027826e 0x1e9a00ac0150063 0xb6c06885f30636 0x11c10b810d054a) (w 0x5940b380f9045a 0x77c12482790302 0x1a4400880990cba 0x17424b8853068e)) (q (w 0x54401886ad05f6 0x17ac00686a1025e 0x5f409b815a806f 0x17cc1e8829f04f2) (w 0xdc03383cb097a 0x540a8805d10a6 0x4bc1a386910022 0x2642f5800d0d42))) (q (q (w 0x5604680310d5a 0x9bc09f84b30049 0x2ac03d8739034e 0xf4c26740258c82) (w 0x9040b9812a8063 0x1140a881610246 0x174350851f0062 0x3413b8007002a)) (q (w 0xf4c26786a08063 0x904045812a806f 0x1140a8810902c2 0xc43648283006e) (w 0x9dc00a805d000e 0x3401b4007801a 0xc2c19985b88063 0xde16e8251060a))))) (q (q (q (q (w 0x48400c82eb0c85 0x1ec11587850a32 0xcac01b80ab0446 0x4427380210ae6) (w 0xc9c0fa4019812e 0xe0018089028a 0x8ac3c282690241 0xa3c00180ab00f6)) (q (w 0x91422d806108ba 0x642c083690d86 0x1ad408784c70d42 0x25c00682770022) (w 0x752001c6bb002a 0xdc40b5820f0282 0x6e4186806f064a 0xf401980a50e72))) (q (q (w 0x1b0400682770006 0xe00a809701e6 0x10cc01282d50c4d 0xdc4100401984fe) (w 0x6e4186806f02ce 0xcc05287390ab2 0x3cc0018019007a 0xc43608097056a)) (q (w 0x9dc00a86a1074a 0x1c4c003847f001a 0x3435086c7009a 0x51424380aa800f) (w 0x4412180bb003e 0xd04039869105c2 0x54400a80450bfe 0x6600686a10d92)))) (q (q (q (w 0x6407986d900d1 0xc402286e50c1e 0x7e00686a1002a 0x11ec2da803b0921) (w 0x90405b402180ba 0x58400680110042 0x540a8805d008a 0x1a84018801f00d2)) (q (w 0x7e003850b001a 0x1a44010c0290bfd 0x1c44198596804b 0x6bc09680ab100e) (w 0x1ce4393857b0066 0x11cc240854f0c82 0x43c211852b0a5a 0x1a4400886b5108a))) (q (q (w 0x3435084e90d76 0xce00a8127042e 0x1ce201bc43307d9 0x1b9403c803d055a) (w 0xc1c1b5403b81da 0xcac164802f0b82 0x16c4106820b0b1a 0x13c429e82af0b52)) (q (w 0x4441d3838100e6 0x108c01084fd07d2 0x4435a86bf0cde 0xd04348803b0c1e) (w 0x1b240ae8051002a 0x1562017c00d0d42 0x2044165816902e2 0x16a4106820b0656)))))) (q (q (q (q (q (w 0xe9c03984f10a7a 0x57400a803b0c1e 0x8435d800d0d42 0x1a443648051005e) (w 0x1a8400a80310682 0xec0194021801a 0x8401b80150d22 0x7c018827f0682)) (q (w 0x343508007098a 0x3e439c400787a6 0x9dc22980ab00f6 0x54022800d0d8e) (w 0x863728014803f 0x3ba01bc0f30279 0xdc00c812700da 0x584010860f01f2))) (q (q (w 0x11400f805d02a2 0x1ce200cc0150062 0xe0401240218646 0x4ec010402586fa) (w 0x8041de86b903aa 0x88c22d81f48043 0x164c2c185bd0d86 0x11a408340378b1e)) (q (w 0x102201ec6b9044a 0xe941f48423006e 0xdc28a86ba806f 0xf40fb81d5025a) (w 0x189c1cc82eb00a6 0x131c08780970042 0xb0c01486b50252 0x9dc389801108a6)))) (q (q (q (w 0x14400a86c7009a 0x3435086c902ba 0xb941b581988043 0x34c197802f05c6) (w 0x172c072860f07ae 0x19bc16180290076 0x20443d685b10afa 0x16a4195818900a2)) (q (w 0x13f400a80250a22 0x1b241d2815d098a 0x84034800d0d42 0x64003800d0d42) (w 0x1c4c24640078062 0x9635086c7009a 0x794306887700b5 0x8bc0d686510342))) (q (q (w 0xa607687230336 0x12bc37783410065 0x13140148727042e 0x640188007004a) (w 0xf4c00a800d0d42 0x6600f8030800f 0xf2c28a822703ed 0xe9404b80210006)) (q (w 0x1c0f581210d92 0x1a8402680190e26 0x1b1c00682770062 0x9dc389812108de) (w 0x3435086c7009a 0xe018800703d6 0x1a415687650159 0x3cc018800d0d42))))) (q (q (q (q (w 0x1c00181ef0bfe 0x1ec06f4003802a 0x1140a880ab033a 0x6601c80ac800f) (w 0x1a44065804f07f5 0x1ab400a80fd0136 0x5200fc6850006 0x7c00186ad00be)) (q (w 0xe00186ad0002 0x5601f80350455 0x178a00fc34d0101 0x202010c5db0022) (w 0xf840e383490002 0xe001800d0a52 0x56c00981630409 0x4dc0d5805d0286))) (q (q (w 0x4e0ed8002801b 0x4c2ef800d0bc9 0xa6102822a804b 0x73c013821d0801) (w 0x6ac09b80050246 0x4c2f2832d00ba 0x15a012c02504fe 0x100c13f800504b6)) (q (w 0x4c00185df004a 0xc0ec8003069e 0x260048694804b 0x9e3eb80b90939) (w 0x125a017c0fb0d2d 0x102c001403180ba 0x1df424e4033804a 0x6e441d83c1002a)))) (q (q (q (w 0x4c2ed81510c2a 0x178400180f1004a 0x6fa00ac0130066 0x124c1f4804b08b6) (w 0x3423985e50602 0xb8419585851022 0x1cc07185a90b5e 0x12fc00584f10702)) (q (w 0x54426f85e70082 0x542e783ab00ba 0x10c2f780330bc2 0x176c00880210006) (w 0x9a005c013004a 0x1e1c115807d0e76 0xc2400585cd00c6 0x3c400980250bb6))) (q (q (w 0x4c01985e10006 0x35a005c0130bbe 0x17b401280030086 0x2e00985df0016) (w 0x4c012840b0bc1 0x2c001834b0006 0x20c005c00303b2 0x2c00c80a8801b)) (q (w 0x4e07986d88023 0xc005809b00b1 0x3c003c00b000e 0x561a58002801f) (w 0x1c303814d0005 0xe043ba804a8033 0x1b942fd80dd0c16 0x9fc02280130022)))))))) (q (q (q (q (q (w 0x28402086070032 0x1a6c34e800f0016 0x35a008c00d000e 0x44351801904fe) (w 0xc007851f000e 0x2041a7840a800f 0xa007c003002a 0x1e0078007059a)) (q (w 0x2c00684490055 0x10c016400f800e 0x1c0058003001a 0x1b3406084cc8023) (w 0x3400580030022 0x3a003c081000e 0x2c07e80ad008a 0xe00181d9000e))) (q (q (w 0xc0f340078046 0xc0da80168017 0x3e00181c8801b 0x24a008c00300fd) (w 0xc25140138006 0x5e00181b0802b 0xe1200cc0030959 0xc0ff40218006)) (q (w 0x96001809c8047 0xc72013c0030a91 0xc2ce402b8006 0xce00185a4805b) (w 0x7201ac00309b5 0xc08c401d8006 0xe60018094806f 0x61a01dc0030239)))) (q (q (q (w 0xc048403d8006 0xfe22786908007 0x202004c0090d21 0xac115404186ae) (w 0x3a015c015006a 0x3e00a8013006e 0x5c01d803d0055 0xd9400385dd0027)) (q (w 0xac009868c8057 0x5c00281d08057 0xac00381dd000b 0xd6c00e402b8082) (w 0x2cc0088032803b 0x205c00a802d002e 0x17ac35086ad031e 0xf84008c0070056))) (q (q (w 0x5c00180b28057 0x9fc0058011004a 0x9fc0a940038056 0x44001800707c2) (w 0xe00881390102 0x7c003834b0bd5 0x4cc2f5400b8006 0x1c0024011800e)) (q (w 0x2c1a483e0800b 0xe2001c0810006 0xc2003c0150002 0xa2005c2fb02a2) (w 0x9ac37b87d70962 0x43200fc43510be 0x65401e800b01fe 0xc00f851f02a2))))) (q (q (q (w 0xc1b3840a8017 0x2c08d803e803f 0x14050801f0026 0xf4c01780030002) (w 0xc00081c70006 0x1e00380028017 0xc205834f0015 0x2c00380110aa2)) (q (w 0x60018001038e 0x4d40cf8213015d 0x64006822b0042 0x2400d8015001e) (w 0x1b22001c001002e 0x8c0008003003a 0x7743644003838e 0x8c0008003000a))) (w 0x4e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h75 h81 h91 h96 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755770 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1541 96),Z2593,Z3960⟩,⟨Z496,Z1841,(R u120 Z2840 120),Z4107⟩,⟨Z825,(R u120 Z2057 120),(R u121 Z3137 121),Z825⟩,⟨(R u85 Z1111 85),Z2345,Z3775,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1599,Z2650,Z4003⟩,⟨Z565,(R u101 Z1892 101),(R u57 Z2929 57),Z4130⟩,⟨Z927,(R Z2164 u108 108),Z3232,Z927⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2380,Z3854,(R u120 (R u96 Z1217 96) 120)⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1703 65) 101),(R u120 Z2685 120),Z4036⟩,⟨(R Z670 u69 69),(R u101 Z1939 101),(R u57 Z2951 57),Z4157⟩,⟨(R Z985 u81 81),(R u44 Z2224 44),Z3394,(R Z985 u81 81)⟩,⟨Z1313,Z2421,Z3896,Z1313⟩⟩,⟨⟨Z378,Z1765,(R u120 Z2790 120),Z4083⟩,⟨Z779,Z2011,(R u57 Z3001 57),Z779⟩,⟨(R Z1041 u92 92),(R u44 Z2240 44),Z3654,(R Z1041 u92 92)⟩,⟨(R u85 Z1475 85),(R (R Z2482 u108 108) u128 128),Z3931,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,Z2618,Z3969⟩,⟨Z500,Z1854,Z2850,Z4113⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2093 121),Z3155,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),Z2359,Z3782,(R u21 Z1144 21)⟩⟩,⟨⟨Z160,(R u96 Z1646 96),Z2662,Z4015⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1898 101),(R u121 Z2934 121),Z4135⟩,⟨(R Z933 u81 81),Z2168,(R (R Z3258 u123 123) u128 128),(R Z933 u81 81)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2390,Z3873,(R u120 (R u96 Z1223 96) 120)⟩⟩,⟨⟨Z190,Z1749,(R u120 Z2690 120),Z4040⟩,⟨Z713,(R u37 Z1959 37),(R u57 Z2956 57),Z4166⟩,⟨(R u28 Z1007 28),(R u44 Z2228 44),Z3508,(R u28 Z1007 28)⟩,⟨(R Z1338 u92 92),Z2427,Z3913,(R Z1338 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1798,(R u120 Z2794 120),Z4087⟩,⟨Z792,Z2042,(R u57 Z3013 57),Z792⟩,⟨(R u85 Z1064 85),Z2276,Z3668,(R u85 Z1064 85)⟩,⟨Z1496,(R u57 Z2490 57),Z3935,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1583 96),Z2639,Z3981⟩,⟨Z504,Z1867,(R (R u120 Z2907 120) u128 128),Z4121⟩,⟨Z901,(R u121 Z2106 121),Z3181,Z901⟩,⟨(R u85 Z1166 85),Z2367,Z3787,(R u85 Z1166 85)⟩⟩,⟨⟨Z175,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2677,Z4022⟩,⟨Z619,(R u37 Z1907 37),(R u121 Z2942 121),Z4140⟩,⟨(R u91 Z967 91),(R u44 Z2179 44),Z3265,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2411,Z3878,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z293,Z1753,(R u37 (R u21 Z2716 21) 37),Z4045⟩,⟨Z735,(R u101 Z1986 101),(R u121 Z2976 121),Z735⟩,⟨Z1027,(R u44 Z2232 44),Z3525,Z1027⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2434,Z3920,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z459,Z1808,Z2804,Z4098⟩,⟨(R u96 Z813 96),Z2048,(R u44 (R u28 Z3071 28) 44),(R u96 Z813 96)⟩,⟨Z1076,(R u101 Z2311 101),Z3713,Z1076⟩,⟨(R u96 Z1527 96),Z2562,Z3940,(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 Z1588 96),(R Z2645 u123 123),Z3995⟩,⟨Z508,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2911 120) u128 128),Z4125⟩,⟨Z923,Z2152,(R Z3207 u128 128),Z923⟩,⟨(R u85 Z1171 85),Z2372,Z3820,(R u85 Z1171 85)⟩⟩,⟨⟨Z180,(R u37 (R u1 Z1677 1) 37),Z2681,Z4029⟩,⟨Z651,(R u101 Z1933 101),Z2946,Z4149⟩,⟨Z972,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3321,Z972⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2415,Z3882,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z309,Z1758,(R u101 (R u85 Z2746 85) 101),Z4079⟩,⟨(R Z771 u75 75),(R u101 Z1996 101),(R u121 Z2980 121),(R Z771 u75 75)⟩,⟨(R Z1036 u92 92),(R u44 Z2236 44),Z3569,(R Z1036 u92 92)⟩,⟨(R u28 Z1409 28),Z2463,Z3927,(R u28 Z1409 28)⟩⟩,⟨⟨Z488,Z1813,(R Z2829 u56 56),Z4102⟩,⟨(R u96 Z820 96),(R u120 Z2053 120),(R (R (R (R Z3103 u92 92) u108 108) u123 123) u128 128),(R u96 Z820 96)⟩,⟨(R u85 Z1107 85),Z2325,Z3758,(R u85 Z1107 85)⟩,⟨(R u96 Z1537 96),Z2588,Z3949,(R u96 Z1537 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1542 96),Z2594,Z3961⟩,⟨Z497,Z1847,(R u120 Z2841 120),Z4109⟩,⟨(R u21 (R u1 Z836 1) 21),Z2059,(R u121 Z3138 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1112 85),Z2348,Z3776,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1634 96),Z2651,Z4006⟩,⟨(R u44 (R u28 Z585 28) 44),(R u101 Z1894 101),(R u121 Z2931 121),Z4131⟩,⟨Z929,(R Z2165 u108 108),Z3233,Z929⟩,⟨(R u96 Z1219 96),Z2382,Z3861,(R u96 Z1219 96)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z4037⟩,⟨Z694,(R u101 Z1941 101),(R u57 Z2952 57),Z4159⟩,⟨Z989,(R u44 Z2225 44),Z3458,Z989⟩,⟨(R Z1335 u92 92),Z2424,Z3897,(R Z1335 u92 92)⟩⟩,⟨⟨Z379,Z1773,(R u120 Z2791 120),Z4084⟩,⟨Z781,Z2020,(R u57 Z3002 57),Z781⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2241 44),Z3658,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1478 85),(R (R Z2484 u108 108) u128 128),Z3932,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1569,Z2627,Z3971⟩,⟨Z501,Z1863,Z2858,Z4114⟩,⟨Z883,(R u121 Z2096 121),Z3158,Z883⟩,⟨(R u85 Z1156 85),Z2361,Z3783,(R u85 Z1156 85)⟩⟩,⟨⟨Z172,(R u96 (R Z1653 u92 92) 96),Z2663,Z4017⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1901 101),(R u121 Z2939 121),Z4136⟩,⟨(R Z934 u81 81),(R Z2169 u108 108),(R (R Z3259 u123 123) u128 128),(R Z934 u81 81)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2392,Z3874,(R u120 (R u96 Z1226 96) 120)⟩⟩,⟨⟨Z261,Z1750,(R u120 Z2691 120),Z4041⟩,⟨Z721,(R u37 Z1961 37),(R u121 Z2973 121),Z4167⟩,⟨Z1012,(R u44 Z2229 44),Z3515,Z1012⟩,⟨(R Z1340 u92 92),Z2428,Z3915,(R Z1340 u92 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1799,(R u120 Z2795 120),Z4092⟩,⟨(R u96 Z806 96),(R u120 Z2043 120),Z3052,(R u96 Z806 96)⟩,⟨(R u85 Z1066 85),Z2299,Z3689,(R u85 Z1066 85)⟩,⟨Z1500,(R u121 Z2516 121),Z3937,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R u91 Z1584 91) 96),(R Z2641 u123 123),Z3983⟩,⟨Z505,(R Z1868 u108 108),(R u120 Z2908 120),Z4122⟩,⟨Z920,(R u121 Z2109 121),Z3204,Z920⟩,⟨(R u85 Z1167 85),Z2368,Z3789,(R u85 Z1167 85)⟩⟩,⟨⟨Z176,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u120 Z2678 120),Z4023⟩,⟨Z621,(R u37 Z1909 37),(R u121 Z2943 121),Z4143⟩,⟨Z968,Z2196,Z3267,Z968⟩,⟨(R u121 Z1268 121),Z2412,Z3879,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z295 u69 69),Z1754,(R u101 (R u85 Z2736 85) 101),Z4047⟩,⟨Z736,(R u101 Z1987 101),(R u121 Z2977 121),Z736⟩,⟨Z1028,(R u44 Z2233 44),Z3563,Z1028⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2435,Z3922,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z471,Z1809,Z2806,Z4099⟩,⟨(R u96 Z815 96),(R u120 Z2049 120),(R (R (R Z3100 u92 92) u123 123) u128 128),(R u96 Z815 96)⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),Z3716,(R u85 Z1103 85)⟩,⟨(R u96 Z1529 96),Z2563,Z3941,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 Z1589 96),(R Z2646 u123 123),Z3997⟩,⟨Z510,(R u101 Z1889 101),(R u57 Z2922 57),Z4126⟩,⟨Z924,Z2160,(R Z3208 u128 128),Z924⟩,⟨Z1180,Z2373,Z3825,Z1180⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1678 1) 37),Z2682,Z4031⟩,⟨(R Z665 u69 69),(R u101 Z1934 101),(R u57 Z2947 57),Z4151⟩,⟨(R u91 Z979 91),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3328,(R u91 Z979 91)⟩,⟨(R u121 Z1280 121),Z2416,Z3883,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z349 u69 69),Z1761,Z2753,Z4080⟩,⟨(R Z773 u75 75),(R u101 Z1998 101),(R u121 Z2981 121),(R Z773 u75 75)⟩,⟨(R Z1037 u92 92),(R u44 Z2237 44),Z3570,(R Z1037 u92 92)⟩,⟨(R u28 Z1410 28),Z2465,Z3928,(R u28 Z1410 28)⟩⟩,⟨⟨Z489,Z1814,(R u120 Z2837 120),Z4103⟩,⟨Z821,(R u120 Z2054 120),Z3105,Z821⟩,⟨(R u85 Z1108 85),Z2329,Z3759,(R u85 Z1108 85)⟩,⟨(R u96 Z1538 96),Z2589,Z3951,(R u96 Z1538 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1544,Z2615,Z3963⟩,⟨Z498,Z1848,(R u120 Z2842 120),Z4111⟩,⟨(R u21 (R u1 Z842 1) 21),Z2064,(R u121 Z3143 121),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1128,Z2356,Z3778,Z1128⟩⟩,⟨⟨(R Z139 u75 75),(R u96 Z1635 96),Z2656,Z4011⟩,⟨Z602,(R u101 Z1895 101),(R u121 Z2932 121),Z4132⟩,⟨(R Z930 u81 81),(R Z2166 u108 108),Z3234,(R Z930 u81 81)⟩,⟨(R u120 Z1221 120),Z2388,Z3866,(R u120 Z1221 120)⟩⟩,⟨⟨Z187,Z1712,Z2687,Z4038⟩,⟨Z697,Z1957,(R u57 Z2953 57),Z4161⟩,⟨(R u28 Z994 28),(R u44 Z2226 44),Z3463,(R u28 Z994 28)⟩,⟨(R Z1336 u92 92),Z2425,Z3905,(R Z1336 u92 92)⟩⟩,⟨⟨Z402,Z1796,(R u120 Z2792 120),Z4085⟩,⟨Z786,Z2026,(R u57 Z3010 57),Z786⟩,⟨(R u85 Z1060 85),(R u44 Z2242 44),Z3661,(R u85 Z1060 85)⟩,⟨(R u85 Z1481 85),(R (R Z2486 u108 108) u128 128),Z3933,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1573,Z2630,Z3972⟩,⟨Z502,(R Z1865 u108 108),(R u120 Z2889 120),Z4115⟩,⟨Z897,(R u121 Z2100 121),Z3179,Z897⟩,⟨(R u85 Z1157 85),Z2362,Z3784,(R u85 Z1157 85)⟩⟩,⟨⟨Z173,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u120 Z2674 120),Z4020⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4138⟩,⟨Z936,Z2170,(R (R Z3260 u123 123) u128 128),Z936⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2401,Z3875,(R u120 (R u96 Z1228 96) 120)⟩⟩,⟨⟨Z262,Z1751,(R u120 Z2692 120),Z4042⟩,⟨Z723,(R u37 Z1969 37),(R u121 Z2974 121),Z723⟩,⟨Z1018,(R u44 Z2230 44),Z3521,Z1018⟩,⟨(R u91 Z1378 91),Z2430,Z3918,(R u91 Z1378 91)⟩⟩,⟨⟨(R u65 Z441 65),Z1800,Z2797,Z4094⟩,⟨(R u96 Z809 96),(R u120 Z2045 120),(R u44 (R u28 Z3062 28) 44),(R u96 Z809 96)⟩,⟨(R u85 Z1068 85),(R u101 Z2304 101),Z3708,(R u85 Z1068 85)⟩,⟨Z1518,(R Z2537 u81 81),Z3938,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u91 Z1585 91) 96),(R Z2642 u123 123),Z3990⟩,⟨Z506,(R Z1869 u108 108),(R (R u120 Z2909 120) u128 128),Z4123⟩,⟨Z921,Z2117,(R Z3205 u128 128),Z921⟩,⟨(R u85 Z1168 85),Z2369,Z3791,(R u85 Z1168 85)⟩⟩,⟨⟨Z177,Z1659,(R u120 Z2679 120),Z4024⟩,⟨Z622,(R u37 Z1911 37),(R u121 Z2944 121),Z4145⟩,⟨(R u91 Z970 91),Z2207,Z3270,(R u91 Z970 91)⟩,⟨(R u121 Z1271 121),Z2413,Z3880,(R u121 Z1271 121)⟩⟩,⟨⟨Z305,Z1755,(R u101 (R u85 Z2742 85) 101),Z4048⟩,⟨Z747,(R u101 Z1988 101),(R u121 Z2978 121),Z747⟩,⟨Z1031,(R u44 Z2234 44),Z3564,Z1031⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u44 Z2441 44),Z3923,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z478,Z1810,Z2823,Z4100⟩,⟨Z816,(R u120 Z2051 120),(R (R (R (R Z3101 u92 92) u108 108) u123 123) u128 128),Z816⟩,⟨(R u85 Z1104 85),(R u101 Z2316 101),Z3739,(R u85 Z1104 85)⟩,⟨(R u96 Z1530 96),Z2565,Z3943,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1595,Z2647,Z3999⟩,⟨Z511,(R u101 Z1890 101),(R u57 Z2925 57),Z4127⟩,⟨Z925,Z2161,(R Z3210 u128 128),Z925⟩,⟨Z1182,Z2377,Z3830,Z1182⟩⟩,⟨⟨Z182,(R u101 (R u65 Z1692 65) 101),Z2683,Z4032⟩,⟨(R Z666 u69 69),(R u101 Z1936 101),(R u57 Z2948 57),Z4153⟩,⟨(R u91 Z980 91),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3331,(R u91 Z980 91)⟩,⟨Z1288,Z2417,Z3884,Z1288⟩⟩,⟨⟨(R Z350 u69 69),Z1762,Z2770,Z4081⟩,⟨Z777,(R u101 Z1999 101),(R u121 Z2982 121),Z777⟩,⟨(R Z1039 u92 92),(R u44 Z2238 44),Z3593,(R Z1039 u92 92)⟩,⟨(R u28 Z1414 28),Z2470,Z3929,(R u28 Z1414 28)⟩⟩,⟨⟨Z492,Z1817,(R u120 Z2838 120),Z4104⟩,⟨(R u96 Z822 96),Z2055,(R u57 Z3106 57),(R u96 Z822 96)⟩,⟨(R u85 Z1109 85),Z2341,Z3762,(R u85 Z1109 85)⟩,⟨(R u96 Z1539 96),Z2590,Z3952,(R u96 Z1539 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1551,Z2616,Z3967⟩,⟨Z499,Z1851,Z2849,Z4112⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2076 57),(R u121 Z3144 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1140 21),Z2358,Z3780,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u96 Z1640 96),Z2661,Z4013⟩,⟨(R (R Z612 u75 75) u92 92),(R u101 Z1896 101),(R u121 Z2933 121),Z4134⟩,⟨(R Z932 u81 81),(R Z2167 u108 108),Z3237,(R Z932 u81 81)⟩,⟨(R u96 Z1222 96),Z2389,Z3868,(R u96 Z1222 96)⟩⟩,⟨⟨Z188,Z1726,Z2689,Z4039⟩,⟨Z698,Z1958,(R u57 Z2955 57),Z4165⟩,⟨(R u28 Z1000 28),(R u44 Z2227 44),Z3467,(R u28 Z1000 28)⟩,⟨(R Z1337 u92 92),Z2426,Z3909,(R Z1337 u92 92)⟩⟩,⟨⟨Z403,Z1797,(R u120 Z2793 120),Z4086⟩,⟨Z790,(R Z2034 u56 56),(R u57 Z3011 57),Z790⟩,⟨(R u85 Z1062 85),(R u44 Z2243 44),Z3663,(R u85 Z1062 85)⟩,⟨(R u85 Z1488 85),(R (R Z2487 u108 108) u128 128),Z3934,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 (R u91 Z1580 91) 96),Z2636,Z3978⟩,⟨Z503,(R Z1866 u108 108),(R (R u120 Z2906 120) u128 128),Z4119⟩,⟨Z898,(R u121 Z2102 121),Z3180,Z898⟩,⟨(R u85 Z1159 85),Z2366,Z3786,(R u85 Z1159 85)⟩⟩,⟨⟨Z174,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2676,Z4021⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 Z1906 37),(R u121 Z2941 121),Z4139⟩,⟨Z943,(R u44 Z2174 44),(R (R Z3262 u123 123) u128 128),Z943⟩,⟨Z1235,Z2409,Z3876,Z1235⟩⟩,⟨⟨Z289,Z1752,Z2693,Z4043⟩,⟨Z724,(R u101 Z1985 101),(R u121 Z2975 121),Z724⟩,⟨Z1019,(R u44 Z2231 44),Z3524,Z1019⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2432,Z3919,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R Z455 u75 75),Z1801,Z2799,Z4097⟩,⟨Z810,(R u120 Z2047 120),(R u28 Z3070 28),Z810⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2310 101),Z3712,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1519,Z2541,Z3939,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R u91 Z1586 91) 96),(R Z2644 u123 123),Z3993⟩,⟨Z507,(R Z1870 u108 108),(R (R u120 Z2910 120) u128 128),Z4124⟩,⟨Z922,Z2142,(R Z3206 u128 128),Z922⟩,⟨(R u85 Z1170 85),Z2370,Z3792,(R u85 Z1170 85)⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z4025⟩,⟨Z650,(R u101 Z1932 101),(R (R u121 Z2945 121) u123 123),Z4147⟩,⟨(R u91 Z971 91),(R (R Z2217 u108 108) u123 123),Z3276,(R u91 Z971 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2414,Z3881,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z308,Z1756,(R u101 (R u85 Z2745 85) 101),Z4049⟩,⟨Z749,(R u101 Z1995 101),(R u121 Z2979 121),Z749⟩,⟨Z1034,(R u44 Z2235 44),Z3568,Z1034⟩,⟨(R u28 Z1408 28),Z2459,Z3926,(R u28 Z1408 28)⟩⟩,⟨⟨Z486,Z1811,Z2824,Z4101⟩,⟨(R u96 Z819 96),Z2052,(R (R (R Z3102 u92 92) u108 108) u123 123),(R u96 Z819 96)⟩,⟨(R u85 Z1106 85),(R u101 Z2317 101),Z3756,(R u85 Z1106 85)⟩,⟨Z1533,Z2583,Z3947,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u91 Z1597 91),Z2649,Z4001⟩,⟨Z519,(R u101 Z1891 101),(R u57 Z2928 57),Z4128⟩,⟨Z926,Z2163,Z3211,Z926⟩,⟨(R u96 Z1213 96),Z2379,Z3835,(R u96 Z1213 96)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1698 65) 101),(R u120 Z2684 120),Z4033⟩,⟨(R Z668 u69 69),(R u101 Z1937 101),(R u57 Z2950 57),Z4156⟩,⟨(R u91 Z982 91),(R (R Z2222 u75 75) u123 123),Z3339,(R u91 Z982 91)⟩,⟨(R u28 Z1302 28),Z2420,Z3886,(R u28 Z1302 28)⟩⟩,⟨⟨(R Z352 u69 69),Z1763,Z2771,Z4082⟩,⟨Z778,(R u101 Z2000 101),(R u57 Z3000 57),Z778⟩,⟨(R Z1040 u92 92),(R u44 Z2239 44),Z3620,(R Z1040 u92 92)⟩,⟨Z1470,Z2476,Z3930,Z1470⟩⟩,⟨⟨Z495,Z1818,(R u120 Z2839 120),Z4105⟩,⟨(R u96 Z823 96),(R u120 Z2056 120),(R u121 Z3132 121),(R u96 Z823 96)⟩,⟨(R u85 Z1110 85),Z2342,Z3763,(R u85 Z1110 85)⟩,⟨(R u96 Z1540 96),Z2591,Z3958,(R u96 Z1540 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
