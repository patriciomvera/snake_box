import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2695720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 138553498501216) (lf 53330676293661) (lf 53330676293661)) (lf 139100905906333) (lf 1843297)) (node (node (lf 110512261111943) (lf 3211591) (lf 110512261111943) (lf 110512261111943)) (lf 100616656707719) (lf 12027664488512367419398) (lf 66527500738601)) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 87421711769747) (lf 138548935098396) (lf 87421711769747) (lf 87421711769747)) (lf 1098977826827436180) (lf 6510272537) (lf 16980599003))) (node (node (node (lf 10000343173) (lf 3293473) (lf 10000343173) (lf 10000343173)) (lf 123705863938201) (lf 4228243487) (lf 1859683)) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (lf 10920940888539839889416) (lf 40136939708425) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 3359103) (lf 30238650343447) (lf 30238650343447)) (lf 62125695639569) (lf 62128917192777) (lf 2007251)) (node (node (lf 51131384569883) (lf 125355600674856) (lf 51131384569883) (lf 51131384569883)) (lf 1107989974220062870) (lf 16846135515) (lf 9445872513900345131228))) (node (node (node (lf 4764852231) (lf 3260715) (lf 4764852231) (lf 4764852231)) (lf 55528894341157) (lf 1441187619047702576) (lf 1062975421309026468)) (node (node (lf 113810124972175) (lf 3228003) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 1695949) (lf 1135037413527748780)) (node (node (lf 118208171548823) (lf 125353990062096) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 132506252353737) (lf 8121131061)) (node (node (lf 8117414157133615890572) (lf 1572928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 139103322218715) (lf 141304224751841))) (node (node (node (lf 13745036271623) (lf 3522871) (lf 13745036271623) (lf 13745036271623)) (lf 1026919682362613892) (lf 1153027620096835744) (lf 1108016365720617126)) (node (node (lf 7674638256168252850312) (lf 3309933) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228259887) (lf 14832738501) (lf 62129856946225)) (node (node (lf 1677910037) (lf 131951596797976) (lf 1677910037) (lf 1677910037)) (lf 12282388627) (lf 6376054807) (lf 16577650871)) (node (node (lf 7010483411371519295630) (lf 1753174) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 95509714816837451367415836) (lf 6510338079) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 138553766936676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244535) (lf 6510321697)) (node (node (lf 92919001325701) (lf 3490121) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 113812943986823) (lf 62129453998121)) (node (node (lf 10182728842672787832836) (lf 3449251) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8781505959783715618958) (lf 16040714439) (lf 958563)) (node (node (lf 120407060603027) (lf 109961766567966) (lf 120407060603027) (lf 120407060603027)) (lf 34638307581975) (lf 8120967241) (lf 2072701))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 106115691372719) (lf 15436906723)) (node (node (lf 112710479093893) (lf 3277145) (lf 112710479093893) (lf 112710479093893)) (lf 96768366002340) (lf 99135754491495030974873608) (lf 13429788191944442740780)) (node (node (lf 47832446984211) (lf 3473791) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 2023635)) (node (node (lf 103914654638235) (lf 138550545711156) (lf 103914654638235) (lf 103914654638235)) (lf 94905178124558541550665754) (lf 14698569883) (lf 9335178535360133824700))) (node (node (node (lf 79187223900077411688054791) (lf 3178801) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 99517413531813) (lf 1441187618913386528) (lf 1892455)) (node (node (lf 927837191354310790) (lf 3391845) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686309) (lf 1679437) (lf 7584211023)) (node (node (lf 100615985488019) (lf 138548129792016) (lf 100615985488019) (lf 100615985488019)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 16980582645)) (node (node (lf 52229017165839) (lf 126456722931776) (lf 52229017165839) (lf 52229017165839)) (lf 68723570860061) (lf 123709890863261) (lf 141304224555201))) (node (node (node (lf 13745036271621) (lf 3211583) (lf 13745036271621) (lf 13745036271621)) (lf 56628003282983) (lf 125907840344261) (lf 57731273498697)) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (lf 3154436111) (lf 14832738445) (lf 13577312605488510795824)) (node (node (lf 88520954929301) (lf 92369446043676) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 52232641372183) (lf 140754200477940)) (node (node (lf 1318945) (lf 1966192) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 6376054815) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 4362592311) (lf 141302345490641)) (node (node (lf 110511187435657) (lf 3293515) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981531652230) (lf 127008023109831) (lf 108807751488355205353373736)) (node (node (lf 86321931657349) (lf 3187075) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 837756402579759250) (lf 125354929586206) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973036613654) (lf 1549304248956272712) (lf 14020088513050675216444))) (node (node (node (lf 13221798021) (lf 3375401) (lf 13221798021) (lf 13221798021)) (lf 8264866511433774596240) (lf 105015642808479) (lf 107598678076773038304280612)) (node (node (lf 918828892453707908) (lf 3211615) (lf 918828892453707908) (lf 918828892453707908)) (lf 385069) (lf 114362699792580) (lf 139104396091597)) (node (node (lf 47832446984199) (lf 85771570872336) (lf 47832446984199) (lf 47832446984199)) (lf 132503030849681) (lf 132506252353743) (lf 2056371)) (node (node (lf 88521223348365) (lf 117659958689846) (lf 88521223348365) (lf 88521223348365)) (lf 16845873339) (lf 68725987057755) (lf 8255168575))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (lf 125906229469349) (lf 141300197744801) (lf 13208364209916567371846)) (node (node (lf 44533509398537) (lf 3359079) (lf 44533509398537) (lf 44533509398537)) (lf 12684992677) (lf 6241755205) (lf 13503521126143398363182)) (node (node (lf 118208171532423) (lf 100065759117336) (lf 118208171532423) (lf 118208171532423)) (lf 3959857203) (lf 5839151123) (lf 16980549813)) (node (node (lf 88521357615255) (lf 1638472) (lf 88521357615255) (lf 88521357615255)) (lf 35738221912093) (lf 1135030266232520860) (lf 141303419248833))) (node (node (node (lf 40134926016521) (lf 3473729) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 125358017413317) (lf 62129454243881)) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (lf 7449468943) (lf 5436465223) (lf 132507192107185)) (node (node (lf 87971199107220) (lf 109961632350236) (lf 87971199107220) (lf 87971199107220)) (lf 11363716799950764785684) (lf 1108007568553951430) (lf 17181909236)) (node (node (lf 18144022437905) (lf 125358687682646) (lf 18144022437905) (lf 18144022437905)) (lf 106115557138589) (lf 123710025195679) (lf 3383707)))) (node (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (lf 123705863954577) (lf 4228341815) (lf 1153045214564941984)) (node (node (lf 7379382255801213173892) (lf 3342673) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727649128487) (lf 1035941177416278150) (lf 62129722662957)) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695672361) (lf 62127843418185) (lf 13651140117477859147826)) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 1794139) (lf 141304224653501))) (node (node (node (lf 2617319431) (lf 3522857) (lf 2617319431) (lf 2617319431)) (lf 55528357437477) (lf 35738356260913) (lf 107598678076773038304034852)) (node (node (lf 9961593105864873598982) (lf 3375457) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532079) (lf 114362699776136) (lf 139104127590573)) (node (node (lf 100615582834835) (lf 109960827043856) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766673) (lf 132505178579145) (lf 9224480056518695862450)) (node (node (lf 8117288054694580748428) (lf 131953610063926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845856923) (lf 53332555702301) (lf 210014908956734))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (lf 125905692565637) (lf 869299194305052832) (lf 1108016365720846534)) (node (node (lf 6493974569610265067656) (lf 3506535) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 14027432133) (lf 131957436235982)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405043) (lf 14430134419) (lf 16712130775)) (node (node (lf 122608365609119) (lf 126457259802696) (lf 122608365609119) (lf 122608365609119)) (lf 68723570810925) (lf 6510338139) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (lf 10847144912193109417990) (lf 56630151028807) (lf 66528037642341)) (node (node (lf 14161240211) (lf 3539313) (lf 14161240211) (lf 14161240211)) (lf 11879702671) (lf 7449731143) (lf 132507057660081)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 1108007568553853078) (lf 8389615675)) (node (node (lf 53330676293663) (lf 125359358771296) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 122610245099679) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 7084401006900703232156) (lf 6510338141)) (node (node (lf 84122371432581) (lf 3227975) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 12027736550504854511622) (lf 57731139051561)) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 16040730831) (lf 1153054011731607728)) (node (node (lf 102815008792731) (lf 92369580261406) (lf 102815008792731) (lf 102815008792731)) (lf 9002857884217955877012) (lf 8120885321) (lf 16980598971))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 96111964126363120197550110) (lf 6913040483)) (node (node (lf 95118293082253) (lf 3178841) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929608) (lf 5436416071) (lf 68726792429613)) (node (node (lf 30238247673863) (lf 3383707) (lf 30238247673863) (lf 30238247673863)) (lf 62126769446929) (lf 53331750363153) (lf 2007219)) (node (node (lf 51129505521685) (lf 126455112319016) (lf 51129505521685) (lf 51129505521685)) (lf 9076653868811560468630) (lf 14832853147) (lf 9445872513900345131196))) (node (node (node (lf 2617434119) (lf 3309867) (lf 2617434119) (lf 2617434119)) (lf 55528894275589) (lf 1441187619047702560) (lf 1099004218327990436)) (node (node (lf 783713206245908614) (lf 3309923) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094009381) (lf 1794253) (lf 1957999)) (node (node (lf 100615582834823) (lf 126453501706256) (lf 100615582834823) (lf 100615582834823)) (lf 132503030800529) (lf 123709085524113) (lf 8389566565)) (node (node (lf 1302559) (lf 117660629778496) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 123709890977949) (lf 141304224751809))) (node (node (node (lf 22541129293831) (lf 3391803) (lf 22541129293831) (lf 22541129293831)) (lf 1026919682631049348) (lf 1613893) (lf 9076870067985174806694)) (node (node (lf 7674638256168252833928) (lf 3342701) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719375) (lf 15906480325) (lf 62129856913457)) (node (node (lf 18143619768329) (lf 136349643374616) (lf 18143619768329) (lf 18143619768329)) (lf 12550824083) (lf 5839052823) (lf 2039929)) (node (node (lf 8191075032088930599054) (lf 1835104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187765) (lf 6376087639) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 131956831289446) (lf 88521357631641) (lf 88521357631641)) (lf 4362592315) (lf 12986944728738600452128)) (node (node (lf 110511187370117) (lf 3162443) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 127008023060679) (lf 66527500509225)) (node (node (lf 86321931657363) (lf 3473785) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 13893165199) (lf 958515)) (node (node (lf 120409073885339) (lf 1294366) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973036711974) (lf 6510157849) (lf 68726792364093))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 106115691372703) (lf 1876069)) (node (node (lf 112711552966797) (lf 3293529) (lf 112711552966797) (lf 112711552966797)) (lf 92919873962120) (lf 114912455614661) (lf 139104396091621)) (node (node (lf 30238650327047) (lf 3506559) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 123709085573321) (lf 2023603)) (node (node (lf 121506840682651) (lf 105565330604086) (lf 121506840682651) (lf 121506840682651)) (lf 12819341499) (lf 16846119067) (lf 9445872510601273245884))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 106115691421873) (lf 61029942616103)) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 5436448837) (lf 7584210991)) (node (node (lf 118208171532435) (lf 85772107743256) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 16712114405)) (node (node (lf 86441664369572614550798358) (lf 131954281152576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977645) (lf 139103322218653) (lf 141303956250849))) (node (node (node (lf 22541666164741) (lf 3375425) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546759) (lf 112713432342661) (lf 57731273498665)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (lf 33538661720085) (lf 12617996332616565440534) (lf 140754200477940)) (node (node (lf 18144022470673) (lf 2031736) (lf 18144022470673) (lf 18144022470673)) (lf 139100906021045) (lf 6375989279) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 138555109113976) (lf 88521357598865) (lf 88521357598865)) (lf 35738356146207) (lf 141302345490593)) (node (node (lf 110512261177481) (lf 3342667) (lf 110512261177481) (lf 110512261177481)) (lf 1384489) (lf 118211393151111) (lf 1941613)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 1712209) (lf 811091)) (node (node (lf 981871590655615122) (lf 126454441230366) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 1549291054145536024) (lf 14020088509751603462204))) (node (node (node (lf 7231862348606289805445) (lf 3408169) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624773776) (lf 864796144299262110) (lf 107598382910851810972958756)) (node (node (lf 25840603766799) (lf 3244383) (lf 25840603766799) (lf 25840603766799)) (lf 163831125229612) (lf 936859236700815496) (lf 139104396091565)) (node (node (lf 84023517438318590189256710) (lf 86871082516496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 123709085573265) (lf 1859795)) (node (node (lf 121506840682637) (lf 123157516910646) (lf 121506840682637) (lf 121506840682637)) (lf 12819325083) (lf 53332555816989) (lf 7449862207))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (lf 125905424130181) (lf 106115557105825) (lf 13208364209916567371814)) (node (node (lf 82208726765350394861289480) (lf 3408231) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11611185293) (lf 7315497029) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 105563317338136) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 6107586579) (lf 16443547829)) (node (node (lf 105014166282395) (lf 117661166649416) (lf 105014166282395) (lf 105014166282395)) (lf 68723839311917) (lf 1135028616763637916) (lf 1157563659344281792))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (lf 56628540137479) (lf 112163609419908) (lf 66527500755017)) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122137102) (lf 6376005711) (lf 141303419363537)) (node (node (lf 84122707067016) (lf 1277980) (lf 84122707067016) (lf 84122707067016)) (lf 11363716796102272647188) (lf 999917328870719638) (lf 2056315)) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472885) (lf 123710025162959) (lf 3522823)))) (node (node (node (node (lf 4630683653) (lf 3440927) (lf 4630683653) (lf 4630683653)) (lf 123708011454623) (lf 4228341791) (lf 9445746397716005126304)) (node (node (lf 7379454313395251101828) (lf 3227987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786647049) (lf 1035945575865442438) (lf 68727060930637)) (node (node (lf 810733704834072708) (lf 3441021) (lf 810733704834072708) (lf 810733704834072708)) (lf 62126769446957) (lf 62128917192781) (lf 2023669)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 1107989974220161190) (lf 6376104027) (lf 141304224522429))) (node (node (node (lf 4764803079) (lf 3162411) (lf 4764803079) (lf 4764803079)) (lf 29139809902597) (lf 35738356162593) (lf 130307497435301)) (node (node (lf 87420906365063) (lf 3408225) (lf 87420906365063) (lf 87420906365063)) (lf 12483674284) (lf 647245) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 1179664) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 114912724066449) (lf 2007157)) (node (node (lf 8117414157133615939732) (lf 136351656640566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 68725987057693) (lf 210014103650366))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (lf 125906229436549) (lf 1153027620231151792) (lf 1108016365720846502)) (node (node (lf 7674566190327676371080) (lf 3539303) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707709976289488437388) (lf 14832771277) (lf 131957436039342)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550840499) (lf 14698569875) (lf 16712130743)) (node (node (lf 87421577519247) (lf 131954818023496) (lf 87421577519247) (lf 87421577519247)) (lf 68723570810909) (lf 6510338135) (lf 3195139))) (node (node (node (lf 110510650499207) (lf 3227973) (lf 110510650499207) (lf 110510650499207)) (lf 100617059377319) (lf 56630687899719) (lf 62129454227529)) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 7449862223) (lf 1153054011731837136)) (node (node (lf 32437673631771) (lf 126454307012636) (lf 32437673631771) (lf 32437673631771)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 1007707)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 103915996946589) (lf 122609976598687) (lf 3293455))))) (node (node (node (node (node (lf 141838207991812) (lf 3211543) (lf 141838207991812) (lf 141838207991812)) (node (lf 53330676293657) (lf 131956697071716) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 53332690051153)) (node (node (lf 92918464454789) (lf 3293511) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774343) (lf 118211393167559) (lf 66528037642313)) (node (node (lf 29138736029701) (lf 3408249) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14027448463) (lf 1153054011597390000)) (node (node (lf 120407194837147) (lf 100066161770526) (lf 120407194837147) (lf 120407194837147)) (lf 1098981675319459988) (lf 5839069209) (lf 16846119099))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 106115691405495) (lf 194620404039779)) (node (node (lf 112710479126669) (lf 3211609) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331913224) (lf 4899512329) (lf 13429734148748914294828)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 91882494582086001678942224) (lf 62127843385361) (lf 2056439)) (node (node (lf 51131384602653) (lf 131952670539816) (lf 51131384602653) (lf 51131384602653)) (lf 4228358203) (lf 14967070931) (lf 9445872513900345000124))) (node (node (node (lf 4764917767) (lf 3326251) (lf 4764917767) (lf 4764917767)) (lf 10773132750418941878276) (lf 11806208975238779502624) (lf 9003074083391570215076)) (node (node (lf 927828394321764486) (lf 3342691) (lf 927828394321764486) (lf 927828394321764486)) (lf 7315234853) (lf 1794255) (lf 7584211047)) (node (node (lf 118207768879239) (lf 131951059927056) (lf 118207768879239) (lf 118207768879239)) (lf 132504104607889) (lf 132505178546321) (lf 8389566517)) (node (node (lf 52229017165851) (lf 123158187999296) (lf 52229017165851) (lf 52229017165851)) (lf 33539064504349) (lf 139103053766813) (lf 141304224686305))) (node (node (node (lf 22541666164743) (lf 3522875) (lf 22541666164743) (lf 22541666164743)) (lf 1368103) (lf 55530505183301) (lf 62129454243941)) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 13758931085) (lf 13577312605488510992464)) (node (node (lf 1677910025) (lf 138548666662936) (lf 1677910025) (lf 1677910025)) (lf 1482805) (lf 52232641470535) (lf 206716307144808)) (node (node (lf 8191210140627843104918) (lf 1867876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 6376087583) (lf 3318163)))) (node (node (node (node (lf 9798992004) (lf 3375385) (lf 9798992004) (lf 9798992004)) (node (lf 88521357631633) (lf 136354877866086) (lf 88521357631633) (lf 88521357631633)) (lf 35738356211759) (lf 141302345490653)) (node (node (lf 110512261111941) (lf 3195211) (lf 110512261111941) (lf 110512261111941)) (lf 819750800968704134) (lf 118210990497927) (lf 108807751488355205487820872)) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 16040845519) (lf 1007715)) (node (node (lf 120407194820755) (lf 117658348077086) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973036711958) (lf 8120967193) (lf 14020088513050675347548))) (node (node (node (lf 11074183301) (lf 3227943) (lf 11074183301) (lf 11074183301)) (lf 123708011454609) (lf 106115691307167) (lf 59930430971941)) (node (node (lf 918828891648401540) (lf 3342681) (lf 918828891648401540) (lf 918828891648401540)) (lf 96768366002312) (lf 110514274869385) (lf 132507057823949)) (node (node (lf 47830836371463) (lf 3539327) (lf 47830836371463) (lf 47830836371463)) (lf 106114751783057) (lf 132505178595529) (lf 2056419)) (node (node (lf 86322065875085) (lf 109963377180726) (lf 86322065875085) (lf 86322065875085)) (lf 12685107379) (lf 9224371956933029675162) (lf 8255299679))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (lf 125905692598437) (lf 106115691421857) (lf 61029808365639)) (node (node (lf 26940249612297) (lf 3457381) (lf 26940249612297) (lf 26940249612297)) (lf 11879686285) (lf 6241787981) (lf 7449927759)) (node (node (lf 118209782145171) (lf 86871619387416) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 1728595) (lf 16712114357)) (node (node (lf 86441664369572614550798350) (lf 136352327729216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738221977629) (lf 139103053652125) (lf 141303956250817))) (node (node (node (lf 40134925950981) (lf 3408193) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 125907571875973) (lf 66528037642343)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 4228243471) (lf 8707854109071898083468) (lf 13577312604388730732592)) (node (node (lf 720660063086346376) (lf 100066027552796) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 122609976631495) (lf 16712122612)) (node (node (lf 35736342749213) (lf 2064508) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021021) (lf 105784551419033653416149022) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 3162395) (lf 4630585349) (lf 4630585349)) (lf 106113677910169) (lf 4362592303) (lf 1153045214564942032)) (node (node (lf 110512261243017) (lf 3211601) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 127008023044231) (lf 68727060930661)) (node (node (lf 99516071190661) (lf 3375485) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 62128917192783) (lf 811059)) (node (node (lf 981886983952629915) (lf 131951999451166) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 1549304248285069336) (lf 139105067180221))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 860289795624386718) (lf 107598678058756990325784612)) (node (node (lf 43432789811215) (lf 3318163) (lf 43432789811215) (lf 43432789811215)) (lf 1433773) (lf 110514207752328) (lf 132507057627309)) (node (node (lf 84023517546408279781031942) (lf 92368640737296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 97318390276241) (lf 132505178595473) (lf 1859763)) (node (node (lf 121506572181645) (lf 125356540198966) (lf 121506572181645) (lf 121506572181645)) (lf 16845889723) (lf 68725718605853) (lf 210014909087838))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (lf 99517413499013) (lf 141300197728417) (lf 13208337187768711561254)) (node (node (lf 82209907429036952849055752) (lf 3424615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218149) (lf 7315628109) (lf 132507192058031)) (node (node (lf 118209782145159) (lf 109961363914776) (lf 118209782145159) (lf 118209782145159)) (lf 3959873587) (lf 1522266157846519826) (lf 1135043461982748852)) (node (node (lf 88521357582479) (lf 123158724870216) (lf 88521357582479) (lf 88521357582479)) (lf 68723839311901) (lf 1135030266232406172) (lf 1157563658807279808))) (node (node (node (lf 79791760533807327459983364) (lf 3522881) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10846928735012546469894) (lf 125358017388676) (lf 66527500754985)) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 7449747535) (lf 141303419363505)) (node (node (lf 87971199107208) (lf 117658213859356) (lf 87971199107208) (lf 87971199107208)) (lf 93091568025196665124454420) (lf 1108007568553951382) (lf 1024123)) (node (node (lf 35736342749201) (lf 131955757547606) (lf 35736342749201) (lf 35736342749201)) (lf 106115557073053) (lf 123710025162911) (lf 3178761)))) (node (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 4228309039) (lf 1153045214564843680)) (node (node (lf 1155085) (lf 3277139) (lf 1155085) (lf 1155085)) (lf 57727649128485) (lf 1646665) (lf 68727060930605)) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 53331750395921) (lf 2056437)) (node (node (lf 33537051025429) (lf 1376296) (lf 33537051025429) (lf 33537051025429)) (lf 1107989974220161174) (lf 6376087635) (lf 139104664527037))) (node (node (node (lf 1543626759) (lf 3195179) (lf 1543626759) (lf 1543626759)) (lf 55528894308389) (lf 35738221944865) (lf 1099008066820260036)) (node (node (lf 113809185431687) (lf 3490145) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 745549) (lf 1080994217999302828)) (node (node (lf 87421443301511) (lf 117657408552976) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833297) (lf 132506252353741) (lf 8389599349)) (node (node (lf 8117414157133615939724) (lf 138550679928886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 68725718491165) (lf 1720442135247568958))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 810742502202318980) (lf 1153027620231151776) (lf 1071983720075411622)) (node (node (lf 7674638247921714299016) (lf 3178857) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 15906513101) (lf 131407076245678)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 1761367) (lf 16577781975)) (node (node (lf 122606218076311) (lf 136352864600136) (lf 122606218076311) (lf 122606218076311)) (lf 68723570745373) (lf 53332690001951) (lf 3227907))) (node (node (node (lf 92919001325703) (lf 3293509) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 56630687948871) (lf 62129454227497)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 7449731087) (lf 1153054011731837104)) (node (node (lf 50029859676187) (lf 131951865233436) (lf 50029859676187) (lf 50029859676187)) (lf 1098981675319574692) (lf 6510272585) (lf 1007675)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971885) (lf 1008928926708908190) (lf 3457297))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 136354743648356) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 6510321745)) (node (node (lf 110510650499205) (lf 3342663) (lf 110510650499205) (lf 110510650499205)) (lf 100617059360903) (lf 127007486189767) (lf 66528037642281)) (node (node (lf 29139004465157) (lf 3424633) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 14966972615) (lf 1007733)) (node (node (lf 102814874558611) (lf 105563719991326) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 8120885273) (lf 138555311210682))) (node (node (node (lf 10000375941) (lf 3227941) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 106115691405471) (lf 15504023779)) (node (node (lf 112711552868493) (lf 3227993) (lf 112711552868493) (lf 112711552868493)) (lf 792726454291169416) (lf 7047094345) (lf 13429788193594314162220)) (node (node (lf 30238650327059) (lf 3441023) (lf 30238650327059) (lf 30238650327059)) (lf 91882494649641645491191824) (lf 62128917192721) (lf 2023651)) (node (node (lf 88521223397525) (lf 1474612) (lf 88521223397525) (lf 88521223397525)) (lf 4094124083) (lf 14967070875) (lf 9445872513899808129212))) (node (node (node (lf 4765048839) (lf 3457327) (lf 4765048839) (lf 4765048839)) (lf 10773348923201055662084) (lf 1441187619047604256) (lf 1099008066820014244)) (node (node (lf 927837190414786694) (lf 3375461) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 14631420108) (lf 62129856897103)) (node (node (lf 118209782161559) (lf 136349106503696) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497320616) (lf 132506252353681) (lf 7852564533)) (node (node (lf 52229017165847) (lf 125357211287616) (lf 52229017165847) (lf 52229017165847)) (lf 68723570860085) (lf 139103322218701) (lf 141304224686273))) (node (node (node (lf 40134925950983) (lf 3277117) (lf 40134925950983) (lf 40134925950983)) (lf 30239724216359) (lf 1459208065542299652) (lf 66527500755045)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 15906611405) (lf 13577312605488510992432)) (node (node (lf 10330320810210796666888) (lf 86871887822876) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538661834789) (lf 52232641470487) (lf 140754200477940)) (node (node (lf 8191210140627843072142) (lf 1884262) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472891) (lf 6376054863) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211743) (lf 123710025212065)) (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 127007083520135) (lf 108807751488355205487591464)) (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 16040714383) (lf 1007699)) (node (node (lf 120409073901723) (lf 123155906297886) (lf 120409073901723) (lf 120409073901723)) (lf 1396146124410372118) (lf 8120770585) (lf 14020088513050675347516))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (lf 7084274890716363292816) (lf 105015911309471) (lf 107598678076773038304280644)) (node (node (lf 918828892453732493) (lf 3178845) (lf 918828892453732493) (lf 918828892453732493)) (lf 96768365985928) (lf 114912455614601) (lf 132507057823917)) (node (node (lf 47832447049751) (lf 83572547584016) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 114912858284177) (lf 2056403)) (node (node (lf 103914386186389) (lf 1490998) (lf 103914386186389) (lf 103914386186389)) (lf 12685107355) (lf 1810525) (lf 8255299647))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 106115691323553) (lf 61029808136231)) (node (node (lf 44532435656713) (lf 3539301) (lf 44532435656713) (lf 44532435656713)) (lf 15906250925) (lf 7315529805) (lf 7449927727)) (node (node (lf 100615985488007) (lf 92369177608216) (lf 100615985488007) (lf 100615985488007)) (lf 3691421747) (lf 6107619411) (lf 16980549861)) (node (node (lf 86441664369572614550765582) (lf 138551351017536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311925) (lf 1008927827197264028) (lf 141303956119745))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 125907840311429) (lf 62129454243913)) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 1695823) (lf 141303419363565)) (node (node (lf 720660063086346376) (lf 105563585773596) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363716799950764785700) (lf 122609976533143) (lf 17181909238)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 106115557138605) (lf 123710025195735) (lf 3547567)))) (node (node (node (node (lf 4630618117) (lf 3244315) (lf 4630618117) (lf 4630618117)) (lf 123705863954585) (lf 4362592287) (lf 1013431976714698912)) (node (node (lf 6198790635083801870468) (lf 3293521) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241189) (lf 963883583378350214) (lf 62129722662989)) (node (node (lf 99516339626117) (lf 3391869) (lf 99516339626117) (lf 99516339626117)) (lf 26941055115281) (lf 53331750395977) (lf 679987)) (node (node (lf 981886983818403986) (lf 136350046027806) (lf 981886983818403986) (lf 981886983818403986)) (lf 135802505322663) (lf 12691900407449786056728) (lf 139105067049149))) (node (node (node (lf 1543577607) (lf 3457321) (lf 1543577607) (lf 1543577607)) (lf 29140078370853) (lf 1581121) (lf 107598678076771388835266596)) (node (node (lf 9961593105863934074886) (lf 3342687) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532077) (lf 114362699792520) (lf 139104127590605)) (node (node (lf 87421443301523) (lf 100065222246416) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 123709085556937) (lf 1728691)) (node (node (lf 6936696433977169445004) (lf 126456051843126) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824091) (lf 68725987057741) (lf 210014909087806))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (lf 125906229502117) (lf 141300197630113) (lf 13208364209916567142438)) (node (node (lf 114910844690577) (lf 3457383) (lf 114910844690577) (lf 114910844690577)) (lf 15906349229) (lf 6241755149) (lf 132507191861423)) (node (node (lf 6715326495144419672198) (lf 1245208) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 14698602707) (lf 16712130791)) (node (node (lf 122606352326807) (lf 125357748158536) (lf 122606352326807) (lf 122606352326807)) (lf 33538661785629) (lf 1826911) (lf 3162371))) (node (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (lf 10847144907794660253702) (lf 1630279) (lf 57731273269289)) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 6375989319) (lf 141303419347121)) (node (node (lf 87971199090824) (lf 123155772080156) (lf 87971199090824) (lf 87971199090824)) (lf 11363716799950764670996) (lf 1108003719927611542) (lf 8389615707)) (node (node (lf 53328528793617) (lf 136353804124246) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472877) (lf 123710025097375) (lf 3293453)))) (node (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (lf 106113677893785) (lf 4228309023) (lf 1153045214430625952)) (node (node (lf 9887797121271134789636) (lf 3359063) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929636) (lf 44535120453701) (lf 62129722466349)) (node (node (lf 30238247673875) (lf 3539325) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 62127843418129) (lf 2007267)) (node (node (lf 51129237069845) (lf 117659019165736) (lf 51129237069845) (lf 51129237069845)) (lf 1107986125593821334) (lf 14967087323) (lf 139104127525053))) (node (node (node (lf 2617368583) (lf 3244331) (lf 2617368583) (lf 2617368583)) (lf 55528088969221) (lf 11806208975238779502624) (lf 1099008066820260004)) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 181425459019852) (lf 1135039063399170220)) (node (node (lf 100615985504407) (lf 123154966773776) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 123709085556881) (lf 8121131109)) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 12839366271999406604316) (lf 141304224751857))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (lf 1026915284316102788) (lf 1153027620231053472) (lf 1108012517094375590)) (node (node (lf 7674638256168252850316) (lf 3260777) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719399) (lf 14027432077) (lf 1974385)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 12550856883) (lf 6376054855) (lf 16577781943)) (node (node (lf 122608365592719) (lf 138551887888456) (lf 122608365592719) (lf 122608365592719)) (lf 95509714830349899919622172) (lf 6510338127) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 56630687883271) (lf 66527500738633)) (node (node (lf 29138736029715) (lf 3539315) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 14027448519) (lf 1085498367919390896)) (node (node (lf 10404369013426366930962) (lf 136349911810076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1098981675319574676) (lf 8120967255) (lf 8255135803)) (node (node (lf 53328528777233) (lf 136354475212896) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971869) (lf 1004422578034032798) (lf 3522833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28560f6840f0885 0x278a50bc58913a1 0x286e4f08a198afe 0x1dc50ec0830019) (w 0xe6439583a0943f 0xdec39183848733 0x45c12a83fb06f7 0x28861ac839c8743)) (q (w 0x288e08b824f06f5 0x107c512c7750f71 0x28a638787b8944f 0x28ae03f808b0019) (w 0x23c4464c9191191 0x28be3a98474945b 0x1e9e3d5871d0f4d 0x215a3d5c923113d))) (q (q (w 0x17845134a319246 0x28d648c89169467 0x28de27284e1037d 0x1906320871f0c8d) (w 0xacc20e82670715 0x1f7c411883f048e 0x143eb87dd0fb2 0x1cac39a865a8c8f)) (q (w 0x28ee36287b69473 0x69e0d380ed0321 0x1ee451ec7110719 0x29062f884c6947f) (w 0xd3c1c64a438bee 0x1262523c12f148b 0x29262b985750eba 0x2454525c9231241)))) (q (q (q (w 0x293e3c887b9149b 0x294609b813d0019 0x15ce2b987290af1 0x23c22bcc5f3090a) (w 0x1b943c68a53946a 0x295e081837094ab 0x29663f889210f75 0x27a44f686ab13c9)) (q (w 0x1d343a88a1294b7 0x1f0c3e089c494bb 0x28043e789ce94bf 0x1c943d04a0194be) (w 0x298610b817494bf 0x109e213842d0575 0x1942216c21502e9 0x248c4814a638c46))) (q (q (w 0x29644354a659242 0x265c10d89cc94b3 0x24644364a6793fe 0x1dc438d876e94d3) (w 0x1dc6489888c8edf 0x29ae1158215131d 0x150430a4a6d82ea 0x1fc447d871894df)) (q (w 0x1fc449087b891f7 0x24244274a7190d6 0x1fac45d860a94e7 0x29de33686ea94eb) (w 0x261a536ca6d1389 0x5d4536822b042e 0x29e6518884a94db 0x1aac31e4a7b8716))))) (q (q (q (q (w 0x29fe3f8884a94fb 0x22f2540c48b0cbd 0x29a442648bd917e 0x2a161b6843f1507) (w 0x24ac543c8bd0c15 0x2a2e3b0839c9513 0x1ed2546c48b0aed 0x29ec1b94a8f8eea)) (q (w 0x2a46008837294f7 0x15d2549c7490ed5 0x1dd43db4a958bea 0x2a662468572952f) (w 0x1dd454dc4110f71 0x2a7e142805c953b 0x111a550c92310d5 0x2a8e49087f110d6))) (q (q (w 0x87c4b34aa58f6e 0x2aa64918914954f 0xdda555ca3110d5 0x10fc385886f14e6) (w 0x1cac1bf4a85950a 0x20164028132955b 0xe2a557c3330575 0x111a174c2ed05d2)) (q (w 0xd0423042ed8822 0x2ace42b838a9563 0xdca55ac5410c3d 0x1c2c1b64ab7869e) (w 0x248c477436d86ee 0x26a255cc8d106ef 0x1eda4d4c74d0e92 0x1aac3d34abb8e22)))) (q (q (q (w 0x1f963f28808957b 0x1e9a404c74913d5 0x1d444d34abf94b6 0x2b0e3628a769583) (w 0x12fc42188b51121 0x1d643b54ac58566 0x2b26140839e958f 0xdfa565c75b0ed5)) (q (w 0xd0422d4acd86ba 0x2b46246800c959f 0x1d44569c3f30f49 0xacc3f4884495ab) (w 0x29ee1a78a7a908b 0x25cc4e0821f02e9 0x2b66390857695af 0x2b6e3ac848d0eda))) (q (q (w 0x2b7642689191209 0xe7256fc2810731 0x1c5431a4ae186c2 0x2b963c182ba95c7) (w 0x25cc573c113134d 0x2bae36287ba95d3 0x12da576c723073d 0x202a577c4b509b2)) (q (w 0xb2415d480b8fd2 0x2bce48c884c95e3 0x173457ac6b10f4d 0x2be6246857695ef) (w 0xdfa57dc3610019 0x9ec1cc4afd87fe 0x2a86550892095ff 0x1122580caa30f75)))))) (q (q (q (q (q (w 0x8ac4e04b039506 0x1cdc2bb4b0593c6 0x88410f89c4960f 0x2c2e30987a49613) (w 0x2c36110820b131d 0x241a587c6930f4d 0x2c4e4378b119212 0x2c5e2238b158eca)) (q (w 0x15ca58cc5ef1531 0x248c4684b1b8bea 0x1ee258fc8c7163b 0x1aac37d4b218ef6) (w 0x1ca439b839e9647 0x2c9e38887b8964b 0x782594c7810b59 0x11441ce4b2b81da))) (q (q (w 0x2cbe2e38614965b 0x2482421c8430565 0x1eec53b837786ee 0xddc3db4b318d8a) (w 0x2cd614282ac9667 0x1c0a59bc5090db9 0x2bec1cf4b398fa2 0x2cee141875f091e)) (q (w 0x141c2cf84e1098d 0x1e8259ec61d0c3e 0x6242d64b3f8e46 0x1b0c3dd4b418ab6) (w 0xe343f588589687 0x1d0455b834f109a 0x87c0898176968b 0x2d2609d800c968f)))) (q (q (q (w 0x29444c54b4b828a 0x2d3e3b0839e969b 0x2bf61ac875115f9 0x2d460a181390019) (w 0x11825a9c3410559 0x110a5aac21f07f2 0x29cc48d4b579556 0x2d6e484891a96b3)) (q (w 0x2d761b68b590f21 0x8f418f8b0306d9 0x2d7e20884429607 0xdc442687eb10da) (w 0x16ec3c84b61869e 0x16862d0873896c7 0x27445b2c48b13c1 0x2440b74b678b16))) (q (q (w 0x2dae3ba879096d3 0x5d25b6c1ff0c15 0x1dd43c74b6f8122 0x2dce526878e96e3) (w 0x28ca5baca311229 0x1e425bbc7f11242 0x24545bcc4430c12 0xe2c42b892310d6)) (q (w 0x2dee1e787750822 0x2dd41c54b7d8e8a 0x2dd63ba84110f22 0xe2a527c775149d) (w 0x1fc442b8b7f8822 0xd3c1b7884b1703 0x246c5bc4b83847a 0x213c3f587ed10da))))) (q (q (q (q (w 0x21ac2214b79909a 0x5c449081e90fe2 0x2de41b680fd0f72 0x292420385d70eea) (w 0x2e0c4d78147073a 0xf3c4ab89e5047a 0x1d343a589ed134e 0x1c84391873b0e92)) (q (w 0x2de602d82650eda 0x27943e6869513d1 0x18da5c1c78f1382 0xa8434a8715094a) (w 0x8f434189e906de 0x27044e889e50f9a 0x1fb4419884f1196 0x2e0c48b891b0fd6))) (q (q (w 0x1d244f6874b0e76 0x1162252c74d134e 0x3231bc2fd05ea 0x2e1608886838216) (w 0x18dc146814702e2 0xf6c4e08973043e 0xa4c13284a5077a 0x1d344d3874913da)) (q (w 0x1db43a489ed0eea 0x16c5bc875712ae 0x2d9c5b289e10922 0x2d5c1c544a58eae) (w 0x29a448b4b578822 0x2caa5bcc44314d3 0x1ee4063800d080e 0x5d42eb808f0112)))) (q (q (q (w 0x50410a8a4902e2 0x29263ba8a331316 0x16c41ec83c71589 0x1e3c36586c90b6e) (w 0x23bc48a86e50f1a 0x19ec52489210fe2 0x1f344f485210d2a 0x2dec4e889c10eea)) (q (w 0x9fc4d7834f13ca 0x27b44d3899d0506 0x1cec3a4874d0e96 0x12944ab876d0e42) (w 0x2784248805b04ca 0x12963ab8b6716ca 0x29261a78b7b1381 0x20ca252c4a50edd))) (q (q (w 0x5ca5b2c84d1232 0xdc408e8b6781fa 0x1fb442b884f071e 0x2e0c48a891b0fe2) (w 0x444006484f869e 0x2b5c10f817701d6 0x25442783db12e6 0x1d344d3874b0e76)) (q (w 0x87c4b9484f886e 0x18de1de83db0c6e 0x18dc5c18b5906dd 0x213c4ce828d047a) (w 0x99452484370eea 0xd3c3a589e50e76 0x27443a689a7135e 0x18de2c089570afa))))))) (q (q (q (q (q (q (w 0x28ac427c11102ed 0x28aa524c13916a2 0x29240ba81710216 0x27044b9821f1493) (w 0x15aa5bdc3cf07b6 0x101c389839d023a 0x24844658a250c62 0x246c3f887ed113e)) (q (w 0x1a5433e8b83122a 0x1f344f487750bb6 0x29d23f6c9e5086e 0xdb425c884d0a26) (w 0x17740bb80fd005e 0x4e45a8898b1456 0xc7449d45dd827e 0x101c04880fd150a))) (q (q (w 0x17741ce817502e2 0x29244b985bb0402 0x180c3dc45dd96f6 0x245c1b787110f22) (w 0x1fc43f58921109a 0x227e221886b10da 0x292641a890910dd 0xe7409f84171315)) (q (w 0x17740f4889f080e 0x8f45bd87ed1382 0x279431b8283133a 0x1cec3a6874b134e) (w 0x15f44e884770e46 0x12942c0876f12ae 0x27b43b6875700b6 0x1d243b644a58eae)))) (q (q (q (w 0x12963ab84a50bbb 0x18de1768b8110d5 0x247a3f6c7850e71 0x7e44a6489f8fde) (w 0x12fc3b888e694eb 0xa7a542c6d111cf 0x24244504b7b846a 0x7e420b84469143)) (q (w 0x218444f878e9703 0x249c484885a913f 0x2e0e3dc838b10b7 0x1441f89010fb9) (w 0x190c16a86be970f 0xff415d4b898c7a 0x20d648488349717 0x2e2a5c6c29f11e6))) (q (q (w 0xd3c1b74b8b87d6 0x1fc63f88ab2971f 0x2ace0c285c50b59 0xe2a5c8c6b70c79) (w 0xd3c1c54b938e2a 0xfb420082ba972b 0x10063f487e687db 0xdfc21782d10575)) (q (w 0x1f9e1ac8a210702 0x1fa608b810f0019 0xa7a566c10f1599 0x2e6633e8b97847a) (w 0x2bf25cdc35f0575 0x1dd43c64b9d822e 0x2e862088b94973f 0x1dd42f0841f1705))))) (q (q (q (q (w 0x2e96212845c9747 0x26e25d3c74b0ecd 0x1e425d4c9b50d2a 0x2a0c2214bab96f2) (w 0x1e3a5d7c371175b 0x1d142248bb194d2 0x1a743c74bb3879e 0x222645f8888976b)) (q (w 0x204a5dbc6e10f1d 0xfd421348138fde 0x2ee6107846108be 0x125ddc74d0ed1) (w 0x116a3eec7df0fba 0x7923efc2fd05ea 0x17844c641838306 0x4741c84bbd8bb6))) (q (q (w 0x1fb62ab87ec977f 0xe725e0c4d30f19 0x2f161448bc39736 0x20e25e3c35906f9) (w 0x1fbc43048398fde 0xaea5e5c38b1793 0x1fbc42a4bcd84fe 0x2e1e5c382b28fdf)) (q (w 0xaca5e7c257178d 0x1c34317483f907e 0x223e44784be97a3 0xaea5e9c3e30575) (w 0x23d25eac3fb07d2 0xc7c5cc48f591ee 0x2f66168837e97af 0x7025edc7111535)))) (q (q (q (w 0x1ae431f4bdd8142 0x2f86090839097bf 0x1f5e3ec87d70009 0x20da3ecc41f17c1) (w 0x245c5b5483791ee 0x2f8e4368be18fd6 0x6142634be596be 0x2fa61af83ba97cf)) (q (w 0x190a5f5c40f0721 0xd3c1c74b7b96f6 0x2fbe2f0898a97db 0x2d5c208870b1755) (w 0x1c8c1ce4bf18eea 0x2fd605180de97e7 0x245c1b887110f21 0x20523f5c7eb109a))) (q (q (w 0xd341ce48159222 0xcf619e80de909b 0x20c248bc18101f5 0x215e42b8bf79246) (w 0x78a5fcc20b02e1 0x103c5ca40ed81da 0x2eb65d6836e97f7 0x1ce25fec6950f19)) (q (w 0x1e3a1dbc3b9076e 0x22c21dcc69d07b2 0x31a3b8c4bf0ee2 0x2540bb48b185fe) (w 0x300618e844897ff 0x1db2601c3db12dd 0xfbc5e94c058e9a 0x1ed41bb86e697a7)))))) (q (q (q (q (q (w 0x3026365830f180f 0xe42605ca7906e1 0x2f9a606c4471556 0x290c0f381e50a16) (w 0x30462fa8616981f 0xa7a609c4ff0c2d 0x7ec2244c159072 0x105c3dc4c1787aa)) (q (w 0x4fc1ce4c198bd2 0x307638a86309837 0x21544658c1f86e6 0x247c48d88771212) (w 0x308617f80c890ab 0xdf2599cb330dcd 0xb3c3d187310592 0x309636287b49847))) (q (q (w 0x5f60bd817d1589 0x1ed4613c3770dd5 0x30ae48489269853 0xbdc21982b7068d) (w 0xad415b8432985b 0x1d343e78ac6985f 0x30ce5ad88ca9863 0x15c261ac5f30ae1)) (q (w 0x15da61bc5570bde 0x1d840a68c398ab2 0x30f60a6800c9877 0xf961f283f50575) (w 0x1e3c1facaa911a1 0x1d0c31186950ca6 0xd6c12f837c9553 0x16c1cf4c3f856e)))) (q (q (q (w 0x142436d4c4180b2 0x1b343678ac49887 0x1b9c55c8650988b 0x3126313865a988f) (w 0x2354373890911e5 0x312e17e828e91e7 0x313639b8b25073a 0x23ce34a88f30ca5)) (q (w 0x312a627c04d02e9 0x15dc1cf839d1882 0x1b145544c4b828e 0x1b144794c518eea) (w 0x8c1c048f38c46 0x289a629c11502ee 0x1c441c94c558bd2 0x23dc493885d0f7a))) (q (q (w 0x1ef646a88d71212 0x194262bca2d0dcd 0x10a41f24c598d8a 0x2e9262dc45f08c2) (w 0xcec19782bb07ca 0x1b143734ba598b6 0x317e386865098bb 0x21dc38a88610725)) (q (w 0x31543de892d0ca6 0xe4e20f812f0bd2 0x1ef62e385370c3d 0x2482430c9091195) (w 0x30ac46a48cb94fe 0x29fe3ba8c289243 0x109a1bcc3790c89 0x30a622e84610676))))) (q (q (q (q (w 0x187246bc8f711ad 0x17cc30e4c2b8bea 0x172430f4c618a62 0x17bc2e1861898c7) (w 0x23465fb88d098cb 0x5f25fbc08b109d 0x1a543c740b38166 0x175c2038a2482fb)) (q (w 0x233647b88cc98cf 0x31a60ba802102e1 0x1d5c635c74b0ed9 0x31be3e5876e98db) (w 0x117a638c11306f5 0xcec15d4c7385ea 0x117423084250852 0x31de144839a98eb))) (q (q (w 0x462483cb5b120d 0x2d6e3e487a50b96 0x12ca63cc4250575 0x8c1bd4c7b88c6) (w 0x19d44ec4c7d8042 0x1cf44f64c7f8d16 0x320e35587a29903 0x32164f486c513cd)) (q (w 0x197a578c2f715e1 0xd6c5784c87809e 0xe16230837f070a 0x32263c68a530dd9) (w 0x322e38f873506f9 0x323638f87350701 0x12647c4dd0c3d 0x17bc2b944018802)))) (q (q (q (w 0x189c3ae865e9923 0xef4203845c9927 0x325e1978bd2992b 0x32662148c730735) (w 0x2f4a64dc28b073d 0x3276230845f0852 0x79a1c9c6c50725 0xeac2194c9f817e)) (q (w 0x1d4c12d83809943 0x3296289861c9947 0xe7a653c3010735 0x32a61ac8a2105fa) (w 0x32ae39287830576 0x31da656c6230ca5 0x1d7c5104c778ebe 0x28846548ca0995f))) (q (q (w 0x32c624784b69943 0x56a5eccbd90701 0xe62659c009000e 0x251265ac265080e) (w 0x21d265bc31f063a 0x24b4222887590ee 0xe6417f81e69973 0xbd41cc4cbb8862)) (q (w 0x32fe3118654997b 0xb241a34cc188f6 0x32a43f38ca09987 0x14423f3c35906fe) (w 0xc844f44ca18182 0x150425b4cc59276 0x13402980d8998f 0x86c213845e9993)))))))) (q (q (q (q (q (q (q (w 0x333649087ba9997 0x186246ac90911a9 0xf9c15d49098bae 0xae42024ccf87ee) (w 0x189c32c4cd1856a 0x10a465e845e99a7 0x33563618662997b 0x105c3ba8cb91831)) (q (w 0x207e43b881e99af 0x331a5b9cb731449 0x1dd460c4cd9891e 0x283c1ea897a99b7) (w 0x337e43a844699bb 0x2a8e66d84171545 0x3386345868713b5 0x327664e8c9718e9))) (q (q (w 0x338e1f7833b08c1 0x33963d0872d0c89 0xe161f9838508b9 0x56e1ac835d02b5) (w 0x97a673c5e91449 0x3082674c02905a6 0x14c4584c2180a6 0x33ae3a68bc69163)) (q (w 0x2ada676c75b1441 0x20459a4ab78e82 0x2f7e3a78bde966b 0x2fca60dc75b1835) (w 0x1d5c3b64bf38eb6 0x33063348cc099df 0x2faa53dc74114f5 0x1d3c6724beb825e)))) (q (q (q (w 0x308e1fe8c2299cb 0x2f1255fc789157d 0x1d1c42a4bc58ebe 0x303e1088c0e90ab) (w 0x3142479c66511e5 0x1ca46264c518cca 0x2aa63328aa8989b 0x123f1c7e30009)) (q (w 0x1f8400247db8fb6 0x1263f98048800b 0xaca3f0c83b0565 0x210415947f3907a) (w 0xbce42382f28567 0xea241dc8630751 0x222c25f43a990ca 0x210644684be907b))) (q (q (w 0x12fa423c891097d 0x226c2aa44bf9126 0x155644e855490c7 0x1892432c8c10c49) (w 0x230c312488b918a 0x223647e87188c4b 0x206238cc8ff0e31 0x246441d48199246)) (q (w 0x223648c888c9077 0xbca3fec8f70ff9 0x22fc40842f391ee 0x207645f881c9023) (w 0x1223ffc8770ffd 0x21dc1d4404990ee 0x21de48888e48753 0x20f23f0c9110fc1))))) (q (q (q (q (w 0x244c412483d9222 0x1f6e48987da904b 0x21023f9c9130fe5 0x240440148419226) (w 0x209e48088269007 0x21ea416c9011059 0x2404441487b9202 0x224648088a69107)) (q (w 0x2192431c90110c5 0x23ac46f48659202 0x1647580049127 0x1fda159c8eb0565) (w 0x22d43fd47f7916a 0x208645a88208ff7 0x221243ec8b510f9 0x22d444b4885916a))) (q (q (w 0x226e45a88aa912f 0x211a3f1c8b50fc5 0x1d446114847916a 0x229e5e28398913b) (w 0x307a455c7611895 0x2c5422448b5847a 0x291c555843e917f 0x8f431c443f881e)) (q (w 0x8f4571836e9183 0x231620b8b169187 0x260246fc07f19b1 0x275a472c3cd079e) (w 0x2e1a475c68b0d02 0xdc411d835306a2 0x8c12f48f786da 0x230a47ec38117b2)))) (q (q (q (w 0x230e3a38af31192 0x23fe2a0846d0971 0x1fbc4308c1d06dd 0x1a543c7891f1236) (w 0x24063a2823d0cfa 0x2446207812f0719 0x197a0bec74302f9 0x246614189138ebe)) (q (w 0x248e4968bc90719 0x4bc1a7841f18aa 0x1ab429e86fa95c7 0x1af416b87a4978b) (w 0xd2e17b834a983b 0x72c0be81a10f19 0x24b4492881f146a 0x1dd42f4841f18aa))) (q (q (w 0xb2413141a18d2a 0x2cd61428b350556 0xdc260fc41f148d 0x308e1a7876515ba) (w 0x22fa625cb130885 0x312c3b24cd9879a 0x2742678c4171897 0x1cfc4f24cf38b06)) (q (w 0x2c5e1918b1699eb 0xe0258acb151429 0x1a144eb4cf7849e 0x19fc4d64cf98cf2) (w 0x19fc4e84cfb936a 0x19e44f44cfd93ca 0x19e45054cff93ca 0xf544b54d018cce)))))) (q (q (q (q (q (w 0x30743d0496b879e 0x1cf439f8a08983b 0x341629886149a07 0x73a0d0c7430341) (w 0x73c05a81cb0166 0x2d61e6843e8167 0x1c3442888cd0c61 0x1d1c33e890106de)) (q (w 0x31e221fc695047a 0x118422e832d0672 0x341e214845e98f3 0xcb663c8ccf065a) (w 0x31e6052853b01c5 0x10fe4808711087d 0x240617b830301b1 0xd6c684c02d06f9))) (q (q (w 0xbdc15d8c3f987e 0xe14230845d113a 0x343643c84669a17 0xdf427382d50d79) (w 0x1c9439587a30f4a 0x1e941678ae49a1f 0x9bc5c34ae58f4e 0x1d446854d1184d2)) (q (w 0xb5412f4d0b87e6 0x1cc41be837f005a 0xdfa689c7a70f4a 0x1f7261fc35b187e) (w 0x17645904d15823e 0x145428d84be9a2f 0x346e34b86e49a33 0x32b268ec72f0aed)))) (q (q (q (w 0x48451f4d1f84da 0xc7c2244d21883e 0x34962c689ea9a47 0x1e042fc85571565) (w 0x15640a580fa9567 0x349e087818106ba 0x34a642388e10d51 0x47c695c3570719)) (q (w 0x34be215839c9a5b 0x34c63b0835902a6 0x34ce343867d140d 0x1e9269ac05f0549) (w 0xacc4334d378f06 0x97a1f0c3e110cf 0x175c3dc4d398592 0x195269dc5750ee6))) (q (q (w 0x17843dd4d3d84da 0x188c62c4d3f883e 0x11dc2458a0d1a83 0x3516388838a9a87) (w 0x3626a3c26b071d 0x1ee26a4c0bb0146 0x48c68a4d4b8836 0x25c4245897a9a2b)) (q (w 0x353e090838c9a9b 0x18ba54cc1511531 0x1dd40be4d518d2a 0x35564f689e51aa7) (w 0x15ca57cc15115f1 0x1de43c84d578bf6 0x1d0c34a8b9e9ab3 0x357613382a29ab7))))) (q (q (q (q (w 0x357e0a581510019 0x1eda61ec1551879 0x35146b0c2e105ca 0x21226b1c2e105be) (w 0xc9e19388498fc2 0x35963ae848b0ae1 0x21fa6b3c2c10d4d 0x6c6b4c4670802)) (q (w 0x35b61ac837e9ad7 0xe2a6b7c7150ca9 0x11432a4d7185c2 0xb9416f8cac808b) (w 0x35d6466890a9ae7 0x35de3a883f31ad9 0x119a022c0430089 0x188c3174d798996))) (q (q (w 0x35f60bf81cc9af7 0x35fe3a883f3178d 0x360626884d50c71 0x359c6c1c84511c5) (w 0x36163be87b89acf 0x122c32c4d878816 0x362e20584429b13 0x325e8cbd10f1d)) (q (w 0xb8c6be4d8d8062 0x35f600c82a085c7 0x8fe11f806b0549 0x28826c7c75113d9) (w 0x54c1d14d918ec2 0x11dc2eb85729b27 0x34a6cbc11d1b2b 0x104c22340b98172)))) (q (q (q (w 0x104e3be87b681a7 0x1a926ccc6210c69 0x1b426cdc84711c2 0xf0c6c548ed91da) (w 0x1b54144865a9b17 0x111c52482a29b3b 0x367e27081c09493 0x1d8424681550aed)) (q (w 0x368e43a84429b43 0x110a6d2ca710885 0x17142634da790de 0x1e0c3d44da98b9a) (w 0x292c5ed838c9b57 0x30cc3174bdb9462 0x1d0c35084cb0f1a 0x347c27c86549b5b))) (q (q (w 0x36be13686230cd6 0x15ca6d8c48b096d 0x36d608e8db388ee 0x36de2968539098d) (w 0x1e8a5bccb7916d5 0x1acc3d14db98f06 0x36f615d8b8b1b77 0x2eaa6dfcbc911b5)) (q (w 0x110a5d5c5bb07aa 0x17644234bb19762 0x17644474dc18bbe 0x1c243194dc38bbe) (w 0x1fc63f888308c67 0xaea6e2c58b13a1 0x197a6e3c33b065e 0x131a6e4c57b0e66))))))) (q (q (q (q (q (q (w 0xcc406f4dcb890a 0x21ac518838c9b9b 0x103c2f08bda9b9f 0x374e23584b89ba3) (w 0x1ddc3c64dd58a76 0x29a653484489baf 0x12da6ecc48b0ae5 0x14bc25b4ddb80f6)) (q (w 0x12d26eec4c7090a 0x37865778ddf88ea 0x2f6a6f1c14b0019 0xc041464bdb8822) (w 0x37526f2c65f0cb2 0x151425b4dd5810e 0x2bbc2a54de780f6 0x942584de9896e))) (q (q (w 0x11d42584deb896e 0x37be2ab84c69bdb 0x37c620b85e11601 0x3012524c26d1491) (w 0x37d66928df38eb2 0x15ca684cd0906fd 0xa543734bbf977e 0x37de47a8631195a)) (q (w 0x37e624681550ae5 0x182a6fdc5590019 0x2940e04dfd8a26 0xcc405f80de9bff) (w 0x380620b8b008663 0x1daa6facdf513c1 0x140c36d4e038f86 0x34e18880d29c0b)))) (q (q (q (w 0x1202703cd73088d 0x9cc1c74e09808e 0x20fc3f18d151c17 0x13c43284e0d9086) (w 0x7c06f4e0f89ea 0xf3c3c74e1181c2 0x175426185d09c27 0x175645e890c8ba3)) (q (w 0x187270ac7cd0edd 0x38662fb8e178a56 0x386e362877514a9 0x7940f18303018d) (w 0x387e26285f11c3b 0x301a710c88d1249 0x2a4a603c6c50eea 0x4bc0d04a938f82))) (q (q (w 0x13a40da80b08343 0x36c07082cd004e 0x1a543ba8b32836b 0x22c08a8176859b) (w 0x1f243a8838489d3 0x2c2e3078b0a870b 0x1e82599c75b1525 0x2c04d4e238d56)) (q (w 0x31a40b881750236 0x333c6e38d069c4b 0x326a63acc7507ce 0x51c0b84c9b8ebe) (w 0x17cc02784989c4f 0x2a52714c5750aee 0x1346434e2b8282 0x335666a87ba990f))))) (q (q (q (q (w 0x15d2716c6930c5d 0xa1c1cc4e2f828e 0x16ec1ed8a4e9c63 0x31d63e38c74949f) (w 0x444719c08302ed 0x380e3a48e029c6b 0x1d2471bc7bf0ed5 0x51c59285769c73)) (q (w 0x38f629386ec9c77 0x15dc2ba85070931 0x39063ac85591c7f 0x84c721c13d02e9) (w 0x11e43284e4580ee 0x178457544798d8e 0x292c62a4e47882e 0x5c4025817698ab))) (q (q (w 0xbfc3af828e9c93 0x31e06381e69c97 0x393635782570c7d 0x196a3b4c7570ed1) (w 0x18fa727c659094a 0xbd406c4e518c4e 0xc146534e53817e 0x395602b828e994f)) (q (w 0x395e3ab86271c9d 0x354631187431aa1 0x30941bbc3770dc9 0xbd41474e598d8a) (w 0x1c1272ec3991cb7 0x24843db4e5f8a82 0xcb6116832c9cc3 0x18c2731c3fb179d)))) (q (q (q (w 0x6e2732c6230cca 0x18720ebc1d703ba 0x28c44814e678a82 0x39ae208838c9cd3) (w 0x1862736c3cf087d 0x2244274e6f8f9e 0xdfc1ae8d8c9ce3 0x2edc3db4e7386f6)) (q (w 0x2d7e1008b5e976f 0x35d43174e75879a 0x121c32c4e778eca 0x304e2f98c129cf3) (w 0x241273dc75d1b11 0x79a5f0c76517c2 0x14cc30e45058a0a 0x39fe10a81709cfb))) (q (q (w 0x64a740c21f02e1 0x15da741c21f042a 0xfe43d34e858eba 0x3a2604a81729d0f) (w 0x37b2546c75d1519 0x15043588ded9bd6 0x7c0b74e8b9cbe 0x233a746c1110382)) (q (w 0x141c2bb4e8f8fde 0x84c5b44e918aea 0x3a561a78d4e9d27 0x2daa74bcbc9148d) (w 0x373c2214e99923e 0x3a7618e84469d37 0xdfa74fc48b15dd 0x1f3c3b74ea18e9a)))))) (q (q (q (q (q (w 0x32960f48ca49d47 0x15d2752c41f1d29 0x15ca753c57100b2 0x7e42234ea98926) (w 0x207442f4eab881e 0x15cc2808dee9d5b 0x1d6425b8aef0aee 0x15ea6f7c04d00ae)) (q (w 0x1f2c3b34eaf82a2 0x1aac31f47678eb2 0x3ace11086189d63 0x28b63178a2d0dc9) (w 0x2dfa75ac2110c31 0x2a7275bc8db1792 0x1d141b84eb98bb6 0x1f41564ebb869e))) (q (q (w 0x3afe1e683709d7b 0x2bba760c42708b1 0x107c1c64ec3891a 0x3b1e24784b49d8b) (w 0x3a9a711c74f1c45 0xe32764c7250e5e 0x1e9a756c1cb1d5a 0x1c1c3b24c8f991e)) (q (w 0x1862765c4111476 0x110a766c7c90456 0x17d454c4ecf83f6 0x3b4e1a783709da3) (w 0x185a76ac53d0c2d 0x11a42594ed78a6e 0x7cc2214ed98a6e 0x3b7648187649db7)))) (q (q (q (w 0x4341ae855901f5 0x2c642634edf8276 0x29945134b198af2 0x36e63558db89dc3) (w 0x17cc754c1451d51 0x3b9604588fe9dc7 0x5142468ed91631 0xb6435f4b1980fe)) (q (w 0x3b9e31386429db3 0x2ca2774c5f70c2d 0x1f245694b298bde 0x320e3a78c8295a7) (w 0x12da775c4110881 0x22c2594eed812a 0x1d7424586609ddf 0x2ed61e98bb49de3))) (q (q (w 0x494779c34f1cd5 0x35063328d409deb 0x3bde19185250dd5 0x1baa77cc2d70d7d) (w 0x15645464efb863e 0x37946f7865e9dfb 0x23f26f7c48b0eb2 0xffc55e4eff812a)) (q (w 0x3c0e13282a89e03 0x12ca782c487096d 0x5142b9807f0a02 0x3c2603f816e9e0f) (w 0x38da785c4990ae1 0x101c1d14e378e96 0x3c3e13282a29e1b 0x15d2788c1f51189))))) (q (q (q (q (w 0x150425c4f138aae 0x3c5e14182aa9e2b 0x50c78cc07f02e9 0x1ea434986ec9e37) (w 0x3c7e3e28abc9e3b 0x17f2790c7610745 0xf346784f238b3e 0x3c9e141839e9e4b)) (q (w 0x3ca6012802f02e5 0x1d84026804f1c75 0x3cb626185fc9e57 0x31aa797c5d70c2d) (w 0x1d4c1c04f318eb6 0x2540ba4f3386b2 0x3bfe77f81729e6b 0x3ea13cc82d04f1))) (q (q (w 0x3cca79bc55b0312 0xf3c2214f3984a2 0x37ac27184749e77 0x4540064f3d8962) (w 0x12546fd4f3f821a 0x37ee3ae85730aea 0x2a7e24a80bb153d 0x1b6a7a0c76118d5)) (q (w 0xd6c1be4f4385f6 0xca45574f4584a2 0x3d1e3af839a955f 0x12fa7a4c02f08e9) (w 0x2b127a5c4d50b36 0x9727a6c419083a 0xbac13a4f4f8062 0x32827a8c6510caa)))) (q (q (q (w 0x19bc23c4ca18a5e 0x81c0fc893288f3 0x29d61028a749ea7 0x2b1a7aac70b0719) (w 0xfb46d54f578e9a 0x3ac0764dab8576 0x17042ab8b2881db 0x3d661d981969653)) (q (w 0x14ac7adc537098d 0x1cbc1bc87a89ebb 0x282a1bcc7330e42 0x3d2a7afc6730d0a) (w 0xdc43c780190802 0x3127a5c36f0f22 0x22c41cc8051027e 0xb401082a69ec3))) (q (q (w 0x3d967ac81e29ec7 0x2d8e3ba83db16c5 0x15ca7b3c3d90f21 0xfe43d14f69828e) (w 0x91a7b5c71f0e5a 0x1f8c41381311a8e 0xa9a7b6c843107e 0x6c406e4f6f8596)) (q (w 0x1a5431841b181c2 0x2b260aa8ac89ee3 0x3dce1ea81ed1895 0x3dd641b890b0ec9) (w 0x3ea7bbc1ed19e1 0x7b42214f798e42 0x31261448c489ef7 0x3df62a3822901c1))))))))) (q (q (q (q (q (q (q (q (w 0x3b727bfcf2b02e9 0x1af43d14f819462 0x95c5ef4f838b8e 0x2a7e03c8a9e9f0b) (w 0x194a6c4c6271b11 0x216c3db4ccd999a 0x11ca7c4c4111f0f 0x1cbc2ba4f8b89c6)) (q (w 0x3e3e2eb8c249f1b 0x1ed27c8c22b08bd 0x3b027c9c7750bb6 0xf8c7a24ec1842a) (w 0x142424b4f958ea6 0x3e6612582ae9f2f 0x18f27cdc6870ec9 0x1d6c3b64f9d89ba))) (q (q (w 0x2c3e1de8b0e9f3f 0x110a7d0c5010c3d 0x1d7c6244fa3882e 0x1c8439188aa9893) (w 0x2fe60a08bf89f4b 0x3bf27d3c08902ed 0x140c36e4fa98276 0x11ca7d5c6fd0e0a)) (q (w 0x14f43824fad8062 0x171c6474faf8d62 0x8a42a3861c991f 0x3ece4908c249f63) (w 0x3ed60ba84510731 0x3d2276cc4eb1db1 0x199c65f4f4989c2 0x3ede3338cac997f)))) (q (q (q (w 0x398a727c7571c9d 0x1d6454a4e638ea6 0x36e63a78db8952b 0x2b22569c75115a5) (w 0x54454f4ac98ec2 0x2a7e3a98f4482a3 0x2d2460c7471181 0x1d8471d40b583da)) (q (w 0x39060058e409c77 0x2d8a069c1f501a5 0x1c59a4b638e8a 0x343e38d8d0e966b) (w 0x36b25d5c2011755 0x1d446894dad899a 0x37c60fc8df09a27 0xcb2765c66d1d95))) (q (q (w 0x1d0466c432d8f92 0x22d63a388b499b3 0x2f426dec7511b79 0x1f147454bd18e86) (w 0x197439386609d17 0x19863358d1e8cbb 0x308a59ac0811669 0x1d145274c238e82)) (q (w 0x12d40178de0949f 0x19d43408a029a3f 0x30e60758c389e8b 0x18d27dcc2491afd) (w 0x3eee311823d0e8e 0x2e1a780c5cb1e01 0xb841d280e7008a 0xe3c14f837306de))))) (q (q (q (q (w 0x2f2441c87ef172a 0xdba5c3c26d069e 0x1fbc5c3829f057e 0x2e1e136834f1072) (w 0x35cc17787f1053d 0x1fc6330826d0cd6 0x6c02280e70fc5 0x28c41b98635071e)) (q (w 0x20cc4188af31192 0x8f4311834f0e8e 0x2e1a7dec26d0cd6 0x2a461a787ef1522) (w 0x12845c3c4d308cd 0x233c31a8631002a 0x21f47de82a11522 0x19ac32a87471086))) (q (q (w 0xd3c3f8862304da 0x154c38c47f1847a 0x21ec23345538efe 0x1dfe2698719911e) (w 0x1fc43bf85531ad1 0x18c425084d30582 0x1d1c54888cf0c6a 0xa8401d829f1b5e)) (q (w 0x188c136866b0caa 0x128644588fa8077 0x1ce22a9c24306e5 0x138c3d3477f8c52) (w 0x35a62708fac9523 0x1d1c1b98e8f0c69 0x2e4e5c986529b5f 0x1942170c2e505c2)))) (q (q (q (w 0xff43d34e8f88f6 0x1c08d4fbd8d66 0xd5c1c74fbf8016 0x4547194fc18252) (w 0x4ec08681709c67 0x281433f89da9f87 0x7fc4b34fc599f2 0x7dc49841ff9266)) (q (w 0x3c9a0f7c1ff03de 0x2df20fbc7230e36 0x3e8430c41ff869e 0x3e862e587a896fb) (w 0x3f1e29e85c90c35 0x3f2616f82eb0dd5 0x15527e5c8c91169 0x373c22045558b3a))) (q (q (w 0x4ca6e7c411069e 0x3f361c6838b0086 0x3f3e02b805b0ae5 0x3f46025804f0ae5) (w 0x289c532ca650ec9 0x17d40a58dfa9fa7 0x309c3dd4fd58012 0x134c34c8ac4984f)) (q (w 0x30da7ebc6350c62 0xe4261bc75d0916 0x1ed27ecc41f025e 0x78a7edc77b0bc6) (w 0x179c5624fdd8432 0x21d42204fdf8bc6 0x14cc2634fe1923e 0x1d6471c4fe38a7e)))))) (q (q (q (q (q (w 0x3b6e20b8eda9fcb 0x3e7c3b68757136d 0x1d247278a0e9fcf 0x182a7f4cfe70e3e) (w 0x11943174feb8b72 0x1efc4f44465958a 0x1efc5654fed93da 0x2c9c0fc8bae9fdf)) (q (w 0x105c2f087b90e0e 0x1f8c41782769fe3 0x4ac175864b1fe7 0x17845ed8ba101ce) (w 0x51c50d4ff59462 0x285c04a81731fef 0x3fd43008957135e 0x1c1c3dd89eb0eca))) (q (q (w 0xa4c07e85e10f72 0x21bc588886b0032 0x7e420b8ff10886 0xf42004ff59a4a) (w 0x67c08081cb039a 0x29cc1b74ff9820e 0x2c9c3dc87071fea 0x7e46d384170bc2)) (q (w 0x1d7c6c44a73882e 0x285c4f38a1b13ca 0xa5c5ca89af0c02 0x27ac11e87650cea) (w 0x1c1c3dd86c3133a 0x28c420b85e10f72 0xdbc4378b1110d6 0x29cc221886d15e6)))) (q (q (q (w 0x1ee43838b2703f2 0x26ba14bc4170bc2 0x3a544f687491f3e 0x1d643b64a73882e) (w 0x1efc3b74da78e92 0x3fd66d389f50f7f 0x5fc2ca85231fd5 0x205c44788ad016e)) (q (w 0x148e3ee84010ff2 0x165434888931151 0x1654448888e915b 0x72a7f5c5210a36) (w 0x2002074c0e701d2 0x5fe084817f102a 0x146c020856b1fe9 0x345c514883d0fae))) (q (q (w 0x73c27e80e90032 0x178420b87bb03f2 0xfc32a8fe8902b 0x165429184a70946) (w 0x13f417887630d86 0x223c28e80b6807f 0x15ac02087dd0ff2 0x182c40a88a3007e)) (q (w 0xbc427e817f033e 0x28a46e881cb039e 0x2c743d580190e1a 0x29cc4f681f901d2) (w 0x1eec68b88191462 0x178451287b90efa 0x1a447a8403f882e 0x20fc3688241046e))))) (q (q (q (q (w 0x1a34151404191d2 0x237441180b7848e 0x8f4347862e839f 0xb9417581cf05e3) (w 0x1d402082b10d9e 0x346444784cf0a3a 0x21e43fa84f51af2 0x13f40e6404191ba)) (q (w 0x16e40cf888f039f 0x100441780410c16 0x158c09687dd0fc6 0x1eec59389110afa) (w 0x1df438687071a2e 0x3a440081090f72 0x6420b85e103f2 0x3fe40e784be8083))) (q (q (w 0x3fa20e7c5b9033e 0x223c3ee812b008a 0x182c27a84a70a2e 0x4240208595039e) (w 0x1c3436188011146 0x1ee453980190ec6 0x3a43dd8a251a2e 0x10620b85e103f2)) (q (w 0x1b3c17282f1016d 0x22b402240b78562 0x20fc3688241046e 0x22444128893016e) (w 0x132c2ca88a51152 0x3fac41e84cf0a2e 0x5fc0cf860b09ea 0x10c01b803d039a)))) (q (q (q (w 0x10443b87d7025a 0x1d8c3868707007e 0x7e40748b1d0032 0x345c40c8a3114e6) (w 0x28943dc877d0f76 0x20d445e84170bc2 0x21b443788731192 0x105c0fc844310d6)) (q (w 0x7e45d682971fe2 0x17843dc8707164e 0x7dc7cf403d882e 0xe7a020c147007f) (w 0xa0c32d40b79472 0x8f44cf40e98c4e 0x254157412d93e2 0x2b240fb8e3e82ff))) (q (q (w 0x27442be89e1028e 0x24b20e6c7230e42 0x105c01e81cf9b46 0xb2437f403d83f2) (w 0x199466641f785aa 0x1fd214bc6230d8a 0x1f8c41442f18fae 0x205c17144a3848e)) (q (w 0xb8e3f187dd1086 0x129e41f882d04e9 0x309a27ec7491fdd 0x176c3dd45178a42) (w 0x148e20084be8a3b 0x2c741c787150ca5 0x10747c38b948b2b 0x15d2346c2710d9e))))))) (q (q (q (q (q (q (w 0x1a3e2ac8761029a 0x173a348c4e11521 0x1eae3d187a70f02 0xaa23fac23d06e5) (w 0x2cfa3fcc2ad0046 0x163c4f548158e62 0x20660818972902f 0x65a412c22b0c3d)) (q (w 0x5ba07cc0f90b52 0xe722d4c1451fa2 0x20be39b8729028e 0x20d641e88af0b7d) (w 0x21ce6fd84990ae5 0xdbc1b880190945 0x96612c86408947 0x1b243da84f30dc9))) (q (q (w 0x242c47a89031496 0xad415c840290ef 0xa1424a865e8807 0xb9436848918eba) (w 0xe7413d8b9a8da3 0x328a449c75b0732 0x137430b48a3822a 0xb6405748a989ce)) (q (w 0xe345558a1485b3 0x33cc4f048ad881e 0x94017817691bb 0x1d7c79348e988e6) (w 0x1cb439a83ba9473 0xd3c092838c8777 0x3a63af80e894e7 0x3aba548c04f092d)))) (q (q (q (w 0x30544874ac9892a 0x30560a3839e967f 0x368e1a78f810719 0x37460ba80eb02ed) (w 0x28ea71fc26d1729 0x3fa65258f278eea 0x31127f5c6c50599 0x3dd41524fef8bca)) (q (w 0x3fd63ac8c6a9fe3 0x2b126d9cdb30cad 0x4ec0b84ff98d3a 0x106416387f09ff7) (w 0x2bcc1a78e3f06de 0x18c44188b1d1462 0x188c11e88331192 0x39541ce48338cd6))) (q (q (w 0x20cc14f4e558736 0x3ffe5b2836e9ffb 0x1d1c11e834f054a 0x18fc7a7863ca003) (w 0x15462a8888c9e9f 0x313a801c0570519 0x7b44624c4f80ae 0x289439e8a64a00b)) (q (w 0x40260a38174a00f 0x402e10e8b8502dd 0x3baa806c1f31189 0x2c9c1c5500f8616) (w 0x243c4818bc91496 0x105c0f98446a023 0x40565928574a027 0x25480bc13f14c1))))) (q (q (q (q (w 0x406e02c849aa033 0x18c280ec5690721 0x211280fc2c3058e 0x1102810c3bf0796) (w 0x19947f54a839506 0x408e391839a9fd7 0x9b411e87471ff9 0x24425b4ffd8cd6)) (q (w 0xd441a98d10a04b 0x3c2e7538f0aa04f 0x2f241368d6f16fd 0x35be4818b1d121e) (w 0x20161ab87db1009 0x111a03ac2f100e9 0x1cfc3b242f1840a 0x40ae0a38398a053))) (q (q (w 0x40b638d872b06f9 0x1d9438587071705 0x2f2480e4b83a022 0x10444878d6f2022) (w 0x16c24c501d84da 0x40c61b58448a05f 0x23465cb88d11959 0x8f47328b1f0fe1)) (q (w 0x1a5421f83d9078e 0xb9c5624b1f8e8a 0x40d613681fea067 0xdc41c680e70945) (w 0x5f4139834f1c7e 0x1d141e78ba1176a 0x24b43f78bc90eea 0x10447938925146a)))) (q (q (q (w 0x40e62d88c44a06f 0x247458e88611bed 0x37de31189151236 0x350281dc4071e4d) (w 0x292c81d503d88f6 0x15cc02d8c4ca077 0x28ea626d0150aea 0x24a40be86e70872)) (q (w 0x2c7446b8a3511de 0x1dd4362869511a6 0x1a6434b8ac4a07f 0x5046348dfaa083) (w 0x1d1c1b75043842e 0x10445245045847a 0x411e42d8f269493 0x11027f0cfe102f9))) (q (q (w 0x1262824cf271542 0x8f47b8504b80aa 0x20fa7b8c7450c46 0xd441b7504d9a2a) (w 0x177c36687b4a09f 0x414e0828466a0a3 0x4156137847f197d 0x1baa82bc40b0825)) (q (w 0x185a279c4f30d92 0x9ac3ee50598a86 0x1d3c3d4505b907e 0x417e18f8440a0bb) (w 0x41863bb859b0f19 0x1de63bc83c70f1d 0x2b12831c6cb107d 0x1dd46125065857e)))))) (q (q (q (q (q (w 0x41a618d8440a0cf 0x81479d506b87a6 0x41b63f9882a9e77 0x1a6c3c684cd0dc9) (w 0x242c47a8905146a 0x41b68368276899b 0x102c421506f8d96 0x317c51d5071882a)) (q (w 0x41d619188c4a0e7 0x1102837d06f0f75 0x172c7435077863a 0x99432b4e878f92) (w 0x41ee18e8cd8a0f3 0x309483ec70d0ca5 0x80466c507f8d8a 0x420e2d88ac4a103))) (q (q (w 0x194a842c1310fb9 0xdba173c2e705de 0x1fbc2208b95052a 0x201a177c8751792) (w 0x11ca002cfcd000a 0x2d9c1b84807804a 0x2d9e3b2890f0fde 0x245a7e6c4111c7d)) (q (w 0x81c74e491786c2 0x211c11c8842a10f 0x422e1018b16a113 0x423627b84f9151d) (w 0x462847c6a30f1d 0x42466bb8d7f005a 0x344a849c06f0549 0x1ed284ac3f30f92)))) (q (q (q (w 0x3c0284bc7a90ee6 0x10443db4f018f8a 0x8f41e6836ca133 0xf7e43383dea137) (w 0x219e1e5824106d9 0x2ad2847c3d3211d 0xa54656509d8f8a 0x42862a084b0a13f)) (q (w 0x2bf2851c6ab0e09 0x2d0c32e50a58226 0xfcc3e484609687 0x9e613c883ea14f) (w 0x32d683f8cb515d5 0xaea854c28b0cbd 0xe74855c4250852 0x35f60088d7ca15b))) (q (q (w 0x42be00880190549 0x42c610b82291265 0x13c627884f90dc9 0xdb2859c22b214d) (w 0x352a85ac2370796 0x1dec25f4d4b8efa 0x13e63dd87b909f2 0x1eea85bc2c10549)) (q (w 0x10646c250b98d96 0xd3c11b86469b0b 0x189447d4647847a 0x42ee1108ab48c4b) (w 0xc3e18c830f107d 0x42f64fc85cb12f1 0x42fe4ea85cb12e1 0x259a827c3c7209d))))) (q (q (q (q (w 0x42ea860c9990b96 0x85c4b350bb8b96 0x1f143e389c4a187 0x12fc26986eca18b) (w 0xf5c1b650c79a32 0x9b432b50c9846e 0x1eb43628624a197 0x1eb616282a48c4b)) (q (w 0x26e2725c0531c95 0x34aa866c9b30f8a 0x189c31e4d2b8252 0x32763e88c9ca19f) (w 0xe641ce8e4b03cd 0x392e1ac813f0856 0x1bb2868c14f0731 0x82c4c250d3863e))) (q (q (w 0x24453050d5a14a 0xd046718ccaa1af 0x25478a50d98fa2 0x934357863ea1b7) (w 0x2a9e10a8aa68d5f 0x2b947ca87831f05 0x2ac4194889d155e 0x2ac63a883f3214e)) (q (w 0x118422e8425155d 0x333c5578d069f07 0x18c2683cf8307ce 0x1c6c55650dd8c46) (w 0x437e0508032955b 0x210a3c9c3cf0f25 0x331a870c3bf0796 0x188c31a50e3812a)))) (q (q (q (w 0x2c3486189768c6b 0x82c1098930961b 0x259c10e8932a187 0x23c0bb50c3a186) (w 0x439e1a182aca1cb 0x6ea874c6950c71 0x50c56f50eb81e6 0x1d4c1288bc695bf)) (q (w 0x10c421782baa1db 0x43c616887a6a1df 0x1c0a879c7e91295 0x9041b750f58a82) (w 0xd8451c50f78796 0x8841148930a1f3 0x43f605f80daa1f7 0x43fe51c87351231))) (q (q (w 0x18c2880c32319b1 0x2ac2881c2350d26 0xa048684ab18f92 0x3e5455782aea1a3) (w 0x53c006510584a2 0x1b2c3db51078292 0x3a3c3868a3aa213 0x442e2188afe9d1f)) (q (w 0x1102886c2c506dd 0xee483887b70dc2 0x443e3ba83cf0f1e 0x1b463db86d10881) (w 0x186e3e285310c35 0xaea5d2c7d11749 0x11020c1d0ef0306 0x1b2c37351119ac2)))))))) (q (q (q (q (q (q (q (w 0x2cee59d90fea227 0xf9287fc52d0db9 0x3e0e7c18c5b0652 0x445609f821702e1) (w 0x196a88bc1490019 0x3b6401951199886 0xc14621511b8c82 0x14dc23584b2a23b)) (q (w 0x2f6485687e6a23f 0x3dbc816512186b2 0x1f2c5654f6f8492 0x195e4908656a247) (w 0x3ac00381430231 0x449600787e28233 0x5f2893c24d17bd 0x24c8734a5394a6))) (q (q (w 0x44ae36a865aa253 0xdfa896c53f098d 0xd7408781811ef2 0x44be2a3861e9ef3) (w 0x63470f51318f8a 0x44ce36b87009c3f 0x388a6a4c0791a91 0x1b1462f51358f8a)) (q (w 0x31c61ff8c7098bf 0xaea89bc6b90575 0x8ac558513997be 0x44f62478d1ea277) (w 0x2e2c54f8c8b2271 0x2a7e15582af05ea 0x3289cc251012a 0x4f4530513f826e)))) (q (q (q (w 0x3fa448a413d80fa 0x44c5ea837aa283 0x13fc23a84b8a287 0x23e28a2cde10982) (w 0x1e6431f514790ea 0x2a7e1288a9ea293 0x444a8a5ca4b1475 0xbc7c551139ac2)) (q (w 0xe047c5c6430c7e 0x3c0a8a6c7270e56 0x104a781c30b046a 0x38863be83551c42) (w 0xdec1ad82490575 0x35228a7cbd506fe 0x11a477c4335866a 0x40b43218d498c7e))) (q (q (w 0x1d343b68c6f0e4e 0x1a6c7fc515184a2 0x454e3e0876e9ff3 0x45562e185c9098d) (w 0x1eda8abc70d1fad 0x13d4373515985d6 0x172c75a44f58dda 0x3e0e1128f829d6b)) (q (w 0x1902659ccb31e51 0x173a8adc6ad08d2 0x944816515d8b3e 0xaec5e6912aa2bf) (w 0x131a8b0c72d0f06 0x44428b1c5c10b8e 0x43bc4495111882a 0x1c6c39386429127))))) (q (q (q (q (w 0x459e129846d22cb 0x39928b4ce611959 0x3104006516b846a 0x45be17a8290a2db) (w 0x210a6c1cd830d49 0x2cf486d51719042 0x3ae2871c54121c6 0xe8a8b9cb6b149a)) (q (w 0x14e438251758862 0x11fc23e8522a2ef 0x45e629386ea8a47 0x45ee1038323088d) (w 0x333a188c3111601 0x105c575517d9932 0x460616183dea2ff 0xd0435990ab08b5))) (q (q (w 0x46165e48ef2a307 0xea8c3c42708b9 0x8ec3235189963a 0x462e17b8ae48c8f) (w 0x233c46388392311 0xd3c311823d0c62 0x117444e8426918f 0x3e5c6f24427a14e)) (q (w 0xe6c3ef8e549f2f 0x462686488f6a14f 0x22d28c6c6c31c9d 0x1dba587c36d161e) (w 0x1b4c32e518f8f86 0x464e3c087a4a323 0x455a8cac6d30e05 0x1eec3dc86cb0d92)))) (q (q (q (w 0x96c32151579a96 0x15c32f519788da 0x131c296870480af 0x18f43c08dc708d2) (w 0x3ac63a78eb0a333 0xab28cdc35f1e8d 0x1cb48cc519d955e 0x1aac3a78c831b72)) (q (w 0x27f433c89f8a333 0x2abc5e682a8a33f 0x189c7ca8251224e 0x42ac09c88a69f2b) (w 0x11b41298ee6a343 0x2545e6919ca347 0x469e23b8de0a34b 0x41fa8d4c92d20fd))) (q (q (w 0x32f283fcb1d1496 0x31228d5c215027e 0x446432f4c4985f6 0x428e2a090a2a233) (w 0x46b6502866d1405 0x46428d7cdb91b8d 0x11a45c85191890e 0x465629691949723)) (q (w 0xaea89ec0812279 0x1d7c05b51b18d66 0x39e63698e78816f 0x43728d9c2f50df9) (w 0x1b5c37d50dd8cd6 0x46ce18091b28daf 0x18fa8dacaa1164d 0x1ea28dbcf4f0592)))))) (q (q (q (q (q (w 0x31122e2c7810b8a 0x46e63dc87b50816 0x1cb43c18d9d0575 0x46f687781e6a377) (w 0x39928dfc8f10dcd 0xbe41a34c5798ae 0x5d21a3c0e301b6 0x1f8c87051c1827e)) (q (w 0x2f5c42b8b94a387 0x44da42bc40d04ce 0x105c4c251378f06 0x471e26e8c1ca38b) (w 0x1e9a8e4c2210c3d 0x44de1f687a5226e 0x45d28e3d1c70f41 0x43c45ef51758512))) (q (q (w 0xc4c87050f18d72 0x44de2e59136a397 0x173429d80a509d9 0xdba2e6c6b708d2) (w 0x4445ee51cd846e 0x5bc016864297bb 0x2eba8e7c08b08da 0x1d7c8ba51b5a36a)) (q (w 0x6662d38198a2eb 0xa8a8e8c8f521a5 0x2a0c1b8406780ce 0xb628e9c34f0822) (w 0x1d6454942d989d6 0x36263ae8d88a3ab 0x1da2451c3591145 0x19ac7dd51d78e96)))) (q (q (q (w 0x3ebe3e28fae9f77 0x42ea5cfc73d173d 0x8a482c50bb8f8a 0x476e3e58e66a3b3) (w 0x428a8cbc753232d 0x1d0476950a38f8a 0x36763af8d9c9da7 0x3d9a6b3c2c11acd)) (q (w 0x1cf47cd4f678e8a 0x154e3a385529f37 0x40fa8eec66d18b9 0x1d746e4503f8cca) (w 0x40563b090149b93 0x3dc21dcc7450771 0x1d1c87b4f718cca 0x43a63a190e8a1ef))) (q (q (w 0x384a5d2c2251749 0x1d143c94e138e8a 0x2ff63a18bfc8f27 0x454270fc00b1c3d) (w 0x1d3c89b5151a2a6 0x410e2fa9042a26f 0x460a8a6c71b2299 0x428c74551838f8e)) (q (w 0x3f4e3a08fd29d17 0x2342170c27105c1 0x19ac46348d18cd6 0x388620c8e20918f) (w 0xea62bc66518ad 0x19c46fb403b847a 0x2ce0f580b29bef 0x2b320f5c7451e95))))) (q (q (q (q (w 0xcd27a5c75107fe 0x1d1c4194335841a 0x392e10a8e4a9067 0x231a86cc21b21b1) (w 0x1c6c0e648c78e8e 0x443e3a2910e839b 0x1da271cc7571c71 0x344a8efc7490f82)) (q (w 0x2422689c3ff0b96 0x85c70c490983d2 0x24b438a8bcaa3c3 0x2f2e3628aeb199a) (w 0x19de34486771415 0x1e943d387832361 0x46c62f4917e999b 0xea523ca4710b6))) (q (q (w 0x291a8f1cb1d106e 0xb1c3734a478822 0x43bc64f8182a3cb 0xe2c6df8654993f) (w 0x3543fe8870a3cf 0x47a611d83728ffb 0x46448ca82f50519 0x5dc7a484b2a3d7)) (q (w 0x47b65a881749e93 0x1ae43d1872d17bd 0x117421290ab15e2 0x326235cc74f08c2) (w 0x110a5efc7270e6a 0x158c6a04c99a36a 0x249c5e488d51de6 0x36fc77951b5925a)))) (q (q (q (w 0x2bac2af85610ca2 0x188c3628665236a 0xfac61f51b58822 0x20c0b751ef8ea2) (w 0x3a5e20f8e96a3e3 0x28ea8f9c22b1a15 0x199c4d151f5a0fa 0x11ca8fbcf451342)) (q (w 0x3a4a255c4ab09b2 0x70405691d903ba 0x44c1ff85cb0376 0x17c430c41dd842e) (w 0x14ac77451f98b82 0x1c9c39a839c9dd3 0x39441688f4ea3f7 0x63c2d651fd8c4e))) (q (q (w 0x2574333895e831f 0x252c8798afca3ff 0x2e2c69b82baa403 0x199c4ec4d378ea2) (w 0x19cc50152038cfe 0x46b2901d20313ae 0x1c7c3d24d019a02 0x47477951ad8e5a)) (q (w 0x276c33689d8a40b 0x2bcc4648b0ea40f 0x2bcc7e54b0f847a 0x46fe33e91bf1f97) (w 0x477e4f591df13c5 0x477a60ec7811839 0x185a8efc9570b02 0x1f0c3b452098a66))))))) (q (q (q (q (q (q (w 0x2132906c9c12417 0x111a426c371080e 0x41c48e5c4432396 0x3f2e3408fcaa41f) (w 0x6140ed8fe301b5 0x17dc06081e683b7 0x11748c58460a423 0x255c2c391dea317)) (q (w 0x1fe416a8262a3bf 0xbdc15d52138552 0x485e29b84b8a42b 0x1c1290cc3bd1db5) (w 0x41c290dc3412306 0x172c4b9521d8636 0x28410881daa43f 0xf041e8884283b7))) (q (q (w 0x110c90e84488783 0xf141eb8842a43b 0x487415890e0a443 0x105c64c520fa41e) (w 0xef421e8f1ca43b 0x3c761a88370887b 0xf2c1b682bd0891 0x1fd63a387f4a447)) (q (w 0x48961e5831b23a5 0x4c42b08d8720dd 0x41be2088ef31742 0x462a913c58713d5) (w 0x48a61fc87c9044a 0x131a818d0310549 0x20e4818522b9682 0x9406d503190ea)))) (q (q (q (w 0x2004084522d8056 0x1a7c83147d78fae 0xc3c28c86ed0dd6 0x99c5ca430f911e) (w 0xc7c840469f883a 0xc7c19189349003 0x420609c90f8a0c7 0xd2a87cc50f00b9)) (q (w 0x2ec06d434b985e 0x48c63e4918aa45f 0x18926a3c1311a8d 0x104c1c687b90ace) (w 0x191c3f184190efa 0x159e1a78d471496 0x229a312c84511d9 0x41c3f148eda156))) (q (q (w 0x2d941b652338202 0x48cc9104b65854a 0x48ce3a78e50a443 0x487c91acb7d098d) (w 0x48de1de83cd191e 0x4112541ca832089 0xbf46675239869e 0x38c291dc45f08c2)) (q (w 0x42aa718cccf089a 0x48f622d87050d66 0x35aa91fc1070aa5 0x2d4a6b5c36d06a6) (w 0x1aac8fe5241812a 0x1ca439b839aa487 0x1bf43559212a48b 0xadc21a4bcd979a))))) (q (q (q (q (w 0x35f43fa5247856a 0x437446788390fde 0x1d1c335823d118e 0x320a463c26d069e) (w 0x118c4604c838e5a 0x492e2868700a493 0xf9c6678dc72265 0x33366678ccca267)) (q (w 0x48f61a0852d2479 0x3b4a926c52d096d 0xfcc8af524f8206 0x3d7e7af9206a2bf) (w 0x2e62903c52b0c29 0x302c5394b9984ca 0x276c33889d89817 0x19bc4d146778cee))) (q (q (w 0x19de33b89a51336 0x34da4cdc22b18e9 0x8ac87149a39f7a 0x3ef618684469a6f) (w 0x1cfc86e82951f6d 0x3ef620a8fbca1c7 0x23248ee86c521c5 0x23d44818b1d120a)) (q (w 0x3f41b650e39216 0x494e1458f46a4a3 0x2a6a92ac26d20fd 0x35ac46152578ac2) (w 0x298a6b5c23d208a 0x112292cc6c708fa 0x308a92dc3d1062a 0x3f6a92ec1a50346)))) (q (q (q (w 0xc0c667525f8d8a 0x89c070846108be 0x4212181c33f011e 0x14bc78241298252) (w 0x421682086ec9e0b 0x159638985650ca1 0x49864af866d12c1 0x498e4e48667138d)) (q (w 0x49964bd866d12f9 0x499e4b8868512f9 0x49a64e5866d1391 0x466e8ce84252335) (w 0x972935d01d0ec9 0xf347bd40298052 0x17a40978bda9ef7 0x41661119058a4db))) (q (q (w 0x1b1458e8a4b1d1d 0x424e19090929d1f 0x11025f4c42517d1 0xae44d1526f882a) (w 0x49ce07387d6a4e3 0x49d63fa92212089 0x24c2192c8490649 0x455a424c201040e)) (q (w 0xefc1b74b219642 0x3fcc41582430fe6 0x4c487b874704ee 0x1fbc5ca8d2b071a) (w 0x2a32098c34f1792 0xf3c5d84277828e 0x1d8456c8f9ea2af 0x241e4838764a4ef)))))) (q (q (q (q (q (w 0x1eea93cc749158d 0xe6480a84070bae 0x49f62ac8e28a4f7 0x15c2669c6d319a5) (w 0x894737527f8e42 0x4a0e3a68acaa503 0x455e0f9841722ad 0x2702942c1530739)) (q (w 0x1b740fb52879c2a 0x7de15a84c10a72 0x416a68ccd190c15 0x16d43eb505b84ce) (w 0x20ea447c7dd111e 0x1b84709528982f6 0x292c48f87b72517 0xdc48e9884b0fde))) (q (q (w 0x474e3ba8745069e 0x185a904c5f72411 0xe7a282c5f70a0a 0x3efc87783591ede) (w 0x27b256fcadf0502 0x31bc27e89e316c6 0x11141918f6f93d2 0xf340fe886b122a)) (q (w 0x7360e68f9ea51b 0x1c7439085ad098d 0x7dc8a281d903a6 0x1db404a803f0496) (w 0x7340bf8f311e6a 0x1d6c27e83370ba2 0x4fc44989e30336 0x27b43a48f9e82ff)))) (q (q (q (w 0x21b451a8b63039b 0x5fc4f48323088a 0x278c01e898b0402 0x3904006417f879a) (w 0x74e044809500fa 0x15d42bb85fb0931 0x1c763918f9e83b3 0x224e09f875b073a)) (q (w 0x2984449840702fd 0x84c49d842d1382 0x2b7c79f89a712e6 0x4fc8e0820b02e6) (w 0x289430189e282ff 0x28d44948c6f0f22 0x314446988d713d2 0x27b46608775079e))) (q (q (w 0x269c39d874913ca 0x9946028f9f1e62 0x306c1cf89c1080e 0x27444f083611a5e) (w 0x25403e81d3001a 0xfc4f3817f0112 0x339a0bfc75b027e 0x27b466088d71252)) (q (w 0x3e7c798874913ca 0xe744f08265080e 0x4e472089e7073e 0x344e8908106c2) (w 0x1d6c044809500fa 0x35520e9c17f1316 0x224e3c48cdb149a 0x41482d8d15071d))))) (q (q (q (q (w 0x45a2469c34f01fe 0xa3256fc41d04e2 0x339e32d865900b6 0x338c6148c971995) (w 0x31ce17e8c729853 0x64264bc67d0c71 0x74407983af0352 0x277640b89dc9997)) (q (w 0x111c374d1470dd1 0x26c436283230822 0x270c4fa893d13e6 0x471c5d387590eb6) (w 0x1a4c28987690a82 0x2782671c7490f42 0x131467185491fca 0x338e3c085c10986))) (q (q (w 0x42064e8858512ad 0xc8c36286e90889 0x24ec4f389e90822 0x2e9c3ad89af1382) (w 0x42043b48541238e 0x1e841de869319c6 0x1e044f587490f4a 0x86c30a851303d2)) (q (w 0x170430c8219042e 0x1ba62c38956888b 0x1d8c4e8881712ad 0x186410b8445102f) (w 0x465c4d34ce38b82 0x1c9c66c91c72103 0x279c789866d0e36 0xc8c0c681d1001a)))) (q (q (q (w 0x27a45948ed1186e 0x25cc4e0893b13c2 0x86422286e90f02 0x7a4108821b042e) (w 0x185467185410c32 0x2c24c44458b82 0xebc66581910ae6 0x45a6753849899c7)) (q (w 0x338c3d2871b1e15 0x12646ce82ba99c7 0x3c4c2b88ea702ae 0x1e943d3871b0d66) (w 0x2ca40c581a9235a 0x111430c84c50aae 0x62e2e087811682 0x1e9c21286f908b5))) (q (q (w 0x3cc66581570322 0x338c3ae8f131d4e 0x1e0426285571652 0x186411284450c2a) (w 0x1af42a3822f0b82 0x1e943d382b70e9e 0x3c4c0798ccb0322 0x130c2628ce30eba)) (q (w 0x170430a86190f02 0x1be65948557088a 0x1be4111818b0a91 0x185430c84c3098a) (w 0x33f4792418b8b82 0x1e9439d88091582 0x270489a8f131996 0x15243ae898b12e6)))))))))) (q (q (q (q (q (q (w 0x3b34110822919c6 0x13142ab8b290316 0x7a430a87810986 0x62e22285c10c32) (w 0x161c4f046f991ba 0x69a5a0c9571653 0x28a42b541a7875e 0x206c40e88a11256)) (q (w 0x17a4097847b0396 0x26bc4f38179083e 0x1ca43ad87570b5a 0x27844e889eb1526) (w 0x1e040c586f91316 0x11142e0861903d2 0x62e3b789ea82f3 0x2674438868723a1))) (q (q (w 0x1be689c81cb8892 0x270474483230395 0x72e49d81e9045e 0x308c4f0868f135d) (w 0x2782117c1030b0e 0x19b44f38c3723be 0x3b344ab89a7045e 0x6440c581cb15aa)) (q (w 0xebc0d481a712e6 0x144c30c85ad1996 0x15042a189e9088a 0x1e941de861502f2) (w 0x1e042e087a10d26 0x267407489e6834f 0x1a1c33689af1c0a 0x269c2018cd9016a)))) (q (q (q (w 0xc8c37c897313d2 0x1ba47668221160a 0x155c5d389e113d6 0xef434981a70e52) (w 0x1e043d287a1238e 0x144c30c81e90c02 0x27a4222898b1276 0x18540bc85410a86)) (q (w 0x440458240b58b82 0x3c4c4b989e10dd2 0x7a43008ccb0352 0x1c6c4f4893b0c32) (w 0x1e0439085ad1582 0x20242a0874f19fe 0x18540bc8543016a 0x44044b940e98b82))) (q (q (w 0x7a43008221160a 0x2b044f4893b0c32 0x20242a0874f19fe 0x18540bc8543016a) (w 0x3c4c4f041a78b82 0x6460c8858701e6 0x64411290751381 0x1af415b81a712ae)) (q (w 0x16b467f80e90f4e 0x1c8439d874f1012 0x262c4f480b50e36 0x5e42a085431276) (w 0x186430a81e9088a 0x2d62e087810986 0x24ca074c1fd20f5 0x2d20bcc20303e6))))) (q (q (q (q (w 0x69e3e481918bde 0x1e9a0d4c71b2045 0x3d1c226844f2426 0x72e3a787230506) (w 0x27aa0d3c1a713c1 0x2ccc11581a70dd2 0x1f2456589ea845f 0x1d7c8be43af9012)) (q (w 0x1a4c64287a7102a 0x187c28986ed0dd6 0x33143b2890b11ea 0x266c4f4832d0d0e) (w 0x1d0468386e9133a 0x8bc0d383af134e 0x1f243c085c115aa 0x8be6838d0a834f))) (q (q (w 0x11721d7c6e9075d 0x35fc1f982572156 0x1c940758b5a8807 0xd243ef839b0732) (w 0x95c855845b235e 0xb41ac83f30f92 0x11161968d771afe 0x183c4f0868f2121)) (q (w 0x11141178d13212a 0xebc3e487891b1e 0x163c54689d0845f 0xad4147895713d6) (w 0x11160a690ad073e 0x1f243b08ac70ab2 0xebc4f083610016 0x1d2422289e08d7b)))) (q (q (q (w 0xd8435e871b0e42 0x15c2222c3af0016 0x183c8b186bd890a 0x1acc2c787a713a2) (w 0x31d40d4844d2156 0x424c15089e904ca 0x1a04037823d1eea 0x255c49d899d13ca)) (q (w 0x1cec4048ac113c2 0xebc3e4871b0e42 0x46444f346f9865a 0x2c3c3fa9163204e) (w 0x163c40789d115e6 0x2e944b9810302ce 0x424c15289e9062e 0x24ec03787c91eea))) (q (q (w 0x1a043a3823d065a 0x3c7ba82a104ca 0x5544c5800d03e2 0x24ec037811d02a6) (w 0x1a043a3823d065a 0x1a043a38f7483e3 0x11346dd90aa8f4b 0x31d41cf83990e62)) (q (w 0x424c15089e904ca 0x27ac34081f10f4a 0x1d84563806f047a 0x24ec4ce89e5134e) (w 0xebc3e489e112ae 0x1be4222832d045e 0x33941fb802883e3 0x11a435b84ed0f4e)))))) (q (q (q (q (q (w 0x481a014c7c90a6e 0xa426384458be6 0x37ac00640298f92 0x12146fc868f0df3) (w 0x458c3d2c5f30a56 0x2742014c1a70052 0xa6014880f8b1e 0x255c0148ac713d5)) (q (w 0xebc11787c913c2 0x35ea014c1f10e9e 0x1e8c48286931192 0x279c39787210eca) (w 0xc467f8f170ae2 0x17cc91e808d090a 0x1a44263847108ea 0x1d840d387c908c6))) (q (q (w 0x7c64f291d513d6 0x12cc6fc808d0019 0x17cc347852b090a 0x72c8ee89e6845f) (w 0xca44858ae511ea 0x42ac22d87650616 0x460c35d8cff13d2 0x131c8b187a70d26)) (q (w 0x69c0f8880f045e 0x269c3a087c91a0e 0x1e9a0e5d1d513d6 0x7c626391630d6e) (w 0x11b46fc868f0019 0x7c42f9880f045e 0x47544f581a70396 0x1fe400641cb8f92)))) (q (q (q (w 0x9ec57f8155029a 0x72c2268453199e 0x42b20e5c7c91a0e 0xd647dc9091029a) (w 0x255c3b08f830396 0x1f241d7802913c2 0x113457f8cce8053 0x8be83e87b68397)) (q (w 0xebe31f82d31e9d 0x2b2238c5f30d79 0x9e0de81bb004e 0x385a056c4212211) (w 0x2f7c7a746918be6 0x1ae41fb879f199e 0x1d3c014822b0f92 0xa411587c90806))) (q (q (w 0x3d2441c8d348d73 0x18743b28507121e 0x1af634884c68d77 0x33d4295823d0d75) (w 0x131c4ce89e5198a 0x2ccc4cd832d13d6 0x342c0d387bd134e 0xa411587c90d72)) (q (w 0x266c34389e88d73 0xa459989eb133a 0x8ac3e48d070d72 0x1f243de92350052) (w 0x1ae6014822b034e 0x46ac65e81470bfd 0x187c2a48c8f199e 0x69c3e4861916fa))))) (q (q (q (q (w 0xcb44cd86b90456 0x100c8f941a78052 0xa411587c91a0e 0x1aee46e89ea8807) (w 0x1ae435d481b8aba 0x51c712492b9666 0x341c19684031256 0x8ac35c81a70b96)) (q (w 0x5da014c7c90052 0x400a0d3c11b0136 0x1ccc331432d98e6 0x1ae63ae85710807) (w 0x4594495c7330ae1 0x26ba4cdc74f0c86 0x33144d389e71ffa 0x28a64cd89e5133a))) (q (q (w 0x8c5144ae5805a 0xcb435c8ae502ee 0x17cc30e84ff0a06 0x4ec0d384c718c2) (w 0x1f244748e25028a 0x172c2e3822b0052 0x13fc26341a78b82 0x242c47a8a76865b)) (q (w 0xa943a08ffe9453 0x3394563823513d6 0x1a2480089e50e9e 0xd3c1de89e9198a) (w 0x14f426e84d900e2 0x24ec4d389af191e 0xa44e884c7133a 0x18642f78b7d104a)))) (q (q (q (w 0x69c26cc7c90456 0x1f248b185f31cfa 0x44b426c41a78456 0x209430c8b7d0bde) (w 0x69e11587c9034e 0x1dc05e849300b9 0x7c40068145189e 0x2f62f98e7c80bb)) (q (w 0x170408a805d0691 0x11748c5838505ee 0xfcc7e1889d235e 0x69c3a890b323e6) (w 0x2c202ec7c90456 0x48ec480853f1ec6 0x5dc1fb8ccf0606 0x23c230845f16aa))) (q (q (w 0x69e11587c9067e 0x5ac24c8c91098d 0x2ac41568bcd1f7e 0x2d5463982b9056a) (w 0x1f24194845f060a 0x131a0f8c22b00ba 0x7c42a488250b82 0x69e3e4805d034e)) (w 0x196a0f8c71b14bd 0x117c1828c730e5a 0xc0e11587c90652 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,51509329277412593564895366843241381892),(19,544755279439118145865691381904),(20,139103321989303),(29,7261835529744121302002566739337220),(30,436884902009806879),(31,1121523313090568342),(32,9187518998431061581977),(34,13208337187768711176199),(36,130868802688602808906743815),(43,9076838540037124710535),(46,76472860093842348599214233),(51,89464347903039054343880711),(58,21761550277852453192908804),(86,1720442135448510495),(89,5801001902343641559859117187842065),(90,1153060607929073883),(91,1071983717189468310),(92,370272078236985594391291418254612587675654),(94,9445746393866841620625),(99,4503205020737253030085446568378502),(105,1441187618040832017),(116,36573843258872979710517265),(118,8191075032088595030158),(124,116010960257179),(140,824244503850426503),(148,1787976884513071108),(150,8412679160296561352741),(152,71946534327728328561881216470743367720),(158,1013402835562471559),(168,8523364128893101547655),(173,7896021713497137275014),(188,711647910324084761),(190,14020088513050473963580),(191,1121496923871895705),(193,549700692219197856098387468438),(197,2097272),(199,75566055071195379099197599),(200,1153060607929049303),(204,1004404982089474194),(208,309519165702383328294594666525),(211,42041399441235270206024366135614578837),(212,134702926586022),(216,62870636581021727692275848),(218,66800826099900788803485832),(229,76471679385118693416771734),(230,16711606396),(231,1724914395572043808),(233,1121496923871846537),(235,67405731727066671241920652),(236,609136020496080754006604038278),(237,557121078272726585324201902213),(238,42041399413999077335795134928254083204),(245,517280375533267470266346813816649917022214),(247,711654512695975969),(248,1153060609405583580),(251,8892366584155731239077),(255,4612122903329062166566),(279,115465624137407002751516710),(287,89464348029139843910148101),(300,1062975419295572101),(315,8523364151435908800665),(316,30829748465705265861550086),(331,4169428086951623770150),(345,220455974060076),(358,37783101322570960462135344),(364,130302598054029),(368,108210298305266000844955695),(369,26125390024826175387184786943403835493996145197060),(371,13208337187768711503919),(372,1396146124410445839),(374,1441187618577842208),(375,8782570580117619737042018246213673),(376,11806353092076257017881),(377,128452426897000134244352014),(385,5132071149981055193634432768876697),(391,8032745361070967260012895353126953),(392,33248928320056223494045713),(402,33852062992223840661471248),(403,33852284393686771224117264),(406,119860794851527),(408,72845455265533977341075596),(410,6383334645262242160775),(414,72845455256526777146785932),(419,4868293345967529398097962876371080),(421,8855301951524279926928),(438,1387141674136010772),(443,14130714927699797540944),(444,626468994951359375908892221589),(445,103366241058964),(450,9335065917328211574932),(457,309519165813135867924619509791),(460,104465886920854),(464,99517413433477),(468,130870721258093759498174490),(471,73753182891143742128193677),(475,9076897086833086128283),(476,14020088513050473570349),(477,1022421581635739802),(480,1819489987679600669),(495,37479061866046405432672284),(496,37478951172067865758367772),(498,106115557081245),(502,139100905914525),(506,3121511),(512,224851335888900),(513,9076870067984168173734),(521,210014103388219),(531,633901772974109457307273527455),(534,869282149525799048),(542,500937686014194698329746387982416809009185),(543,4612194980714644938793),(546,9445746396616157946057),(562,3969690554303389798429058855267370635557716012),(568,9076811512392852299977),(572,13208377720165357969481),(592,1022661787384852826866206785586),(593,51177630844839428400516100105909190662),(594,1121523314164293729),(595,17531416839961858464342022),(597,114912321380484),(607,224306412503116),(614,933444573054567718107344601165),(628,905323041642455173),(632,13577312604388730724423),(633,13577312602189103489072),(634,13577312604388730724400),(636,15054263590886797008958),(638,139104932995255),(642,68010194853064910488985750),(651,279807698175895012606894129200),(654,1720435537305329726),(657,31133160660864922755940356),(680,126035018222850515277332499),(681,11363649242107861958661),(682,1801492083522560018),(690,108202919607636519708975187),(691,4605525852907653741202617226711445052175040516),(697,122060220711062),(700,1013428127551529110),(714,1022632168259496368033604354070),(720,74357940935342691024781490),(724,8191322730618124664967),(738,9335151509363181977757),(742,9335083938325132976273),(744,138553499295900),(746,3088737),(750,16980582646),(781,76473450434700800018735264),(786,33854018585804027250196524),(793,107598714970261185723138084),(794,107598678058758090038738980),(795,2398324455052759318560),(800,129757741613220),(803,767540355810700743991263117318),(811,14130701413602044723238),(814,130857387475110),(816,13208364209366676987945),(827,1080990367829262441),(833,707149264137011332),(838,549495783079452719),(839,122060220588179),(840,9445746393866841956512),(847,1396146124611772457),(855,9003096601389706879145),(860,8781690632659889864870),(861,16644751560),(862,77379554472072366438031520),(872,63478060952963170955203656505872597052),(875,9445818463005819134127),(884,10201538647),(892,936859236700405894),(908,3320765255824928448516),(910,16711606451),(947,1121530463808921815),(948,140754200461543),(951,2097401),(952,192970331111500),(956,14020088509751603191861),(959,75566940623003356736667826),(969,14020088505352482988085),(978,1013428127551529143),(979,1153060608667254972),(981,633901773675279406684966453404),(982,89464532510091380156342280),(990,9445872500153832251552),(991,16980582641),(1003,1033125766064871882756),(1004,1396146123605008409),(1005,216055242866692),(1006,218254266122244),(1007,1153027620096827559),(1008,213858904293420),(1009,222652312633348),(1010,3318039),(1011,74357940782199410422628500),(1012,99516339626118),(1013,126035128903311657187844116),(1014,74357940935341591244529842),(1015,3547445),(1016,886396201694690895436865437737),(1017,216057927548972),(1018,11363649242107862130708),(1019,3318029),(1020,96768366002309),(1021,3318031),(1022,97019248719316160239206408),(1023,3547409),(1024,299615645498825792032900194333),(1025,3252501),(1026,212942311368808125136680042500),(1027,112163609419913),(1028,16980549752),(1029,3350807),(1031,13422764057),(1032,3514649),(1033,3547417),(1034,1153060608667254963),(1035,13423018105),(1036,85765463941141),(1037,16644636759),(1038,3514655),(1039,3547423),(1040,3318049),(1042,9445746396615688069273),(1043,3252517),(1046,3252519),(1047,968389931113570457),(1049,10957829906074121445417),(1050,3542193746400837730332),(1051,3481897),(1052,3547433),(1053,126035017979635242799349786),(1054,213861052039244),(1055,217707194990636),(1056,216060075294796),(1057,222105241501740),(1058,224854020571180),(1059,222657145061452),(1060,702640713217089569),(1062,6247591279737933690714596791722004),(1063,720662262310830213),(1066,115154169283443240294711316),(1067,34155880939180379420876841),(1069,3137847),(1072,3449189),(1073,1787978535861379090),(1074,218259904036963),(1075,11363649248705133256724),(1081,67103316016415098771914884),(1082,3547457),(1083,13909394532861196697679),(1085,3252549),(1086,3318085),(1089,3252551),(1090,3318087),(1092,3514697),(1093,224307217989731),(1094,15385134060406556999730),(1095,2535531480880623379406947543465988),(1096,1040455773166313607),(1097,68913383913006881357398047),(1099,3318097),(1101,3318105),(1102,1153060604975915181),(1103,11474437830878757224508),(1104,3449175),(1105,1031424932129742981),(1107,1040435979809554582),(1108,1067476821644779680),(1109,69521167673649411661299865),(1110,19647258425752038611853334),(1112,113260906021007),(1114,881506399244266231986032812052),(1118,3514721),(1119,36574286156377732552196128),(1120,107598382910851808959569961),(1121,126034354072493372836585513),(1122,36574286156377731746758687),(1123,3984960646211910934569),(1124,3416421),(1125,3137845),(1126,3481957),(1128,33249260523574189116170278),(1129,8052884153005523859052699559600149),(1130,3449191),(1131,3481959),(1134,14362935417),(1135,8892371098750474723463),(1138,1134992872366907445),(1139,201766424133708),(1140,918844288368115865),(1141,1026930674324283433),(1142,1040437629076996246),(1145,4612194981816907989030),(1146,3481969),(1147,6247269378149671555080555692457990),(1149,15237560107816880586802),(1150,73752887527039391577047177),(1151,8892362091551219843205),(1155,209465086214248),(1156,1153045214429700129),(1160,11437373174605322534943),(1161,1040455772025577638),(1163,63475357754257671850197139),(1164,1040455772025577641),(1168,3137895),(1169,1724912745834758166),(1173,1108010317802823878),(1205,810733703222796349),(1229,76473007699328382340202660),(1233,9445872508950931742894),(1236,136905640345652),(1262,136352864600089),(1280,1157562001754161216),(1290,11806208974138932191261),(1291,13422764129),(1292,15033376855),(1293,15034138745),(1294,689131017068421254),(1295,84122438606985),(1296,1107989974220185750),(1297,846776247090651269),(1298,210015110283326),(1299,1720443783440949279),(1300,113945723119711875372810288),(1301,110511187443849),(1302,2353039321721917269672125079879748),(1303,1103494072113733764),(1304,3383607),(1305,1720443783642275871),(1306,3416445),(1307,7564052382712138514580),(1308,1040432131183288470),(1309,1720442135448969278),(1310,1396183508611162134),(1311,14094708639879789994006),(1312,1013432525530955935),(1313,123710025072799),(1314,1396149973036736534),(1315,34155954825241363753639967),(1316,257522660409538627833044402184),(1317,3383679),(1318,3137917),(1319,4612122919272450531357),(1320,87421443301508),(1321,13614260143428863828028),(1322,2535603292889062664220725840937040),(1323,93091568025196665124397081),(1324,176478999003198),(1325,130300450308196),(1326,134702322122872),(1328,1013397337601654920),(1329,13208364209916567396422),(1330,210564597842024),(1331,9150310206077084893214),(1332,1715907196182986784),(1333,869283249036984350),(1334,5645379301272462032926),(1335,9445818456959444811977),(1336,176479804309566),(1337,11437373172956055117849),(1338,711652310518341665),(1339,111225640025578959729721392),(1340,2548021),(1341,36572293687334791633207316),(1342,9335151512112632447172),(1343,37783101322570959992520752),(1344,9076838540038265970854),(1345,250083535267882063511752671273),(1346,33854018585810625662386222),(1347,15827743316089871400992),(1348,14130642861308592652320),(1349,968378385771675798),(1350,1040449725517078678),(1351,210015110414430),(1352,963883583378350217),(1353,139104933036257),(1354,9187491976835109216406),(1355,210015110414398),(1356,999917328266420359),(1357,1720442134173589559),(1358,1720443783441031223),(1359,1139536611954204808),(1360,3137857),(1361,4612077867332318527519),(1362,4501500985682430394400),(1363,869283249036443676),(1364,309521886228302928163606331430),(1365,2629943),(1366,135802303979668),(1367,106115355779241),(1368,9335065917328211648672),(1369,1139531116677685405),(1370,9445818456959310438560),(1371,11363739315200122454036),(1372,3023207),(1373,210014103388211),(1374,9445872508951536042172),(1375,9445872497403911602276),(1376,16980549684),(1377,13577348635934461657136),(1378,3320765255823988736044),(1379,140754200461527),(1380,74357461301979076927676551),(1381,140754200461495),(1382,1098981675319402643),(1383,9445818439365111021737),(1384,968384434159108228),(1385,9335178524913699397813),(1386,9445872513898734166197),(1387,689133215487098908),(1388,1108020212937572502),(1389,1121514518205350023),(1390,3088693),(1391,36876296250373398803701807),(1392,1107989974219931795),(1393,562997785868541983),(1395,86321931657268),(1396,84122639171612),(1397,1720437186975481918),(1398,1108020210789826710),(1399,112713432350856),(1400,105015844151461),(1401,3416373),(1402,9445872508950931939516),(1403,9445872508949925167261),(1404,9076766473647195152519),(1405,100617327526020),(1406,1139511323186667668),(1407,855784546259771542),(1408,4058707070319363227680),(1409,279804976653788186213557207060),(1410,88520954478656),(1411,1108003719122149526),(1412,725165861937872960),(1413,76473782561664169179316385),(1414,725163659088871452),(1415,8458398706495535807934369781587988),(1416,3449209),(1417,3088705),(1418,299616552193046385068060434461),(1419,299616552525263421529548652561),(1420,8449622213886123122823),(1421,1013428126947205270),(1422,3383655),(1423,37783101291044110716018729),(1424,63477857623784878031817731975785250847),(1425,9445872508952140095696),(1426,116010759012502),(1427,210013029646387),(1428,14362288153),(1429,57429880105953286979477646),(1430,77682560577619534917410966),(1431,9445872500154973159629),(1432,36574175471425634928410672),(1433,139104932864183),(1434,8523422693281852891271),(1435,131407076188334),(1436,8892402623948336406704),(1437,8523301086195570884740),(1438,9445746390018014355616),(1439,13909313432329279291428),(1440,14362542201),(1441,14094352912690812010558),(1442,36572293687334791498874900),(1443,869294244422164616),(1444,968358042658717828),(1445,118207768879236),(1446,84122774044702),(1447,968374537145335958),(1448,100615582834820),(1449,1085473624411127944),(1450,9445872482559699689625),(1451,2398346975799809458208),(1452,3121461),(1454,309521886338902304169849552916),(1455,11806353092076122857501),(1456,35061247115800046077214740),(1457,1711436584387518493),(1458,257509664014224383754369138696),(1459,3103580092478433690384364242116658),(1460,7416311777694326096017),(1461,1711436585662906428),(1462,106389051217826614903808017),(1463,905311496300576913),(1464,1711436585663037500),(1465,37783433390988083551780924),(1466,309520072064607569498224345126),(1467,1860055372090761247),(1468,37783211921949166332772384),(1469,6004197426639407695084078913364006),(1470,1153045214430617760),(1471,1396151622304153638),(1472,1441205211434975263),(1473,4464580491880165728294),(1474,86321931657350),(1475,1459226207484157956),(1476,76171329727819428086251716),(1477,139100905971886),(1478,13614165527149926465572),(1479,11363716799950899028004),(1480,9335151505515361181897),(1481,886458763938104537795170590758),(1482,1396149973036736550),(1483,89464348029142593159110694),(1484,89466672372965464705728553),(1485,100617327853740),(1486,1139511323186667653),(1487,1711436585998581852),(1488,1396151622304178214),(1489,4612122897831168360479),(1490,1085491218207924381),(1491,140754200477925),(1492,8855464076159572877366),(1493,37783433390982034291671069),(1494,287221736446443471758726299680),(1495,287221736446443471758726266900),(1496,309521886338974364513270726688),(1497,37783433354935644281241632),(1498,114852565098911132782436397),(1499,7748821340808228381947603509018673),(1500,1153027619291390109),(1501,140754200477877),(1502,117658348167263),(1503,93699942342885263777652774),(1504,114852565098911131373248581),(1505,9076653868811292082326),(1506,9445818464106740195533),(1507,1098981675453816996),(1508,3547447),(1509,34155991790803048599052326),(1511,9003042535651304448173),(1512,940942028867007175288410374204),(1513,106115557138606),(1514,103915996954781),(1515,89464680070542517336350758),(1516,1098977826827509908),(1517,1860038327513047062),(1518,66497856775238581711151237),(1520,4612231017760954220604),(1521,1445724207648047164),(1522,37783211921949166198513696),(1523,927853684095951003),(1524,9224241334949502181530),(1525,11437373174605322436639),(1526,1396146124611698710),(1527,10603995231),(1528,37782326356633689086279712),(1529,1121531010141839510),(1530,62870636653085369849487502),(1531,905311496569036933),(1532,968361341596410004),(1533,11437274089915827929119),(1534,14020088513050473963612),(1535,905316444572688532),(1536,11806208974137992675345),(1537,7084252354570109820981),(1538,16712122549),(1539,37783101313563761341874224),(1540,36876406948852788856479785),(1541,2352974934330993486388430870093844),(1542,19647332212727234408218646),(1543,68009604521225754697244822),(1544,8302025743298779676831),(1545,8302025743298712887456),(1546,9076766458802244731033),(1547,11806479192864883712025),(1548,1720442133703827487),(1549,9187334333253817720985),(1550,633901773675297423283573186764),(1551,1396163716932083743),(1552,113260906135695),(1553,4464580473187998277652),(1554,1720442135448969310),(1555,34156213156235533949059120),(1556,77380144799395826363531423),(1557,9445746393866908729503),(1558,8855301951524280008862),(1559,105565935476894),(1560,1121520016703365301),(1561,3121509),(1562,9076811512392852299974),(1563,1040455223679312073),(1564,1108003719121903763),(1565,118210789040275),(1566,118209782145156),(1567,9003038032051945513128),(1568,1107994922022486151),(1569,131957435981998),(1570,4095641104608263618604),(1571,279807698323500495343442247728),(1572,1040457420286337199),(1573,36574286156377732686512160),(1574,74357424408490927696707734),(1575,91819959591047),(1576,4612194981816908087334),(1577,9002826357370088792197),(1578,1860055371419672607),(1579,287236245327382478658266857508),(1580,13208377720715449483334),(1581,9445602261084499345565),(1582,13577312604388730921008),(1583,13208422761659592663110),(1584,9445818456958974943392),(1585,9445746390018416705693),(1586,9445746396066401747101),(1587,210021687746685),(1588,87971199107205),(1589,16712122597),(1590,16711999717),(1591,16712081633),(1592,1139510222534189209),(1593,1153027619224346784),(1594,1139543209829392544),(1595,1040435979809603759),(1596,61964864639088882328150152),(1597,936859236700323909),(1598,103366240837765),(1599,1035937873579024425),(1600,16912425077),(1601,9445872508951536099516),(1602,16108011631),(1603,1108012517093875847),(1604,2535603292889062655211326757535792),(1605,124807187701924),(1606,124806717800596),(1607,9445872500153832145056),(1609,1040457422433992870),(1610,1153027618216861757),(1611,881448370989410184922258546724),(1612,287230501269325153310246961172),(1613,1040432131183132807),(1614,8892344059559316725920),(1615,549700692145356836058130727057),(1616,71939277553794800009076881),(1617,1031423832416747653),(1618,1153045214563803169),(1619,1108016912255041711),(1620,1107986125795221654),(1621,9335183005420965167254),(1622,13208364209916567396390),(1623,1040435979809628310),(1624,1040445876621869191),(1625,7896093772740442660997),(1626,945894395627069972385255710814),(1627,1080943079768596521),(1628,14130498728526183006240),(1629,8191178623676855869590),(1631,13208413748962578186278),(1632,13208332683068834390054),(1633,8855301943827497287845),(1634,131951059410985),(1635,1085491218744918152),(1636,6494006103054195196039),(1638,77380587606848379209392302),(1639,139101174472878),(1640,1135011022027219100),(1641,9076883578784258318534),(1642,945860547475350514149565907006),(1643,37782141889192951520952351),(1644,36573843258872980180303901),(1645,1720443782971269151),(1646,9298194926832661831741),(1647,1950094376940470304),(1648,1080973869852729385),(1651,74357719596934550942761128),(1652,125355601207437),(1653,1121499673590669476),(1654,1121500773102297238),(1655,16712106215),(1656,36574286156377732552065055),(1657,13422764119),(1658,15301812341),(1659,9002826357370692731013),(1660,1026930674324349033),(1661,8412616117600708796470),(1662,125357748330601),(1663,131956697145449),(1664,1080990369707925609),(1665,138553766912117),(1666,9445818456959444811983),(1667,9445872482560169549984),(1668,1098981675319574661),(1670,1747438441694011396),(1671,77380587620358628872519861),(1672,31131979875570177766735876),(1674,1787959290313760772),(1675,210013231210558),(1676,1010265461698397453190494371872),(1677,111225344864159682825683021),(1678,1130538760830238870),(1679,1026931229247840392),(1680,14094708639879320035353),(1681,11806425149670160670752),(1682,16643792921),(1683,968373436358566035),(1684,37480722248671019093557292),(1685,1396163717401862163),(1686,1396149973036507155),(1687,9076667379610442522774),(1688,968380035039142047),(1689,1117018059497611305),(1691,77380144799400225215422617),(1692,1026918033095172228),(1693,115461677146725808306569278),(1694,108202698242201285109932073),(1695,1720435537305067551),(1696,1612350795918647366),(1697,7261716721353962852075719434764389),(1698,1396183508611162150),(1699,11437373169107428777991),(1700,5111771407403391015996397480026276),(1701,210013029621791),(1702,7932996253789706584092),(1703,11437260579116744433689),(1704,107599010140684363347304516),(1705,1711436585461653564),(1706,1711506412167635004),(1707,968387732626989206),(1708,14020088509750529458235),(1709,1711436585461653596),(1710,89464347821974261453889544),(1711,118208171532420),(1712,210014908588079),(1713,1720545485649223727),(1714,1040453574143393993),(1715,37480832969660160073408558),(1716,121509458256037),(1717,69292256519968720942135276702116683782),(1718,1098981675453816980),(1719,113945095885355380191453225),(1720,11437229051170506792998),(1721,13208337187768912715823),(1722,3088741),(1724,1459210814321369092),(1725,107598678076773038438522948),(1726,10920940888539839766533),(1727,1139516820879220900),(1728,107598678058756989990314020),(1729,33853944789819433645621292),(1730,210013029621815),(1731,210013029670971),(1732,1071983720276877513),(1733,1441220604597854240),(1734,108312969494662),(1735,16443154556),(1736,968378385771700374),(1737,74356870862035935812698271),(1738,118207567093831),(1739,118203875909655),(1740,107602773289986198843457572),(1741,33853944789827131569438764),(1742,1085494518957400239),(1743,61964717119179488180207756),(1744,968389382095954055),(1745,36574286156376082949251094),(1746,4501428928088392564768),(1747,16980582615),(1748,139103053660317),(1749,76473561164703735578198173),(1750,37783433336941040001228877),(1751,257522057164172478927826354196),(1752,1040449725382860936),(1753,886432171444096440866301599782),(1754,122060219670551),(1755,132505782591689),(1756,9445872508951535780027),(1758,77380587633869974691815598),(1759,2941239),(1760,222657614962764),(1761,217709812637772),(1762,13422567449),(1763,132504104681649),(1764,8523395679381877997718),(1765,981902929958609095),(1766,72845455265533976401526924),(1767,2398346975800010866710),(1768,87971199082632),(1769,936861435924906117),(1770,112713431916677),(1771,14020088509751603462235),(1772,1040453574143320214),(1773,936859236700397703),(1774,8043748802220925264008),(1775,8412634142449746378884),(1776,1026931229247733892),(1777,968361341193601156),(1778,74357461319984127709347974),(1779,1085478024403624071),(1780,72543814246074809807143048),(1781,114362699792517),(1782,1026935077941616838),(1783,75264155684704446714396840),(1784,495449289687171103),(1785,16711868597),(1786,99512312578073),(1787,943345372953688209717109497897),(1788,999917328266616967),(1789,1040453574142902404),(1790,12987449133546267705376),(1791,66498484090639526938181777),(1792,4058707070318423572511),(1793,139104933036225),(1794,131957436063918),(1795,7261894951168312449307894763348000),(1796,12027664488512367419431),(1797,11437445226701466550279),(1798,51509674068472335329081600336944316420),(1799,13208337187768711651407),(1800,7674638256168252850309),(1801,14020088513050138124341),(1802,16712081601),(1804,9445746389468392456351),(1805,309520072839564499570479824976),(1806,549707643026093256057979797638),(1807,68010157747890537482051728),(1808,4280140074941199900727),(1809,9445872513900143747292),(1811,968374535937269908),(1812,609136020865038158979241525385),(1813,9076811512392851906713),(1814,107603142224867673034735684),(1815,9076798001593969991833),(1816,76471679385118692879810695),(1817,815239503753126021),(1818,720662262310903941),(1819,1139547611433148645),(1820,139104932995303),(1821,968382783818088601),(1822,111225344855152483302244369),(1823,11437445230550093045801),(1824,9187514494832574906515),(1825,720663361822457991),(1826,87421443252359),(1827,14093821435703349223455),(1828,87971199090823),(1829,67102504256082619969822873),(1830,9003096601389706944685),(1831,1121527164602957921),(1832,1099008066954502308),(1833,52896666541324006669254792),(1834,74357424264358147099312296),(1835,1121527164602982497),(1836,36876406948852789460844624),(1837,1035925232349929606),(1838,69520245214845237038596230),(1839,9445818463006959935664),(1840,197370525368382),(1841,1031424932129906845),(1842,107598678099293235598630948),(1843,9445818456959444656288),(1844,3088695),(1845,1396151622304153622),(1846,4612194980714980483113),(1847,9187491980684071280800),(1848,761196308493181061),(1849,9002898420463094104198),(1850,11806353092075787296797),(1851,36574286174413574290292804),(1852,9076883578784056991945),(1853,1071983720075550921),(1855,869282149525799060),(1856,869281050014171284),(1857,8043649699386536173714),(1858,1040449725517054102),(1859,1139540463197888669),(1860,905316444102901908),(1861,9335137992515778035888),(1862,66497856775238581711192197),(1863,124825760307802112581509182),(1864,1108003719927685270),(1865,7416307274094698725521),(1866,11437260579116945760281),(1867,1950106471098654751),(1868,1945623766286172220),(1869,19647332235249081641074710),(1870,11806208975237504303121),(1871,1040449725181534344),(1872,1121499673456427156),(1873,16711950529),(1874,1396146124611641369),(1875,1108007568553951367),(1876,999917328669024391),(1877,11806353092075787255839),(1878,232751467765222564116929134614),(1879,74357129229057803179778183),(1880,1139543212245663908),(1881,9445746397716004708505),(1882,9445872500154972758173),(1883,1616828004045307942),(1884,14093875475599671697463),(1885,11363757332347545362452),(1886,792726454291079303),(1887,93091568047714663261249556),(1888,7121289985950399848601),(1889,968386633316499591),(1890,1396146124410314774),(1891,1040442027995627655),(1892,138003609215111),(1893,115466288269738199998799927),(1894,9335065933273747693721),(1895,11806208975238779346969),(1896,1013428127148531847),(1897,11363739317949035880468),(1898,8892344075504718553248),(1899,8302034753246612496544),(1900,138554573168781),(1901,1441187618913247257),(1902,226507516444776),(1903,968373436022988947),(1904,1697925785304096799),(1905,1013428127551135879),(1906,8892362091551219982469),(1907,1099005318040944804),(1908,8302025738900263403679),(1909,1441187618913443888),(1910,936859236700594329),(1911,7674750867053080682629),(1912,1071983719337238694),(1913,1396151622304178198),(1914,11437373174605322559513),(1915,111225344864159680946511889),(1916,1135039063399170237),(1917,111225344864159681416273961),(1918,1040449724912681107),(1919,604183655359389975044328439956),(1920,9335137994716411764893),(1921,92912021200933),(1922,1040445326866129032),(1923,64987400661665223802036359),(1924,7416311777694326096007),(1926,9076622340864584368191),(1927,10921224649951651635208),(1928,36574286156377731746750481),(1929,1108007568822427798),(1930,1085491218744901768),(1931,1040432130579267720),(1932,905311496300576903),(1933,905324141154082951),(1934,11363716799951167463444),(1935,9335137994716412084412),(1936,7932955736241568268438),(1937,1008928926910234782),(1938,299616552193046381218226233373),(1939,1720443784716410942),(1940,108312164221061),(1941,968374535467376775),(1942,1008928925903593630),(1943,1013430876397371487),(1944,16711983287),(1945,1031424932129833108),(1946,905316444572688534),(1947,8080475631340185878675),(1948,1031424932129874068),(1949,96718677692073663508422681),(1950,1067478469972664518),(1951,99516071190662),(1952,136904567349431),(1953,131957436039345),(1954,1035953266741813289),(1955,1040435979809603750),(1957,139100368904339),(1958,3320765255824324354092),(1959,73753182891143742128226472),(1960,7261830578286269596025549368918022),(1961,711647912471830561),(1962,1396180210076278806),(1963,140754200223925),(1964,981889732597473426),(1965,1013429776953229513),(1966,123709689569481),(1967,1080990367828877417),(1968,7600914342913118437519),(1969,792726454291046533),(1970,4503234731599910820776388678795406),(1971,14020088513049064284205),(1972,999917328065290393),(1973,9445872506202622533789),(1974,421966752096624259329823143097241952206852),(1975,14020646992939305050141),(1976,107599010140683813456879657),(1977,309521584107501446457467330589),(1979,36574286156377732552056861),(1980,6936791010669057196179),(1981,11806208975238309601309),(1982,72846082459332233862955144),(1983,7932924198398115102855),(1984,170982179242088),(1986,1139536614974202029),(1987,170982246301758),(1988,1400686561704026167),(1989,9003042556543166087317),(1990,1130538761300140182),(1991,1720497661390233703),(1992,9445746381771072995481),(1993,1720443784515035223),(1994,9335092958717990576297),(1995,4990064567660894311008860789604486),(1996,792728653515522181),(1997,1693422187489140777),(1998,9003042556543770403012),(1999,16712106167),(2000,76473782561670216627486877),(2001,1441187618913255455),(2002,9039940542241757790361),(2003,761196308224704645),(2004,1040449724912705683),(2005,9445818463007295275182),(2006,112163609419941),(2007,1139543211977056432),(2008,9445818456959444263057),(2009,1616859344019447902),(2010,77680605177702377904586888),(2011,13208413752811003355174),(2013,13134545706772720951337),(2014,1441187618040913952),(2015,98966516703367),(2016,1396163716931960851),(2017,968373436425642131),(2018,1080989268317249641),(2019,77380144799411770892746909),(2020,13577312602188096593959),(2021,126034981293335217824931860),(2022,11437445232199360487465),(2023,122060220457095),(2024,122060220211335),(2025,37783396443449041405517855),(2026,1040455223410417811),(2027,484581366593525060521805575663115454234660),(2028,1396163716931960863),(2029,210014103625815),(2030,68010268423848631332905102),(2031,3505273228957730586668),(2032,309521886228262374873621823536),(2033,123709689569425),(2034,139104932995287),(2035,136905573056566),(2036,1860055373164896318),(2037,4612194981816908103728),(2038,141303955292272),(2039,33551491951468893700456479),(2040,36574286156368385428193288),(2041,30829305680793252013326340),(2042,16711983319),(2043,1008906932113825913),(2044,37783101318059662709833774),(2045,968361891083747475),(2046,3800484172986658979881),(2050,36574286156377731746750493),(2051,563016480854884414),(2052,968374535937269896),(2053,5792966772360890876038),(2054,36574286156377731746750489),(2055,1441249191900184631),(2056,1697908740726382630),(2057,1441187618107940889),(2058,999917327058518166),(2059,1013410532143865992),(2060,8301940157311056339097),(2061,1035945575865442455),(2062,113945095885364726040289321),(2063,107598678058756990325727277),(2064,1842007985816510510),(2066,936859236700463249),(2068,206716307046501),(2069,968378385771577497),(2070,135802303979684),(2071,1035941177416278183),(2072,8782540869556344792471200375939080),(2073,27203708975712865310048295),(2074,37782732329121247551463465),(2075,4612194981814492127285),(2076,309518561313305554164793163820),(2077,1860091657854001255),(2078,13208377720165559361609),(2079,13245325257006199382081),(2080,34156176249234388490338350),(2081,1040455223410417817),(2082,11363649245956354228265),(2083,1400688211173105726),(2084,37783101291024319976538160),(2085,1035941177416278159),(2086,17531453733450004876681220),(2087,11363757363134139375652),(2088,1720442134777831503),(2089,97925795618181276881854485),(2090,108203325431501441642864647),(2091,210014103412795),(2092,8302034753246343700625),(2093,17531453724441157293981700),(2094,9335178530961617551548),(2095,11806425149670295044137),(2096,14020088509751603486811),(2097,756683909819277361),(2098,27203708975711765798461486),(2099,1720443784716410974),(2100,11806425149670295044141),(2101,11806479219254303899693),(2102,30829748429675369062522886),(2103,63476924625512144645910558988810158120),(2104,222105711403052),(2105,945894393044345653132953960510),(2107,11806208975238779445265),(2108,13208620918393929523270),(2109,299612923976687449788758859793),(2110,13208422760010325221414),(2111,15237519568823500128294),(2112,1031448572971753524),(2113,309514329703916443748513726508),(2114,61146779975913399661411661500725461038),(2115,11806353092076256960529),(2116,250091091644622525645348741157),(2117,299616552525263421529548595217),(2118,210015110160455),(2119,114852565098911131977130029),(2121,89464680084040120937947153),(2122,76472970819353782246613160),(2123,945862663575195233759448121438),(2124,1720442135247331383),(2125,93091014645392451370721300),(2126,9335137992517053128864),(2127,886398317425758372751909134373),(2128,1085491218744918212),(2129,9335137994716411928752),(2130,1139511323186667673),(2131,5192905994554511962466671706652840),(2132,9076838540037124972679),(2133,106115691372716),(2134,9076667379610442629270),(2135,10920940892388331790341),(2136,1013398437112299536),(2138,11363487112520941248532),(2139,89464532510089730620424200),(2140,1720437186371239983),(2141,9335137992515777699993),(2142,9335079443514820132892),(2143,9335047906772287815708),(2144,8302030215556687446044),(2145,725163654659670032),(2146,1157564208629153856),(2147,8276134276314787336632057165553712),(2148,11363433064927097757716),(2149,108202919607636518030991401),(2150,9482765964655509372982),(2151,1099008066954502340),(2152,855784545857036423),(2153,111225344855152482161532969),(2154,76471236537145840095379486),(2155,8301940144115842990225),(2156,8892344059559182409887),(2157,8892344063958235553945),(2158,107598678076772488547999780),(2159,59243416400319521383055493),(2160,1819489987679658030),(2161,113945723119710775861354537),(2162,761196308224704657),(2163,1085460430070096008),(2164,107599010140684363212816420),(2165,66497856775238581576958099),(2166,1031427681043259561),(2167,105015642783903),(2168,9445872502354264948909),(2169,6678405983748827086872),(2170,9445818464106471563440),(2171,11363649248705133297709),(2172,72240955565824604694970503),(2173,1013398437112283152),(2174,62870599701049876713406600),(2175,8892407130296810021038),(2177,107603142445550652047007842),(2178,1031430429688012936),(2179,100615985488004),(2180,1720442135448633391),(2181,824254950418931862),(2182,93091568245876895357747245),(2183,1000371018179327175831755169845),(2184,14094753691269427855407),(2185,115465993126336620609208367),(2186,1013410532143866004),(2187,824246153117745284),(2188,9076879075184429351078),(2189,623994323798500117755466940549),(2190,131957435982015),(2191,8301958181607116439685),(2192,9076897063191639670932),(2193,1121530463808921783),(2194,222660030251014),(2195,1139536614974136489),(2196,1085478022457639057),(2197,9076883578784056729766),(2199,9445818456959310102673),(2200,9335137992517052792977),(2201,633901773564598933446817489085),(2203,9445872502354197463197),(2205,9335065917328211648665),(2206,8523422693281114529927),(2207,716156463525970052),(2208,1715940185089040446),(2209,815247201072816281),(2210,1026934527983943812),(2211,3023169),(2212,77682819061745439835922596),(2213,1860053723897454654),(2214,1112515015465148580),(2215,9002826355171669549204),(2216,9187509996730573037737),(2217,16980582625),(2218,123709890871453),(2219,309521886338974364512666509337),(2220,1720442132025958439),(2221,1085493418036633764),(2222,1008928926910218396),(2223,9335165016312028504233),(2224,76473819464168312482922665),(2225,139103322218702),(2226,135805055565988),(2227,1112515015532159109),(2228,609136020754357694537387278535),(2229,107600485893726007131431013),(2230,9076694401208206639236),(2231,1035927981732978822),(2232,158883322904620),(2233,309520072249196622269337010231),(2234,8523220018653901873302),(2235,9445818463005617758384),(2236,111225344864159682556985361),(2237,11806425167262682431505),(2239,14093821435703147896863),(2240,37479061866046405432614940),(2242,1950094376470749206),(2243,9445602263833009979551),(2244,6247269378149671555078905619709958),(2246,1121523315975774305),(2247,16980582593),(2248,1085494517682479270),(2249,9445872510600199495868),(2250,9445818460256972906672),(2251,1031448572972146821),(2252,77380587593330981982445756),(2253,8523265057398552051848),(2254,869296994006646920),(2255,8855464099249048592480),(2256,8523265057398753271955),(2257,9003051565391755419781),(2258,69822882543159460287029401),(2259,1026931225086951495),(2260,130577196896100666317717542),(2261,9445602261084432228505),(2262,1153060608063275196),(2263,77380587593330981445533873),(2264,14093821435702678134815),(2265,1153054011597119655),(2266,34155954888303853835837493),(2267,73753182891143742128267432),(2268,945823066051981443245023961132),(2269,76473819464168312483012780),(2270,67102135271650004401569934),(2271,279807698323486957053413761044),(2273,19647295310230786880356356),(2274,819741997962616886),(2276,9445746396615687774361),(2277,122113314206227216940310560),(2278,93091568025196665124528169),(2279,604183958513272144484042457221),(2281,309519164374105167747145441300),(2282,139104932864215),(2283,140754200355045),(2284,8302034753246343667857),(2285,9187564039927510933664),(2286,13577348635934797389872),(2287,139103724306519),(2288,9445746389468392448153),(2289,8621046651157975999391358970568708),(2290,111225344864159680141066285),(2291,257522661627091298389806432294),(2292,93091567993669817861308421),(2293,633898146418074599845939970182),(2294,824246703007793284),(2295,1139536062601142440),(2296,5903647236803349586053),(2298,945894393044345653132953894950),(2299,1035953269896061033),(2300,9445872500154771439775),(2301,124807321936022),(2302,73753182900152591254454440),(2303,8486529178192438960152),(2304,76471310414191377426645016),(2305,1035953272043544681),(2306,1396198901975277621),(2308,8302025738897511932049),(2309,1139547611298848961),(2310,1139547611298848832),(2311,14906410425564845744160),(2312,68009715161141307633746065),(2314,105015844151468),(2315,1013422629590696072),(2316,1441255788969713689),(2317,633901773564472824409638756521),(2318,287230501269316142261292228628),(2319,139103322218524),(2320,2250741493063529701382),(2321,96725429056282854917668884),(2322,35063018025749120331128852),(2323,16643711001),(2324,9335151503315935174813),(2325,75566055071188231870718099),(2326,7674732831760427630725),(2327,62870046294216368882516103),(2328,76473561115164140952322208),(2329,1139540463600836772),(2331,633901772974222031897009561653),(2332,11363649245956488470569),(2335,11363649242107862032389),(2336,8892235973167320187033),(2337,626471413245770012427306827944),(2338,116011228913830),(2339,105015575683230),(2340,107601666449312979251273769),(2341,77380144848951916751347888),(2342,1085481323140268168),(2343,93091752492638501932867609),(2344,1387190602873348132),(2345,1040435979809603719),(2346,124825760307802113051123753),(2347,14093861959301754970135),(2348,108203030288100962368938063),(2349,11806208965891655467037),(2350,36573843384974869593858077),(2351,1720437186975457367),(2352,8855473066865884733464),(2353,8486529200182671515712),(2354,8855473069064907989020),(2355,8855337961076086874140),(2356,8855473088856117289024),(2357,299616552193217536697978773545),(2358,1860034479222349855),(2359,1441187618913386543),(2360,9445872508950931792053),(2361,1033125767164584837124),(2362,762601591532319595810621988870),(2363,1121514518004293782),(2364,140754468937943),(2365,14094280846850437333102),(2366,609136020865038153478327918729),(2367,1108020213407473862),(2368,9187491980684071280797),(2369,140754199961781),(2370,9076766462650871070879),(2371,16712081472),(2372,1032478867289171909012273487901),(2373,940872213290266487855325290545),(2374,1020137854755225456224896262161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695720,get4 s2695720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c3d0871f0cb5 0x37442ac81f11c52 0x209426e811b0276 0x31cc55881a70b8e) (w 0xca422f830516aa 0x69e115805d0f92 0x69c0b88e491691 0x3d8c7d341a78456)) (q (w 0x1f241948c73034e 0x323a0d3c05d0456 0x131c11587c9199e 0x69e3e48191034e) (w 0x26ba181c99b1f89 0x4743a083031b46 0x49fa181c4070ae6 0xc0c4f543498e36))) (q (q (w 0x2ac493c8029134e 0x130402e845d11d2 0x8ac30e84ff18c2 0xb43e481a70be6) (w 0x174667800d1f4e 0x13fc2b9813b028a 0x17cc11587c90c3a 0x31cc1534303834e)) (q (w 0x2247d3802d0652 0x51409d800d0606 0x17cc30e84ff0ae6 0x1f24115805d034e) (w 0x6443de84c680bb 0x1f24115805d0d22 0x69e3de86bc80bb 0xc0e3e48191098d)))) (q (q (q (w 0x131c2f98fd1096d 0x6446e5800d1eba 0x12c57744d98f92 0x1c9468e46bd891a) (w 0x7c456c87a091d3 0x1adc79e490191d2 0x14dc3e485c71202 0x136400686bd091a)) (q (w 0x1af6003815689b3 0x16942fe499b89b2 0x493a2d2c5730aee 0x1a542514a5f87b6) (w 0xf0c7ef4ab18d3a 0x427c3184ad987a6 0x249449388c911aa 0x188c83386c5180e))) (q (q (w 0x24ca572c6950e86 0x2d26048808b227e 0x262449c81371439 0x5dc0b88e491692) (w 0x28762158a8a826f 0x34ea545c3d92399 0x15c25a4c7250e5e 0x2f363958b5b8e6e)) (q (w 0x2f7e20887751fc1 0x28c45888f550ec9 0x2d2639c86b10de 0x238c3544c918be2) (w 0x146c68d46a9908a 0x332e09f8cae997b 0xef41ea8ae906fd 0x1d6c6024ce386ca))))) (q (q (q (q (w 0x342e2be89d099cb 0x20dc48f8bd71edd 0x270484d88510fde 0x99467289a71a5e) (w 0x28e44ce875b073e 0xf2689cc6d13ca 0x293c4f64d1b879a 0x178468d89c11c06)) (q (w 0xf6c21f4d1d8eb6 0x2ccc63789ed13d2 0x344c4c58d1d13c6 0x2e144b98c6d13ca) (w 0x28e4203828b133a 0x269c3ad839d073e 0x355251cc0fd19ca 0x1e241ed837516b2))) (q (q (w 0x28e21bac9e50e8e 0x2184318471d8e3a 0x5f41ba891b0e2a 0x1d1c3ba869507b6) (w 0x346c4e0437593ca 0xdd2689c9e31473 0xdd64f2823d0cfa 0x27a463787cd1a25)) (q (w 0x26744f68c6d06ea 0x1db43b78f170e92 0x2e140068973005a 0x50c09c816b1316) (w 0x1d6c07e871d027e 0x7320b5cce5134e 0x33944d3803d079e 0x1c7609f898b06eb)))) (q (q (q (w 0x420a689c7492419 0xee465e8c09078e 0x23d433e8d550f1a 0x2494494899d146a) (w 0x1a547c984ef1232 0x1b0c65386db1886 0x1c8c3a58e4f13ca 0x1d143ba8f9f0e3e)) (q (w 0x2ef438e8d1313da 0x1d6c0a3813f13c2 0x13be36f8ce5134e 0x3314476821f17e9) (w 0x143c16689c10616 0x38142038e6d0cfa 0xe744f286c30db6 0x1c7c391874b1c9e))) (q (q (w 0x1b7c67289a70eb6 0x3e7c277803f133a 0x229c18280b6807f 0x13bc01f82b50512) (w 0x47ec8c68a8e807f 0x293c48a84071496 0x269c01f897316c6 0x7342ed84ef19ca)) (q (w 0x1db42528aec807f 0x13bc01f89e124ee 0x1044f0403f8eb6 0xf3c7368893133a) (w 0x31b44e0898b13ca 0x2ccc751911513da 0x33944d3803f13c6 0x2eac4b9403f82d6)))))) (q (q (q (q (q (w 0x306c0b884070416 0xf3c01e898b027e 0x1db470a87231382 0x269c3a2816b0eb6) (w 0x38e44f6877519ca 0xfc4f48c6f13c6 0x1061e7803c807f 0xc7466b40b79382)) (q (w 0x2674041893b03ea 0x51c4f08e7102ee 0x4e4006813f1316 0xf3c0a18973170a) (w 0x33944d384fd13da 0x88401e89e282d7 0x13f44f683cf02d6 0x262c67289a712e6))) (q (q (w 0x21d47bd416b827e 0x2ccc4f68cdb125a 0xf3420b803d13c6 0x278467289a702d6) (w 0x5ae09f898b028e 0x4a1a277cea31381 0xd7c6e3416b82d6 0x2bb672a845f11db)) (q (w 0xa3a27ec4fd13d9 0x25cc0bf820b1e36 0xbf401e8a4f1316 0x1c8c5f9839f080e) (w 0x27449438f9f079e 0x269c3ad85db0afa 0x5ac63789e309fa 0x1db20b5cce5007e)))) (q (q (q (w 0x278401f875b1f4a 0x2dc4c5416b82d6 0x278c0b5817f1c2a 0x33944d384fd18de) (w 0x5ae02089a6816f 0x17845b18a4d1849 0x2b5c70189ed0eea 0x269c3ad83751382)) (q (w 0x27a401f89e719ca 0x4a321bac1d3016e 0x321420b87b71496 0xfc67289a70eea) (w 0x27b44b9893b016e 0x2c1459982210452 0x74c0ba837513c6 0xdd662689e083a7))) (q (q (w 0x110227ec5d70bd2 0x3cc44f24bab879e 0x26745dec67115ca 0x13f405b89e713d2) (w 0x30263ad803f03a6 0x27040fc831f1c01 0x27b45998e0313c6 0x267464284fd1812)) (q (w 0x27a401f875b03a6 0x2dbc49d41d3816e 0x2c0429389d103d2 0x1aa227ecc270a2e) (w 0x1b9c11b85178a36 0x20c4477829f1df6 0xe64132907f11a2 0x13f4203840b082a))))) (q (q (q (q (w 0xdd227ec31f0ce2 0x321427e85d70bb6 0x2ccc70189e31382 0x33944d3875b13da) (w 0x2dc4f4803f13ce 0x74c4c5817f133a 0x27943a58aca86eb 0x269c21b8e6d0faa)) (q (w 0x1e2405b89e919ca 0xe64026800c89fb 0x10ac216836118d2 0x262c3ad8d2f042a) (w 0x313c0064c0983a6 0xe741cc83611837 0x298410b84070042 0x1d6c27e9049222a))) (q (q (w 0x267418f803f13ce 0x27a40e9898b02fe 0x30244e083cf016e 0x5fe67289a706ea) (w 0x380a0e9cea313c5 0x13f64e083758eb6 0x87c2be8bf713a1 0x249451a8b6312e6)) (q (w 0x13f44f68c851f26 0x269c4e084ef13c6 0x278405b803f19ca 0x4e40a1800d028e) (w 0x1c740bf403f82fe 0xc7c82444fd807e 0xf3c79888928e3b 0x13f44f18b3313da)))) (q (q (q (w 0x4fc4f0898b007e 0x2dc4f4817f028e 0x117201fcce5134e 0x300205bc22507ca) (w 0xd3c605417f8406 0x13f63e5876888bb 0x1eda449c6ab2465 0x302639e877514ca)) (q (w 0x17b2605c4d51069 0x1adc32247718ee2 0x335e3668770989b 0x78a672c5c91dad) (w 0x344e2b98e1d0a16 0x126268ec41f1c7d 0x19ac57244ff89fe 0x34be7f4886a95cb))) (q (q (w 0x37c269ac4190825 0x38243284d3b8d8a 0x16c46eb4d778ca6 0x241451a8b9e9b47) (w 0x212c8f188509b77 0x86c6154851869e 0x380626d86189baf 0x1b143ba8a530dcd)) (q (w 0x354a529c6950cca 0x80c2244e09946a 0x107c6a74e178646 0x10445db8eea9c4b) (w 0x30425dbc73d0eea 0x50458d4e298a86 0x19b43628c089637 0xd3c1e78e9a9cfb))))))) (q (q (q (q (q (q (w 0x127e24f862e9daf 0x1b6a23cc4791589 0x3c2e32f86590602 0x46a278bc67124a9) (w 0x3d2642e8bc911ae 0x1d92491c34f1245 0x444c5624dbb9b76 0x16f42da83c907ba)) (q (w 0x3dbe2f98ea69ec7 0x2a8a753c5ef1d4d 0x3e745c44aa383e6 0x1b245474b898962) (w 0xf743c74f7589e6 0x1e3a7c1c8451ff2 0xc5e1ee83170f5a 0x2e7c43b8f6302f9))) (q (q (w 0x241451a86950eea 0x242c47a89031496 0x3d8e03b800c8f5b 0x381e31182e71c0d) (w 0x37b27cec07b245d 0x81c6004fa5890e 0xc740fa84489803 0x16d42de8ac49f73)) (q (w 0x334a1e4c3c907ba 0xb547d543dd8922 0x2fb27d5c2b50592 0x17e47894fe184da) (w 0x1d141e78bac9fd3 0x400618f8baa9fff 0x24741b7871102f9 0x399446788cd0fde)))) (q (q (q (w 0x42b2466c7450d2a 0x14342b848cf9736 0x15ca5cdc75d0cb2 0x3792801c5090a1a) (w 0x124461a405780ae 0x189c4894c358eba 0x409e04780e2a047 0x41d61ea81fd0891)) (q (w 0x3b9a841c5ef1e25 0x122c8504ee78e96 0xb4077800ca123 0x7ec0818bae81df) (w 0x13ec3db509f869e 0x10c525888f153a 0x16f443580190202 0x110c7ff8baf1d36))) (q (q (w 0x1dd41a78b5717ca 0xf543a28411213e 0x42860fa8e9c911f 0x152a859c6b522ed) (w 0x140c7d251018a02 0x3e9632c8f0b0982 0x32565298c951fd5 0xef420391410f1d)) (q (w 0x3254185846108be 0x32563ba87430d2a 0x322896c11102dd 0x39843305135860e) (w 0x44e620b8b789cc3 0x2ff28bec3ab0869 0x460e3ba8a27149a 0x44ba8c5c7cf1929))))) (q (q (q (q (w 0x40fc6a0512f8452 0xa5e2088296a31b 0x21046e1877b1849 0xe8a8d4c8811106) (w 0x19441328477160e 0x35147304b078ca6 0x198446d8bc904da 0x2f2e1368bca8cc3)) (q (w 0x21aa6a2c6710822 0x357c6fd4bdb97b6 0x2f2446a8b929abf 0x4706111861e9cc3) (w 0x337e0f9841719bd 0x471e37d832f0db9 0x1a648ee82bd1cc9 0x127c53151cd8e7e))) (q (q (w 0x245448d8b1d10c2 0x19946bd449f8c46 0x478e1aa905aa3a3 0x1c12476c8ed08b5) (w 0x398449351c7a38e 0x1db2730c7b7125a 0x47ce3ab8e4f0e3e 0x292c8d4d1a91aed)) (q (w 0x16ac3c351fb963a 0x46ba1dbc3b70e72 0x28922d5c32f199e 0xd8c07d4cb99972) (w 0x46be5258eb886c7 0x433a1eec75d07b9 0x1d842bd52078d5a 0x143c89a520d82a6)))) (q (q (q (w 0x38be3b08e2e8a1f 0x7960a9820f03c9 0x44d63ac81411e25 0x1b1458e8a4b20e5) (w 0x2f8639e8be0a0e7 0x2baa5b6c52716d9 0xc2c8024a6594ca 0x382e0228e0aa427)) (q (w 0x48d63e38ccf2331 0x48ee6e5924d098d 0x3a4a2d5c7c70b55 0x11dc328523d8282) (w 0x15343898571249b 0x189c180865e8e27 0x1b6436d875d0916 0x493e03f84b28db3))) (q (q (w 0x12d251eca3d2131 0x400c65052559b1a 0x3cb62608f2c9943 0x2a623580a909d9) (w 0x460a93fc077245d 0x125474251838bd2 0xd840a6839e9d0b 0x107c803528d8ec2)) (q (w 0x2dde5bb8902a51f 0x18e255ccab90dc9 0x17cc26342c38586 0x1cf45b852918bde) (w 0x4a4e208908696e3 0x374070821d0161 0x232451a8bd0a52b 0x4a5e18286da97a3)))))) (q (q (q (q (q (w 0x449a784c1451e11 0x139423951278c4e 0x122c6f044738056 0x24846a05299812a) (w 0x1354423529ba2fe 0x1e3c3c885e720e2 0x247c7ed8a8f0f6e 0x1dd442587ef1496)) (q (w 0x84025800ca53b 0x122c92a529f81d6 0x50421652559f52 0xeac1659214885b) (w 0x48562ac81568597 0x439a950c53b1f39 0x1d0c6d150e7811e 0x11dc83c8d929b47))) (q (q (w 0x54c2ba85730e6e 0x4a8e00a8466a0f3 0x4a963af848f2151 0x35b22adc55b0b41) (w 0x3dc65745a18756 0x3de3a980f10b42 0xed46b680eb195d 0x1d7c07b87390762)) (q (w 0x3de3a983590c4e 0xed64e083d512e5 0x2f1a2d0ca1b13d5 0xaec12b863f05ae) (w 0x3dc3a986270512 0xd64075839ea54f 0xe0a954c75f254e 0x1d4c12b863f05ae)))) (q (q (q (w 0x4aac65382baa557 0x3dc953865b2552 0x3de1ac86270ebe 0x96c8cb8f8b1945) (w 0x286c4fb51978ea6 0x4a9e952800c93ef 0x1d7c1458c411225 0x3dc00683590c4e)) (q (w 0x3de1ac8627232e 0x42a2726c7531c99 0x3132854c75f092a 0x1d4c12d84c708de) (w 0x96c2378644989b 0x4a34006446f8ea6 0x6142f88fdc8c8b 0x42ac5e98bce9fbb))) (q (q (w 0x17a45804bcf8ea6 0x4aa60a18c9aa32f 0x255a955c1551935 0x7d44c752ad8b1e) (w 0x135454252af927e 0x13ec2cd82e50dc6 0x11043b28b6b1c26 0x241448f87b90f6e)) (q (w 0x2bcc3f78a4b10da 0xf3c3ba873d1096 0x13ec2cd8a84a563 0x1ee43db82e50dc2) (w 0x292c48788750882 0x1dd470984d51206 0x28d439e83cf16d6 0xd7c57852b3920a))))) (q (q (q (q (w 0x41d618e9074a56b 0x2f295bc5390971 0x1f2421340bd845a 0x224a213c21b07e6) (w 0x35a635590cf1ad2 0x1c443838f8116fd 0x1d9473483909f03 0x239a734c73d083e)) (q (w 0x2f843c786d109aa 0x1e442cd87750e7a 0x28d448788750eea 0x1d944818a4b120a) (w 0x302480384fb0e7a 0x239e0af84428da3 0x1e3a95cd0831fc5 0xb061e984410582))) (q (q (w 0x10441ea8be30881 0x482e3a4920a97c7 0x44d295dc7c324f1 0x10a457f51358bf2) (w 0x2f7610e8bdca57b 0x48425c8c74f1721 0x1f4469b52118432 0x1de63a287789a6f)) (q (w 0x287293bc14724ed 0x1d5c32c4a1d82a6 0x3a9e2ab8ea6a57f 0x364a714c2191c51) (w 0x10a45e74d938ec2 0x46663e39198979f 0x3332921c74f2485 0x172c9144ccd8f8e)))) (q (q (q (w 0x2a2e3a28a8aa453 0x2e6a8b0c72522c1 0x50c7bf4b9b8922 0x79621581e49eff) (w 0x46ea01dc34f0075 0x83464f51bb8e4a 0x44ce3e39132993f 0x30a2747c66f1d1d)) (q (w 0x1f1c90d4c298fa2 0x127e334849ea437 0x1eb2334c74522ad 0x2bcc6b547ad8cf2) (w 0x3e963ab8fa49ad7 0xc3a583c761160d 0x1d14558430f8d12 0x36c17c80c89563))) (q (q (w 0x11a425c40c981c6 0x264c333899085f3 0x264c3368994a2af 0x1f441158e66a583) (w 0x481e2349206a587 0x4b163008b0d0c2d 0x1bfc32d82f519cd 0x3cde1b08f36a58f)) (q (w 0x8ac961859f1569 0x1442965c7d12593 0xb145c745118a62 0x1fbc39e83d916e2) (w 0x4b364828a35121e 0x3fe47c185bf173d 0x22bc25f87750e7a 0x285c4ea45bf907a)))))))) (q (q (q (q (q (q (q (w 0x30dc23484c6907b 0x2672457d09107ba 0x1e425cfc9e70cea 0x375a3bbc7770b36) (w 0x3e8a7c1cc371eba 0x1ad42764bdb97b6 0xffc0e052cf8156 0x35c414f52d18b96)) (q (w 0x1d141ed8a569ae3 0x4b4e236864294af 0xe3296ac1450019 0x2a021d3c3a7074a) (w 0xdea540c75d0c4e 0x29495052d7822a 0x3ace2e18eb2a543 0x214400a80111b5d))) (q (q (w 0x9b44198b8f0542 0x4611e8623069e 0x39240bb80230019 0x36be110837b10a3) (w 0x7ec20881cf2131 0x94425592c6a5b3 0x189c3ae865904b6 0x12ae3a990cf1ca2)) (q (w 0x30aa74ec1fd1d39 0x26d2700c5f51c02 0x4b1e4de89ab231a 0x3f8a6e6c5471b99) (w 0x276296dc61f18ca 0x17cc30b52dd8b1e 0x29c47d152df8a66 0x17bc2634a71882e)))) (q (q (q (w 0x465e20b91969f47 0x18723b5c9a90ed5 0xd2226dc61909b6 0x24a451e49a9a2d2) (w 0x104446d88d71792 0x4b8618582a8a2d3 0x41047eb86e7046a 0x439611490e49faf)) (q (w 0xbb6101832305d9 0x4b8e32d86c32131 0x1982896c08b2259 0x13846f646618d8a) (w 0x41401d44e18962 0x20dc42c8af30fea 0x3c52972c85d11ae 0x19c462e52e7967a))) (q (q (w 0x33de1ac8cf698bb 0x16b2974cce51b95 0x4a4a0c2c1850b86 0x2347cc52eb90ea) (w 0x4bb612982ae9f33 0x1da2977ccd10fbd 0xc8403a52f18faa 0x13b203ac2a1053e)) (q (w 0xef462552f38b5e 0x2e3c9108ab6a5eb 0x483402b52218e82 0x155c3ae85f90af6) (w 0x4bde24590248af7 0x1d94385870923cd 0x45b28f3c26d1ade 0x4be61ac8115021a))))) (q (q (q (q (w 0x2d3a78cc1451e31 0x107c51f4b4f86b2 0x4bee3ea8f56947f 0x103c3b28b132141) (w 0x122624484b69627 0x1cfc33386231ced 0x466e141919a9cef 0x2dba97ecb1d197d)) (q (w 0x123c6ed4b6f844e 0x374402c800c9bb7 0x35e297fc17517ee 0x3a6a6bcc84310fa) (w 0x3952980c3c306aa 0x8446314ca7994e 0x4c0e3a5876698c7 0x12e24d4c7211351))) (q (q (w 0x374a982c46d011a 0x131c6db9307811a 0x37f645e8dfca613 0x402e24680912015) (w 0x423a975d2eb1259 0x1d0c1e9831514d2 0xb24016826294d3 0x347c25282ad0556)) (q (w 0x4c363ea91d6a617 0xcf2975d2eb1d71 0x17cc7b4433d8146 0x972988c491261f) (w 0x11a477281f721b6 0x4448f850dba2b6 0x4c5639187a8a627 0x4bb298bc82f1c5d)))) (q (q (q (w 0x10343f052ed811a 0x5400e8ff0881b 0x189416e8ce6802b 0x35bc6da839099cf) (w 0x2f24208826d0cea 0x24ac73d5319921e 0xa4602682909257 0x4c6e20781f5162d)) (q (w 0x412a98ec11d1cd1 0x30fc6e3504b8a16 0xd041f987510b56 0x2c8e3e28b228ea3) (w 0x99c5e488391ae1 0x35c689987a2987f 0x3b4a2d5c5ab2145 0x2f4c4d3513387b6))) (q (q (w 0x4c8627b8650a63f 0xe3470581270fc5 0x208c41487e106aa 0x18bc15e801d048a) (w 0x2f244648b1d0c62 0x188c48789051206 0x18be1f989a6848b 0x3982411c4d11781)) (q (w 0x20a6208826d1f02 0x2f067538f6f098d 0x20ea705c6271c99 0x20ee3be83550832) (w 0x24ae3ae848b1255 0x1f9a597c7c5165d 0x1f5a726c7210e52 0x1f5e00c81270256)))))) (q (q (q (q (q (w 0xd3c7ff8baf1d36 0x81c2214ea7881e 0x2b148848d9a9edf 0x366e51287b709f6) (w 0x327c0c9211a79 0x317c6124e859d0a 0x3ffe34a88c098bf 0x27a28f1c35723c5)) (q (w 0x129415653239c2a 0x1c7c0bb8fa508ae 0x115e70a8cef2616 0x44fc252c07f1c85) (w 0x4c2e44284809c87 0x115475081691441 0x1d6c941835908a2 0xfcc3a8846088ab))) (q (q (w 0x1d143ba8b7287e7 0x4a0e42a878c96e7 0x4b961a792e51c7d 0x3d9a68acd151b85) (w 0x278a5acca8b16b2 0x29e47524dc398de 0x37ba7b3c34f14ae 0x43fc37e4def8e3e)) (q (w 0x17c40c250ff8e0a 0x9c417082f2830b 0xb8620e82e90d9e 0x1b3c1388d6305e5) (w 0x289a138c41d05d2 0x32174cea510b6 0xbce7d4848b249e 0x13a47e18f190019)))) (q (q (q (w 0x4c96724800ca49f 0x367a993c215249d 0xc47398a2f09ca 0x4ec7444a2f86f6) (w 0x2548824d9f821a 0x3ea42ac88aa9ce7 0x3cd4634800d06c2 0x1542455c1471e32)) (q (w 0x134259455186a6 0x284064532980b6 0x4cae13d81a88193 0x4bb49838f990d81) (w 0x1f4401483411cbe 0x4bbc4674f998a82 0x42ac3b08d910732 0x10141d68e54a5db))) (q (q (w 0x23b485343ad99a2 0x23b64838b70880b 0x4bb42a0856f1bd5 0x241e01487d1174a) (w 0x397a360c4e70d81 0x37aa72ac7d108a6 0x1b7438150a78916 0x1112977c5410f4a)) (q (w 0x1b7426084c50ba6 0x10a422582d70e02 0x15043e880292156 0xcbc2298aec8897) (w 0x1f4472a845e95db 0x1b044838a6e9cab 0x1b0601487d105ae 0x1f442258aed1ca9))))) (q (q (q (q (w 0x3cca225cba50ec2 0xeb412d88ff0042 0x101422582d70d82 0x429c5d287610052) (w 0xb5e3e88f990a82 0x10942148dc725dd 0x150485387d105ae 0x1d041ed88ec85af)) (q (w 0x112e40c8956875b 0x42ca360c819134d 0x22c78a49078676 0x11ae16b8b4108d6) (w 0x187a576c44f1cb9 0x2d0272ac61d0b3e 0x2d0272ec7d12592 0x2e942e94f998456))) (q (q (w 0x1f4472e8f990c3e 0x11ac72ec0290a82 0xe6216bc9e905ae 0x27a2025c04d0096) (w 0x420c263446b9cba 0x1d843d28c3d1cbb 0x30ec8418dca9f33 0x11aa977c761029a)) (q (w 0x4bb2235c2d71f32 0x1f440148ba5120e 0x50c5a04ba5987a 0x3409c8b40a5db) (w 0x1b7487a52eda5da 0x1f441a08b3b257a 0x17fc9614b3b8982 0x130c2608b2912ae)))) (q (q (q (w 0xcec8d0828ea57b 0x46ac22f8399001a 0x10ac59d87d11e36 0x4bb495e8b410436) (w 0x27a416b846b174a 0x1de456242d793a2 0x2cee6de89a688d7 0x2dc4162c2c506d9)) (q (w 0x10845624ba587b2 0x3ea41474dbd8836 0x3cfc0068e892343 0x4ca47968474a57b) (w 0xe7c65492bd1bf2 0x4bb61ac8761028e 0x169212ac25525ad 0x4af4976848d0a5a))) (q (q (w 0x1d840a3839f1952 0x2f4c5e7825506b2 0x34c46548a21119e 0x255c50d8761028e) (w 0xb5c4e889e9134e 0x2f4e2dd897284ab 0x3212ac58d04a9 0x9544f151a1a342)) (q (w 0x14b4925425585ae 0x2cdc259524b8bfa 0x36dc2638701232a 0xb6c13080230062) (w 0x1e043d58c750366 0x42cc21492350f46 0x1acc3d384251b8e 0x286a0d9c7c72156))))))) (q (q (q (q (q (q (w 0x1f1c5aa915d1c5e 0xb6e2c6895684c3 0x42cc16b89e304c2 0x1f1c2128dc72156) (w 0x6cc39089e913a2 0x274412a836505ae 0x1f1c85586b30f4e 0x3dac11841b393d2)) (q (w 0xa0c04a84af1226 0x486c87f85452336 0x371c35981b31a0e 0x1f1c4e882d72156) (w 0x10a4215842513d2 0x43720d9c429199e 0x9864a7895d047a 0xb5c212c2db13c5))) (q (q (w 0x2c09c8aec895f 0x2fa466685a31d06 0x10146e3871b0e4a 0x2b3c2578c7508b6) (w 0x10164f487c70366 0x116c19d8ff7114d 0x1bc432c44af8f8e 0x6ac24587a7235a)) (q (w 0x494c0e8823102b2 0x229c1af8be901e6 0x116c1a2833b1b8e 0x12bc3af87c718ea) (w 0x39e448384c682b3 0x56439687812376 0x6cc16b84050ebe 0x5664f489d10f8e)))) (q (q (q (w 0x75402885450189 0x1cd418487030746 0x367436a8289232a 0x16344f140518ebe) (w 0x9846ba9028818b 0x116a0d5c95d12be 0x1f1c0d98159065e 0x1d040d5415993d2)) (q (w 0x14463a41aba3ee 0x4372028c32f0f8e 0x15fc4cf89f1025a 0x278c3b289051192) (w 0x4b68fb874113ce 0xd84006808b16cd 0x1e543ce8739069a 0x47dc31483bd0e82))) (q (q (w 0x20520e8c761028e 0x756925839d0b3e 0x20bc0a38e3103a2 0x31d40968761262e) (w 0xcbc3e381ab2356 0x752096cccf00a2 0x1f1c8d59317028e 0xa7a0d5c761065e)) (q (w 0xd446b58d6704de 0x1fbc461904509a6 0x40a448789051072 0x253c4ae895f047a) (w 0x6ac50d41d1a3ee 0x144096869303a2 0x1e244e882d7018a 0x333c16e83bd0366))))) (q (q (q (q (w 0x14612a89e902b2 0x1bf43938735194d 0x1d3c35592431e9e 0x1f1c12a836500a2) (w 0x333c19783f70366 0x8c2028c9e902b2 0x44a43fc8081222e 0x72c13d919d2482)) (q (w 0xf9c19780511a0e 0xb5c0ac83f9199e 0x1464f487c713a2 0x108a096c5b72071) (w 0x1b6a0acc7f310d2 0x35a471141ab8f9a 0x79a0d9d12722c2 0xfc4ab405980b2))) (q (q (w 0x122c2368b888397 0x1dd45d941d18c4e 0x8c63888e1283ab 0x196a130c7750cd1) (w 0x1c7c0d48919223a 0x26bc14187571f3e 0xa2620b8b2084df 0x3e4a184cdef19dd)) (q (w 0xf4c422432f86ee 0xd160e589ae8677 0x2672118c23106e1 0x4ae430b43e79cda) (w 0x27921fbc5f502a6 0x31b413789c107ce 0x1d34677426f9d46 0x9bc211c9a7080b)))) (q (q (q (w 0x12be0fd897284df 0x134e4bc8e6d12dd 0x26ba2cfc5f51d69 0x27a413789ed1666) (w 0x168e2148c7684df 0x278232ccc3d1d09 0x122c7d246b38b02 0x1bc673689ec8db7)) (q (w 0x1c7c36d46fd93ca 0xa2c59246db99de 0x269a145c659001a 0x346c4b846599bea) (w 0x1e766e283448e03 0x2a0a3d5cc6d0db6 0x1f361a883bf0816 0x72a3fcc82308cd))) (q (q (w 0x27844d788158b02 0x310c7d247ab8f56 0x9bc3d589e2905f 0x1eae60289a684df) (w 0x4b9a434cc63098d 0x1d0c4f248a78a82 0x244e6e1826e920f 0x72a48cc1f32439)) (q (w 0x1044c5494f8d66 0x72c2c58912959f 0x25ca576c9d1135e 0x2a845124b338fd2) (w 0x30f45464b559e76 0x2a348538c3c96cf 0x1c8472786f3129e 0x244c5768cef0e3e)))))) (q (q (q (q (q (w 0x9be137876f135e 0x3d8a489c5cb2381 0x4c024a7c16f2626 0x44fc0b84aed8812) (w 0x110416f81309713 0x99452592e297d3 0x1dd45b58b75122a 0xc8c872893a9887)) (q (w 0x1f548e98bdf01fa 0x10443c4843713d2 0x255c63689e504de 0x2e145fc4c63879e) (w 0x278c0208bd31316 0x22446218c630f96 0xd3c4f08cef0e3e 0xf3c4ab874504de))) (q (q (w 0x3dbc49d4bf98eae 0x99449690e710ea 0x1f2c4f181ff1d72 0x2fe46318411079e) (w 0x108c3b7895704de 0x318e3a48cee97f3 0x11aa5fccbf913da 0x25422b446b8772)) (q (w 0x18ac2be89d10ede 0x27944e08ea313c6 0x255c5fc89e118da 0x345c28ffa88af) (w 0x33bc738871f1122 0xca475e800c9123 0x453c5668a2304fe 0x115c3a6811307e2)))) (q (q (q (w 0x27044ab821f1122 0x1b0c8f9445797f2 0x2d8c48a8a4b1f26 0x25cc4f08405134e) (w 0x278c90589ed08ae 0x22465fc89c11d46 0x2744290867b14a9 0x1b0c4f487750d2a)) (q (w 0x385439d89e50db6 0x22446778c6d23e6 0x27b44f1845717a6 0x2fe44e0920b1d46) (w 0x4741328dc888af 0x356a36dcef31742 0x380c4f648919866 0xe348f1839097f3))) (q (q (w 0x9bc20889c09867 0x2eec4d34c7583a6 0xbbe1a782ee9777 0xac41868a830d49) (w 0x13ec4238a8511c2 0x2a743db859b09aa 0x247c4968b6b0f1e 0x1b0c67342b185de)) (q (w 0x120c25448478c92 0x119680f84648907 0xd3c54183cd12e5 0x88483189e5133a) (w 0x487c60e44a98452 0xef41e69237191e 0x267418f89e51506 0x38e43a489e90952))))) (q (q (q (q (w 0x1f043b5834f23ae 0x12a613787890eae 0xf3c1a787750561 0x9bc32482b18e8a) (w 0x31d44f184a913da 0x115c4ce845712ae 0x238696a8dfa8ed7 0x269c3a684fd13d1)) (q (w 0x36ba3b5c9e30ed6 0xf541da8acd15d2 0xc7c4f28bdf077a 0x9bc4ce874d06ca) (w 0x31d425489ed0ed6 0x278c636845703a6 0x48140b84a8592ae 0x2ec448f81e91792))) (q (q (w 0x1d143ba869502fa 0x2f7e1e791d301fa 0x2e84364826b03d5 0x28c45798a9d2132) (w 0x21b448f892d01ce 0x40041778dcf10d6 0x2f7c4d080e7863e 0xd3c1e7874523a6)) (q (w 0x1dac6368a85134e 0x12a44f6877504de 0x115c4ab8c7513c6 0xd3c3ba80e68953) (w 0x39e1e791d30e8a 0x74e0e984a91381 0x1fbc61f8d4724e9 0x12a611e834f1792)))) (q (q (q (w 0x1dae470813b1bf5 0x1fd407e8e8112e5 0x2f241c6811d0fde 0x293c4f2899d069e) (w 0x28cc2f0841f125a 0x33440d7817091c3 0x854760814103c2 0xc1c470898b056a)) (q (w 0x2e6c0d592971e86 0x47cc4d3871f0e42 0x1d5c3b78df30eda 0x115c13792bb03a6) (w 0x11620d5ce1518da 0x10fc1de83db154e 0xc1e0a08d56856b 0x6ae95d81ab13d9))) (q (q (w 0x23864e0875717f1 0x19f48c18607065d 0x27844f282b50d2a 0x20bc17d8305133a) (w 0x47cc38f89a70d86 0x4c8c4e88cef180a 0x74c22b826f0eae 0xad66368e150356)) (q (w 0x238415a857d03a5 0x27040d589e11382 0x180497841ab92ae 0x33ba15ac789086e) (w 0x84c93f46078e76 0x24437a80e2905f 0x189c72b8f970ed2 0x9bc1c387570e96))))))))) (q (q (q (q (q (q (q (q (w 0x84c4f281d308ae 0x46da37ac957105e 0x30140718347059e 0x189c72b8f970122) (w 0x9bc1c387570e96 0x6ac21b81d308ae 0x20bc10986f513ca 0x104415840e392ae)) (q (w 0xebc3778ed8868f 0x1d2c3ab8769180a 0x74c22b8e570c4e 0x38e3c480e313ca) (w 0x212a1d7c6ef0fa9 0x32c2377c36f235e 0xebc31f46f5990e 0x189c0d584370c02))) (q (q (w 0x1d2c3b481d31cae 0xebc11a86ee875f 0x30144d3834f079e 0x1e240d5826f0eae) (w 0x3a844d343af83a6 0x268497589408ddf 0x115c13780e3075e 0x38e30381ab03a6)) (q (w 0x395c3a586f30ed1 0x27943a592f103a6 0x10dc0e9860101c6 0x6aa071c7890356) (w 0x74c15ac74b056a 0x1041588982875f 0x1b7c2088405134e 0x115c1378649075e)))) (q (q (q (w 0x108a1d7c1ab03a6 0x103c0fc812f1dae 0x9bc07183af1322 0x27c2071c1ab03a6) (w 0xad607181d3056a 0x9bc32486df068d 0x267c20289a7056a 0x38e0d5845701c6)) (q (w 0x6ac15ac41104dd 0x269c1f389e8875f 0x6ac22b8cef0e9a 0x2fa21f3c6df01c6) (w 0x7fc158892d10ea 0x9bc32483cf1d72 0x278407181ab03a6 0x1d5c3d583af07ce))) (q (q (w 0x44c719932481c7 0x4c344c841139f86 0x3d4c08989a71cda 0x25344ca898312ce) (w 0x1e2421b860108ae 0x6ac10081e901c6 0x1a544d0411383a6 0x2dcc8eb80e707cf)) (q (w 0x1dac2eb87d50822 0x115c21b81d30c02 0x6ac1e7878904de 0x3b9c269440581c6) (w 0x5bc4b4802f005a 0x10dc22b80832626 0x74c0d5820103d2 0x940118ee689a7))))) (q (q (q (q (w 0x39b4088894102de 0x101426989351092 0x7a407184570282 0x255c0d581d3040e) (w 0x74c30092fb134e 0x38c3c481ab086e 0x3d5c15889a6804b 0x944d287d50822)) (q (w 0x115c13786490226 0x6ac21b81d30c02 0x269a012c0e30f12 0x6ac1378649068e) (w 0x4bea089c457134a 0x6ac21b81d30c02 0x134e07184058f12 0x475c07383e71761))) (q (q (w 0x1d143ea84110eea 0x134c4d38113079e 0x9bc22b84370c02 0x940d581d30f12) (w 0x940b581d2804b 0x9607184050356 0x39e6c58fbd0c49 0x37cc4d382b11339)) (q (w 0x6ac13784570c92 0x941d786df01c6 0x38e949893a804b 0x27b2089cd0b13c1) (w 0x146c8444025804a 0x1c1c38686ed0c62 0x345c54d8d852082 0x1b2452588c911ea)))) (q (q (q (w 0x21ac43688710d96 0x104418f84471602 0x1d5c2ee802482d7 0x6ae7ae8dea804b) (w 0x19720e9c2031275 0xf5496c42b1a52e 0x123c64384b4875f 0x25d41d789c287cf)) (q (w 0x16044f143af8eea 0x27442c28024880b 0x134e11192da88af 0x2f9c0dc80a10a91) (w 0x124402b90028373 0x1c3c7c4838c80af 0x356a303c4110e2e 0xf263ba817d0792))) (q (q (w 0x3fe238bc6951c79 0xf3484f482f8d92 0x24d61df906c91c3 0x3fca4b4c3bf175d) (w 0x2eb408f8105047a 0xd3c2088e9b175e 0x458c30f49838e8e 0x8b405e8fe3133f)) (q (w 0x24b45e48ea49343 0x41b416e9118934b 0x380216ec64904ca 0x1acc0124a858436) (w 0xba44c54b7393c6 0x4afc3798dec975f 0x2f7e2458b728de7 0xf9e003847507cd)))))) (q (q (q (q (q (w 0x24c3b786f30a95 0x379495f8ded0a06 0x9bc1c38c6d07ce 0x17e40ab454b8eae) (w 0x2dcc379ca8d0ae2 0x152c6f08009098e 0xe1c95f8ded0a06 0x1c84012815d04de)) (q (w 0x1d5c6368cef07ce 0x17e45d743e797be 0x9413789ed098e 0x14042eb8c630846) (w 0x2dcc24585711bda 0xf9c3998c6d0eae 0x2346f185fc87cf 0x2a342458e9f0692))) (q (q (w 0x33bc59a872116e6 0x1304636842306ca 0x3bca1f3c3e70986 0x2dca2a5c7751f12) (w 0xf9c13783870612 0x27a43e590f48613 0x152c6e786c30616 0x27b41e78025024a)) (q (w 0x2784137842318c6 0x4a2c2a543e78612 0x28d44358bab0eea 0xad453988591462) (w 0x108c012826f024a 0xf9c4f08c6313da 0x31bc78542b59382 0x33bc38f87211736)))) (q (q (q (w 0xc243ab82b50916 0xf9e7ad861e856b 0xad61848ea30569 0xc2646084cb0dd9) (w 0x230601282b51b89 0x278c7518ef31381 0x940b2826f0846 0x27b452b884b1462)) (q (w 0x108c1a78c631182 0x12820b2c02504de 0x13f44f487751aa6 0x3c390854d0802) (w 0x262c2fa8d5f152a 0x474090811f0246 0x9bc1a780250c92 0x13ba200c4230e8a))) (q (q (w 0x2784200816703f6 0x204448f816513c6 0xf6c42588530fde 0xd3c46089ed14ae) (w 0x940818c6304de 0x16bc5f241658846 0x12863e787688803 0x4a044c585d705d1)) (q (w 0x30d426385c91c02 0x89463284a10e42 0x1f3c211802504de 0x318c4f689e312e6) (w 0x16bc0f486188943 0xf3c2088c431dae 0x4744e08745069e 0x17d45d7454d8aea))))) (q (q (q (q (w 0x1c7c390854d0bae 0x9bc3ab84fd0f96 0x461227ec423004a 0x35545d8891f02be) (w 0x27944f4869523a6 0x13f44e083cf0822 0x1d14012826f0eea 0x12842118c6313da)) (q (w 0x5944608c6d13c6 0x2a8479d402593c2 0x57e3ba84112132 0x260a0b2c40f1dad) (w 0x104474d82eb0246 0x8141e7815f03fe 0xad422b4123869e 0x1b8444f4025804a))) (q (q (w 0xf3c6e78ef50a96 0x57e3ba8745024a 0x1d141ec910d0f1d 0x3aec469883e84df) (w 0x1c6215ac34f1516 0x2b7c1e44423803a 0x1dd4362866524b2 0x128679889ae88af)) (q (w 0x26ac4da83d51aa5 0x269c1ed8d5489fb 0x13f627e875b180a 0x24c4af8e171285) (w 0x419c4f3454d812a 0x3a8c27e89151496 0x942eb89ed0942 0x29346a944fd93d2)))) (q (q (q (w 0x25ac3abd0670dc3 0x25ec4bc875b180a 0x13f44b6897d12de 0x3a8c2eb80250942) (w 0x40dc4f344fd93da 0x27044d380250ed3 0xf22408c9ed1d46 0x396451a88d51c1e)) (q (w 0x1a54492892715be 0x1b1483386650c46 0x1dd44e4896f138e 0x3cd48a2901a8793) (w 0x9404a84e91dda 0x2562429cdf322a2 0x115e4ae894b08ae 0x11dc25b80931275))) (q (q (w 0xebc09286070ad6 0x21d4362845705da 0x22844928a35125a 0x1dd454d892711aa) (w 0x33746a98a02824b 0x249451a8853024a 0x184430983c91536 0x20443b791511be6)) (q (w 0x3a8c2eb80250eea 0x49627e89ed13a2 0x223c5b581a306e1 0xebe1ea8745069e) (w 0x3b3c308885312c1 0xebc4d3876f0c26 0x249443a87ef146a 0x104454e83d5125a))))))) (q (q (q (q (q (q (w 0x13f409289cb12fa 0x27b42eb89d11d46 0x26442fa89f0824b 0x26bc7988d548793) (w 0x115e4f48925146a 0x250c25b92a10935 0x17c470b854d098e 0x264c43a85f50bee)) (q (w 0x1a546a98669123e 0x30944db8f311406 0x4942eb802508ae 0x1dbc309861113d2) (w 0x26d222bc9ed0eea 0x45447cf8fe70eae 0x175c22b89a70e9a 0x129a22bc9e913da))) (q (q (w 0x275a27ec04705be 0x419c79889251c12 0x175c01289d9135a 0x25497f8eec8a9b) (w 0x3cc43ab895c8ad7 0x184c2b5895112be 0x153422b876f0c22 0x4944f685d7004a)) (q (w 0x3e7c4a8445793d2 0x12dc23b92c68a9b 0x2047cf8fe70c22 0x15ae3a6876f22a2) (w 0x10dc2b58f9f1359 0x288c3a68acd001a 0xf3c4d38125077a 0x115e4f489ed08ae)))) (q (q (q (w 0x32b42b5c4fd180d 0x19941dc87791a82 0x28d446a89a70d2a 0x24944938c05138e) (w 0x1b14833875b1e62 0x3a8c4e489ab0eea 0x175c149802508ae 0x35e222bc9e913da)) (q (w 0x39648e887790486 0x1b1434a8e6515be 0x1dd41dc87451192 0x90e8338925146a) (w 0x2c2497f8611096d 0x18044a9876f012a 0x20424d46079d46 0x131c23484b10972))) (q (q (w 0x17d42fb85f11eba 0x271c3038ea5130e 0x24b45e48457024a 0x3a8c01289c920ce) (w 0x4964f485d713da 0x494121c6650485 0x115c4f489ed0bae 0x49675180251392)) (q (w 0x39941de82352059 0x271c3a186950eae 0x269c3a691510eda 0x419c49288c9024a) (w 0x27b42eb80251392 0x3faa092cea313d2 0x1a5414b8e651e06 0x249446484110e86))))) (q (q (q (q (w 0x279c2eb85f7a0ce 0x944d3915113ca 0x27b401281250ed2 0x454c4e8845713d2) (w 0x2ec420891c4824b 0x31bc09244578eea 0x221415e9070824b 0x35dc7938e650dce)) (q (w 0x383c525886111ea 0x295448a891b123a 0x1b1481f86231ab6 0x181e3ba86650d2a) (w 0x185430e82210ba5 0x28b2334c4c50982 0x3bb425a851308c6 0x38847eb4811812a))) (q (q (w 0x188c2fb85650bc6 0x2b7c65682650e86 0x232481f866524b2 0x426449488f5124a) (w 0x25642b2c7750d8a 0x269c8a88df312ba 0x17de012895f206e 0x99448a903b0351)) (q (w 0x25741e78c5102fa 0x25443a6874b134e 0x944af85f70a9a 0x27448a989ed0eea) (w 0x463423b881082fb 0x1b1431186950cca 0x153425089e48a9b 0x2792250c9ed0e8a)))) (q (q (q (w 0x269c8a889070a9a 0x12864f684a10a9b 0x274425090370a99 0x454c0be89e713da) (w 0x27a20bec4ef004a 0x5f60be84a198de 0x4b822a6c7c10169 0x17de6288a5304ca)) (q (w 0x204620b8d2f1db5 0x214e2ac814b0ae9 0x227e752841f208d 0x27b2450c11d1489) (w 0x27944d789e90aca 0x45447cf8c6f22a6 0x279c75189c10e9a 0x8d42fb4565804a))) (q (q (w 0x454c4f683cf119a 0x269c01289e70bef 0x230675189c10aca 0x25cc38383cd08b9) (w 0x24b475a87b70d82 0x27b45e4898b0f82 0x10440af8ef5148e 0x23044f28f31135e)) (q (w 0x3a8c4e08c8513d2 0x15944d3802513ce 0x11762088ed682bf 0x27920afcc6f02bd) (w 0x40dc4d78f310bee 0x27b43b787cb13d2 0x1d646f989a71526 0x27044f3815f13c2)))))) (q (q (q (q (q (w 0x27447518125004a 0x3d74244412582fa 0x3b145a6415f898e 0x122604a8ad7023a) (w 0x2d8c244858112ad 0x24b44928bc9146a 0x27844f18f93069e 0x459c4f68c85135e)) (q (w 0x1dbc7fa8c6b0f86 0x3cc409280251c2a 0x3be2244c9c1134e 0x11a431f8799250e) (w 0x31ac8b2902d0e4e 0x1d2c244876f04a2 0x245428d91fa8913 0x1a543328bfd14aa))) (q (q (w 0x15963ba86230d8a 0x16dc3028ab92351 0x188c83390510aca 0x159634a87750cca) (w 0x1b9c2788d7308d5 0x23d46d18d41197a 0x249c4948a3511aa 0x37cc4d38565124a)) (q (w 0x199409289e313c2 0x1a543ba802513ce 0x39946d1842288d7 0x14544648a3523a2) (w 0x3e4c19789250a36 0x1994483869508d6 0x279c64289e313da 0x4c8c2448125004a)))) (q (q (q (w 0x27043b787c31c2a 0x1592197c48913ca 0x944f344238d8a 0x1a641208c5688d7) (w 0x17ec65044898636 0x102420644f19b96 0x103623b8c7a8813 0x63a12cc2cf04b1)) (q (w 0x269a0c7c5570bf2 0xfbc1be43f187e2 0x19946a8451b84ae 0x108c5268d5a8acb) (w 0x269469f44238e86 0x1b060a08e7e8bef 0x2912460cd09134d 0x1214183491d883e))) (q (q (w 0x3a5453c8a5e92d7 0x26962428f069307 0x28f2523cc370355 0x243c4818bc91496) (w 0x1d143f54a3d8822 0x29ce67689a68fd7 0x269a53cc21323e1 0x1d145f2435d86ba)) (q (w 0x29345b14a95879e 0x35843754a4da0ce 0x1d3c8fe46eb8d96 0x27444f28a5b2332) (w 0x1e243458b9f0d02 0x33ca55cc99d0dbe 0x487c25489e50b56 0x269c55c857f13c6))))) (q (q (q (q (w 0xfce3e383f3133a 0x16ac4f286812051 0xfcc4878a1b11ba 0x255a1f9c55d133a) (w 0x286c46e8b291a6e 0x2c141f98ab48b57 0xfce3e3843713c6 0x488a55cd02913c9)) (q (w 0x134a56bc1fb0206 0x25cc3b184370fa6 0x2ccc05d8bf489a7 0x75c7494adf92e6) (w 0x2947ce8b41170a 0x66c90f9209098e 0x1f044f585f50432 0x23742f88fe31226))) (q (q (w 0x3f8c48987c113d6 0x1aea0ebc5f10bea 0x150c7f187c11566 0x487c0eb86170c32) (w 0x269a0ebc19b0432 0x9244d343fb87f6 0xdf61be89a68493 0x269a1c0c381134d)) (q (w 0x28844d343a18742 0xdfe1bf89a69227 0x269a1f1c3e3134d 0xe0c4d343ef87de) (w 0xdee1bd89a68707 0x269a510ca23134d 0xd9408d4117822e 0x43e08789a68237)))) (q (q (q (w 0x269a086c10d134d 0x1d344d34115822a 0x1d561b287548e9b 0x269a3a9c753134d) (w 0xd644d3424f849e 0xd6e1ad89a686b3 0x269a1f4c3e9134d 0x9444d343eb87d6)) (q (w 0x95e12b89a684a3 0x97212dc25b134d 0xd94131425d86ca 0xffe1ff89a684c7) (w 0x269a1fec3fd134d 0x2bf44d34a2394ba 0x2bf65a389a694bb 0x269a584cbc7134d))) (q (q (w 0x2e744d34b3599d6 0x2dce5ea89a6968f 0x269a5cdcc7d134d 0x2f644d3489d913a) (w 0x2e2e5c589a6973b 0x269a3f3c7e7134d 0x314c4d34bab9952 0x2f1e65189a6975f)) (q (w 0x269a5eacc8b134d 0xd946684bd9991a 0x2fa669389a697bf 0x269a5fccd0f134d) (w 0x23f44d3415b82b6 0x2ff66c789a691fb 0x269a602cd91134d 0x35b44d34c1d9afe)))))))) (q (q (q (q (q (q (q (w 0x314e69889a69887 0x269a274c4e9134d 0x2b544d34c639cc6 0x2b4e56989a695ab) (w 0x269a636cedf134d 0xde44d34c759e7e 0x31ee77f89a686f3 0x269a63ecf39134d)) (q (w 0x3c044d34c8b9e66 0x32867e189a6991b 0x3efa651ce33134d 0x40b44d34ca786ca) (w 0x228e45189a69953 0x269a655ccab134d 0x42544d34cb1a14a 0x333689089a6997b))) (q (q (w 0x269a657ccaf134d 0x44144d34cd19c96 0x33ae87989a699cf 0x269a676cf79134d) (w 0xe144d34cefa1da 0x327664e89a6870b 0x269a683d0d9134d 0x43544d34aad955a)) (q (w 0x343e89d89a69a13 0x269a693d143134d 0x31c44d34d2fa29a 0x2b3656689a698e3) (w 0x269a698cf95134d 0x3d2c4d34d519f0a 0x359e8f789a69aaf 0x269a6b6d15f134d)))) (q (q (q (w 0x48044d341dd83ba 0x2a7e54f89a69ae7 0x269a6bad271134d 0x338c4d349a39346) (w 0x30a661489a699c7 0x269a665cccb134d 0x30c44d34d799be6 0x2f3e5e789a69863)) (q (w 0x269a213c427134d 0x31344d3446f88de 0x1fa63f489a6989b 0x436a07bc0f7134d) (w 0x12ac4d3436586ca 0x35fe96889a68957 0x269a5a7cb4f134d 0x33dc4d34d8fa5ae))) (q (q (w 0x364697c89a699ef 0x269a6ced24f134d 0x4c9c4d3445588aa 0x36be72689a69b47) (w 0x269a517ca2f134d 0x1d444d34b339666 0x367e6cf89a68ea3 0x269a6e3ce73134d)) (q (w 0x146c4d34dc99c16 0x269e56f89a68a37 0x4b4a56fc46b13d5 0x17946de4dcf8c4e) (w 0x13ec3b84dbd8bd6 0x37be3ba87b7144a 0x23d44818a4b1ee9 0x11a42764df39216))))) (q (q (q (q (w 0x8dc1b644ed814a 0xe3c34f904c9beb 0x10643234e09869e 0x38863e78ba69c17) (w 0x3822718c10523d1 0x8ec11b8b950832 0x38ce69a8e0c9c13 0x175c289837715d5)) (q (w 0x38e636286190c3e 0x41841d28d6120c9 0x28d447688770dce 0x302448588f5120a) (w 0x13344818a4b151e 0x38f63ba873d0eca 0x1dc420d84210b7d 0x3c92210c5e50bd6))) (q (q (w 0x157c53145bf8e82 0x21b22afc7570d8a 0xe0a725cd230fd6 0x3821f4c35b07d2) (w 0x2dcc11182f505fe 0x455463283e69c9b 0x176c83f43e78d22 0xcee1e1833a9c9f)) (q (w 0xbce2458eef05e5 0x19e82d80670fc5 0x9061ec82411199 0x2fc2466c22b09d1) (w 0x28d41184bf184da 0x38f2118c74515e6 0x372c2bb4e578d2a 0x2f065e081572106)))) (q (q (q (w 0xf6c3b287eb1209 0x1f6c45247eb8206 0x456c8b28e5c9cc7 0x39c647f846d0046) (w 0x39ce2e085c71b95 0x10444c58d071381 0xed47674d07883e 0x1be273fc43712e6)) (q (w 0x170c97485730296 0x15042fa82110c2e 0x166c3b84e819da2 0x279c27d8bf10b7a) (w 0x1b0c525892b144a 0x1dd473f92d910d6 0x70c30083b50822 0x10dc4ce85f50aba))) (q (q (w 0x3a0e740897303f6 0x2e7c037831d1491 0x8648f5893b13ce 0x2cbc30e89eb098e) (w 0x27b43e28fe5016a 0x15042fa81fb1d06 0x267474089731da2 0x19d48f34219870e)) (q (w 0x476c4f389eb0822 0x2c6c10b84770916 0x26742fa821912ae 0x15043e88dd68433) (w 0x16bc714893a9493 0x21d4714cbe120ea 0x1cf45cf8765121e 0x1d9c4f689eb076a)))))) (q (q (q (q (q (w 0x122c6e58721165e 0x54c2b98f130aea 0x267410c89af0ec2 0x3a044b985410bea) (w 0x335a10cca491382 0x2f8460490070b6a 0x11a4356863c99af 0x335c33389e51d07)) (q (w 0x15d438d87270822 0x344f68559076a 0x372c98484c9165e 0x25cc2a0855d0c02) (w 0x270424e812513d6 0x15cc24589e70af2 0x387c8138956965f 0x2f8c0f481fb0616))) (q (q (w 0x2c42d685af17ca 0x1c9c261818d0d5e 0x15d4597871b0e4a 0xed400685590296) (w 0x3b44740930512e6 0x27944f489d10a82 0x199c3368b9f0ce6 0x192421b85f50386)) (q (w 0x16f45f040b18e7a 0x302a0c6c3d519ae 0x28d45f088ed0eee 0x130e39e8765120a) (w 0x32fc00682732249 0x4ab2249c4770926 0x274458e8493060e 0x2fa43248c851d02)))) (q (q (q (w 0xf0c4218973079e 0x1a9431188fb06ae 0x21d416084bd20c2 0x238c4828a35121e) (w 0x22dc2f6859d0d8a 0x1b3c0c684c30676 0x1b340e1855d0c02 0x1dd420890071812)) (q (w 0x1cf405887651206 0x131c2e48ed48927 0x22dc2f685990926 0x25cc10884c30676) (w 0x321436686cf031a 0x18040588c09200e 0x10442fa855d0386 0x8447e340b18c92))) (q (q (w 0xd9477484c68927 0x267482a8d6a86cb 0x104458e89af2032 0x40a480389051206) (w 0xf3c4f284c90cce 0x27ac4e08365098e 0x1f442eb85f113c2 0x185c60889ed0f96)) (q (w 0x19242a0909d156a 0xd9610b8ee9093a 0x361c5758fdb2065 0x2c74525907f24b2) (w 0x19943b284891206 0x40644d744bd8e8e 0x12745728243133a 0x27ac25e89c08987))))) (q (q (q (q (w 0x130c4f687c10f92 0x185c60885d713c2 0x131c7ae84c90c3e 0x32144f482171dd2) (w 0x28a21b2c64906ca 0x27044f587650646 0x3b342a685131276 0x85c1b2861723b2)) (q (w 0x27a43328649190a 0x132c372454d8e8e 0x1a5c4858e7711ea 0x27ac4e084bd0eca) (w 0x25ac3e087c913c2 0x192464282171c32 0x130c4f687470cca 0x17c42a644bd93d2))) (q (q (w 0x27b425e916306ca 0x13821b2c9e90986 0x240c58e8a6308ee 0x38643e089eb0eca) (w 0x85c2a691630a56 0x27a43328649190a 0x27941b285d70e8e 0x159404a840c897b)) (q (w 0x2c74430899d14c6 0x245448d8df70a26 0x19246428d5b14aa 0x27a434a87750cca) (w 0x7427b8718881b 0x232458e8e6514c6 0x28b447888ef09a2 0x166c30b85130dca)))) (q (q (q (w 0x27b434a840d0b5e 0x1d1c1b285d7097a 0x12744f286230cca 0x192464289e9042e) (w 0x12f663789ea86cb 0x2c741c587151a79 0x130e48789031792 0x161c4ab8d3707e5)) (q (w 0x46a265cadf0c02 0x2545ff92291ba2 0x468c69891df160a 0x33fc343874f133a) (w 0x2b7c30084cb13d2 0x2672265c43713ce 0x1a2c3a789e90366 0x132c4e88cfd0d0a))) (q (q (w 0x6ce3e489e715be 0x57a265c6e915bd 0x48c463a85c100fe 0x1ef4560862f070a) (w 0x1f243008437160a 0x32448f084c682bf 0x243c5e48c1f1316 0x1ef40af87410eca)) (q (w 0x160c4e884cb160a 0x2b7c30089e10366 0x266a0afc7c9086e 0x17461a85790ab2) (w 0x122c29b8dea8367 0x3b4c1eb80b28997 0x216442f8af3103a 0x25cc09088191d4a))))))) (q (q (q (q (w 0x18bc1bf454d883e 0x3d42a6859b9582 0x13642ac8c39151a 0x14dc30a85d70996) (w 0x6cc8b184c70992 0x268449d81a7044a 0x3e0c2458c371316 0x279c3ae87c9070e)) (q (w 0x2b7c0af805d12ae 0x156437a815681eb 0x14dc2b985710e66 0x2ca4407875d0916) (w 0x2b7c0ae89e7070e 0xe241cc89ae82af 0x69e2038265023a 0x29dc73b908d0d4d))) (q (q (w 0x35dc25d8e0f08ce 0x23d452585870b1e 0x210c442887d1216 0x10e41d2884511c6) (w 0x1cfc48288c9203e 0x298c43a8e070c46 0x40a44878903163a 0x28f413a41b38cce)) (q (w 0x20b40d381b3047e 0x20e421c83a5107e 0x381c5318fb7008e 0x240c58e890f10ea) (w 0x40a448288c9203e 0x69e311873f0cce 0x35dc25d84f709f1 0x292c311858f0b0e)))) (q (q (q (w 0x40a44818b1d14c6 0x210c42288850cce 0x407c4818b1d1c0e 0x188c39f89051192) (w 0x40a44878875034e 0x240c52584130cce 0x69e0d386672052 0x2fe20d9c6011435)) (q (w 0x18bc3e18bbb1ada 0x278c68786e8847f 0x6cc11f89eb13c2 0x27aa11fc23f13d6) (w 0x1b7c99182758b56 0x463c4f5423f847e 0x286c5e580f48713 0x1a1c2ae841f0bd2))) (q (q (w 0x262c2138a1a874b 0x157411f899d074a 0x363a1d2c38913d2 0x4212213d299049e) (w 0x292c47a8d851a2e 0x240c48586c90d96 0x26746629029184e 0x149c4f28cff084e)) (w 0x213c9e91276 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51509329277412593564895366843241381892),(8,287233524986002379870711488553),(10,36574286156379930770087941),(18,2040039),(19,544755279439118145865691381904),(20,139103321989303),(29,886454532439467932373360123908),(30,436884902009806879),(31,16711606425),(32,563003284097769503),(34,13208337187768711176199),(36,130868802688602808906743815),(37,104465886683271),(40,9334921796638550655048),(43,609138741169542763124549402792),(44,67102725648525156399825031),(46,1139534415212847257),(51,551306617957315708254927436968549486313476),(58,402913099889380477215662886066372529405956),(84,71334740861516989435453573),(86,1720442135448510495),(88,557138003307853041943171309623),(89,5801001902343641559859117187842065),(90,1153060607929073883),(91,9445746381771072979101),(92,370272078236985594391291418254612587675654),(94,9445746393866841890961),(98,15033376793),(99,4503205020737253030085446568378502),(100,4219251277218595687711611131314309),(105,1441187618040832017),(113,11806564778851130859561),(115,53171655409929211629861870899390914592),(116,36573843258872979710517265),(118,8191075032088595030158),(119,98417364869254),(122,9335065921727062917175),(123,127008962437172),(124,116010960257179),(134,84122639949876),(135,86321663205428),(137,14362935393),(138,84122639835188),(139,86321663090740),(140,824244503850426503),(141,702643465285042229),(145,309515841156424429559739752473),(146,136904298537032),(148,1787976884513071108),(150,37783027504065619404734508),(152,71946534327728328561881216470743367720),(155,5903647235698736742416),(158,1013402835562471559),(168,8523364128893101547655),(171,68010268631016409993240601),(172,19345137664825822487609374),(173,7896012694752540540980),(175,9335065928873888497719),(178,37781330187413862662529046),(181,2292169807269766153997007519555616),(188,711647910324084761),(190,1121520013615366168),(191,11806208974137992618001),(193,549700692219197856098387468438),(194,9224385467181551575197),(197,2097272),(198,20771641863224013919619664273029185565),(199,9224362949183750496415),(200,1153060607929049303),(204,1004404982089474194),(208,309519165702383328294594666525),(211,299614738767585607312646340633),(212,134702926586022),(213,1013429776416292997),(216,62870636581021727692275848),(217,14362288225),(218,66800826099900788803485832),(220,326707630253518710233325391745822972084357),(229,16711606296),(230,16711606396),(231,1724914395572043808),(232,623995533130305763731834478725),(233,79169199546393),(234,4612172442924828983328),(235,1139534411454455953),(236,609136020496080754006604038278),(237,557121078272726585324201902213),(238,42041399413999077003695193706546102324),(242,67103315957858958371430554),(245,517280375533267470266346813816649917022214),(247,711654512695975969),(248,1153060609405583580),(251,8892366584155731239077),(255,4612122903329062166566),(268,8892344071655152484511),(279,115465624137407002751516710),(280,126035128867268016761905172),(287,1139528366422302772),(288,4612194981816908029997),(289,309519165776233376427377352757),(290,34437925919850179349445424869500092728996278894623),(292,95119098552372),(295,92919806599220),(296,125905424130100),(298,7121267437711665987636),(299,125905692565556),(300,1031432078687051909),(301,125905155432500),(302,774711505958502453),(304,4612172442924828844057),(305,1026915284114505781),(311,114859316620756203868667949),(312,128462463042699176935047215),(314,1117025213101908137),(315,8523364151435908800665),(316,30829748465705265861550086),(324,63477857623784878031817731975986577439),(325,8523364136589078970500),(328,1035927981531652233),(331,34155954888307702126534694),(344,8855477600157494141094),(345,220455974060076),(346,51513832128326560638222427171619938329),(352,940931148534693700615275003949),(353,881448370804924729786653712429),(354,11363685274753373151252),(357,12819341489),(358,37783101322570960462135344),(363,8301904128510815764552),(364,130302598054029),(365,10201538657),(366,4990067043540972179122097280573446),(368,1052357243690878499665100554287),(369,26125390024826175387184786943403835493996145197060),(371,13208337187768711503919),(372,4612109387032487518233),(374,11806425149669824995345),(375,1072091135268264128056886992937),(376,11806353092076257017881),(377,8523364150336397279385),(380,1031438677636096136),(385,9335065929424517562561),(387,968387732626989209),(388,61151708623732123861249260337978802217),(391,980559736458795251114854268969),(392,33248928320056223494045713),(395,517278381691273799240357174214102670778376),(402,33852062992223840661471248),(403,33852284393686771224117264),(406,119860794851527),(407,1121506819475832896),(408,72845455265533977341075596),(410,6383334645262242160775),(413,1842040971433844782),(414,72845455256526777952116878),(418,16710549528),(419,37783064393032572460245033),(420,134705074331846),(421,8855301951524279926928),(428,12282388532),(429,12550823988),(430,12013690932),(433,7748474768760792842387),(434,594280135930640709930380484661),(438,1387141674136010772),(442,139104932602039),(443,14130714927699797540944),(444,626468994951359375908891959348),(445,103365100077108),(446,1098981675118133300),(447,1098981675118002228),(448,1098976176620339252),(449,9002857882567748780084),(450,9335065917326802190388),(452,16980123768),(457,309519165813135867924619509791),(460,104465886920854),(464,95118292983860),(466,76473413433110309697413172),(467,1396149423549374486),(468,130870721258093759498174490),(470,4612231013362907389981),(471,114859316620724867921518621),(474,105563586273341),(475,76171403532808471092543643),(476,14020088513050473570349),(477,1022421581635739802),(480,1819489987679600669),(484,8412728730129971986462),(494,1085494519158989007),(495,37479061866046405432672284),(496,37478951172067865758367772),(497,106115557187636),(498,106115557081245),(499,9445746393866438967453),(500,9002853371271070253108),(501,139100906020916),(502,139100905914525),(503,106115557072948),(504,106115556941876),(505,42041723925122677195469471972347011127),(506,3121511),(507,609134509523296185109586370705),(509,103915459944500),(510,139100905906228),(511,139100905775156),(512,66797763742179984220282912),(513,9076870067984168173734),(514,15033098265),(516,1751935993403334700),(518,594271973024684867354740170844),(521,210014103388219),(528,63140865400599605625402719970435522591),(529,309519165776233378077987225672),(530,15033630841),(531,179610424167687944368460269112275220165033730731597876),(534,968380033428299912),(542,500937686014194698329746387982416809009185),(543,4612194980714644938793),(546,9445746396616157946057),(549,85772107948053),(554,9187347844051558932532),(555,450657931481961693277835460640),(558,4611978782643293782038),(562,3969690554303389798429058855267370635759140910),(565,2039910),(567,8707894651364148551732),(568,9076811512392852299977),(569,13423386765),(572,59485244978705468047328414006407184428),(577,446504633550722663928413208842008329781254),(580,287236245327359959558202499117),(585,77380144799411770892738717),(591,943345372842998735326683996233),(592,16711950448),(593,51177630844839428400516100105909190662),(594,905311496703254663),(595,17531416839961858464342022),(596,1072087509819083444718221467677),(597,596759038729724023150615117876),(599,85766269313049),(606,16175079544),(607,224306412503116),(609,933438225492831272879117377574),(614,933444573054567718107344601165),(617,5111761499349272818435624782012444),(620,76472860093842898354847876),(621,1153045214564819104),(624,1026942225035632838),(628,905311496300437556),(630,584376917663376681140766351505),(631,16711950400),(632,539806844529100977525486698641),(633,13577312602189103489072),(634,13577312604388730724400),(638,21460573363693539025027111),(639,1035942826683719814),(642,68010194853064910488985750),(647,131402243891334),(648,72846562295392469364818062),(651,2515298598248603998718671251161132),(653,9003042538399747907636),(654,1720435537305329726),(657,31133160660864922755940356),(677,4612181450124217982998),(680,126035018222850515277357075),(681,11363649242107861958661),(682,1801492083522560018),(685,74357940935342691024519315),(687,886402851229627825640715247676),(690,13134644792563942072388),(691,4605525852907653741202617226711445052175040516),(693,1393950400484699779270672364536744931009822759),(697,122060220711062),(700,1013428127551529110),(701,69823804997472680739668127),(714,1022632168259496368033604354070),(717,1139516820543406132),(719,9445872500154502996125),(720,16644833494),(721,1040437629077045423),(722,74357203016031898994720918),(724,8191322730618124664967),(735,36573843258872979106553885),(738,9335151509363181977757),(742,9335083938325132976273),(744,138553499295900),(746,3088737),(750,16980582646),(763,4058720575620083081241),(771,2535588436701527899523787031904321),(781,76473450434700800018735264),(786,33854018585804027250196524),(791,139101174472756),(793,107598714970261185723138084),(794,107598678058758090038738980),(795,2398324455052759318560),(800,129757741613220),(802,968374536339767428),(803,767540355810700743991263117318),(811,14130701413602044723238),(812,53332085735449),(814,130857387475110),(816,4169428086949476229161),(820,77380550627781392704594073),(827,1080990367829262441),(833,707149264137011332),(838,549495783079452719),(839,122060220588179),(840,9445746393866841956512),(847,1396146124611772457),(852,37480722248663321169739820),(857,14362091545),(860,8781690632659889864870),(861,16644751560),(862,6715326495144419672197),(864,968380033428299924),(872,309521583959927514208957612092),(875,9445818463005819134127),(876,8855513641600037798089),(877,767592648014341266775235551285),(880,1724947384343765052),(884,10201538647),(885,115465993126336620340576303),(887,1121499673254854708),(888,9297667975437206593577),(889,334876234950961818386421260202835061129350),(890,9076838540037796208775),(892,936859236700405894),(894,9298185895991423967273),(896,60452046801771206751461407),(905,886439425257561279649062641747),(907,911161652015335430038917349393),(910,37783101291024319976538153),(934,16712114228),(936,1139543209829343284),(937,16443547700),(938,1135043461982748725),(939,4612194981816908365884),(947,1121530463808921815),(948,8486065285986584551477),(949,1040453574142926980),(951,2097401),(952,29017724957496355706208286),(955,14020088509750731038780),(956,1711436585125765173),(959,75566940623003356736667826),(969,14020088505352482988085),(974,136902620225590),(978,1013428127551529143),(979,1153060608667254972),(981,16712122420),(982,13909408048058460839965),(990,9445872500153832251552),(991,16980582641),(998,3726535069304258691113),(1003,16624095218389588881104917),(1004,1396146123605008409),(1005,216055242866692),(1006,218254266122244),(1007,1153027620096827559),(1008,213858904293420),(1009,222652312633348),(1010,3318039),(1011,74357940782199408342237236),(1012,86321663098932),(1013,309521584107501461300270309401),(1014,74357940935341591244529842),(1015,3547445),(1016,886396201694690895436865437737),(1017,216057927548972),(1018,11363649242107862130708),(1019,3318029),(1020,940932357460513315244919529476),(1021,3318031),(1022,97019248719316160239206408),(1023,3547409),(1024,299615645498825792032900194333),(1025,3252501),(1026,212942311368808125136680042500),(1027,112163609419913),(1028,16980549752),(1029,3350807),(1031,13422764057),(1032,37783101291024319842082841),(1033,3547417),(1034,136901479374935),(1035,13423018105),(1036,85765463941141),(1037,16644636759),(1038,3514655),(1039,3547423),(1040,3318049),(1041,14020088513050675093573),(1042,9445746396615688069273),(1043,3252517),(1044,36574064795469739094106153),(1047,37783101327077308130345006),(1049,10957829906074121445417),(1050,3542193746400837730332),(1051,3481897),(1052,3547433),(1053,1878034033922203674),(1054,123158725075016),(1055,217707194990636),(1056,216060075294796),(1057,222105241501740),(1058,224854020571180),(1059,40878446666608516708054821753326092332),(1060,702640713217089569),(1062,6247591279737933690714596791722004),(1063,720662262310830213),(1064,743181909715222674),(1065,1108007568553533587),(1066,115154169283443240294711316),(1067,34155880939180379420876841),(1069,3137847),(1073,1787978535861379090),(1074,218259904036963),(1075,11363649248705133256724),(1076,77379554472068518281207965),(1081,67103316016415098771914884),(1082,3547457),(1083,13909394532861196697679),(1085,3252549),(1086,3318085),(1089,3252551),(1090,3318087),(1092,3514697),(1093,224307217989731),(1094,15385134060406556999730),(1095,4611978782643293782045),(1096,1607853794032132188),(1097,1139543212379906212),(1099,3318097),(1101,3318105),(1102,1153060604707446836),(1103,37783101291018821814181913),(1104,1396198901773951029),(1105,1031424930250530868),(1107,77380144799400225618002056),(1108,1067476821644779680),(1109,968384433085481113),(1110,19647258425752038611853334),(1111,8892371100951109099721),(1112,113260906021007),(1114,881506399244266231986032812052),(1118,3514721),(1119,36574286156377732552196128),(1120,1098981675117879348),(1121,126034354072493372836585513),(1122,36574286156377731746758687),(1123,3984960646211910934569),(1124,3416421),(1125,3137845),(1126,8301940162807540523060),(1127,9076667379610174193814),(1128,33249260523574189116170278),(1129,8052884153005523859052699559600149),(1130,3449191),(1131,3481959),(1134,14362935417),(1135,8892371098750474723463),(1136,35061247124807245331931161),(1138,1134992872366907445),(1139,96716463925156080141918229),(1140,138003139313814),(1141,1026930674324283433),(1142,4612231017761222754364),(1145,4612194981816907989030),(1146,3481969),(1147,6247269378149671555080555692457990),(1149,15237560107816880586802),(1150,73752887513523093794529332),(1151,8892362091551219843205),(1152,77380587570808036982833302),(1155,15301845109),(1156,1153045214429700129),(1160,11437373174605322534943),(1161,1107989974219931700),(1163,63475357754257671850197139),(1164,287230501269316142261225070612),(1166,1396146124611641366),(1168,3137895),(1169,1724912745834782742),(1173,1071983719807115465),(1178,2068966730215651793863039443591174),(1191,48362825751357528080531601),(1204,287221736446438968159098896404),(1205,968387732828315801),(1217,309521582115032403515944443929),(1231,9445872500154033619104),(1233,9445872508950931685428),(1234,7933032307332046069895),(1235,4219177004745321274628355721166876),(1236,74357977846845786440712392),(1262,136352864600089),(1275,136354475982934),(1280,1157562001754161216),(1290,11806208974138932191261),(1291,13422764129),(1292,15033376855),(1293,15034138745),(1294,968380035039117471),(1295,84122438606985),(1296,846769649215381556),(1297,134698496884788),(1298,210015110283326),(1299,1720443783440949279),(1301,110511187443849),(1303,59546533312454463620956212),(1304,3383607),(1305,1720443783642275871),(1306,3416445),(1307,7564052382712138514580),(1308,864744458326106141),(1309,1720442135448969278),(1310,1697917537020731414),(1311,14094708639879320035350),(1312,1013432525530955935),(1313,123710025072799),(1314,1396149973036736534),(1315,8523409190180961697925),(1316,8892344071655152689311),(1317,3383679),(1318,37783101291041914310008861),(1319,4612122919272450531357),(1320,87421443301508),(1321,4612194981816908087344),(1323,11363757328498918924313),(1324,176478999003198),(1325,130300450308196),(1326,1139511321575981108),(1327,93091900341310668878880793),(1328,1013397337601654920),(1330,36574286196931572561330238),(1331,9150310206077084893214),(1332,37783433323410446352719904),(1333,869283249036984350),(1334,5645379301272462032926),(1335,9445818456959444811977),(1336,4501428928088258117663),(1337,1121500773102043188),(1338,711652310518341665),(1339,111225640025578959729721392),(1340,5866753748655930482821),(1341,36572293687334791633207316),(1342,9335151512112632447172),(1343,37783101322570959992520752),(1344,1040457422434017446),(1345,250083535267882063511752671273),(1346,9445746393866707673247),(1347,15827743316089871400992),(1348,14130642861308592652320),(1349,11363757328498919055401),(1350,1040449725517078678),(1351,210015110414430),(1352,963883583378350217),(1353,139104933036257),(1354,4612100385330925314080),(1355,210015110414398),(1356,999917328266420359),(1357,1720442134173589559),(1358,1720443783441031223),(1359,1139536611148628020),(1360,3137857),(1361,4612077867332318519321),(1362,4501500985682430394400),(1363,869283249036443676),(1364,309521886228302928163606331430),(1365,2629943),(1366,135802303709236),(1367,106115355779241),(1368,51177813418727111886528013115288862726),(1369,1139531116677685405),(1370,9445818456959310438560),(1371,11363739315200122454036),(1372,206723487834216),(1373,210014103388211),(1374,9445872508951536042172),(1375,9445872497403911602276),(1376,16980549684),(1377,13577348635934461657136),(1378,3320765255823988736044),(1379,140754200461527),(1380,74357461301979076927676551),(1381,140754200461495),(1382,1098981673708707892),(1383,711637467111366709),(1384,968384434159108228),(1385,9335178524913699397684),(1386,9445872513898734166068),(1387,96725429056282854917644313),(1388,37782437136186119910039598),(1389,1121514518205350023),(1390,3088693),(1391,983142),(1392,1107989974219931795),(1393,562997785868541983),(1394,4612194981816908365865),(1395,86321931657268),(1396,84122639171612),(1397,1720437186975481918),(1398,4611978784842451255318),(1399,112713432350856),(1400,105015844151461),(1401,3416373),(1402,9445872508950931939516),(1403,9445872508949925167261),(1404,9076766473647195152519),(1405,100617327526020),(1406,869281050014056500),(1407,855784546259771542),(1408,4058707070319363227680),(1409,279804976653788186213557207060),(1410,88520954478656),(1411,7261635009754919340917610303512674),(1412,1098981675453677620),(1413,76473782561664169179316385),(1414,725163659088871452),(1415,8458398706495535807934369781587988),(1416,3449209),(1417,299616552193046382318341840913),(1418,299616552193046385068060434461),(1419,299616552525263421529548652561),(1420,8449622213886123122823),(1421,1013428126947205273),(1422,3383655),(1423,37783101291044110716018729),(1424,63477857623784878031817731975785250847),(1425,9335137999664482885840),(1426,116010759012502),(1427,210013029646387),(1428,14362288153),(1429,57429880105953286979477646),(1430,77682560577619534917410966),(1432,36574175471425634928410672),(1433,81922609283100),(1434,1121499673590530100),(1435,131407076188334),(1436,8892402623948336406704),(1437,77380587633869974691758132),(1438,9445746390018014355616),(1439,13909313432329279291428),(1440,14362542201),(1441,14094352912690812010558),(1442,36572293687334791498874900),(1443,1139511321575858228),(1444,1720513060794449982),(1445,118207768879236),(1446,84122774044702),(1447,968374536339898420),(1448,100615582834820),(1449,1085473624411127944),(1450,37782510954681564624494617),(1451,2398346975799809458208),(1452,37783433282871452972195881),(1453,1108007568553853107),(1454,309521886338902304169849552916),(1455,11806353092076122857501),(1456,35061247115800046077214740),(1457,1711436584387518493),(1458,257509664014224383754369138696),(1459,8523364151435908800644),(1460,7416311777694326096017),(1461,1711436585662906428),(1462,106389641527148872808505361),(1463,905329638242435217),(1464,1711436585998581820),(1465,103915527053364),(1466,309520072064607569498224345126),(1467,1697925785505423391),(1468,37783211921949166332772384),(1469,6004197426639407695084078913364006),(1470,1153045214430617760),(1471,1396151622304153638),(1472,1441205211434975263),(1473,4464580491880165728294),(1474,86321931657350),(1475,1459226207484157956),(1476,5903674260050381160580),(1477,139100905914420),(1478,13614165527149926465572),(1479,11363716799950899028004),(1480,1139536614974398665),(1481,886458763938104537795170590758),(1482,1396149973036736550),(1483,89464348029142593159110694),(1484,89466672372965464705728553),(1485,103363288014900),(1486,1098976177224319028),(1487,126455112474729),(1488,1396151622304178214),(1489,4612122897831168360479),(1490,114859316620755654112813076),(1491,140754200477925),(1492,8855464076159572877366),(1493,1107986125392363572),(1494,287221736446443471758726299680),(1495,9002812836675132104756),(1496,309521886338974364513270726688),(1497,37783433354935644281241632),(1498,114852565098911132782436397),(1499,7748821399743472791143216371433527),(1500,1153027619291390109),(1502,75262384342353726562615337),(1503,93699942342885263777652774),(1504,40878324944924677743057647138216542354),(1505,9076653868811292082326),(1506,9445818464106740195533),(1507,1031422181135917108),(1508,3547447),(1510,122060220711091),(1511,1031430430359216180),(1512,126035128867289459990233148),(1513,85770296369245),(1514,124807187562548),(1515,89464680070542517336350758),(1516,124805576818740),(1517,28412155107919584207036438),(1518,8117414155484079988869),(1519,1135011021691519029),(1520,563016480854868028),(1521,37783211921949165862912029),(1523,927853684095951003),(1524,968361341596360756),(1525,11437373174605322436639),(1526,1396146124611698710),(1527,10603995231),(1528,309516143055693821953406476320),(1529,1121531010141839510),(1530,62870636653085369849487502),(1531,905311496569036933),(1533,11437274089915827929119),(1534,16442687540),(1535,905316444572688532),(1536,11806353092076122742801),(1537,7084252354570109820981),(1538,968378385771446324),(1539,37783101313563761341874224),(1540,563016481257619518),(1541,4021822604766240948252),(1542,19647332212727234408218646),(1543,68009604521225754697244822),(1544,8302025743298779676831),(1545,8302025743298712887456),(1546,9076766458802244731033),(1547,11806479192864883712025),(1548,1720442133703827487),(1549,752189108969947268),(1550,1139516820879081524),(1551,1396163716932083743),(1552,113260906135695),(1553,4464580473187998277652),(1554,1720442135448969310),(1556,8892344059557773041716),(1557,9445746393866908729503),(1558,8855301951524280008862),(1559,105565935476894),(1560,1121520016703365172),(1561,93694038664121072536961028),(1562,1040455223410835663),(1563,1040455223679312073),(1564,1108003719121903763),(1565,118210789040275),(1566,118209782145156),(1567,130870057143776410199203876),(1568,1107994922022486151),(1569,1098981675453546548),(1570,4095641104608263618604),(1571,279807698323500495343442247728),(1572,1040457420286337199),(1573,36574286156377732686512160),(1574,76473007717344430653481012),(1575,91819959591047),(1576,4612194981816908087334),(1577,968380035038961716),(1578,1860055371419672607),(1579,287236245327382478658266857508),(1580,13208377720715449483334),(1581,9445602261084499345565),(1582,13577312604388663361577),(1583,115465624150917801633890374),(1584,9445818456958974943392),(1585,1031424931592904756),(1586,9445746396066401747101),(1587,210021687746685),(1588,87971199107205),(1589,16712122597),(1590,968358592548855860),(1591,16712081633),(1592,1139500876215558196),(1593,11843354688055209811990),(1594,84122639843380),(1595,1040435979809603759),(1596,61964864639088882328150152),(1597,604183655359376450501349638196),(1598,1031424931324395572),(1599,1035937873579024425),(1600,16912425077),(1601,9445872508951536099516),(1602,16108011631),(1603,1108012517093875847),(1604,2535603292889062655211326757535792),(1605,1031424930988851252),(1606,9335137994716411568180),(1607,9445872500153832145056),(1608,1153060607929049247),(1609,1040457422433992870),(1610,77378373619193386508279909),(1611,881448370989410184922258546724),(1612,287230501269325153310246961172),(1613,1040432131183132807),(1614,8892344059559316553780),(1615,67102135271649454511538321),(1616,968361891083739188),(1617,720660062750679092),(1618,1153045214563803169),(1619,85771907293237),(1620,135802303840308),(1621,9335183005420361007156),(1622,13208364209916567396390),(1623,1040435979809374260),(1624,1139511321576022068),(1625,7896093772740442660997),(1626,945894395627069972385255710814),(1627,1080943079768596521),(1628,37782400143611083771740192),(1629,8191178623676855869590),(1630,76472970819353782246506548),(1632,13208332683068834390054),(1633,8855301943827497287845),(1634,131951059410985),(1635,1085491218744918152),(1636,6494006103054195196039),(1637,8523251546598998745140),(1638,9076897063189559279668),(1639,139101174472878),(1640,67102504256075472540213300),(1641,9076883578784258318534),(1642,945860547475350514149565907006),(1644,36573843258872980180303901),(1645,1720443782971269151),(1646,9298194926832661831741),(1647,1950094376000806937),(1648,1080973869852729385),(1649,73751042726502087084449844),(1650,8302034745000006516893),(1651,1031430428882436148),(1652,125355601207437),(1653,5608481308422950846488),(1654,6936691930377273630772),(1655,1031427681043161140),(1656,36574286156377732552065055),(1657,13422764119),(1658,15301812341),(1659,9002835359620735737908),(1660,1026930674324349033),(1661,8412616117600708796470),(1662,125357748330601),(1663,131956697145449),(1664,1080990369707925609),(1665,138553766912117),(1666,9445818456959444811983),(1667,8892344046357123096628),(1668,76470498649366287536783390),(1669,13422567511),(1670,1747438441694011396),(1672,31131979875570177766735876),(1673,549710363109187388973622886534),(1674,29319956349332572229263364),(1675,210013231210558),(1676,1010265461698397453190494371872),(1677,436884901539864605),(1678,11437445226701668032543),(1679,1026931229247840392),(1680,14094708639879320035353),(1681,11806425149670160670752),(1682,16643792921),(1683,783716505653289012),(1684,37480722248671019093557292),(1685,1396163717401862163),(1686,1396149973036507155),(1687,1112515015465009204),(1689,1117018059497611305),(1690,210014103363639),(1691,8892344063958034227353),(1692,1026918033095172228),(1693,4169428084750654242847),(1695,1720435537305067551),(1696,1612350795918647366),(1697,7261716721353962852075719434764389),(1698,4169428083101386858537),(1699,11437373169107428777991),(1700,5111771407403391015996397480026276),(1701,210013029621791),(1702,7932996253789706584092),(1703,11437260579116744433689),(1704,1139536614974136372),(1705,1711436585461653564),(1706,1711506412167635004),(1707,139098758209588),(1708,14020088509750529458235),(1709,1711436585461653596),(1710,89464347821974261453889544),(1711,1040453574142976132),(1712,210014908588079),(1713,1720545485649223727),(1714,1040453574143393993),(1715,1139536062601035828),(1716,76473561187227784720392392),(1717,8458022326779099100543935393898502),(1718,9335165016312028405812),(1719,113945095885355380191453225),(1720,5192923331761572853469155495108801),(1721,76471310283577087125323800),(1722,9445872508950931791924),(1723,7261909808262209505806627541467208),(1724,16711868468),(1725,107598678076773038438522948),(1726,10920940888539839766533),(1727,76472859846120726573711412),(1728,107598678058756989990314020),(1729,33853944789819433645621292),(1730,210013029621815),(1731,210013029670971),(1732,1071983720276877513),(1733,1441220604597854240),(1734,108312969494662),(1736,9076694401206528942132),(1737,7932955736241568268447),(1738,118207567093831),(1739,118203875909655),(1740,107602773289986198843457572),(1741,63473172402020505893931246749171007532),(1742,968384431541919796),(1743,7933005268139210072116),(1744,968389382095954055),(1745,7933005281333752307764),(1746,4501428928088392564768),(1747,16980582615),(1748,139103053660317),(1749,76473561164703735578198173),(1750,37783433336941040001228877),(1751,7785390790849267400756),(1752,1040449725382860936),(1753,886432171444096440866301599782),(1754,122060219670551),(1755,132505782591689),(1756,9445872508951535780027),(1757,4612231017761222754396),(1758,427883750270271519),(1759,2941239),(1760,222657614962764),(1761,16712081504),(1762,13422567449),(1763,8449514115398290841652),(1764,1085494519158644788),(1765,981902929958609095),(1766,72846082454832482526281868),(1767,9003051565391755378821),(1769,936861435924906117),(1770,112713431916677),(1771,9445746393866908999839),(1772,1040453574143320214),(1773,1040445876621942919),(1774,8043748802220925264008),(1775,8412634142449746378884),(1776,1026931229247733892),(1777,968361341193601156),(1778,74357461319984127709347974),(1779,1085478024403624071),(1780,72543814246074809807143048),(1781,114362699792517),(1782,1026935077941616838),(1783,945823972488073720587438506014),(1784,495449289687171103),(1785,13909408043659810168880),(1786,11363464594522804396052),(1788,999917328266616967),(1789,1040453574142902404),(1790,15828247720897538654240),(1791,66498484090639526938181777),(1792,9445746393866707402911),(1793,139104933036225),(1794,131957436063918),(1795,886461786031288140784654999584),(1796,93693780400695191879852057),(1797,767541866967975262277731500038),(1798,51509674068472335329081600336944316420),(1800,7674638256168252850309),(1801,14020088513050138124341),(1802,16712081601),(1803,11806425149670160539665),(1804,9445746389468392456351),(1805,309520072839564499570479824976),(1806,549707643026093256057979797638),(1807,68010157747890537482051728),(1808,1121531562515243201),(1809,9445872513900143747292),(1810,1396146124410314777),(1811,968374535937269908),(1812,3568425521622208092015495920009815091633791005),(1813,9076811512392851906713),(1814,107603142224867673034735684),(1815,999917328870596761),(1816,93091567993669817861349381),(1817,520002966471350726336462858948450451603460),(1818,720662262310903941),(1819,1139547611433148645),(1820,5192853998049329595528531101409342),(1821,968382783818088601),(1822,4612231016112089563240),(1823,11437445230550093045801),(1824,9187514494832574906515),(1825,7416311780993062330500),(1826,87421443252359),(1827,14093821435703349223455),(1828,87971199090823),(1829,2535581002713029497046704324870164),(1830,557135888794662531743066685492),(1831,124825760307802113252712486),(1832,1099008066954502308),(1833,52896666541324006669254792),(1834,1153045214363517088),(1835,4612231016112089530469),(1836,36876406948852789460844624),(1837,1035925232349929606),(1838,9076811512392583839894),(1839,9445818463006959935664),(1840,36876296250373396186456102),(1841,189666963800068),(1843,9445818456959444656288),(1844,37783396443427599787745302),(1845,1396151622304153622),(1846,4612194980714980483113),(1847,9187491980684071280800),(1848,596756318240729450374000459909),(1849,9335065932723656401095),(1850,11806353092075787296797),(1851,544994935452770372),(1852,9076883578784056991945),(1853,1071983720075550921),(1854,563016481458937918),(1855,11806618837439822151705),(1856,8892344071655152410781),(1857,9003096601389707141321),(1859,1139540463197888669),(1860,905316444102901908),(1861,9335137992515778035888),(1862,66497856775238581711192197),(1863,15237519568272670400574),(1864,1108003719927685270),(1865,7416307274094698725521),(1867,1950106471098654751),(1868,1945623766286172220),(1869,19647332235249081641074710),(1870,11806208975237504278545),(1871,1040449725181534344),(1873,16711950529),(1874,1396146124611641369),(1875,20771540354603675131665374855104266264),(1876,999917328669024391),(1877,11806353092075787255839),(1878,232751467765222564116929134614),(1879,74357129229057803179778183),(1880,1139543212245663908),(1881,9445746397715937599641),(1883,1616828004045307942),(1884,14093875475599671697463),(1885,11363757332347545362452),(1887,93091568047714663261249556),(1889,968386633316499591),(1891,1040442027995627655),(1892,138003609215111),(1893,115466288269738199998799927),(1896,1013428127148531847),(1897,11363739317949035880468),(1901,1441187618913247257),(1902,226507516444776),(1904,1697925785304096799),(1905,1013428127551135879),(1906,8892362091551219982469),(1908,8302025738900263403679),(1909,1441187618913443888),(1912,1071983719337238694),(1913,1396151622304178198),(1915,111225344864159680946511889),(1916,1135039063399170237),(1917,111225344864159681416273961),(1918,1040449724912681107),(1922,1040445326866129032),(1924,7933005263191407755399),(1925,9076879075184429613254),(1926,9076622340864584368191),(1927,10921224649951651635208),(1928,36574286156377731746750481),(1929,1108007568822427798),(1930,1085491218744901768),(1931,15237519568273140015145),(1932,968384431541919879),(1933,905324141154082951),(1934,11363716799951167463444),(1935,9335137994716412084412),(1936,7932955736241568268438),(1937,1008928926910234782),(1939,1720443784716410942),(1940,108312164221061),(1941,968374535467376775),(1942,123160269267102),(1943,1013430876397371487),(1944,16711983287),(1947,8080498149338322731155),(1950,1067478469972664518),(1952,136904567349431),(1953,131957436039345),(1954,1035953266741813289),(1955,1040435979809603750),(1956,11474383777786751598630),(1958,3320765255824324354092),(1960,7261830578286269596025549368918022),(1961,711647912471830561),(1962,1396180210076278806),(1964,981889732597473426),(1966,123709689569481),(1967,1080990367828877417),(1968,7600914342913118437519),(1970,4503234731599910820776388678795406),(1971,4611933745546032029721),(1972,999917328065290393),(1974,421966752096624259329823143097241952206852),(1976,107599010140683813456879657),(1977,309521584107501446457467330589),(1979,36574286156377732552056861),(1981,11806208975238309601309),(1982,72846082459332233862955144),(1983,968374535937269895),(1984,115758484614792717451845673),(1987,170982246301758),(1989,9003042556543166087317),(1990,1130538761300140182),(1991,1720497661390233703),(1992,9445746381771072995481),(1996,8302003219252859297924),(1997,1693422187489140777),(1999,16712106167),(2000,76473782561670216627486877),(2001,1013432526134952140),(2003,761196308224704645),(2004,1040449724912705683),(2005,1153054011194450085),(2006,112163609419941),(2007,1139543211977056432),(2008,9445818456959444263057),(2009,1616859344019447902),(2010,77680605177702377904586888),(2012,11806208974137992667153),(2013,13134545706772720951337),(2014,1441187618040913952),(2016,1396163716931960851),(2018,1080989268317249641),(2020,13577312602188096593959),(2021,126034981293335217824931860),(2022,11437445232199360487465),(2023,122060220457095),(2024,122060220211335),(2025,37783396443449041405517855),(2026,1040455223410417811),(2028,1396163716931960863),(2030,68010157743385838343037070),(2031,3505273228957730586668),(2032,11437445226701668032534),(2033,123709689569425),(2034,139104932995287),(2036,1108005919286091926),(2037,4612194981816908103728),(2038,141303955292272),(2039,33551491951468893700456479),(2040,36574286156368385428193288),(2042,16711983319),(2044,37783101318059662709833774),(2046,3800484172986658979881),(2047,881451091072486303439392251945),(2048,96718677764131257546350633),(2049,131406069620886),(2050,36574286156377731746750493),(2051,563016480854884414),(2052,968374535937269896),(2053,64987179291706597158600849),(2054,36574286156377731746750489),(2055,1441249191900184631),(2056,1697908740726382630),(2057,1441187618107940889),(2058,999917327058518166),(2059,1013410532143865992),(2062,113945095885364726040289321),(2063,107598678058756990325727277),(2064,1842007985816510510),(2065,1040457421293019302),(2066,936859236700463249),(2068,206716307046501),(2069,968378385771577497),(2071,1035941177416278183),(2072,8782540869556344792471200375939080),(2074,37782732329121247551463465),(2075,4612194981814492127285),(2078,13208377720165559361609),(2079,13245325257006199382081),(2080,34156176249234388490338350),(2081,1040455223410417817),(2084,37783101291024319976538160),(2085,126457260597391),(2087,11363757363134139375652),(2089,97925795618181276881854485),(2091,210014103412795),(2092,8302034753246343700625),(2093,17531453724441157293981700),(2094,9335178530961617551548),(2095,11806425149670295044137),(2099,1720443784716410974),(2100,11806425149670295044141),(2101,11806479219254303899693),(2102,30829748429675369062522886),(2103,63476924625512144645910558988810158120),(2104,222105711403052),(2105,15237519568823499931710),(2106,11806479192864413949969),(2107,11806208975238779445265),(2108,59487942833847847839469779504709042279),(2109,299612923976687449788758859793),(2110,13208422760010325221414),(2112,1031448572971753524),(2113,1108009218089869462),(2115,11806353092076256960529),(2117,299616552525263421529548595217),(2119,114852565098911131977130029),(2120,8892371098751414640836),(2121,89464680084040120937947153),(2123,945862663575195233759448121438),(2124,1720442135247331383),(2125,93091014645392451370721300),(2128,11806208975237504294929),(2129,9335137994716411928752),(2131,1040449725382860933),(2132,1040455773166428295),(2133,106115691372716),(2134,9076667379610442629270),(2135,10920940892388331790341),(2136,1013398437112299536),(2138,11363487112520941248532),(2139,89464532510089730620424200),(2140,1720437186371239983),(2141,9335137992515777699993),(2142,9335079443514820132892),(2143,9335047906772287815708),(2144,8302030215556687446044),(2145,725163654659670032),(2146,1157564208629153856),(2147,8276134276314787336632057165553712),(2148,11363433064927097757716),(2149,108202919607636518030991401),(2150,9482765964655509372982),(2151,1099008066954502340),(2152,855784545857036423),(2153,111225344855152482161532969),(2155,8301940144115842990225),(2159,59243416400319521383055493),(2160,1819489987679658030),(2161,113945723119710775861354537),(2164,107599010140684363212816420),(2165,66497856775238581576958099),(2167,105015642783903),(2168,9445872502354264948909),(2171,11363649248705133297709),(2172,72240955565824604694970503),(2173,1013398437112283152),(2174,62870599701049876713406600),(2175,77380144848955764572029102),(2176,8855446084306689687696),(2177,107603142445550652047007842),(2179,100615985488004),(2180,1720442135448633391),(2181,824254950418931862),(2183,1000371018179327175831755169845),(2184,14094753691269427855407),(2185,115465993126336620609208367),(2186,1013410532143866004),(2188,9076879075184429351078),(2189,623994323798500117755466940549),(2191,8301958181607116439685),(2193,1121530463808921783),(2197,9076883578784056729766),(2198,7416311779893550694533),(2199,9445818456959310045329),(2200,9335137992517052792977),(2201,93091900341310668878880788),(2202,1121516718168203417),(2203,9445872502354197463197),(2204,37783211921949166198325279),(2206,8523422693281114529927),(2208,1715940185089040446),(2210,1026934527983943812),(2211,3023169),(2212,77682819061745439835922596),(2213,1860053723897454654),(2217,16980582625),(2218,123709890871453),(2219,8486529181490973843486),(2220,1720442132025958439),(2221,1085493418036633764),(2222,1008928926910218396),(2225,139103322218702),(2226,135805055565988),(2228,1616852743728062486),(2229,107600485893726007131431013),(2230,9076694401208206639236),(2231,1035927981732978822),(2232,158883322904620),(2233,309520072249196622269337010231),(2234,8523220018653901873302),(2235,9445818463005617758384),(2236,111225344864159682556985361),(2237,11806425167262682431505),(2238,860291444891828382),(2239,14093821435703147896863),(2240,37479061866046405432614940),(2241,37783101282031965806452767),(2242,1950094376470749206),(2243,9445602263833009979551),(2244,6247269378149671555078905619709958),(2245,616562148762636556910168170597),(2246,4612194981816908169281),(2247,16980582593),(2248,1085494517682479270),(2249,9445872510600199495868),(2251,4058675545121031979039),(2252,9335137994714801250492),(2255,8855464099249048592480),(2256,532374971835372787530464280708),(2258,69822882543159460287029401),(2259,1026931225086951495),(2264,14093821435702678134815),(2265,1153054011597119655),(2266,34155954888303853835837493),(2268,945823066051981443245023961132),(2270,67102135271650004401569934),(2271,279807698323486957053413761044),(2273,19647295310230786880356356),(2275,77380144848955765042036929),(2276,9445746396615687774361),(2277,122113314206227216940310560),(2278,111234310031324049505558573),(2279,604183958513272144484042457221),(2282,139104932864215),(2284,8302034753246343667857),(2286,13577348635934797389872),(2288,9445746389468392448153),(2290,111225344864159680141066285),(2291,299612925378716573780503093289),(2294,824246703007793284),(2298,945894393044345653132953894950),(2299,1035953269896061033),(2300,9445872500154771439775),(2303,8486529178192438960152),(2305,1035953272043544681),(2306,1396198901975277621),(2307,9003096602489420095689),(2310,8191322758108935544991),(2311,14906410425564845744160),(2312,8301967182756440096913),(2313,53499432152487914434191389),(2314,64987548150027427373047942),(2315,1013422629590696072),(2316,1441255788969713689),(2319,139103322218524),(2320,762607636235218156049880293382),(2321,96725429056282854917668884),(2322,35063018025749120331128852),(2323,16643711001),(2325,75566055071188231870718099),(2326,7674732831760427630725),(2327,62870046294216368882516103),(2329,1139540463600836772),(2331,633901772974222031897009561653),(2332,11363649245956488470569),(2333,8892312546457962487944),(2334,7933005262641651941521),(2335,11363649242107862032389),(2338,116011228913830),(2339,105015575683230),(2340,107601666449312979251273769),(2342,13208765033582005379170),(2344,1387190602873348132),(2346,69823399088010775026008198),(2347,14093861959301754970135),(2348,108203030288100962368938063),(2349,11806208965891655467037),(2350,36573843384974869593858077),(2351,1720437186975457367),(2352,8855473066865884733464),(2353,8486529200182671515712),(2354,8855473069064907989020),(2355,8855337961076086874140),(2356,8855473088856117289024),(2357,299616552193217536697978773545),(2358,1860034479222349855),(2359,1441187618913386543),(2361,1033125767164584837124),(2363,1121514518004293785),(2364,140754468937943),(2365,14094280846850437333102),(2366,609136020865038153478327918729),(2369,20771662175345689966629207120894263316),(2370,9076766462650871070879),(2371,16712081472),(2372,1032478867289171909012273487901),(2374,118209782268051),(2375,4612231011163213062175),(2376,123710025162956),(2377,11806353092075787198481),(2378,4219246330294658315468693994274948),(2380,69823878766426878540718212),(2381,34155954888307702462160927),(2382,765084727490368035942113443884),(2383,10134659209),(2384,61964864567030738534408327),(2385,1459208065542299657),(2386,1040455772226904199),(2387,8523413686082799288452),(2388,1040432131183157383),(2389,1040449723704950919),(2390,10201538633),(2391,8264852992934283845665),(2392,93394131796240165501386805),(2393,113945870729688861471391797),(2394,860288146155643045),(2395,1085480223628624008),(2397,139104932782273),(2400,8855473070164419616798),(2401,8892344075503443386521),(2402,68010268698597895616839708),(2404,77380144799410121357140121),(2405,8892344073854175944857),(2406,13909408048054568132653),(2407,72845898136035275568423069),(2410,968358042658816132),(2414,1035937873578999833),(2415,8302025743298712567953),(2418,31133566376633007601950745),(2420,557140121105158536195325821085),(2421,37782510923156366763040785),(2423,8302003219252859297939),(2425,8707800064226497757277),(2426,57126209611331801958563872),(2427,8523364150336396927121),(2430,15237555597070628864038),(2433,1121528813736173783),(2437,14942250052158476574726),(2439,8302003220901925413017),(2440,8523409190181364228249),(2441,5903665252851260727429),(2442,9335178530961013309619),(2444,933473892936810283072366239785),(2445,299616552525263421529078882321),(2446,45641561921463411940835359),(2447,106115557081140),(2448,108202919607636519910367311),(2449,16711688304),(2450,720660062952112260),(2453,1103486374592766121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189c6c480571e15 0x122c3ae84271b8e 0x89c1c4862f070e 0x367458285e1083e) (w 0x27846d1898b086e 0x371c55c4057874a 0x249c1908b11133a 0x279c3368aeb1662)) (q (w 0x178449d852700ae 0x262c5828227083e 0xe944f08da31b3a 0x15e4f484370712) (w 0x36745828bd30845 0x157421b849d13d2 0xc864f2809515fa 0x341c4c48d1bc1))) (q (q (w 0xc841a082af049e 0x40a2190c0951b3e 0x15cc4c585d71dc2 0x51403f848d085a) (w 0x9544d789e50cce 0x38544f586df093a 0x240c23b92fc874b 0x31ec38d90290aee)) (q (w 0x199c09d835d0ab2 0x4c740b9442793ca 0x262c213800d0116 0x9b41d28c750d82) (w 0x27941908667133a 0x1b7c24e8255135e 0x2ba12ace1513d6 0x89c1f782d908de)))) (q (q (q (w 0xdec0198bd9043e 0x96c274808b08da 0x16b41de84008067 0x420c07580f30706) (w 0x11c45e084c70bde 0x1c9c39687350e66 0x1d4c128863f22b6 0x3fbc60440af870e)) (q (w 0x199c35186a1200e 0x1cf434980af13ca 0x2be058898b1a0e 0x69c46286cf0489) (w 0x7cc39e86672052 0x1cdc1ae8bc0834f 0x20466342458e56 0x9141c18b33091a))) (q (q (w 0x27943a9825122b6 0x115c1de83d5034e 0x2744058898b03e6 0x1d8c692858f13c6) (w 0x1cf41c3815d0526 0x57405784111652 0x7cc0908aed1652 0x32057c58d13c6)) (q (w 0x22bc245913d1872 0x2bc4f390a70eba 0x16344f185411652 0xed40798a36834f) (w 0x15645ed8a8d077a 0x2040ab800d0bae 0x122c6d890911bda 0x69c4f390a7115e))))) (q (q (q (q (w 0x7cc21b8b29015e 0x16344f185410242 0x9b407340af9316 0x30247348c730bd6) (w 0x1dd43408a69200e 0x9b473440e78822 0x279445789e7173e 0x278c057899d01ce)) (q (w 0x262c0f981210b1a 0x1092057cb290dbe 0x2ca40ae80b18162 0xf4c1e1884681cf) (w 0x401c60486d109f6 0x481c2bd84c682af 0x55c34589d10916 0x1b7c31383dd0ea6))) (q (q (w 0x55e4f3875d133a 0x18940398d631ab9 0x27445e488391496 0x240c27d83d30786) (w 0x30243688219121e 0x1a044f18765200e 0xd1c0ab89e50cb2 0xe1c36f899d01ce)) (q (w 0x1044594855d0e7a 0x278c740880e80e7 0x243c43a8e7f1652 0x10442c6873d0eca) (w 0x21491690de81cf 0x2ccc0608533049e 0x134c0a89155001a 0x39c4f4908b1276)))) (q (q (q (w 0x39fc0cd821117d2 0x243c95989e310ea 0x1cf43c487650b1a 0x39e4f384111652) (w 0x17ec1a481d11abd 0x27442458d890db2 0x1e244f48cff0d0a 0x340a58efc82a3)) (q (w 0x2ca42458de10102 0x22bc212415793ce 0x39c0a8815d02ae 0x55e4078b2913ce) (w 0x12dc6db85570de5 0x5440048007011a 0xe1c0ae80e702ae 0x2ca4407848b0eba))) (q (q (w 0x16bc26940e793ce 0x196449d8dbb13c6 0x1bf43d6908b0d2a 0x1cc34089e90eca) (w 0x1cf43c480e7133a 0x27942088b290aba 0xed42d7905880e7 0x312c49d8dbb0bae)) (q (w 0x33fc98d8695200e 0x5944f180af13d2 0x262c0f981210b1a 0x10dc39e89e500e6) (w 0x262a039c80f0822 0x278c3ec88af02a2 0x42644968d251792 0x362413286c31812)))))) (q (q (q (q (q (w 0x279c40780731502 0x104459487750ec6 0x32143368c0880e7 0x2742073c64913d2) (w 0x4840b2858f015e 0x1cc073898b03e6 0x57403980b10822 0xa44e040739652)) (q (w 0x2be4f689e3135e 0x1a443de80b5098d 0x105420e80ae8163 0x2d636c8d88815f) (w 0x36ba073c8af138d 0x2efa0a8ce2f028e 0x328a0abc4770c9e 0x1cac1c041658452))) (q (q (w 0x14ac33441a78e36 0x86613684c283a3 0xe3a122cb5102e1 0x42da135c26b0256) (w 0x174c5be42d9846e 0x267a1c7c4c1098a 0x17ac31243a598c2 0xd3c1e68e9a8803)) (q (w 0x109e2088660884b 0xd6420391411c25 0x32b4132839f0732 0x1a543628775207e) (w 0x11be3708f2688af 0x12ee3888eb720f9 0x41f2261c4111cc2 0x132e42e8e6111ae)))) (q (q (q (w 0x134e2088ba10d8a 0x13e650a8aab17f5 0x39822a6c5af1211 0xea2bdc26d0822) (w 0xd3c3fa8fbb0036 0x9b42658e3e8077 0x16ae1ae837e8997 0x286a2d6cae702ed)) (q (w 0x86c61445c191be 0x1966388878e8c9f 0x2e2a330c73d0f19 0x1bb2334c79b0dae) (w 0x2f3c1cc46a59a52 0x1b5e7fc8e3c8d5f 0x240a370c71b1351 0x17846a546f398aa))) (q (q (w 0x1c663a08ebe8dfb 0xee23c6ca8922fd 0x1dd43f7929d123e 0x4bc212479b8e8a) (w 0x105c0e747d9881e 0x20b60f681cf99b6 0x3c72023c047094d 0xb1c22044a7877e)) (q (w 0x42e2423c31b0dce 0x45c0e04861882a 0xaf45c749098142 0x1bac7e4907c857b) (w 0x240c5258b1d0d8a 0x41e2375c90b11ea 0x17ac25f491b8ec2 0x22046bb44bf8bca))))) (q (q (q (q (w 0x104c3db87f30e1a 0x358416f907c8827 0xb9e17384789103 0x11e65ca80431489) (w 0x1b143878f8f0e25 0x1c4e20b8a248e1f 0x1dcc3868e2d0f51 0xb0e16382c29337)) (q (w 0x33e06780d10891 0x62a163c5c715e9 0x1f240af8e390cda 0x262c349841f0456) (w 0x3d743c091f90f42 0x1f2455a861f13d2 0x248c57547a18456 0x34dc1f984bc9247))) (q (q (w 0x248c02b43f38c02 0x107c09783f313d2 0x478430e898b0bae 0x57c3d091630a56) (w 0x1e8611587c913c2 0x1d944c58e97121d 0x27941f9866706ca 0x2ff440489e102be)) (q (w 0x1e243d0873b0e9e 0x183c2b8415f92ae 0x1e8c3d387250e5e 0x57c02e895687e7) (w 0x15c632480f482bf 0x183e35b85371e79 0x204c0b381211315 0x116c20387b9125a)))) (q (q (q (w 0x23426c80fb01fa 0x12e40af87c900be 0x1e0c3ca8195155e 0x2a140c887310ee6) (w 0x1ef411281e909c6 0x183c2b6856f0bae 0x1f2429b85c70c2a 0x3a9462f899281f7)) (q (w 0x240c5e48b1d1496 0x33d46808765121e 0x19946df8d42832b 0x281c506841f1a9e) (w 0x2b4c1a7819514ce 0x57c300812501f6 0x27a435b87bd150a 0x175c21b849d0d62))) (q (q (w 0x1f2429b85c70c2a 0x3ee30784770ae2 0x25e44a090c90165 0x217c5798b0f103a) (w 0x48420f8d4f10b2 0x231c4c840b3869e 0x2ce40c80b31326 0x496338846b1a65)) (q (w 0x267409280b31979 0x27a42eb857101f6 0x1adc30a8225045a 0x2a142e387bd0d62) (w 0x57c3e484c90a6e 0x121479e40b38d26 0x1af207dc3030a56 0x3a944c540098012))))))) (q (q (q (q (q (q (w 0x59c40681259462 0x35b440c84b700be 0x65404b84b6832b 0x3ec005855908e2) (w 0x7a4112800909b2 0x1a4405e8dd7023a 0xc0c242852b0af2 0x5743e483870166)) (q (w 0x19b407a400982be 0x47544f489eb1846 0x18bc3cb88191ae2 0x11141a483f3077a) (w 0x121429585f30d22 0x24743815f0f92 0x3b4c092884a812f 0x18bc701881913d6))) (q (q (w 0x171c3d381f1077a 0x3a1c04b8303150a 0x260af87c90012 0x62c0048b2902bd) (w 0x17446e40098f92 0x27aa04bc00912ae 0x25e04b80b39d46 0x2f64e8858513c1)) (q (w 0x277207dc0970012 0x25c00480fb23aa 0x3ec2c7809681f7 0x1aea04bc00913a2) (w 0x26004805d231e 0x210a07dc24f06f5 0x2d340b8406780ce 0x1cac63a8217175e)))) (q (q (q (w 0x27ac4c58a93027a 0x17a494d41259582 0x11ec4f491b5024a 0x27944f58adf18de) (w 0x25c4f085831382 0x4964f0858512ae 0x2b7c4e0842713d1 0x267404b84bd13ca)) (q (w 0x127446e4125824a 0x1f62092c125027b 0x3ecc6a0415f83da 0x292c8ac8b948317) (w 0x320cac41d1462 0x1c6c5b98acd1182 0x43441ac89132216 0x33dc9958b7283e3))) (q (q (w 0x7c488381171442 0x21403c800c83e3 0xc2c18f80d9133a 0x415c20a8fde80f3) (w 0x1b147939067099a 0x28d45da89031496 0x3c82042c775120a 0x8b60aa82870862)) (q (w 0x1b1458e8a4b23e9 0xd2616d89628607 0x26721f9c57f12c5 0x19fc4aa44279f36) (w 0x33bc4ce444592ba 0x136639e8f7288f7 0x14c02686110361 0x554616839f0ae6))))) (q (q (q (q (w 0x31043a69303158e 0x4aca0d8c3590eb6 0x40c38c456d8822 0x2f4c4f6456f869e) (w 0x183e1158fa68ae3 0x27b44d78a271315 0x18561ed87908c23 0xc0c41846b18b5e)) (q (w 0x58e0b191688d77 0x173e26084c50b9d 0x4a3a1bbc3770f6d 0xabc4ce46bd8bae) (w 0x28d418b8c32855f 0x243c4828bc91072 0x107c345873d0eca 0x27444d789730eea))) (q (q (w 0xfc449d898b13d6 0x1b0408e805f1736 0x389c0b8817713da 0xe144668165133a) (w 0x278c618860f0456 0xc5e4f0800f022a 0x278c1158ca10019 0x2b5218bc9e1062e)) (q (w 0x15cc4748f2d22ba 0x1c54f8dde870b 0x12ca307c07f091a 0xdfa26ec4e309ba) (w 0x267238fc71f0e6a 0x4a3c4b6425184a2 0x4a3c4d7479592ce 0x27444ce868b1316)))) (q (q (q (w 0x31fa3cbcc3113d6 0x1e5a3d0c8eb1926 0x1f47e885d70bea 0x27b40a281751efe) (w 0x278c115805d1e32 0x1d9218bc9e1062e 0x1e5e4c5873d16ee 0x1fc3cb8c750d81)) (q (w 0x1e5e18b89e1142e 0x394432186ad100d 0x23ac63f87530c4e 0x323dec68713d2) (w 0xd741c047c99f52 0x343a987d9821a 0x22c03f87c923ee 0x2e7a3dec99d0f7a))) (q (q (w 0x1ef4011807f0f92 0x15641db8c6c900f 0x1d74643800d06ba 0x23ac63f87530c4e) (w 0x1e5c3de8023100e 0xede3c4899d13c2 0x2d3c60284292341 0x22c03f89af028e)) (q (w 0xc5c4f083b7142e 0x4546c88de0876f 0x51c6028173179e 0x279a3cbc9e10ec2) (w 0x95608a803304aa 0x24ec662871713c9 0x242c47a899d13d2 0x89c12a873d0eca)))))) (q (q (q (q (q (w 0x45401991f709d2 0x4ec006831713c2 0x2f62019c9e1028a 0x122c3ae8de524aa) (w 0x514019800d022a 0x27841db87970276 0x3e6c2ea8b6c8067 0x27a473c85a484ab)) (q (w 0x175c574893b04aa 0x122c54685730e66 0x9564ce86010eba 0x24342eb8dfd096d) (w 0x2e7c24687650ae6 0x2dbc0f7873d18ea 0x2bf40b98bd3085a 0x2dbc0b98bd304aa))) (q (q (w 0x278457e842d0066 0xc5a019c3b7062e 0xce0198255942e 0x51c60284510709) (w 0x2b043178c431b22 0xd742cd43858ec2 0x3bc44f343b7821a 0x40443ef830504da)) (q (w 0x33d46b38765086a 0x1f1c3a8919908b6 0x26bc2f0841f00ae 0x180410a83851316) (w 0x2792182c62f133a 0x26bc34080572332 0x26743008385060a 0x87c6ce82150c5e)))) (q (q (q (w 0xc5c4f082551b3a 0x279a019c03313da 0x339c94c80578642 0x3a2212ac095022a) (w 0x15ca182c0fb25aa 0x34568860f1e5a 0x10b4182811502d2 0xedc3178d9d012a)) (q (w 0x15a0b4c601142e 0xc141f783e3234a 0x367c04a8ce704aa 0xcc0b489ed142e) (w 0x27aa019c31713c2 0xce4f080331af2 0x15e634807d0019 0x16aa0b4cff513d5))) (q (q (w 0x51c5d54255821a 0xc5e5cd8176860b 0xe4a190ca190065 0x2ab43d5438584da) (w 0xe4e0198a1913d6 0x34e412f924708b1 0x341bf81390ea6 0x5dc0b8802302b6)) (q (w 0xdec019855d1c92 0x206a0adc3930456 0x4c921dbc0330dde 0x3ec5ff83b706ba) (w 0x3ee1c9822b02b6 0x3ec10a8e491711 0x3ee07d8215062e 0x17fa0adc57f13d5))))) (q (q (q (q (w 0xcc2ae8317871e 0x4b0c11583f10c5e 0xd7632787d12592 0x26bc7cd86f31315) (w 0x27b401989eb133a 0xd7472189e90c5e 0x2ffc46680fb02e2 0x27aa1aecea30456)) (q (w 0x206c019438f8b06 0xd76751835d0727 0x1e44612873d15bd 0x22ec45c8a351496) (w 0x2f4c3ba85db16da 0xef401989731276 0x278c31789ed07e2 0x27421dbc0fb06ba))) (q (q (w 0xf8e2be81770122 0x278a1c2c6710709 0xcc1db822707c6 0xd7419043b786ba) (w 0xc861db932313d6 0x27aa1aec4e91c85 0xc840ae83b78396 0xcc4f1857f07c7)) (q (w 0x262c2f48756886b 0x27b41de813f13ca 0xcc19080fb0c5e 0x5b438d88fc88b7) (w 0xd6422d90ad15fe 0x10d4855931f0456 0xfbe19080fb07de 0x175c2f48cd11315)))) (q (q (q (w 0x109c4818a4b184a 0xc8401983ef18fa 0x18bc4f6877507c6 0x168c4f389e901f6) (w 0x10d4115931f193a 0x3ee07d832106b2 0x8ac2ae8f1b11b9 0xc8607d803318ea)) (q (w 0x34d42f3841d0dad 0x292c612925f1e4e 0x3b74362866d0eea 0x244f6873d0cda) (w 0xf8e0198321135e 0x274496192c9062d 0x27a43e8864f0b06 0x8ac573855d07c6))) (q (q (w 0xcc19089af0012 0x4c8c4f5400981f6 0x3a8c00489ea862f 0xc8622a8f1a8013) (w 0x12921c2c385135d 0xe144c543e3842a 0x463c4f6832107c6 0x454086800d0066)) (q (w 0x15742d0432181f6 0x2419083858066 0x4c8c2d04321933a 0x24019855d0642) (w 0xcc2ae82748643 0x9d619089e92646 0x15c413a86df0819 0x1d0c573800913c6)))))))) (q (q (q (q (q (q (q (w 0x8fc4f68dc713ca 0xc8407d80330aba 0xcc00489e31a16 0x1f603e899c8013) (w 0x44f211fc3592551 0x3ec4f38c751b8e 0x1bcc21342758012 0x27b41f1898b04ea)) (q (w 0x26bc0198adf01ea 0x3ec4f38c75047e 0x157446e83850012 0x3d6004803315be) (w 0x3d44f485c10725 0x157463a8adf13ce 0x11ac00480fb0066 0x248486540098012))) (q (q (w 0xce362867120ce 0x3d62e4853d1049 0x5042168e4100ad 0x390202bc025042a) (w 0x27b207dc0250276 0xcbc4e84275a31e 0x278475189e30afa 0xdca190c4371fea)) (q (w 0x3f0470580751afa 0x3d24418884b08fe 0x15f42ed8e4f0066 0x1dd4730834f0e8a) (w 0x267433886c504da 0xcc7fa89e08067 0x9d40ae87cf13c6 0x2b7c19093230012)))) (q (q (q (w 0x1dbc01f89af0ec6 0x396402b8bee8067 0x2744685852113c2 0x1a54463899d0cca) (w 0x2401f89af2646 0x1d8c56f803313ca 0x1dbc3ba87cf13c6 0x1274197405784ea)) (q (w 0x1a54463899d00ae 0x26bc991803313ca 0x2421b8adf007e 0x2672019c2750ec6) (w 0x267202bc17d087e 0x2d4c4ce40758556 0x9d636a8ef082fb 0x112420583151089))) (q (q (w 0xaae7de90210886 0x4264190c4fb0c49 0xe163888b27065f 0x1aa21c9c0af2211) (w 0xb9c79343e3899e 0x2c7452587790772 0x16c447888ef146a 0x188c70d86e50b6e)) (q (w 0x14843ba87450d2a 0x49ca173c66f0d8a 0x103623c83ef8032 0x109e0fe81ed1265) (w 0x29d44c781f312b5 0x8040fc8966886b 0x7f40418932887f 0x24c222ac967001a))))) (q (q (q (q (w 0x7b40fa800d0106 0x39240bb813908aa 0x25ca22ac1e902e2 0x4640ba8077084e) (w 0x4660f4845518ea 0x1dc4b981fd1275 0x46409f81e902ea 0x109c63a9114884f)) (q (w 0x2b9c88a41198232 0x1c6c5ce44278232 0x12c02690ef073e 0x7a40b8445586b2) (w 0x133e08c8ae708b7 0x20c49d81f51315 0x5dc21384cf16a2 0x4660f4811915ce))) (q (q (w 0x346518f53255d 0x7a409f81430272 0x7f44bb44278232 0x2eac6938849127e) (w 0x5b40418023034e 0x109c08c81e9022a 0x115448b800c8107 0x5b6573816d1b5e)) (q (w 0x11563a6875b1999 0x133e0f4842702e1 0x434290ce450019 0x25dc0fe893f099e) (w 0x10dc0f4898f02da 0x5b604184270232 0x43421f85211091 0x5b422d808315ce)))) (q (q (q (w 0x2b9c0b84083884e 0x20c0f681f912ee 0x20e0f48119084e 0x4664c581f312ae) (w 0x3f8c050802321f9 0x255c101800d1276 0x5240a7808303d2 0x1d9421d8b3e82db)) (q (w 0x175c1328675200e 0x2bfc65d8399133a 0x43bc0b6873d03d2 0x2e744f68b73046a) (w 0xd6452e8aad034e 0x1ca439281850e36 0x5b608c875f13ce 0x131c0d6853f245d))) (q (q (w 0xe5c026921103c2 0x2ec3948725030a 0x2bc47f189a6835b 0x43bc21783fb1952) (w 0x80c49d81ad0732 0x45c8838b3312ae 0x1c94394818502da 0x4640cd808303d2)) (q (w 0x2e6c0ed81b682db 0x20c5a041b78142 0xe848b6857283b7 0x17d45f4891321de) (w 0x4640b681db02a6 0x81449f411986b2 0x81c4ad416d925e 0x8144f141db8406)))))) (q (q (q (q (q (w 0x466041811912ae 0x3459a8af11991 0x45c0878b730146 0xe7c5d590ef085e) (w 0x27fc3ad8a7308aa 0x34e459a41e186b2 0x318c05183351992 0x43bc08b8ceb16e6)) (q (w 0x29cc22a839f1756 0x78410289630eb6 0x4640cd81e906b2 0x20c0ed816d086a) (w 0x8c729839a83c3 0xe0405090ef16e6 0x1d6c103cb9d06fe 0x258c675800d0e9a))) (q (q (w 0x81a1c0c19b06b2 0x441c3a6875b022e 0x5241c0820513fe 0x76c0b681e1029e) (w 0x20c0f48359086a 0x45540dc416d8232 0x3734299853f0a86 0x2fc08b80a11c22)) (q (w 0x76e17a91070373 0x2f1c05088fd01b5 0x441c7f181f1022e 0x6a49228725030a) (w 0x10c405f81db0736 0x45c0db40a186b2 0x2860508b73220e 0x2841db81f31315)))) (q (q (q (w 0x2860f4811902da 0x9944798c6f12c1 0x25744ce839b063a 0x27b45e38cf721de) (w 0x33ac6b9800d173a 0x257c4a6814f0292 0x943a6875b03ea 0x20c1ac8963125e)) (q (w 0x2840b681190336 0x31446378944817f 0x43bc1de839b04ca 0xe84460894113da) (w 0x250c08b8bc7168e 0x943a6875b001a 0x5e44a3814f0292 0xd6405080bf0406))) (q (q (w 0x258a050c16d0232 0x46404181d30396 0x3845d38d38817f 0xa7a06dc5470f96) (w 0x19c418f83031062 0x267411a80db12c2 0x1340298281166a 0x45c675826516e6)) (q (w 0x257c1cf8bab080e 0x943ad8a7308aa 0x20c0f4835912c6 0x2840b681190336) (w 0x23bc77d40db817e 0x26544c68e8f0d8a 0x6c433b89891326 0x33a4289854321de))))) (q (q (q (q (w 0x330c06c80e10146 0x1340298281133a 0x940f48437001a 0x2cd40878117080e) (w 0xe7c5d5912316e6 0x1d343ad8a7308aa 0x2fc050816d06b2 0x48ba06cc0db03e6)) (q (w 0x327c0258a43014a 0x151c05d833d21de 0xcc405284c681c3 0x1c94394828f030a) (w 0x32bc1cc921103e2 0x45e07085471226 0x2dcc1d08ced0019 0x45c0a7c43121de))) (q (q (w 0x6e400640e181c2 0x1ca41478e5b122e 0x244c657839903e2 0x2ab208bc7e9029e) (w 0xe6402581ad1c9a 0x288c1be414f9226 0x267469c866b059a 0xcd45fa8a0700f2)) (q (w 0x43bc5b98c630146 0x3f8c0a784070862 0x2ec5068fdd0d8a 0x45c00580071936) (w 0x3644cb80e11422 0x28405f80db03e6 0x7a41ac811902da 0x1e60418957095e)))) (q (q (q (w 0x24ea041cb2913d5 0x3fa426340a183ae 0x60408781ba8147 0x3662a08b22817f) (w 0x36e2fe8f232325 0x4c4a070c7c5058d 0x1d3c53e410f843a 0x4663b08f0c822f)) (q (w 0x27b20a7cdc512ad 0x1e140c7416d8e92 0x606332925882f3 0x245a0c7c20d2541) (w 0x1d1482741498292 0x6b63a9851a8353 0x423a0d8c74f1ad1 0x240a841b78e86))) (q (q (w 0x6e61e78ce282a3 0x16fa0e9c7470911 0xb9444041db83da 0x7c6365882e83c3) (w 0x42103c3cf0461 0x30f414540118cd6 0xa2e33a88288463 0xfda163c7752221)) (q (w 0x8744a742cd8ec2 0xe063cf8668866b 0xc221cbc7071335 0x199422b43098d2e) (w 0xfde3a192828743 0x2672199c3331339 0x92c4ce4337866e 0x926124899c8497))))))) (q (q (q (q (q (q (w 0x2672194c3291339 0xd044ce433f867e 0xd0e1a1899c8683 0x2672195c32b1339) (w 0x24c4ce408f811e 0x25604a899c8127 0x2672044c0891339 0x93c4ce40818102)) (q (w 0x9ee13d899c849f 0x267213ec27d1339 0xa144ce427f84fe 0xa0e141899c850b) (w 0x2672126c24d1339 0x2344ce425384a6 0xa06140899c811b 0x2672154c2a91339))) (q (q (w 0xab44ce42a7854e 0xa36149828c855b 0x97a147c293051d 0xa4c12e425f8526) (w 0x26e149809a84bb 0x972149cf5d0961 0xfee321863d05aa 0x12d2213c2830cbd)) (q (w 0x1d7c2134435812a 0x1c543c58630884f 0x10ee3a2837306da 0xe6422c827b07c9) (w 0xc9221fc1530856 0xbac1c243259ac2 0x6dc1c6839106aa 0xbae3ba84112132)))) (q (q (q (w 0x19121aac0230c89 0x25415643858112 0x115e04a807488ab 0x42aa22cc5411b61) (w 0x92e03a8f470496 0x270a22dc7611829 0x27a499189cf1fca 0x257c01989c88913)) (q (w 0xcac15d44af804a 0xbdc1cc44b1866e 0xa0471d42f784f6 0x51c0b98b85091a) (w 0xf3c75d44cf812a 0x94c236911a8a37 0x14ce04a84b68a43 0x262a29fc04502cd))) (q (q (w 0x1c122cdc9e10bea 0x14f435683410fa2 0x168e2da8ff88b43 0x16ae8f6804b0019) (w 0x1a0a2dfc07d0019 0x87c7138c691efe 0x133421045c1828e 0x28d43628e7d20ce)) (q (w 0x1d944818a4b120a 0x49342b944218eea 0x1edc08e85d70e1a 0x2f2420f8a4514ca) (w 0x240c5258b1d121e 0x175636287410eca 0x5d22ffc3cb20d1 0x3cac341460f811e))))) (q (q (q (q (w 0x18be0a3817502e2 0x1be2322c02912a1 0x189c36c85030dea 0x140e245875d1b12) (w 0x4740a3891d1365 0x3fc1a983728c9f 0x61e0c383628cd3 0x1bfa1b1c28308b5)) (q (w 0x3f3c14746778962 0x123c142865c8daf 0x308427280dc8db3 0x13041a182ad0972) (w 0x2aec6a740dd8a76 0x243c4818bc91496 0x3e1c7aa44e5883e 0x48427287650e0e))) (q (q (w 0x1c3c47d44e5883e 0x29b2379cb1d1496 0x9946d946f5812a 0x292c65a927b0bae) (w 0x3b7437cc6c5163a 0x193e327898e8e1f 0x1c5e2b9904b03cd 0x92a394c1f704b9)) (q (w 0xca413182bb06be 0xa0c15680750666 0x9dc1418b248497 0xd7c2584751828e) (w 0x1c621afc45b055a 0x11a495b4785869a 0x2bac6ca90728f17 0x3ea428147979496)))) (q (q (q (w 0x1ef60f492f48f3f 0x40423efc1272385 0x201e13693190bae 0x2f2451a8a4b05d5) (w 0xbae48789051206 0x384c08e9185123d 0x206e08e8e6a901b 0xab2283c507205d)) (q (w 0x18fa40ec2650616 0xdea37bc2af0dee 0x21aa412c115049e 0x58474d48298f2e) (w 0x5861a7841116c2 0xa3a417c2830709 0x4a341ce82fd85fa 0xcf2418c361029a))) (q (q (w 0xa8a0efd0ef03be 0x1aee18f86710d76 0x217e157916f00e9 0xe641cf92b50559) (w 0x146628c8d289103 0xab245dc2511915 0x6c55b48c78506 0xf1c78e48cd803a)) (q (w 0x23ce141902291e3 0xf541e191710411 0x2206440807491fb 0x2d9248bc2810102) (w 0x134a035c06b0476 0x45a48ec67104da 0x18c19349218c4e 0x40482d8b970542)))))) (q (q (q (q (q (w 0x30fc1eb83c52442 0x20e491c823d0fea 0xf5e1a787ef247e 0x248e040828102f9) (w 0x13415d8249055d 0x141c347493f84fa 0x2241c2800d1876 0x9fc895438580fa)) (q (w 0x2f241368b928a0f 0x25564818b1d121e 0x18f47588faf1f59 0x388c1d8872d0962) (w 0xec63a786ab157a 0x30a31ec5f31a09 0x3aa458d86b905fe 0x17cc24885111f62))) (q (q (w 0x1ae619586dc8187 0x26ba4c6d1770df6 0xa64e080970052 0x107c10c815712a9) (w 0x3ac20abc90f1792 0xe0612883811906 0x2556878803104b9 0x265e35580f70955)) (q (w 0x11824cdc2510c81 0x24fc15444618456 0x26f468e8998927f 0x3184263499d941e) (w 0x319407a84c6933f 0x131a07ac22b18c2 0x1a4472a861f09ce 0x26862458f3c89cf)))) (q (q (q (w 0x1f44d3c0890019 0xb3c16a82ae9353 0x28561b089a8859f 0x1f9a50cc2491611) (w 0x2d3a510c139021a 0x2862511c28102aa 0xaba1fecac107fa 0xaba047c343011e)) (q (w 0xfa4195893f134e 0x1d4c3ec8ae71a4e 0x15640a443e984a2 0x28662038c4a8293) (w 0x213a322c64512c9 0x19cc4ea4a29843e 0x290e1919178945b 0x81a52acf5d1821))) (q (q (w 0x47b2103c8f11b06 0x88452ec09517ee 0x12dc2e192e894c7 0x150c04990590446) (w 0x16b611085ac94cf 0x16b2539c32b055d 0xd745304a75812a 0xb2c153435d842e)) (q (w 0x16c42f4395872a 0x24c157405b80ea 0xca405b433f867e 0x331a05bc22508be) (w 0x117e04a822b114e 0x196c32f84950a1d 0xafc49a450f9842 0x3aac16f844308f2))))) (q (q (q (q (w 0xb7e5fd81f9081e 0xa0c0a3882f1101 0x1f2249ac6272152 0xa14245843508da) (w 0x94c6e74a7d9502 0xd8e1ac8362950b 0x3e2c2718ef906f5 0x9443a9863f0c86)) (q (w 0xd6c1be4a898c4e 0xcac13f82ac953f 0x10242688d0c9557 0x2f2451a8a450f26) (w 0x43dc487890517a2 0x279467f90290d2a 0x5bc08e8b4d0a42 0x146c5c780fd0032))) (q (q (w 0x2541a789e90e82 0xa3a204c9ed079e 0x8746ff44d185fe 0x29143ef82ee8a43) (w 0x9ac5fd840f04ce 0x24da3c9c34f1792 0x2e423efc96d1c6a 0x13d42944aad8c4e)) (q (w 0x345688eae89eb 0x2aee5ea8f8a955f 0x2fd255ec4910ae5 0xd6c3f64ac78592) (w 0x1fb60a08a7886b7 0x1fbc1a78c3f2441 0x2b363a08765121e 0x47222d5cc690b55)))) (q (q (q (w 0x1342569c973243e 0x44b495344d180a6 0x42bc47b4ad58c4e 0x14c1474aed8002) (w 0x2bc60a3891280a7 0x2a2a164c2c904b9 0xf1c6ac4af5869e 0x2bfe2a292f695fb)) (q (w 0x972587c3cf05dd 0x16424c4b258152 0x94c1574059a096 0x32597c08d0933) (w 0x300a570cc3d15c2 0x91c3344b31879e 0xd7c94689a88cd3 0x54c4a64b338506))) (q (q (w 0x2d1e12682ae967f 0x4661a68119164d 0x30419e85fb2379 0xcf610681530a6a) (w 0xbfc8258b5b1e41 0x51c3b0843103ce 0xbbc23c91c28a6b 0x2f2434f87410822)) (q (w 0x25a61a8896896a7 0x177259fc147167d 0x451c52145dd8ec2 0x5040ba4b5ba2f6) (w 0x3ec4d48b658416 0x4d6022813496db 0x2dde43a87ef2445 0x1892398c7312629))))))))) (q (q (q (q (q (q (q (q (w 0x2db40a742e585ca 0x1d64404876c96db 0x173449d480993d6 0x17ec58084c70646) (w 0x2df655989e90bae 0x1ccc1298de30ae9 0x11a435b8b910c82 0x27925c4ca990eb2)) (q (w 0x2b7c4f486651fea 0xd3c09088ac9723 0x17744d74b93879a 0x1d141e78ea68bbb) (w 0x2d540828d14972f 0xf3c2088b6108ba 0x262a5cec2050e8a 0x2024020857116da))) (q (q (w 0x101c5aa4b6d93d6 0x1c8c2ba839d0bae 0x26bc3b681530e42 0x1044c58759173a) (w 0x255c04a8b64973f 0x1042b8898b173e 0x27ac40485b716da 0x2e7e8778bc296db)) (q (w 0x14e435a8b370ced 0x131c218842f21de 0x15dc7488fe9073a 0x1db40a987210e46) (w 0x27b2217c759004a 0x2792218c80916da 0x27a43ea8e6d174e 0x2c1a33bc789086e)))) (q (q (q (w 0x31145b6c92711aa 0x19ac3118a692372 0x4b3c5924a698eea 0x11a48ad86ad164b) (w 0x102c29c8a6913ca 0x17ec5aa84c7080e 0x26bc0a982050bae 0xc740ea45fb973a)) (q (w 0x36dc054893b0d26 0x15cc0068dcb1baa 0x19dc2fd8a9910a6 0x2e744d781531fd2) (w 0x15c456f80411316 0x1e2430082051b8a 0x16dc2d889eb0eb2 0x26ba054c5af0862))) (q (q (w 0x2a456f83b7206a 0x2c948ad40a98862 0x42d435245b188d2 0x21b44388af311ea) (w 0x44b400645fb863e 0x8745b446779e12 0x23d43638efa8d4b 0x17ee33888710bf6)) (q (w 0x1b1e4f4891d0f39 0x1f340e98d1111a1 0x131a3cec6c5063e 0x13c655985cd09e2) (w 0x1bc521903111f1 0x1e744f284f11276 0x54c102810501fe 0x34ec4d7898b0396))))) (q (q (q (q (w 0xc7c363891d0d8a 0x26ba2e6c9e90ce2 0x173440c891d076e 0x2a421889ed13d2) (w 0x62a363cadf13d6 0x1dcc4748dc108ee 0x135413487a921c2 0x46fc46883bd0d26)) (q (w 0x1e7618f85af1606 0x1fdc11d84d7013d 0x2ddc907909301aa 0x23e443a88390ffe) (w 0x24ec03785271486 0x27443ce89e509e2 0x72c0a982050b16 0x24746f889af1316))) (q (q (w 0x27a4642831f0ce2 0x940cd89ed0e92 0x415c8648ac480df 0x2bcc28a860510c2) (w 0x21ac43685fb1496 0xf3410084491606 0x25cc18f85b90b66 0x1b1c03789e9190a)) (q (w 0x27ac01280a90862 0x3fb493c406f95be 0x1bc04fc9ed0dbe 0x278a037c0a913d6) (w 0x35603780a9a3aa 0x14142b98f5d00b1 0x8440a98fe90c2e 0x26bc2cd898b080e)))) (q (q (q (w 0x157481b88110e3a 0x27a41e78759004a 0x3d7427f405992ae 0x405430b85730502) (w 0x262c10881531fd2 0x40dc40889af0b36 0xf3c3ac80250aba 0x27a44f1895700b2)) (q (w 0x1664f68dc315be 0x27a4218d037135d 0x370c02c803f15be 0x1bc2d780d513da) (w 0x28c4902879680b3 0x77c6c940d58822 0xa3c006868f06c2 0x2946ea818f0662))) (q (q (w 0x151419e820d098e 0x1d6401281531fd2 0x63e05489ec814b 0x77e2eb87130b35) (w 0x54c63583a113c9 0x223c40889af1316 0x255c0fd8c6f13d2 0xf3c56f89e312e6)) (q (w 0x1640378759031e 0x63e01f89ae80b3 0x128456f803f0861 0x1644f191d513da) (w 0x131a02cc9eb00de 0x17d410884930c36 0x1504608406f8f8a 0xcc65258a96851f)))))) (q (q (q (q (q (w 0x155c84187250309 0xfb48ba8534830b 0x1c8439b87d30f52 0xcf60a08e2f0e5e) (w 0xe9430c853d2521 0xe964ee89628743 0x4a1a249c2290c1d 0x1b141bb44a180b2)) (q (w 0x135e95d89c086ef 0x2e3462e450580b2 0x132c7a68319046e 0x8de362867104da) (w 0x8da18cc0591381 0x107420c85b71ff2 0x8de36286710996 0xe6465d805303cd))) (q (q (w 0x2fbc2158153041e 0x2792029c5710bae 0x14c7fa89ed15ca 0x3832029c02513ce) (w 0x27b43a28af51c62 0x3d244258fe1023e 0x1064136834f1e2e 0x1b1433884cb083a)) (q (w 0x177c11b89ec883b 0x14c4d7841d0bb2 0x15aa029c02513ce 0x1a540c58cad078e) (w 0x31ac4f28d550cca 0x249c51a88d50772 0x27b43ba9067124a 0x944f386c50eb2)))) (q (q (q (w 0x60a11bc38713d2 0x83c21f8cbb0666 0x8dc2eb8bef02a6 0xb9c12141838ae2) (w 0x27a44f68c6b13ca 0x180c4d7802513ce 0x27a44ab80530306 0xf646fa40538eb2)) (q (w 0xc6402989e28307 0x2792029c4a10a0a 0x258a11bc9ed163e 0x14c4ff82439a4a) (w 0xb9e107843e80a7 0x42aa20ec75d1591 0x14a21fcc5b0666 0x14e02c89c10166))) (q (q (w 0x2b7c4f4889f135d 0x32146628a7e80b3 0x188462340b393d2 0x8c32086430d26) (w 0x11b46f584b908ee 0x5c40448b4a8943 0x1f4407a44cb82ee 0x14160c28a5481eb)) (q (w 0x14c4f580330631 0xc6601989c080a7 0x54c1998329173d 0x20fa173c76105ce) (w 0x3c8229ac3c707b2 0x412c906873709a2 0x15ae2bc8e5c89a3 0x2cbc32082590d7d))))) (q (q (q (q (w 0x33942bc8be684b3 0x8942fa81e502a6 0xabc6c68f1483cb 0xec22c5c00d011a) (w 0x3a2a2d9c5cb0f8a 0x1f140c88faf1b96 0x16e673984e08b6f 0x19722fdc48b148d)) (q (w 0x79a301c48b0506 0xb413144d189a2 0x98e1a787f4805b 0x1694794850105e5) (w 0x1d740a382311bb2 0x2d7a302cfa90916 0x183e1e680d510d6 0x1b1437c88ef1485))) (q (q (w 0xb3c12686408c37 0x5cc07782a6849b 0xb3e4d4834b092a 0x420c10b8f6509a1) (w 0x412c3478761028e 0x41c002434b9ed2 0x146c002c34f0202 0x247c1398bc90fde)) (q (w 0x223c5b58b7503da 0x1d141a783cd0822 0x30e36980c289a3 0x1214226872301b5) (w 0x38ec815839f202a 0x1bfa06dc761028e 0x2e7c36e86b5066e 0x50404a835f04f6)))) (q (q (q (w 0x1ca219bc76112d6 0x11363c5915b0116 0x9dc2d287331cf1 0x190e245875d028e) (w 0x3ea446f90a70019 0x7e42f0878c8cbb 0x5c408589a88d6b 0x26a451446bf82ea)) (q (w 0x1b1e35f813b1696 0x14ca0a4c1490019 0x1f72242c52d090a 0x37b236ec12b024e) (w 0x13062608cd30a5a 0x2ee41078333230d 0x14b682b8046841f 0x19be337867b1405))) (q (q (w 0x2a237fc7011311 0x386a054c9eb029e 0x127e34a8d5b093e 0x271c4e487018d8a) (w 0x10fc05b47138cde 0x127c4f240b7844a 0x31ac33789e70d8a 0x27b43a28759004a)) (q (w 0x27a44f580a900a6 0x4444b340a993a2 0x5dc0ba81411696 0x10443078b5b2186) (w 0x1f543b7443f8d8a 0x2a40198809093f 0x51c37c460f93d6 0x40dc5b589b5122a))))))) (q (q (q (q (q (q (w 0x1c4c1e789e70e02 0x944f487450cde 0x2a4c4f68ff50066 0x27ac029860f0eb2) (w 0x1454985460f8152 0x1ad40fc91cb2536 0x10fc43582730bc2 0x157420880d509a6)) (q (w 0x87437f443f8cca 0x402430d89390426 0x275421f89ad028e 0x157430389df1526) (w 0x26fc07d89a90eb2 0x275c33287470066 0x944ec89db1fea 0x2a44f580530c1e))) (q (q (w 0xc6448e846a887f 0x380419644d3831e 0x3a62196cb1b1856 0x145620883cf161e) (w 0x111a196c2170659 0x134c21f460f9052 0x1452054c9eb0152 0x2a44f4443f8e8a)) (q (w 0x108e21189e48153 0x2452269c55d093a 0x19943118d5b0de6 0x3fd426945158eea) (w 0x278c26b89ed08d6 0x47427844d389de 0x24ec73a8e6b12e6 0x24b419188751792)))) (q (q (q (w 0x1b141a78a3b154a 0x24c6ee44d78822 0x2df45ad8b891276 0x23844b98ab31722) (w 0x255c10284d70e0e 0x27ac05484110d8a 0x255c2fb898a89af 0xc2c63c44f18d8a)) (q (w 0xbc40498ddd041a 0x25cc435893b1566 0x199447080d516b6 0x1b144ab89e50e8e) (w 0x2a427884d70822 0x27ac05484d315be 0x280a106c9e300a6 0x48e4af8a0f0246))) (q (q (w 0x94091903713d9 0x8343ea8ba713c6 0x2a426984370eb2 0x27aa091c05313d6) (w 0x10dc091849f0bba 0x14c4f580a909a6 0x181c63589e48247 0x1d1424e802513ce)) (q (w 0x134c0918a9313da 0x27ac3ac80530aba 0x27b2091c9e90152 0x108a106c9eb1b4e) (w 0x15744f384239fea 0x27a44f5802500a6 0x134e10680a9093a 0x278c4e08e21046d))))) (q (q (q (q (w 0x1e244f4875908d6 0x48c4f5820d09a6 0x27041ba89ec841b 0x1a541fb4237935e) (w 0x15742114375847a 0x8dc24e89e908d6 0x27b401489b2846f 0x27b450087491596)) (q (w 0xdd44f243f7846e 0x8948c543758ce2 0xdd440c89e313ca 0x11ac7fa89c10eea) (w 0xdd611b83f713d2 0x19144ae88911ee1 0x254c4ad89511e62 0x83411b837512be))) (q (q (w 0x27ac012805313d2 0x325a106c1230152 0x232447a9041218e 0x21c42ef85d92042) (w 0x5ac3e68a8310da 0x8f43a3867d10ae 0x257c501820505e2 0x10441a7831f123a)) (q (w 0x282c9728a04846f 0x104411b82f192c2 0x280c54986f0846f 0xbc4012891d13f6) (w 0x947fa8411046e 0x3e3c48d42378eb2 0xbc63628b1d1496 0x488c77d85170dcd)))) (q (q (q (w 0xbc4435884b11de 0x2a94203840b082a 0xdd63628671063e 0x21d445e82ab1a31) (w 0x1ec458388db11b2 0x1dec30784070557 0x262c0a983750e1a 0xc7c69d86c50ce2)) (q (w 0xdd42e6881886eb 0xaaa1bac789040a 0x101c362870d0ef6 0xaae18f86710c1e) (w 0x1f54235837512ad 0x18043ac862b174e 0xdd611b8437135e 0xaac2038b6d0f69))) (q (q (w 0x262c6e081531602 0x234434b82691086 0x188c3e68c5703a6 0x8144f2823d0e8e) (w 0xc7c69d86c50ce2 0x26bc1ba846b12ae 0x48c02989e9046e 0x164211bc20d13d6)) (q (w 0x234413487f3114a 0x1b144f287cd03a6 0x157424e802513ce 0x83411b8ff5063e) (w 0x48e4f580a90246 0x165a106c40705e1 0x27a211bc7f3114a 0xd9c42a41238246)))))) (q (q (q (q (q (w 0x356c02b869506d2 0x12bc4e386650a2a 0x2452155c75913d2 0x1dd45b584172296) (w 0x9402b8a031322 0x22844dc4057879e 0x1ee42eb8e2f0aea 0x247c48a8bc91496)) (q (w 0x26543ba8b6b082e 0x38ac15583cf00ae 0x57424e87d502da 0x1c843b78ff50066) (w 0x1d643b687490e76 0x17840fc816a80af 0x2a402b812282d7 0x4a1c02bc05313d6))) (q (q (w 0xa4415740a993d6 0x53c6e141238552 0x2a520a7c9eb00ae 0x5b67f289ed040a) (w 0x10bc148cacf13d9 0x370c7f2816d135e 0xa7438a853e8557 0x2d741b888f70536)) (q (w 0x24ec18a80a50896 0x1fbc58e817f0892 0x245420a88751026 0x2dac3ba8b79123e) (w 0xaac04f8745079e 0x26bc01289e7040a 0x370c7f2829102da 0x15c0a780530152)))) (q (q (q (w 0x5ca04fc95713d6 0x2d940ec80a5994e 0x3f944e740a98282 0x27241a7826d1746) (w 0x2a4148414f804a 0x1efc4d4876d0e42 0xc6407d8759004a 0x3ee1a38a0e8153)) (q (w 0x26bc07d903513d9 0x2a436f80251fca 0xfe6e1803f0632 0x2a6085811115a1) (w 0x13445678b6512e5 0x279c0ae855d13da 0xfc04a8fe5004a 0x2a44c040fb8632))) (q (q (w 0x49dc0b989991a36 0x3f944de8147085e 0x7dc01640a9812a 0x2be40b984c710be) (w 0x945678141226a 0x1c842428ff5012a 0x38ba016c7590eda 0xb40a38bf318ce)) (q (w 0x1c845b589151496 0xf3c3ac876d0e76 0xc6401f80fb0152 0x23646e08a86805b) (w 0x1fc442180cd01a2 0x20cc1e383270542 0x8f433580111ffa 0x131c264844d138e))))) (q (q (q (q (w 0x2d644c3896b226a 0xd3c0a7826d0d1a 0x1d1401289c9005a 0x1b7c24480330eea) (w 0xe7a008c03f0aba 0x2b6c3918bf305fa 0x1d6401281471f3e 0xcc00889aa8153)) (q (w 0x4601f802d0152 0x12e4805846d1695 0x26040488545204a 0x4a4c73a8a091292) (w 0x20dc46b886b0076 0x21745188af31192 0x283c1368ba110b2 0xfc7f28025087e))) (q (q (w 0x494201dc02d0022 0x24dc4da923d047a 0x1fbc2638c01089a 0x247c4b5913510ea) (w 0x1d141e78791130a 0xec4de87750082 0x9401680a90022 0x27c6e1803f1fca)) (q (w 0x4602989eb00ae 0x1dd423e85e70315 0x31dc5978afa805b 0x4a9488c84290652) (w 0xee3af82830c4e 0xfe31382830cb5 0x1dd45b58c0b0f1d 0x41c436783108083)))) (q (q (q (w 0x1a43ee87e3107e 0xca41f2405380c2 0x369202bcbb9041e 0xf3c3ba91730c12) (w 0x285444040618e8a 0x1a63af8283073e 0x96204fc1391351 0x2a62368253242e)) (q (w 0x2a5a066c7d108bd 0x16aa068c4411542 0x10ac0b88f611656 0x2e1412240fb827e) (w 0x7f4447414f97ee 0x5fe00889e082db 0x1b142088a591ce9 0x1dbc3e189c08317))) (q (q (w 0x127a0c5c18b13d6 0x2b7c0c589650066 0x5fc4f585db0b02 0x27aa019c9e9135e) (w 0xce0bf8033102a 0x160425785db1499 0x76618c89568317 0x62e4f5818b13d1)) (q (w 0x62c21b8789093d 0x25cc4f5817f0066 0xa44f6403393c6 0x7de8a989ec8317) (w 0x10c4235420593d6 0x292c7ef8c5e841f 0x21ac34e869b163a 0x1dd418f8d231766)))))))) (q (q (q (q (q (q (w 0x91638e84150816 0xcc4f5820f0409 0x8161028032841f 0xce01984ef13d5) (w 0x13f2107c9e9041e 0x2aa48c68a5311e2 0x32144f281d30f36 0x40c1ed87450eea)) (q (w 0x444f081cb13ce 0x27ac7988387004a 0xcc102820f13d2 0xd4c2918c5883a7) (w 0x2c745798a570e2a 0x21ac43685b50b7a 0x7ec60b806b1c96 0x19c418f83db0206))) (q (q (w 0x8140bf846b0396 0x27ac10781d30066 0x762019c97313d2 0x27ac4f089e30b02) (w 0x14bc263406b8022 0x39ac42d851c83a7 0x816362834f0822 0x83e008840513c1)) (q (w 0x63c012820513cd 0x8164f5801113c2 0x4bc4c5820b0d7d 0x63c0198205023a) (w 0x27ac00889e112ae 0x83c4ab818f123a 0x27ac01289e713c6 0x2f2035c9e900d6)))) (q (q (q (w 0x7dc03540bd8022 0x204006418f93d6 0x102c0234081811a 0x46342378c51082a) (w 0x292c92f42058482 0x754435847d1ff2 0xc7c1018e17048a 0x1c7420584150ce2)) (q (w 0x16040bf41d5879e 0x9060ec89ea841f 0x15c05b80591315 0x27ac3e7818f0066) (w 0x150c059405780d6 0x39bc30f85d70a26 0x162059c7cf004a 0x18744c585d7177a))) (q (q (w 0x2cc8aa852b1c32 0x15c2c2867113a2 0x7644e082250f9e 0x9400889e113ce) (w 0x1ac0c7803313d6 0x279c0e5843080af 0x15c4f58059804a 0x2792059c0bd031e)) (q (w 0x40dc4d78f31040a 0x27ac01289e7079e 0x13b205bc18f00ae 0x17c460384c70d26) (w 0x84477490590bae 0x441c90840bd8a86 0x150c25080bd22aa 0x262c0ea874b1276))))) (q (q (q (q (w 0x1da473689e5135e 0x1b143388aa3004a 0xf3c18f9049080e 0x2dc019817f15be) (w 0x27ac0598057031e 0x27ac02b805900d6 0x12da019c9e9031e 0x1cb47584057914e)) (q (w 0x1f2c20240599c46 0x27ac1078dc280d7 0xb1c47b40b38066 0x2f60598240816f) (w 0x27ac3b786df1fd9 0x2f420880610066 0x27ac63789e30bb6 0xd1400889e10066))) (q (q (w 0x41b2008c0b313d6 0x239c1b8403388f2 0x4792030c0110e82 0x1d7c01f40b3857e) (w 0x2f650b8010807f 0x2864b980a11315 0x44779811f16a5 0x13cc3b8411f9792)) (q (w 0x7c40ac8a8f1ac2 0x23c434d85b51bde 0x1d0408183ad0fd6 0xea20acc7750022) (w 0xd446a5841b038a 0x240c525890f078e 0x11c329417f8eea 0x19641b8418f8ca2)))) (q (q (q (w 0x63a0e2c0110e82 0x1b1438887150726 0x816956801083ab 0x83e0088a1713f5) (w 0x4aaa037cab300dd 0xaa41aa90a90e6a 0x906141834102fa 0x6c63e281b10761)) (q (w 0x441ec86a316e1 0x1de46058afc848b 0x17ac129c0110e82 0x1d041e38d4b0eee) (w 0x2844f642598022 0x11e48e180608523 0xd3c17084111cd6 0x712030c0ff020a))) (q (q (w 0x320e2c3d9058a 0x1d04253429ba152 0xaf4775429d8022 0xa861e580110e82) (w 0xe32155c5830021 0xd3c20c81a9081a 0x146c2068b8e857b 0x1d042088ef3075e)) (q (w 0x1d92162c3cf0022 0xbf60088741259a 0x1d840a683612159 0xc663618bc48623) (w 0x2552193c57f0021 0x1aac3a790cf22c6 0x1f141ee86271126 0x1aa427a86ec86ab)))))) (q (q (q (q (q (w 0xd441e2837086cf 0x278a1a8c0110e82 0xcc5d043698316 0x3d746d840338822) (w 0xa444f14375986e 0x442c683688523 0x122c0a98572875f 0x27442cd89af1316)) (q (w 0xec62c689e31652 0xf6604985431b61 0x9064df82411359 0x26ba1f2c7c50161) (w 0x4a3404043f791e6 0xfdc4f2440d8496 0x106e61d850287ef 0x1b6c13285d71685))) (q (q (w 0x243c5e484111742 0x42211c9031496 0x28dc4b94429902e 0x131c0798b93077a) (w 0x2a344d7898b02c2 0x30ec7ea8203186a 0x20449d85591872 0xa4c7ae8db10126)) (q (w 0x1d74214848b186e 0x16344f183af13ce 0x42079c0110e82 0x2ca400841618b1a) (w 0x42079c0f30407 0x43bc6c9442f8b0e 0x109c3998b668863 0x278c61b89af0356)))) (q (q (q (w 0x47a213c48b0b1a 0x443a087ef1c62 0x27a208fc90f069e 0x1a0434389e506aa) (w 0x47c3b2858d13c6 0x279c0088741075e 0x14ec0e9411f81e6 0x10fe18f89e883a7)) (q (w 0x487c11190132262 0x25cc4f1893b0522 0x88e20b90a11ef6 0x6ac4f28aad1f31) (w 0x21bc58887650d02 0x30dc1d889af0446 0xebc4f384290916 0x8143a0858d13c6))) (q (q (w 0x47c2ae80f30022 0x3ce0088b2913da 0x47e4d782e71315 0x1b3c13480af045d) (w 0x4d40b340af8cea 0x63c3f287b300a6 0x7540f09071064a 0x110c388871506a6)) (q (w 0x1c640ed835119b2 0xf340fd856f15ae 0x1fbc40988750206 0x240c5258b1d121e) (w 0x14e00887410eca 0x104c3dd870d2641 0x2afa09ac4112132 0x278c90f89e90f8a))))) (q (q (q (w 0x1f8c2a981350d8a 0x34b423c83bd21c2 0xa840308ed305c2 0x21d4485834f0822) (w 0x2c7448787ef1792 0x1d944818a4b0aba 0x18600883690e82 0x63c7a886cd0901)) (q (w 0x1fcc4158843110a 0x54c108850482cf 0x17ac1e5841283ab 0x3c7c4f48c8522fe) (w 0x262c20b8edb077a 0x26bc4b989e503aa 0x19244f1921f13a2 0x292c58e890f10ea))) (w 0x443a087651206 0xda42ae805300c2 0x45f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,51509329277412593675575834034680537094),(4,12953264180),(8,983093),(10,36574286156379930770087941),(18,2040039),(19,544755279439118145865691381904),(20,16980385856),(22,4612194981816908308559),(25,6287799536547216687777121367851048),(29,72544072604074632835162152),(30,436884902009806879),(31,1071983720276615208),(32,940872213068828986233145753628),(34,13208337187768711176199),(35,21460573363691889757585447),(36,130868802688602808906743815),(37,104465886683271),(40,9334921796638550655048),(41,20605143560309641289324931471456313369),(43,77380144799404074042917000),(44,9445872508951536042148),(45,8486398590298805567528),(46,1139534415212847257),(48,344401480841652758153379838430599421591577),(51,402911603879095863382613444073036984762372),(52,1040432129505411112),(53,1157562009605824537),(55,76473450434699700171169949),(57,563016478237319193),(58,91270472073256),(60,100609676443681),(62,84121834545192),(64,110510717607976),(65,16644751385),(66,933444572833193273475675643969),(68,84121834528808),(70,110510113595432),(71,1085457680418611240),(73,110510650499112),(74,110511187370024),(75,139103321989175),(77,7379346223155702169641),(79,824242854582886440),(80,1139534402796355600),(81,9076766471448373223574),(82,5756073284212867784757),(84,623994323798630742484820467752),(86,1720442135448510495),(87,945894393450223561800239407145),(88,77380587521269540593410208),(89,13577312605488242204717),(90,8855477612803018834121),(91,4259877945526821247408009247797880256247005190),(92,370272078236985594391291418254612587675654),(94,13422567477),(95,66497856775239681491230772),(97,77380144826435018595885209),(98,15033376793),(99,4503205020737253030085446568378502),(100,4219251277218595687711611131314309),(102,8892344063958034096168),(103,11806281034482084618249),(104,4612181450124687802416),(105,1441187618040832017),(106,1022603456381960985033633620021),(108,9335137999664482885833),(109,348491185106199810741486772488372921548953),(110,72845344702162024944173096),(112,1139543211977056444),(113,11806564778851130859561),(115,596756922703639254939204354112),(116,36573843258872979710517265),(118,8191075032088595030158),(119,98417364869254),(121,684615319926775833),(122,8892344071654615523481),(123,127008962437172),(124,116010960257179),(125,62266800977612557794877584),(134,84122639949876),(135,707149264204210309),(137,14362935393),(138,84122639835188),(139,1139543212245663940),(140,115460348697398782632640563),(141,702643465285042229),(143,7932969232738476687390),(145,8486322025807276703784),(146,9335079445721493610551),(148,1787976884513071108),(150,37783027504065619404734508),(152,71946534327728328561881216470743367720),(154,520010941839327926220216970605356313329708),(155,5903647235698736742416),(158,14362288201),(164,64986515028775958184247428),(167,7416415364334516117638),(168,8191322743262508384308),(171,933473892936733721878029738015),(172,2341928584870877983995491621868048889847472588013982425113),(173,16643792983),(175,3210026233041367851037),(176,6509994009),(177,108505150886873399094878217),(178,1013394038529761332),(179,3991974965117418987555093623882813886582554630),(180,15369691256),(181,279805884676485110276748025887),(182,4611978782643293757457),(188,990912328974688415),(190,1085473624209555496),(191,13909408013969573290015),(192,13208377720165559361615),(193,11363757328498583478292),(194,8302021239695863947414),(195,7748474770410060284051),(197,15100510272),(198,20771641863224013919619664273029185565),(199,59485184133954048623229250940814327848),(200,1153060607929049303),(202,1860053720004730927),(204,1004404982089474194),(208,309519165702383328294594666525),(211,135800693096500),(212,1387177408666705956),(213,1013429776416292997),(214,1031430429486719028),(216,76473450461726246409142312),(217,14362288225),(218,66800826099900788803485832),(219,14020088513049668362285),(220,9002812832824961802301),(226,14020912673427523215380),(229,16711606296),(230,16711606396),(231,4612077867333123833887),(232,77380550627781392637436057),(233,119860794826897),(234,68010194889099756365406365),(235,1139534411454455953),(236,16710631448),(237,4464580475936642949149),(238,42041399413999077003695193706546102324),(239,14094325904834191605825),(240,14094924818162213330991),(242,68010010358604226440192157),(245,517280375533267470266346813816649917022214),(247,711654512695975969),(248,4612194986215491715130),(251,16711950460),(255,4612122903329062166566),(257,14361731097),(258,10201145397),(259,4650124622541221992179312994868112137010905108),(262,8377167535839255460094429711097919),(263,1035951073020133429),(268,113945095885355379990126633),(273,6490997508308655413760991607119897),(278,7932924208295196221575),(279,2821336931054819394793697447763361823784763417),(280,1040449723704688772),(283,297134626821326288816120889368),(287,1040432129505288244),(288,596756922334636748543512461352),(289,136349643374689),(290,1711436584655953965),(292,95118829191208),(293,69823878667337788918505512),(294,1031432078418313256),(295,90718635196456),(296,125905154768936),(297,940872212330932195088654573596),(298,1098981673440272436),(299,125905692565556),(300,945901042579012316225293508636),(301,125905155432500),(302,774709854475821097),(303,1026915284114505769),(304,4612172442924828844057),(305,11363649243207575085076),(309,11437229051169969790983),(311,114859316620756203868667949),(312,128462463042699176935047215),(314,8892371093252916764838),(315,8523364151435908800665),(316,30829748465705265861550086),(317,100617059360808),(318,96218475716648),(319,127005338427432),(320,100616522227752),(321,127005875298344),(322,127004801294376),(324,63477857623784878031817731975986577439),(325,4464607518425933602857),(326,819750800901324841),(327,72846082657524706085961887),(329,1013429776416293060),(331,34155954888307702126534694),(333,8523413693779380682884),(334,1387144423317872660),(336,11807303351597162471469),(339,792724804889280552),(340,96768164659240),(341,5839069237),(342,96768164429864),(343,96768030212136),(344,8855477600157494141094),(345,220455974060076),(346,51513832128326560638222427171619938329),(350,6288309585977326452157963638603797),(352,940931148534693700615275003949),(353,107598678058756988312461357),(354,940928132971666477780698570776),(355,14094753692918695297071),(356,797227852612673577),(357,12819341489),(358,68010194889089859217252497),(359,179610424022711321011207694980944493571381227534024744),(363,8301904128510815764552),(364,89464532510094128935411720),(365,10201538657),(366,4990067043540972179122097280573446),(367,6491138626824078832721117382508575),(369,26125390024826175387184786943403835493996145197060),(370,33854018585804027250221100),(372,4612109387032487518233),(373,933444572685569779638280314902),(374,11806425149669824995345),(375,1072091135268264128056886992937),(376,8377167537955761254773703444332647),(377,8523364150336397279385),(379,824256050333138984),(380,1031438677636096136),(382,563007131717378093),(385,15237519568823499866150),(386,9076766458802043297844),(387,968387732626989209),(388,7464808181607777688554819541139497),(391,980559736458795251114854268969),(392,968380035039068307),(395,12952993904),(396,9445818459158669271151),(400,33854018585813373099032620),(403,6510272565),(404,106114751782952),(405,132503030849576),(406,9445746395516645925017),(407,63473111530030778348448003184524640300),(408,227057540644926),(409,106114751766568),(410,5792966772361092284561),(411,40047658859606519154828568844452438056),(413,1842040971433844782),(414,192332887398338845852733510555731214234564855898284185),(415,905329638980591656),(416,132504104607784),(417,132503030603816),(418,16710549528),(419,37783064393032572460245033),(420,136349643186200),(421,38219868970687517556864845125224964137),(426,626470506182461410584700559401),(428,12282388532),(429,74357940935341591244529716),(430,8301940144115842875444),(431,72845713555983104425918504),(433,8523364136589279526952),(434,594280135930640709930380484661),(435,275400985416523380418287081654989506351621560856838160),(436,8322285632),(438,1387141674136010772),(442,1040455223410761864),(443,36876406948852789460729918),(444,626468994951359375908891959348),(445,103365100077108),(446,1098981675118133300),(447,1098981675118002228),(448,5192923329040936266926642786893864),(449,9002857882567748780084),(450,69521167628613413709619240),(452,8412683682041486696580),(455,16643711049),(457,14093870985745684758575),(458,57733181580107307199561768),(459,7221164290312465483973489165377604),(460,104465886920854),(464,77380587593328784234438816),(466,136352864862328),(467,1396149423549374486),(468,130870721258093759498174490),(470,4612231013362907389981),(472,69819930582159826547359769),(474,105563586273341),(475,12281905176),(476,14020088513050473570349),(477,1022421581635739802),(480,1819489987679600669),(484,8412728730129971986462),(491,71946919720750618070805580196633452573),(492,8523409190180961263656),(494,1085494519158989007),(495,37479061866046405432672284),(496,37478951172067865758367772),(497,37480722248666069948809260),(498,76473450434700799683141792),(499,9445746393866438967453),(500,8892362054164602585128),(501,139100906020916),(502,139100905914525),(503,1365185175439756402694),(504,106115556941876),(505,1116976276981866520),(506,3121511),(507,1040440372285063208),(509,73752924623199415415775273),(510,1139511322648936488),(511,139100905775156),(512,277332120254983152427275223071),(513,9076870067984168173734),(514,15033098265),(516,28136716739219368376996170275388394557855435653150),(518,4685801184088629266036462964875304),(525,72544072604082329953550519),(526,8523395679382683246727),(528,2535600817008984066435828962476063),(529,113949781862823629427236917),(530,19647332212729982784610326),(531,69823399087986579125633049),(534,968380033428299912),(535,5838905369),(536,7932924208294994952351),(538,905332389907210280),(541,7221300427746963705813745826824212),(542,500937686014194698329746387982416809009185),(543,131945757810729),(546,8412616101108034379800),(549,85772107948053),(550,596756620619713267872695754793),(554,905320293266038824),(555,905314795573682216),(556,8892371098751414640776),(557,968374537145335961),(558,4611978782643293782038),(560,9445746381770938777753),(562,3969690554303389798429058855267370635759140910),(567,4612194981816908103740),(568,9076811512392852299977),(569,13423386765),(572,1396149973036736519),(573,1031427681042202664),(577,446504633550722663928413208842008329781254),(578,8892299031260832145448),(585,1013394038865403944),(588,1031421080818982952),(591,1135044011402985664),(593,51177630844839428400516100105909190662),(594,905311496703254663),(596,1072087509819083444718221467677),(597,596759038729724023150615117876),(600,132503634845736),(605,37178527705277053681459238),(606,16175079544),(607,224306748031007),(608,9076883578782781874374),(609,4058752127206559244326),(613,968361891083747368),(614,933444573054567718107344601165),(615,7933005275836059951144),(616,2535556243913018575211400597315608),(620,37783396443433098956496925),(621,1153045214564819104),(622,1067465825119158408),(624,1026942225035632838),(626,4464607518975018131481),(627,77379997225455333127299232),(628,905311496300437556),(631,16711950400),(633,13577312602189103489072),(636,19647258425753688349073437),(639,1035942826683719814),(641,8855477612803018793106),(643,9076883578784056729640),(647,74357461319993475168714895),(648,72846562295392469364818062),(652,2515298598248603967193475201966124),(653,11363757335096324431892),(656,66498484090637877402304657),(662,7748152836864412503717249489895463),(665,936859236700463144),(666,1783494176009527342),(671,59488632143586669407084212438557589511),(677,4612181450124217982998),(678,1153045206041075745),(680,126035018222850515277357075),(682,1801492083522560018),(685,74357940935342691024519315),(687,886402851229627825640715247676),(690,13134644792563942072388),(691,4605525852907653741202617226711445052175040516),(693,9076811512392449597590),(694,113945870729688861471334453),(696,138548934877277),(697,122060220711062),(700,1013428127551529110),(701,36876296250373396387782697),(709,72846082571934868997980200),(714,1022632168259496368033604354070),(717,123710024106014),(719,9445872500154502996125),(720,8892362091551488745512),(721,309519165997558267717840388125),(722,74357203016031898994720918),(724,8191322730618124664967),(725,7010586994712637522066),(726,1013396238089912372),(728,40047780588730089052999092848896155689),(729,76473450452716846453071912),(731,9335137992516717584560),(732,76472970819354333479043273),(735,689131016531509288),(736,968380035038945433),(738,9335151509363181977757),(743,123160135065756),(744,138553499295900),(746,532350791068189452387303727135),(765,1040455223410761861),(767,11806425149670294986797),(769,8781690628810659520552),(770,69823731192474289803870361),(775,4361089480952886546018234444152864),(776,1720513608335736926),(778,114852565098911131373051933),(786,33854018585804027250196524),(791,7932924198398383562884),(793,107598714970261185723138084),(794,107598678058758090038738980),(795,2398324455052759318560),(798,9445818456959310553295),(800,129757741613220),(801,596756922666745766791181746329),(803,767540355810700743991263117318),(807,767590532135645794230246047797),(811,14130701413602044723238),(814,72846304040971589207531673),(816,14020088513051010891868),(820,51181200588555841609812006112860463108),(827,532374971318814406173913153682),(833,707149264137011332),(838,549495783079452719),(839,122060220588179),(840,9445746393866841956512),(847,1396146124611772457),(850,7416298266895443984529),(852,37480722248663321169739820),(855,8449478081103512387636),(856,114856106887287382634569757),(857,14362091545),(860,8892407130296608497704),(861,34155954726160521744400392),(862,8227810873355314585631),(863,720662262310944808),(864,968380033428299924),(867,7932969234394657267752),(872,309521583959927514208957612092),(875,8486502191232848289833),(876,1071983718397173800),(878,1787959290716413956),(880,9039940546092196282568),(884,10201538647),(885,13909353995516412297263),(887,1121499673254854708),(890,60754167814914396110782494),(891,636374933560044045776299556904),(892,124829523799403360160645223),(894,210013230948383),(903,532369530783529108938402103399),(907,569519521387264314457717989526),(908,93091752515155400356765716),(911,124807187431476),(920,1139540462862303411),(934,16712114228),(936,8523364146486898270248),(937,16443547700),(938,1135043461982748725),(939,4612194981816908365884),(947,1121530463808921815),(949,1040453574142926980),(951,2097401),(955,14020088509750731038780),(959,75566940623003356736667826),(962,93093892589676127068594196),(965,1085493418036633736),(969,1072091135268232599010264997892),(970,450657932625700365393917100060),(971,124829523650764230888316990),(975,8855477612803018793113),(976,64987142393719795766599721),(978,1013428127551529143),(979,1153060608667254972),(981,16712122420),(982,13909408048058460839965),(990,57127685373382296546582590),(996,8523364146484884848772),(998,3726535069304258691113),(1003,16624095218389588881104917),(1004,1098968479300739124),(1005,216055242866692),(1007,55012028439693078640689168),(1008,213858904293420),(1009,222652312633348),(1011,74357940782199408342237236),(1012,86321663098932),(1014,7932816108158431928453),(1015,3547445),(1018,11363649242107862130708),(1020,940932357460513315244919529476),(1021,3318031),(1022,97019248719316160239206408),(1023,3547409),(1024,299615645498825792032900194333),(1025,3252501),(1026,212942311368808125136680042500),(1027,933471773848556985929699876905),(1029,3350807),(1030,45641561925969211262689333),(1031,13422764057),(1032,37783101291024319842082841),(1033,3547417),(1035,13423018105),(1037,1396198901975277618),(1038,74770079350823),(1039,3547423),(1040,3318049),(1041,14020088513050675093573),(1042,846760851511083048),(1043,3252517),(1046,4612077867333123825693),(1047,69823399006939383589814312),(1048,74357424376948135702872105),(1050,3542193746400837730332),(1052,3547433),(1053,1878034033922203674),(1054,123158725075016),(1055,217707194990636),(1056,216060075294796),(1057,222105241501740),(1058,224854020571180),(1059,911220587149068666456068571181),(1060,702640713217089569),(1062,6247591279737933690714596791722004),(1063,720662262310830213),(1064,743181909715222674),(1065,1108007568553533587),(1069,3137847),(1071,8486322019207656554536),(1072,1720437186371264559),(1073,1787978535861379090),(1074,218259904036963),(1075,11363649248705133256724),(1076,77379554472068518281207965),(1081,67103316016415098771914884),(1082,3547457),(1083,13909394532861196697679),(1085,3252549),(1086,3318085),(1088,9076622334266440745000),(1089,3252551),(1092,3514697),(1093,224307217989731),(1094,15385134060406556999730),(1097,1139543212379906212),(1099,3318097),(1101,3318105),(1102,1153060604707446836),(1105,1031424930250530868),(1107,77380144799400225618002056),(1108,1067476821644779680),(1109,968384433085481113),(1110,19647258425752038611853334),(1111,8892371100951109099721),(1112,113260906021007),(1114,881506399244266231986032812052),(1117,1031424929914322984),(1119,36574286156377732552196128),(1120,1098981675117879348),(1121,126034354072493372836585513),(1122,36574286156377731746758687),(1123,1040432131048800296),(1124,3416421),(1125,3137845),(1126,11363739322896838205445),(1127,9076667379610174193814),(1129,8052884153005523859052699559600149),(1130,3449191),(1134,14362935417),(1135,8892371098750474723463),(1138,1134992872366907445),(1140,138003139313814),(1141,1026930674324283433),(1142,4612231017761222754364),(1144,11363757363134139375636),(1145,1040457421293019176),(1146,3481969),(1147,6247269378149671555080555692457990),(1149,15237560107816880586802),(1150,20771134706411903997629874393642631184),(1151,8892362091551219843205),(1152,77380587570808036982833302),(1155,15301845109),(1156,66497856775238581174181940),(1160,11437373174605322534943),(1161,1107989974219931700),(1163,9076703408405582241832),(1164,287230501269316142261225070612),(1168,1139543212379906244),(1169,8892235973168259457064),(1173,1071983719807115465),(1178,74357461333504272507281448),(1183,6862981519123384008744),(1191,48362825751357528080531601),(1204,35061247124809444355211284),(1205,968387732828315801),(1217,309521582115032403515944443929),(1222,5192893616968872978222011358191656),(1227,76473450493252543580921908),(1229,1062975419294580776),(1230,767598995169893507983779209257),(1231,77380144799409572540940448),(1232,8744797147811005726921),(1233,9445872508950931685428),(1234,7933032307332046069895),(1235,689131016531525672),(1236,84122438541352),(1275,136354475982934),(1291,13422764129),(1292,57730672521139116545900576),(1293,15034138745),(1294,968380035039117471),(1295,84122438606985),(1296,74357940782199408543555636),(1297,968374534258720808),(1298,210015110283326),(1299,1720443783440949279),(1300,869281050014056581),(1301,110511187443849),(1302,8265042131474853978208),(1303,59546533312454463620956212),(1304,3383607),(1305,1720443783642275871),(1306,3416445),(1308,864744458326106141),(1310,1697917537020731414),(1311,14094708639879320035350),(1312,1013432525530955935),(1314,1396149973036736534),(1316,8892344071655152689311),(1317,3383679),(1318,37783101291041914310008861),(1319,4612122919272450531357),(1320,87421443301508),(1322,68010194902618253036880031),(1325,130300450308196),(1326,7416415364334516117544),(1327,93091900341310668878880793),(1328,1013397337601654920),(1329,8301940157310250983464),(1330,36574286196931572561330238),(1331,68010268676076049458667560),(1333,869283249036984350),(1334,5645379301272462032926),(1335,9445818456959444811977),(1336,4501428928088258117663),(1337,1085463728470687784),(1338,8301940143016330559528),(1339,111225640025578959729721392),(1340,5866753748655930482821),(1341,36572293687334791633207316),(1342,8523427204579470811176),(1344,1040457422434017446),(1346,9003051565391755124776),(1348,76171182113334440017428520),(1349,11363757328498919055401),(1350,1040449725517078678),(1351,210015110414430),(1352,963883583378350217),(1355,210015110414398),(1356,999917328266420359),(1357,1720442134173589559),(1358,1720443783441031223),(1359,1098981675722113076),(1362,4501500985682430394400),(1363,869283249036443676),(1365,1085494515534463016),(1366,1139537714687353033),(1367,609133602644441525298010407044),(1368,51177813418727111886528013115288862726),(1369,1139531116677685405),(1370,9445818456959310438560),(1371,11363739315200122454036),(1372,206723487834216),(1373,73752924506101429205901364),(1374,1040453574143369366),(1376,16980549684),(1377,13577348635934461657136),(1378,3320765255823988736044),(1379,62870525936592130573213838),(1382,299612923607752568314836262918),(1384,968384434159108228),(1385,9445872500154033184796),(1386,4685803655736803236726074881786002),(1388,37782437136186119910039598),(1390,3088693),(1391,983142),(1392,9076766462650870710404),(1393,562997785868541983),(1395,86321931657268),(1396,84122639171612),(1397,1720437186975481918),(1398,419277059835457252561782950781553643692037),(1399,112713432350856),(1400,9076766462650870865972),(1401,3416373),(1402,11363757329598632009769),(1403,9445872508949925167261),(1407,8892371093252916584593),(1410,88520954478656),(1412,1098981675453677620),(1413,76473782561664169179316385),(1414,725163659088871452),(1416,3449209),(1417,299616552193046382318341840913),(1418,299616552193046385068060434461),(1419,299616552525263421529548652561),(1420,8449622213886123122823),(1421,1013428126947205273),(1422,3383655),(1424,63477857623784878031817731975785250847),(1425,9335137999664482885840),(1427,210013029646387),(1428,14362288153),(1430,77682560577619534917410966),(1432,864776898751209525),(1433,8892371093251708624936),(1434,1121499673590530100),(1435,131407076188334),(1436,8892402623948336406704),(1437,77380587633869974691758132),(1438,9445746390018014355616),(1439,968374535332282392),(1440,14362542201),(1442,36572293687334791498874900),(1443,1031421083302035496),(1444,1720513060794449982),(1445,118207768879236),(1446,84122774044702),(1447,968374536339898420),(1448,100615582834820),(1451,2398346975799809458208),(1456,35061247115800046077214740),(1457,1711436584387518493),(1459,8523364151435908800644),(1461,1711436585662906428),(1463,905329638242435217),(1464,1711436585998581820),(1465,103915527053364),(1469,6004197426639407695084078913364006),(1471,1396151622304153638),(1472,1441205211434975263),(1473,4464580491880165728294),(1474,86321931657350),(1475,1459226207484157956),(1477,139100905914420),(1479,11363716799950899028004),(1482,1396149973036736550),(1483,309504656895294362931437994008),(1484,89466672372965464705728553),(1485,103363288014900),(1487,9076622338665963839638),(1488,1396151622304178214),(1489,4612122897831168360479),(1490,114859316620755654112813076),(1491,140754200477925),(1492,8855464076159572877366),(1493,1107986125392363572),(1494,287221736446443471758726299680),(1496,309521886338974364513270726688),(1499,7748821399743472791143216371433527),(1507,1031422181135917108),(1508,3547447),(1510,122060220711091),(1511,1031430430359216180),(1514,124807187562548),(1515,89464680070542517336350758),(1516,124805576818740),(1517,28412155107919584207036438),(1518,8117414155484079988869),(1519,1135011021691519029),(1520,563016480854868028),(1521,37783211921949165862912029),(1524,968361341596360756),(1525,11437373174605322436639),(1526,1396146124611698710),(1528,309516143055693821953406476320),(1531,905311496569036933),(1534,16442687540),(1540,563016481257619518),(1542,19647332212727234408218646),(1543,68009604521225754697244822),(1545,8302025743298712887456),(1547,11806479192864883712025),(1548,1720442133703827487),(1549,752189108969947268),(1550,1139516820879081524),(1551,1396163716932083743),(1552,113260906135695),(1553,4464580473187998277652),(1554,1720442135448969310),(1559,105565935476894),(1560,1121520016703365172),(1563,1040455223679312073),(1564,1108003719121903763),(1565,118210789040275),(1566,118209782145156),(1570,4095641104608263618604),(1572,1040457420286337199),(1573,36574286156377732686512160),(1574,76473007717344430653481012),(1575,91819959591047),(1577,968380035038961716),(1582,13577312604388663361577),(1583,115465624150917801633890374),(1588,87971199107205),(1589,16712122597),(1590,968358592548855860),(1591,16712081633),(1592,1139500876215558196),(1593,11843354688055209811990),(1594,84122639843380),(1599,1035937873579024425),(1600,16912425077),(1602,16108011631),(1604,2535603292889062655211326757535792),(1606,9335137994716411568180),(1607,9445872500153832145056),(1608,1153060607929049247),(1610,77378373619193386508279909),(1612,287230501269325153310246961172),(1616,968361891083739188),(1618,1153045214563803169),(1619,85771907293237),(1620,135802303840308),(1621,9335183005420361007156),(1622,13208364209916567396390),(1624,1139511321576022068),(1625,7896093772740442660997),(1627,1080943079768596521),(1628,37782400143611083771740192),(1632,13208332683068834390054),(1634,131951059410985),(1635,1085491218744918152),(1637,8523251546598998745140),(1638,9076897063189559279668),(1639,139101174472878),(1642,945860547475350514149565907006),(1645,1720443782971269151),(1646,9298194926832661831741),(1647,1950094376000806937),(1648,1080973869852729385),(1650,8302034745000006516893),(1653,5608481308422950846488),(1656,36574286156377732552065055),(1657,13422764119),(1658,15301812341),(1660,1026930674324349033),(1661,8412616117600708796470),(1662,125357748330601),(1663,131956697145449),(1664,1080990369707925609),(1665,138553766912117),(1668,76470498649366287536783390),(1673,549710363109187388973622886534),(1675,210013231210558),(1677,436884901539864605),(1678,11437445226701668032543),(1679,1026931229247840392),(1680,14094708639879320035353),(1681,11806425149670160670752),(1682,16643792921),(1685,1396163717401862163),(1687,1112515015465009204),(1689,1117018059497611305),(1690,210014103363639),(1693,4169428084750654242847),(1695,1720435537305067551),(1696,1612350795918647366),(1698,4169428083101386858537),(1699,11437373169107428777991),(1700,5111771407403391015996397480026276),(1701,210013029621791),(1702,7932996253789706584092),(1704,1139536614974136372),(1705,1711436585461653564),(1707,139098758209588),(1709,1711436585461653596),(1711,1040453574142976132),(1712,210014908588079),(1714,1040453574143393993),(1717,8458022326779099100543935393898502),(1719,113945095885355380191453225),(1722,9445872508950931791924),(1723,7261909808262209505806627541467208),(1724,16711868468),(1725,107598678076773038438522948),(1727,76472859846120726573711412),(1728,107598678058756989990314020),(1729,33853944789819433645621292),(1730,210013029621815),(1731,210013029670971),(1732,1071983720276877513),(1733,1441220604597854240),(1734,108312969494662),(1736,9076694401206528942132),(1737,7932955736241568268447),(1739,118203875909655),(1740,107602773289986198843457572),(1741,63473172402020505893931246749171007532),(1742,968384431541919796),(1744,968389382095954055),(1746,4501428928088392564768),(1748,139103053660317),(1749,76473561164703735578198173),(1750,37783433336941040001228877),(1754,122060219670551),(1755,132505782591689),(1756,9445872508951535780027),(1757,4612231017761222754396),(1758,427883750270271519),(1764,1085494519158644788),(1769,936861435924906117),(1772,1040453574143320214),(1773,1040445876621942919),(1776,1026931229247733892),(1779,1085478024403624071),(1780,72543814246074809807143048),(1782,1026935077941616838),(1783,945823972488073720587438506014),(1785,13909408043659810168880),(1788,999917328266616967),(1789,1040453574142902404),(1794,131957436063918),(1795,886461786031288140784654999584),(1796,93693780400695191879852057),(1801,14020088513050138124341),(1804,9445746389468392456351),(1806,549707643026093256057979797638),(1807,68010157747890537482051728),(1810,1396146124410314777),(1812,3568425521622208092015495920009815091633791005),(1813,9076811512392851906713),(1815,999917328870596761),(1817,520002966471350726336462858948450451603460),(1819,1139547611433148645),(1821,968382783818088601),(1822,4612231016112089563240),(1823,11437445230550093045801),(1825,7416311780993062330500),(1827,14093821435703349223455),(1828,87971199090823),(1832,1099008066954502308),(1835,4612231016112089530469),(1839,9445818463006959935664),(1841,189666963800068),(1843,9445818456959444656288),(1845,1396151622304153622),(1848,596756318240729450374000459909),(1849,9335065932723656401095),(1850,11806353092075787296797),(1851,544994935452770372),(1852,9076883578784056991945),(1853,1071983720075550921),(1854,563016481458937918),(1857,9003096601389707141321),(1862,66497856775238581711192197),(1865,7416307274094698725521),(1870,11806208975237504278545),(1871,1040449725181534344),(1874,1396146124611641369),(1877,11806353092075787255839),(1878,232751467765222564116929134614),(1880,1139543212245663908),(1881,9445746397715937599641),(1884,14093875475599671697463),(1889,968386633316499591),(1891,1040442027995627655),(1892,138003609215111),(1893,115466288269738199998799927),(1896,1013428127148531847),(1897,11363739317949035880468),(1901,1441187618913247257),(1905,1013428127551135879),(1906,8892362091551219982469),(1908,8302025738900263403679),(1909,1441187618913443888),(1913,1396151622304178198),(1915,111225344864159680946511889),(1917,111225344864159681416273961),(1922,1040445326866129032),(1924,7933005263191407755399),(1925,9076879075184429613254),(1927,10921224649951651635208),(1928,36574286156377731746750481),(1929,1108007568822427798),(1930,1085491218744901768),(1931,15237519568273140015145),(1933,905324141154082951),(1935,9335137994716412084412),(1937,1008928926910234782),(1939,1720443784716410942),(1940,108312164221061),(1942,123160269267102),(1943,1013430876397371487),(1944,16711983287),(1947,8080498149338322731155),(1950,1067478469972664518),(1952,136904567349431),(1953,131957436039345),(1954,1035953266741813289),(1955,1040435979809603750),(1962,1396180210076278806),(1964,981889732597473426),(1966,123709689569481),(1967,1080990367828877417),(1971,4611933745546032029721),(1972,999917328065290393),(1974,421966752096624259329823143097241952206852),(1979,36574286156377732552056861),(1981,11806208975238309601309),(1982,72846082459332233862955144),(1983,968374535937269895),(1984,115758484614792717451845673),(1990,1130538761300140182),(1992,9445746381771072995481),(1996,8302003219252859297924),(1997,1693422187489140777),(2000,76473782561670216627486877),(2001,1013432526134952140),(2004,1040449724912705683),(2005,1153054011194450085),(2007,1139543211977056432),(2008,9445818456959444263057),(2010,77680605177702377904586888),(2012,11806208974137992667153),(2014,1441187618040913952),(2018,1080989268317249641),(2021,126034981293335217824931860),(2022,11437445232199360487465),(2023,122060220457095),(2024,122060220211335),(2025,37783396443449041405517855),(2026,1040455223410417811),(2028,1396163716931960863),(2032,11437445226701668032534),(2033,123709689569425),(2036,1108005919286091926),(2037,4612194981816908103728),(2038,141303955292272),(2040,36574286156368385428193288),(2042,16711983319),(2047,881451091072486303439392251945),(2048,96718677764131257546350633),(2049,131406069620886),(2050,36574286156377731746750493),(2051,563016480854884414),(2052,968374535937269896),(2054,36574286156377731746750489),(2055,1441249191900184631),(2057,1441187618107940889),(2059,1013410532143865992),(2062,113945095885364726040289321),(2063,107598678058756990325727277),(2064,1842007985816510510),(2065,1040457421293019302),(2068,206716307046501),(2075,4612194981814492127285),(2078,13208377720165559361609),(2079,13245325257006199382081),(2080,34156176249234388490338350),(2081,1040455223410417817),(2085,126457260597391),(2089,97925795618181276881854485),(2091,210014103412795),(2092,8302034753246343700625),(2094,9335178530961617551548),(2095,11806425149670295044137),(2101,11806479219254303899693),(2102,30829748429675369062522886),(2103,63476924625512144645910558988810158120),(2105,15237519568823499931710),(2106,11806479192864413949969),(2107,11806208975238779445265),(2109,299612923976687449788758859793),(2110,13208422760010325221414),(2112,1031448572971753524),(2113,1108009218089869462),(2115,11806353092076256960529),(2117,299616552525263421529548595217),(2123,945862663575195233759448121438),(2124,1720442135247331383),(2125,93091014645392451370721300),(2128,11806208975237504294929),(2129,9335137994716411928752),(2135,10920940892388331790341),(2136,1013398437112299536),(2138,11363487112520941248532),(2141,9335137992515777699993),(2142,9335079443514820132892),(2143,9335047906772287815708),(2144,8302030215556687446044),(2145,725163654659670032),(2146,1157564208629153856),(2149,108202919607636518030991401),(2150,9482765964655509372982),(2153,111225344855152482161532969),(2155,8301940144115842990225),(2160,1819489987679658030),(2161,113945723119710775861354537),(2164,107599010140684363212816420),(2165,66497856775238581576958099),(2172,72240955565824604694970503),(2173,1013398437112283152),(2175,77380144848955764572029102),(2176,8855446084306689687696),(2177,107603142445550652047007842),(2180,1720442135448633391),(2183,1000371018179327175831755169845),(2185,115465993126336620609208367),(2188,9076879075184429351078),(2191,8301958181607116439685),(2198,7416311779893550694533),(2199,9445818456959310045329),(2200,9335137992517052792977),(2201,93091900341310668878880788),(2203,9445872502354197463197),(2204,37783211921949166198325279),(2210,1026934527983943812),(2212,77682819061745439835922596),(2218,123709890871453),(2219,8486529181490973843486),(2221,1085493418036633764),(2225,139103322218702),(2226,135805055565988),(2229,107600485893726007131431013),(2230,9076694401208206639236),(2233,309520072249196622269337010231),(2234,8523220018653901873302),(2237,11806425167262682431505),(2238,860291444891828382),(2239,14093821435703147896863),(2240,37479061866046405432614940),(2241,37783101282031965806452767),(2244,6247269378149671555078905619709958),(2246,4612194981816908169281),(2248,1085494517682479270),(2251,4058675545121031979039),(2252,9335137994714801250492),(2255,8855464099249048592480),(2259,1026931225086951495),(2264,14093821435702678134815),(2265,1153054011597119655),(2275,77380144848955765042036929),(2278,111234310031324049505558573),(2279,604183958513272144484042457221),(2282,139104932864215),(2284,8302034753246343667857),(2286,13577348635934797389872),(2288,9445746389468392448153),(2291,299612925378716573780503093289),(2294,824246703007793284),(2303,8486529178192438960152),(2305,1035953272043544681),(2307,9003096602489420095689),(2312,8301967182756440096913),(2313,53499432152487914434191389),(2314,64987548150027427373047942),(2316,1441255788969713689),(2319,139103322218524),(2322,35063018025749120331128852),(2323,16643711001),(2325,75566055071188231870718099),(2329,1139540463600836772),(2331,633901772974222031897009561653),(2333,8892312546457962487944),(2340,107601666449312979251273769),(2346,69823399088010775026008198),(2347,14093861959301754970135),(2349,11806208965891655467037),(2350,36573843384974869593858077),(2351,1720437186975457367),(2352,8855473066865884733464),(2353,8486529200182671515712),(2354,8855473069064907989020),(2355,8855337961076086874140),(2356,8855473088856117289024),(2357,299616552193217536697978773545),(2358,1860034479222349855),(2359,1441187618913386543),(2366,609136020865038153478327918729),(2370,9076766462650871070879),(2372,1032478867289171909012273487901),(2374,118209782268051),(2375,4612231011163213062175),(2376,123710025162956),(2378,4219246330294658315468693994274948),(2383,10134659209),(2385,1459208065542299657),(2386,1040455772226904199),(2390,10201538633),(2392,93394131796240165501386805),(2400,8855473070164419616798),(2401,8892344075503443386521),(2402,68010268698597895616839708),(2405,8892344073854175944857),(2410,968358042658816132),(2414,1035937873578999833),(2415,8302025743298712567953),(2421,37782510923156366763040785),(2423,8302003219252859297939),(2425,8707800064226497757277),(2433,1121528813736173783),(2439,8302003220901925413017),(2440,8523409190181364228249),(2444,933473892936810283072366239785),(2445,299616552525263421529078882321),(2447,106115557081140),(2449,16711688304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132423386a71ced 0x1f140c8863d098e 0x44f1921f13d2 0x59c43e88e30d8a) (w 0x219c4218845031e 0x2c7448787ef053a 0x1d043b289030aba 0x59e311801106d2)) (q (w 0x21f431a8b870c61 0x443a090e106d6 0x7544c542918c46 0x487c22589d1135e) (w 0xa4476d89e3040a 0x21d41178167020a 0x1d9448288c9121e 0x14c03080110e82))) (q (q (w 0x3cc0b083690aba 0x220c4594053840a 0x194427b8d770bda 0x1eec806870d0ef6) (w 0x1b3c0f084150f6e 0x1d944818a4b163a 0x14c030c0110e82 0x8140b083690aba)) (q (w 0x2c8a029c20301e6 0x15042db87a50d72 0x27a44e889e5135e 0xf340fd8b6113c6) (w 0x5841b486490e82 0x14c3368667040a 0x59e08180f30022 0x27942db832b226d)))) (q (q (q (w 0x1f140b389d112e6 0x8140b089e313d2 0x44029866d0cce 0x16cc4ed405381e6) (w 0x2ca20b3c97113ae 0x14fa029c01100a6 0x1c648c4871500ca 0x204c08183cd03f6)) (q (w 0x240c58e890f0fde 0x443a086750eca 0x8445598a5480cb 0x88c4c5897303ab) (w 0x21d44f189d1243e 0x292c057890f00ca 0x19d43b28903163a 0x2ca41b480110e82))) (q (q (w 0x3cc0b080530022 0x41f43da4053840a 0x27b2079c6cf04d2 0x47c4f0405380a6) (w 0x786225811f9382 0x28d448787ef0389 0x297c0ac41c5920a 0x6ac6af41598022)) (q (w 0x274c12089d88407 0x26c401d89f08447 0x2704524898a8077 0x2744120cb29045f) (w 0x166c101898a84d3 0x2784148cc370916 0x8144e889e313ce 0x1c6c42942e182c2))))) (q (q (q (q (w 0x2794768800d0c7e 0x18844e889e11316 0x3c001855511f6 0xacc11a8827048e) (w 0xd3c1388ab7107e 0x23c45e481c51216 0x30942eb890f0fde 0x1a543498a4b0eea)) (q (w 0x1d9448186c51c7a 0x91e008866d0e82 0x278c123811f12e5 0x243c3f781c502b2) (w 0x242c47a89031496 0x443a0866d0eca 0x91e11789d0823f 0x9a64f4826913c5))) (q (q (w 0x38ca08fc011023e 0x243c5e4834f0d1a 0xee40f089031496 0x3fc08287750d8a) (w 0x8140298161023e 0x19b43b28905146a 0x9a400882e10e82 0x3fe0b082050022)) (q (w 0x4164df82d71359 0x35ea07fc42f01fd 0x19a208fc8230d42 0x209c44688630006) (w 0x19e4422883f1116 0xee43b280ad04a6 0x2bcc51a8903125a 0x28c45e485e50bd6)))) (q (q (q (w 0x3a94174898310b2 0x443a0834f083e 0x408c20640038eea 0x27bc4d9848b0506) (w 0x7864fd89d5138a 0x4434a86790759 0xee01d89f284a7 0x9a64f3848b07ed)) (q (w 0xee134803b1385 0x279c4f08603135d 0x1a5433c8e3d0d86 0x274436f80110076) (w 0x3fc0b080530006 0xd0459c4003840a 0x1504134c9c10077 0x2a5c4f186c313a2))) (q (q (w 0x107c7528bc9125a 0x26dc21389b08567 0x88c0f089c105ae 0x81400189e90566) (w 0x3fc0b080530022 0xee46de8c248007 0x240c2668a351496 0x19b473e8765120a)) (q (w 0x1dd400887410d8a 0x2a5c361826883c3 0x107c7528bc9125a 0xb5c4e042238a82) (w 0x27441118269935e 0xc0f089e913c6 0x5840298011040a 0x212001c42f01fe)))))) (q (q (q (q (q (w 0x3fe008866d0e82 0x28d42f285eb0081 0x105c4368da50447 0xf3c3a081f31db6) (w 0xace3ba80110206 0x8440a98ce50ad5 0x166c4c589af0ec2 0x846039897313c2)) (q (w 0x10bc15981030022 0x274402981610006 0xb860b089e3040a 0x3b6c48c822310d9) (w 0x88e1e780110e82 0x44111821113a1 0x2e943168d9a85cf 0x292c5798a3506da))) (q (q (w 0x21b426a89690bca 0x24640ed913910d6 0x1d0476d8261082e 0x7ec3ba8011079e) (w 0x15ac29b8dd284c3 0x2a640a98081001a 0x166c4c587610d1e 0x7ec5b089af13c2)) (q (w 0x98400883cf0e82 0x814217816105ce 0x2744029800305c2 0xe0b089e3040a) (w 0x279c33a806100c9 0x98430080110762 0x1d0408181fb16c2 0x88a030c3cf0022)))) (q (q (q (w 0x4403082110566 0x23d40ac40618c02 0x242c0e287ef1496 0x1a1c7cd890f1206) (w 0x27844c58a4913d2 0x18430080111382 0x122c20d40658206 0x7844f289e70207)) (q (w 0x9a44d786df04a6 0x444f080651ece 0x2a044f3406580c2 0x2794704826504da) (w 0x443a087f506e6 0x1ddc6f74159869e 0x1e4426a8d850832 0x443a088ed056a))) (q (q (w 0x234c29a41618eea 0x292c0ac8161078e 0x6545e487ef146a 0x243c482890305fa) (w 0x7943438f9b135e 0x25cc123898b13d2 0x1dd400889c113c2 0xc03280610c02)) (q (w 0x3f2a0acc20500a6 0x21e48748d8120a6 0x1f8411e86951ab6 0xee412c80ad13ca) (w 0x232451a8a4b0206 0x784482890313ce 0x26bc36f86871f36 0x18043ba874104d2))))) (q (q (q (q (w 0x4403089e100ca 0x27a43e88e66815b 0x28c42eb89031f36 0x8940568ea505d2) (w 0x18403289c112e6 0x39c4e440618022 0x562032c6750d02 0x14c001820500c2)) (q (w 0x440628011102e 0x1d041e780b68007 0x71410340538022 0x1fbc48280110e82) (w 0x161c0014061921e 0x1c441dc40038022 0xc4ab40ad9516 0x299c3c592908007))) (q (q (w 0x1d842b540b78126 0x122c10140e782a6 0x4d2081c5f5186e 0x216c5ca41358542) (w 0x2a0436182651a7e 0x157a0acc41f1b12 0x58634a8b7107ea 0x2d4281855908e1)) (q (w 0x365c86540b58eba 0x27c20e2cf171fc2 0x3f1459989d30cfe 0x3c520f2c0030022) (w 0x278c4fa8b510062 0x2543a884571102 0xc3af828303ca 0x3b9424b41e593ce)))) (q (q (q (w 0x80e0348b510286 0x24d428489e313ea 0xc3af803f11e6 0x27c20f2c1e513ce) (w 0xc67c8d010ea2 0x81600886790dbe 0x81e04a8f430559 0x23cc49a850913a6)) (q (w 0xc3af8283007e 0x15ac7ae82f88447 0x51c3b080952106 0x88c4fd89f31ebe) (w 0x79436f8685040a 0x278a0f2c0030022 0xc04a89e108b2 0x30dc0d58de0840b))) (q (q (w 0x8144fa89fd0916 0x3df20d5c003012a 0x9bc25142058686 0x2f243f78a3508f2) (w 0x175c512892d124a 0x224072813b10e6 0xd3c00187411352 0x33f2072c7750022)) (q (w 0x6ae4f380110356 0x88e0018a7d13c1 0x6ac11188dd0021 0x3e448be8460848f) (w 0x98682183410fa2 0x85c7ea89a902dd 0x392137c0030282 0x10441e7800300fa))))))) (q (q (q (q (q (q (w 0x7d43eb845c81cb 0x5744c5893b02da 0x143c07282050006 0xdc45c780fd04de) (w 0x1d041e784112562 0x441a780030eba 0x1d7428382611382 0x18ac1ee89af0006)) (q (w 0x88c4f189e90c4e 0x3960f282470356 0x34d20b6c1b113d9 0x99416e865b0d86) (w 0x6c61508ba108f2 0x3944f1816d13d1 0x48aa072c1ab0446 0x3944f3416da2aa))) (q (q (w 0x6ae04a837481cb 0xc67c919f13e2 0x79600886790dbe 0x62608581890375) (w 0x3b1c7a1863b054d 0x2742102c2850db2 0x1a140f289e114fa 0x279c001801101ca)) (q (w 0x79604a845881cb 0xc599856d135d 0x2ccc4d742238022 0x1438c42478006) (w 0x1fbc001815d03b6 0x2f242088479069e 0x443a08765121e 0x3ebc1de900e84df)))) (q (q (q (w 0xad64f682b381c2 0x4742489083098e 0x88c1238ef30846 0x243c5e488750eba) (w 0x39400887410eca 0x9845ef84608447 0x2ccc07a83410fa2 0x91e3c489c10006)) (q (w 0x9864de805d1355 0x88e11182470315 0x91e7bf882f2011 0x279c4f0822313d1) (w 0x213a16ec9e30447 0xc35f8b510112 0xe62173c22105c3 0x124c22d8e3b059e))) (q (q (w 0xa0c0a39043251a 0x10dc4d782cf8006 0x27844f382dd0dbe 0x394137897285d3) (w 0xa74430803285f3 0x5c43b580fd0bae 0x3bcc08e8003021e 0x410c4c5931b1276)) (q (w 0xba415082f90442 0x21d45e487ef1496 0x279c3b2890f1206 0xc16e80e50e82) (w 0x91a019c01113c2 0x43e00182cf0456 0xa7636f8247935e 0x107c2da83a91b35))))) (q (q (q (q (w 0x26443c8819f0d36 0x94c1ed9133075a 0x240c525890f0fde 0x241451a87750772) (w 0xd3c00887410eca 0xb3e00786dc833f 0x107c3b58535148a 0x25e44b385d71aa6)) (q (w 0xc821819f0f2a 0x243c5e486df021e 0x1dd40ca8905146a 0x443a087651206) (w 0x88436389c0832b 0x62c001829d032a 0xb744f0803301ca 0x1b7c6428e3c832b))) (q (q (w 0x17450786950022 0x65450189c90006 0x278416e80e50066 0xc0a0864e8067) (w 0xce01989e2832b 0x292c12384110361 0x240c43a8bc90fde 0x443a08765121e)) (q (w 0x11e20cfc6270eba 0x4044c58ab1083e 0xd3c1ed9133075a 0x1d9448787ef1792) (w 0xa0d8c0110e82 0x6c44b982478d8e 0xc4e0822b2086 0x62c36f810f135e)))) (q (q (q (w 0x1b7c01980e5033e 0x278c4f389e10446 0x3c4478a8cfc8067 0xc2c1a18d8d1276) (w 0x2244c588c700ea 0x2d4409f81430272 0x27a44d7828300d2 0x4400189e30e82)) (q (w 0x1a404f817c81cb 0x27a44d789c10506 0x5c2034c00301ca 0x85c07e862d101a) (w 0x262c3b28ed3171e 0x2b8c2b683cf2562 0x4400187410eea 0x85c4c5409f8822))) (q (q (w 0x331c56988a702be 0x1f144e880950a82 0x1d8c04f89ed071e 0x44019800313c6) (w 0x27040668cf2813f 0x1a44f489e5013e 0x44019800313c6 0x27e72186f480d3)) (q (w 0xab44c5921312e5 0x1d04141901714c6 0x39600180950022 0x3bcc098856110c1) (w 0x274407289af0822 0x240c5e48a4b071e 0x1d043b18765121e 0x396008803313c6)))))) (q (q (q (q (q (w 0x4467980950495 0x28a404f410f8006 0x262c4b98cf3012a 0x43c4d78ae304a6) (w 0x3941b48b051382 0x1a436f89e519fe 0x1a600880330006 0x14245488c490559)) (q (w 0xa0c01f88f32232 0xa072c6270ebe 0x43e01f85090406 0x1424087820701c9) (w 0x26bc1fb8283007e 0x262a01fc62b0006 0x88410b897302be 0x3f40b840e58006))) (q (q (w 0x2b8c9588b4d0a36 0x331c45387c513da 0x39420880951dca 0x15740088069007e) (w 0x33cc019800313c6 0x1022087c0110066 0x10444f68ae32562 0x44034803f01ca)) (q (w 0x278c24e810f0aba 0x41ba098c0030066 0x81209cca311496 0xa1436c848f21f2) (w 0x25cc11a8b852466 0x4e44258719156e 0x1d040b880fd244a 0x1a401f80e5069e)))) (q (q (q (w 0x25408789e90aba 0x44098800313c6 0xa145c241398066 0x1c6411a897300ea) (w 0xd3c00180fd168a 0x3bcc42c8af30822 0x43aa0cfc011023a 0x1b64775800d077a)) (q (w 0x25cc90f86c30dc6 0x2d342f4815f0f76 0x24b43b2819f150a 0x28c45e4886b1206) (w 0x1d3c09c811d1de6 0x10443a080950262 0x1574034803f01ca 0xc4f1810f13d2))) (q (q (w 0x4467980110066 0x2a404f410f8066 0x33cc04fc095019a 0x2c144e08ae31316) (w 0xfc087802906d2 0xc4f1855d00d2 0xa64f380110066 0xfbc1b8403f85be)) (q (w 0x574008874106de 0x28c400240698006 0x2d5c5b0886b0086 0xf3468d8e75084a) (w 0xc0ae87410402 0x162088011069e 0xa2021c21f048d 0x43e00886490366))))) (q (q (q (q (w 0x346c1de81bf12e5 0x169c4c589c1007a 0x2a346b281411e46 0x18042428db70aae) (w 0xac5778ded1a3e 0x10d453e80951bc2 0x43c50b80030916 0xae00886490052)) (q (w 0x270467f84230ec9 0x285c53e848b0056 0xa43a08003021e 0xeea015c0110c92) (w 0xaec73d84c50326 0xccc2298e051bd2 0xabc13f844f0682 0xc4514822700ea))) (q (q (w 0x37b421a8de102ee 0x122c2168aef1a3e 0x285c53e80951f52 0x1804001802b021e) (w 0xae00886490052 0xc6001821f05c1 0x28e0a0896b0145 0x43c50b8751135d)) (q (w 0x4432480290056 0x497441a402b8006 0x312c26a85e70bc6 0x1d044768be1200e) (w 0x43e20883cf0022 0x4262098ccf30021 0x28c45258b7f0c96 0x5c407e851b1096)))) (q (q (q (w 0x3c544f2846d169a 0x39481b866713d2 0x27041a78ae3021e 0xc9c01489e3135e) (w 0xc09880950eea 0x15a483941398022 0x42ec4f4815f94ca 0x5c407e871912e6)) (q (w 0x2f243f78ef3023a 0x1d043b2890f1206 0x3940018411069e 0x2704008832713c6) (w 0x3c5459e85328327 0x19b44f487c50a82 0xc9c4f180e50326 0x27b44f389af1382))) (q (q (w 0x254008802b0272 0xd92072c0030262 0x334571898b013e 0xa44f189af0456) (w 0x4c40018789064e 0xda2014c0e5086e 0x10dc014809f8afe 0x5ca014c01101ca)) (q (w 0x27a407e8ee516a2 0x199c3368c9913ca 0x76c20b81ed0bd2 0x405c4b9898b079a) (w 0x278c098809514c6 0x1d044f389c1064e 0xc014802b0022 0x4c601589e681cb)))))))) (q (q (q (q (q (q (q (w 0xf6c054816113c9 0x3344b9866d23da 0x33cc52e82d7012a 0xc9c4f1822b0b06) (w 0xa400887890262 0x10dc04f80e50006 0xa64f0801101ca 0x12fc0bf82c11089)) (q (w 0x1dd43a0841719e2 0x243c43a83cf0022 0x105c8038905146a 0x1d041e7879109aa) (w 0x28d400887751c26 0x296c82e40a9920a 0x36a411a863513ca 0xef424288cd054e))) (q (q (w 0x25cc4f4830b05c6 0xf437e812713da 0x175475585e103f2 0x2414464881f007e) (w 0xa842ae826f012a 0x345c23c87ef10ea 0x4745a48ba104ca 0x10444878bc91de6)) (q (w 0x1d043b289031496 0xa40018011142e 0x131c2648c44807f 0x262c55983bf12d6) (w 0x4d4001897300d2 0x127458e890b04e2 0x1574137834f142e 0x3bcc3f788750542)))) (q (q (q (w 0x345c4878bc908f2 0x1d944818a4b0822 0x279c00880290e82 0x26bc015803f13da) (w 0x57416289ae807f 0x2f2401f80e58006 0x241451a890f0fde 0x270400887410eca)) (q (w 0x25cc85d89e8807f 0x1f140c892368263 0x8844f6806913d2 0xc4f180d512e6) (w 0xfc01987ef1206 0x3bcc2ae826f069e 0x243c5e4841108f2 0x4401487410eca))) (q (q (w 0x4d609889e281ab 0x11c82c80d3126d 0xc0c2ff90570bae 0x26e4362917f20e6) (w 0x105c4b685cb2176 0x243c43a800303b6 0x1d043b289031496 0xc8c56140d38022)) (q (w 0x185c49b90cd0a26 0x17d473991d90162 0x34c4c28b1b042e 0x1d043b2890b11ea) (w 0x26cc2ae80330022 0xe82058c0030052 0x34e4d989b9219a 0x11c30b85130dd5))))) (q (q (q (q (w 0xc0c2ff90570bae 0x34c362917f20e6 0x105c4b685cb0442 0xcc487887503b6) (w 0x1d043b289031496 0xa44d980110aba 0x64419640478006 0x101c3cb90cd01a7)) (q (w 0x50410b85f50e2e 0x26cc0588047130a 0x240c00180d5137a 0x4401587410eca) (w 0xa42ae803f0066 0x48ec271898c807f 0x2542a084850972 0xfe01f89c0808f))) (q (q (w 0x243c3f78bc901c9 0x1d043b28905146a 0xfe01f89c10022 0x1e2c24285c5098d) (w 0x279452d89e90e9e 0xc04a89ed12e6 0x4433686670052 0xef44f380b1817a)) (q (w 0x131a01ec02b007a 0x27a4559896b0f16 0x262c4f6897313ca 0x199c33680bd012a) (w 0x1401e80110006 0x2bba06ac0290aba 0x5c4263810b15a2 0x285c04a896b225a)))) (q (q (q (w 0x25ec0a0820b1566 0xf406a8a0f1326 0x15740158003000a 0xf601f80110052) (w 0x5c206ac13513d9 0x396001912d0d06 0xfc019866d01a9 0xf4014855d0022)) (q (w 0x59c4ea40d58006 0x19cc33380d513be 0x157401e80330cda 0x356008803f0052) (w 0x2d8400c8e630b25 0x7b45d68273024e 0x3541e684f9115a 0xd3c001815d0e82))) (q (q (w 0xf401986730822 0x4401f80290aba 0x166c10b83e48033 0x278c2ae898b13d2) (w 0xcc336800313da 0x35600880290aba 0x2624069c7c501a5 0x3544ef8f5f13aa)) (q (w 0xf401986730032 0x157401580030022 0x27044d7803f0052 0x2a5c46580688033) (w 0xf3c139864b0a96 0x144f38411069e 0xac014855d03fe 0x24ea002c019007e)))))) (q (q (q (q (q (w 0x25cc4f281f5016e 0xc0ae89e9172e 0x19b433389e30052 0xa42ae80110066) (w 0x44019867313a2 0xcc201ec0290aba 0x3dec27c886b0c96 0xcc20883cf007a)) (q (w 0xa3a01ec0290aba 0x25cc4f4896b22aa 0xcc3368b0d1316 0xc014855d0022) (w 0x16bc268406993c6 0x262c4f48217051e 0xc0ae89e300d2 0xa42ae80330cda))) (q (q (w 0x19cc01e89d10022 0xa42ae80050066 0x26bc00c803f0022 0x9940be40059382) (w 0x107c2ea8b9513d2 0x1d043b2890f1792 0xc04a80290022 0x2a9c12389668033)) (q (w 0xa40018095085a 0x10b400c898a807b 0x279c0148003012a 0x440028a170056) (w 0x3ab40ce80b0807f 0x2e3c0f4811d077a 0x3f4579817702e6 0x8d45ca8a7b10b2)))) (q (q (q (w 0xd0415682af04ca 0x443a0866d13d2 0x107c0018095069e 0x10c00140698bc2) (w 0x1a44f340438052 0x46cc15640698056 0x1aac1a087c721fe 0x1a44cc91572582)) (q (w 0xa40158095085a 0xfc50b80030022 0x285a01fc0050022 0x292c5b18a33007a) (w 0x444828903146a 0xab41a0926480d3 0x2e8c2f08265149e 0x1d043b2834f083e))) (q (q (w 0x4401580690086 0xc04a842d1316 0x1401f8a170052 0x6c44f4403f8022) (w 0x263c02e80cd1332 0x25400c842d007a 0xa42ae80330006 0xf621b83688033)) (q (w 0x7ac1ed804312e5 0xe3423c85eb024e 0x28d43f7841f1fa6 0x243c5e4834f120a) (w 0x443ba87410eca 0x84076811a80d3 0x5042fa8a612096 0x259c4bb8b1b0d82))))) (q (q (q (q (w 0xc53580290056 0x3f426540438086 0xa400880432266 0xf4034800314d6) (w 0x1d9448787ef0032 0x278a00cc0110e82 0x19b44f48003019a 0x44014855d0066)) (q (w 0x6433989d0807b 0xa42ae80110066 0x1401f8019007a 0x28e44b94005935e) (w 0x28c29c83368033 0xac4c5803d8ec2 0xfe01480050006 0x1d044f3870f13d1))) (q (q (w 0x140a380110056 0x6401f80030052 0xef4070897c8033 0x15ac4628cf10646) (w 0x25dc4b7898121f6 0x51c3b080110e82 0x6404a900903d2 0xc0148005099e)) (q (w 0x10e0ed8010807f 0x11e4e290c5008d 0x11dc132865715d5 0x2b8461d928d080e) (w 0x2540b98ca7001a 0xcc3628761028e 0xc00284cf0032 0x12e2034c0290aba)))) (q (q (q (w 0x25403480b19e52 0x1d844e290831eba 0x51c26780191396 0x1a600280290006) (w 0x175c34780b10019 0x420c0238f5d00d2 0xfc02189cf138a 0x2540b98ca70056)) (q (w 0x133c00c8761028e 0xfe0148003000a 0x2704008874119e1 0x40240f4803f1662) (w 0xc00284cf012a 0x1fbc3c2403f8052 0x1d94203890f073a 0x2c3453683cd1896))) (q (q (w 0x3f42678019007e 0x254804817303d2 0x51c3b080110e82 0x660148003000a) (w 0x5cc5c282811101 0x51c3b0802b070a 0x640148003000a 0x11e0218972807f)) (q (w 0x1d84015927d1351 0xa40018005028e 0xfc02389c080d3 0x3f44268c4a807f) (w 0x1d04804817303d2 0xc00281470ec2 0x278a058c0110052 0x2c205bc019017a))))))) (q (q (q (q (q (q (w 0x2c341e6876515ba 0x2dc034900914da 0x140a380110e82 0x6405e80290006) (w 0xb9c4ea4019807e 0x133c05e80330ce6 0xa42ae80030022 0x4a5201fc019000a)) (q (w 0x3084058c499168e 0x1e2c24283430a8a 0x8cc68d926324d2 0xac00881c312e6) (w 0x2544409009007e 0x1d840018147017a 0x2de00280190052 0xd0c2a280dd0161))) (q (q (w 0xf4610823322ae 0xfc008802b090a 0x51c04a88812012 0x6401487610006) (w 0x11a4126403d800a 0x4b046808b9f0146 0x220413d80b7007a 0xac00880bd012a)) (q (w 0xc00281470ec2 0xf64f180190052 0x3437d86130d1d 0x11a401784e31a02) (w 0x2bbc25c827b166e 0x3d74804888102e6 0xac04a856b122e 0x1d8400181472106)))) (q (q (q (w 0x27440088029000a 0xf430080330ce6 0x64014855d0022 0xe742288faa8033) (w 0xabc13d80ef119e 0x40243b0834106be 0xce0a3809502e6 0xf60a38fb501b5)) (q (w 0x333c3988b2d0f4d 0x1a4c2d7803d04f6 0x23bc4f686e50c16 0x1be452685271172) (w 0x25cc4f3893b190a 0x2dbc0f790090bc2 0x329c01989e9085a 0x1d840a3809502e6))) (q (q (w 0xac01480050062 0x10b44c580190006 0x640148003012a 0xca018c011142e) (w 0xc44f140339246 0x402404a80688063 0x1401480030456 0xc6018803d8032)) (q (w 0xfe31487550e71 0x9ec4678333168d 0x25401988811a02 0x51c3b080110056) (w 0x640148003000a 0x285c51640058062 0xac0088005041e 0x25ea002c03d0062))))) (q (q (q (q (w 0x144b6896f1f9a 0x26bc07189c08033 0x5d4015c21d0053 0x2702018c0050006) (w 0x64019c9af1cea 0x243c5e488750062 0xf600887410eca 0x3ca425981d30051)) (q (w 0x140b980310236 0x2a342ab848b1f52 0x243c43a803d0006 0xc600887410eca) (w 0x14001802b17ed 0x25ca015c90f10ea 0x243c43a802b0066 0xc409d8145001a))) (q (q (w 0x443a087650006 0x243c43a80288057 0x4400287410eca 0x278c001802b0122) (w 0x24ea015c9e3017a 0x14018c4172142 0x11c4c540339316 0x51c01986a5007b)) (q (w 0x1d9448788750006 0xce01580110e82 0x1a6002843f1701 0x169403f8501096d) (w 0x444568800d0ae6 0xcc01e80030216 0xac00181470ec2 0x44b478481488067)))) (q (q (q (w 0x25ca01ec1470416 0x14008893b20f6 0x51c749803d1092 0x36a43d440b18006) (w 0x1cdc11689ed07da 0x23a426e80530e42 0x2b4401a807f1b42 0x51c0858111170a)) (q (w 0xc3b080a312d6 0x2de00280fd216a 0x426c4f4844d13c9 0xc4f3897318be) (w 0x292c58e890f0fde 0x143a087651206 0x15dc2eb84770022 0xc0a387611c5e))) (q (q (w 0x27a408b89e4819b 0x2d8c400909b13da 0x28d448787ef12e6 0x143a08765120a) (w 0x3406ac02f0022 0x329c066873301e2 0x28c05880fd016e 0xac3b080030066)) (q (w 0x292c48787ef10ea 0x443a087651206 0xc7c5cc86628067 0x1a44ca90031322) (w 0x1432185a50f3e 0x1ccc24581470ec2 0x46a034c00304ee 0x2c407e80b701aa)))))) (q (q (q (q (q (w 0x3ea413b873300d2 0x21d4001802b0066 0x292c48787ef1072 0x443a087651206) (w 0x49ba015c0bd1382 0x278a019c005061a 0xa1c219402b8056 0x1ea41cf839d0f06)) (q (w 0xcc47b40698e62 0x1485a80110e82 0x2de18e8f108163 0xc77987df130a) (w 0x3400880050e82 0x47409d81411792 0x1d940b88e49121e 0x8840cd80110e82))) (q (q (w 0x2502066c0030056 0x1a9c45a83c9016e 0x974320902111c6 0x2ac27580f318be) (w 0xef41e781c113ce 0x241446480030442 0x42d44818a4b163a 0x1d043b2890f0fde)) (q (w 0x17242648011000a 0x19544c940ab8bae 0x2c9c08c841704ca 0x12b405583710e2a) (w 0x175c61d8fa908ee 0x1fc8968ce5001a 0x15743b0856b0d4a 0x884066814702de)))) (q (q (q (w 0x243c3f780030056 0x1d944818a4b163a 0x131a055c0110e82 0xc11092df0a42) (w 0x13ac3908daa816f 0x131c2bb82b70572 0x3b8c2d4804f0332 0x6ec05b809b0016)) (q (w 0x27b42e58e8d0382 0x420c00283bd079e 0x2e001822102de 0x71c7b484770091) (w 0x1ee414a85d70392 0x262c20b8cf10882 0xdb41b880b10e22 0x5bc02f80ab0016))) (q (q (w 0x243c3f788750442 0x1d043b289031496 0xc0a38011000a 0x12601580cd0ec2) (w 0xc7465b90bb1291 0xc1e7836b054a 0x113401f40ab800a 0x1d8c00187d30f0e)) (q (w 0x251201fc0050022 0x317c45f899503ea 0xfc85d89e7196e 0x15640c384770156) (w 0x175c61d8fa906c2 0x33942e4800d0c3e 0x1a9403f912d1eba 0x5bc02f90830ad6))))) (q (q (q (q (w 0x2c7448788390442 0x1d043b289031496 0xc0a38011000a 0xfe01580cd0ec2) (w 0x172c49d913113d1 0x3ee4054905f13da 0x2c4c58033082e 0x21d41108049007e)) (q (w 0x143a08765121e 0x1d8400181470022 0x27b2005c02b019a 0xef41e78e8d0b96) (w 0x1f4a01fc0030442 0x186430b84c70a7a 0x2c6c00887631826 0x41da024c5f50006))) (q (q (w 0x2dac6078949080e 0x1d0402485af0b92 0x420c1108011000a 0xc58d81470ec2) (w 0x3a343cc833c8153 0x2a42e5806f0b3e 0x1a3c0068335007e 0x2c6c2fa803d009e)) (q (w 0x241443a8a350016 0x1d043b18765121e 0x3340a3816f0022 0x2e001802b0442) (w 0x26f44cc8b131291 0xf600280110e82 0x243c3c98f11126d 0x4400287410eca)))) (q (q (q (w 0x32dc152823b1316 0x131c01e8c8f0f8a 0x17c03b8fd10bde 0x514771822102ea) (w 0x14c05883bd1072 0x21d485a800d006a 0x243c3f789031496 0x4400287410eca)) (q (w 0x3f4001810b0222 0x884317802b0016 0xc00581110056 0x6bc7d08048807b) (w 0x131c0f185c91152 0x125402a8ec90dc2 0x2c6c2fa81851da2 0x347718145007a))) (q (q (w 0x884005810b0222 0x11c005c0030056 0x140748010807b 0xf601e898a807f) (w 0x410c00c826f135d 0xac01e800b0aba 0x1d944878bc90006 0x27b200cc0110e82)) (q (w 0x420c02485af16d6 0x2c47280190ec2 0xac01e82170282 0x1d944828a350006) (w 0x31a023c0110e82 0xd2c7ac931122ea 0x16a450f8a2b1a26 0x1a3c10b800502de))))))))) (q (q (q (q (q (q (q (w 0x1cdc0a087612106 0x12600185f51c5e 0x79c6c9850b1161 0x14e3478d131eb2) (w 0x3f8c0da80c122c5 0x46c0108053059a 0x420c39b8049194e 0x643b0868f1c5e)) (q (w 0x50458d800b008e 0xf42fa8003042e 0x4a22005c9c10056 0x49c323877d078a) (w 0x107c135838d159a 0x243c5e48905069e 0x4400287410eca 0x1fc02687a08033))) (q (q (w 0x140018011009e 0x16943ae89e68057 0x12342b984b70a02 0x51400280110cea) (w 0x169201ec02b0006 0x23ac3ae849507ba 0x1401e8ce118fe 0xf600181450022)) (q (w 0x5cc65382210416 0xc0a2802b02ea 0x12d423689e4808f 0x1a044f3848b0093) (w 0x2c00280110cea 0x14005868b107a 0x3ea44f3404f8022 0x19d4001808b001a)))) (q (q (q (w 0x20f4029c0050022 0x15600280110d16 0x26b41aa834713bd 0x22c3e4406f91d6) (w 0x13c3e4883c80ef 0x19d4345805513ce 0x2c0028011008e 0x17ec3e4404f8006)) (q (w 0x22e33a89e680ab 0x3382054c0050022 0x13c054805500de 0x19d4343868b0006) (w 0x2c0028011008e 0x12dc28085a4808f 0x14c054848b1bb2 0xac761403d807a))) (q (q (w 0x3d142268a0a8057 0x15ac0158055009f 0x1400886750d0e 0x14e00181470ec2) (w 0x19d4343804f0005 0x3a7a027c0050022 0x28c015804f00ee 0x51c3b08053007a)) (q (w 0x1a2c4e8402b8006 0x14008802b007b 0x26aa015c0470016 0xc4c3864302b2) (w 0x19d44e48681138e 0x1a1c4e58065138a 0x14005868b137e 0x3a0a023c02b0022))))) (q (q (q (q (w 0x5040518a8d0e42 0x2724313875d008e 0xac4df89cb138e 0x1a2c34386810cea) (w 0x1400180110016 0x1a4c169863e8017 0xef46dd81bd004e 0x23c40c188f7025a)) (q (w 0x440028741151e 0x240c525890f0fde 0x26741fc9198804f 0x87c78480fd004e) (w 0xd44878bc90016 0x2c7452580f31bce 0x143a087651206 0x12340a285730bae))) (q (q (w 0xa013c0110006 0x28cc8c0402b814a 0x1bf4611869f156e 0x3f40138993136e) (w 0xac0cd821f1e12 0x1fbc5e4800b086e 0x240c5258f2d121e 0x3c8c00287410eca)) (q (w 0x169c2d287270e36 0x1fc25b85010bfa 0x12340a285730022 0x34744c740278006) (w 0xae00289fb1366 0x15cc2eb8f17135d 0x240c001848d028a 0x4400287410eca)))) (q (q (q (w 0xac01389e713d2 0x1d043b2890f1792 0x1c6f040278022 0x9c001848d00fe) (w 0x38fc20f898a804f 0x1d944878bc9006b 0x26bc00880050e82 0x243c5e481c4808f)) (q (w 0x1d043b28903163a 0x13e3628011000a 0x5bc15f805f1fe1 0x345c7810b07be) (w 0x49c10f912d0c8e 0x28fc4bd8479023a 0x28cc00c841f0d3e 0x264c4db85e10dfa))) (q (q (w 0x10dc0158027008e 0x1fbc5e480030016 0x1d944818a4b121e 0x9e00880050e82) (w 0x14344d28d8908e9 0x5146fd85a51e5a 0xae245875d000e 0x264432f823d1b31)) (q (w 0x29145f6841f04ca 0x1694231846d023a 0x143a084c1096a 0x2414464890f1792) (w 0x3ea4006848b0eba 0xc008802b00ee 0x9942018a8c808f 0x28fc5ca86c3023a)))))) (q (q (q (q (q (w 0x1d742f0841f1a7e 0x240c525898b0916 0x1d043b2890f1792 0x175c59040538022) (w 0x65411e841f1bb2 0x1e7c02989f9131e 0x243c5e4804713d2 0x240c52589051192)) (q (w 0x4400287410eca 0x9e01389af0006 0x175c55a86b10f29 0x28d407a92c30fa2) (w 0x443a08765120a 0xc00580270456 0x2b44392816c808f 0x15cc89685790ad6))) (q (q (w 0x29142eb811d19ca 0x6420f8a2712f6 0x240c525804f1326 0x1dd402389e90456) (w 0x1d944878bc9133a 0x17400280110e82 0x14e0058003004e 0x14c4c281e1136d)) (q (w 0x26743ba804713d2 0x1d043b2890f1792 0x9c02e80050022 0xa029c00b0006) (w 0x19661b8f5d0cba 0x2a342eb873319a9 0x2914132811d1bb2 0x1be245875d172a)))) (q (q (q (w 0x107c4c88fff1331 0x1e7c179846300de 0x243c5e4806513d2 0x240c52589051192) (w 0x4400287410eca 0x3d74005800300ba 0x1960138053186e 0xbcc4da8ba92491)) (q (w 0x9843ba80470f3e 0xc005843700ca 0x1d043b289051192 0x30dc7ae8011000a) (w 0x25ca013c02700a6 0x28d44f689e316c6 0x1be44f34047920a 0x170424e804700a2))) (q (q (w 0x9c00181470016 0x443a087651206 0xc11588aa808f 0x9c02380518016) (w 0xc01380510c0a 0x44002808b004f 0x3403b8048808f 0x11c7d4848b0056)) (q (w 0x1401386810006 0x237c02a40478022 0x15042f984e7238e 0x11c11592c30fa2) (w 0xc013868713d2 0x9e0058011000a 0x15cc1fd84ad0859 0x1c6c39385f9239e))))) (q (q (q (q (w 0x1422680a3098e 0x25ac00582150282 0x2792023c003004e 0x243c3f780050fea) (w 0x1b040054049869e 0x12407e8003004e 0x11c00887410eca 0x13c4f34049935e)) (q (w 0x12602489af13d2 0x122c7d48a2b15dd 0x9c027c75d0146 0x3d12024c0490006) (w 0x1434389e9008e 0xc013804f0022 0x1245b780fa808f 0x50410a896b008e))) (q (q (w 0x9e0058003004e 0x1264f18047817a 0x243c5e4803513cd 0x4400287410eca) (w 0x1c5c2fa89e2806b 0x140138e3f080e 0x8540a0890f1792 0x11c4f3800b0006)) (q (w 0x443a08765006a 0x12441834035935e 0x278c02e89ec809f 0x146023800b0006) (w 0x27a400c80f512e5 0x278c4c5800b0006 0xb3c1874053808e 0x179412c8a450ed6)))) (q (q (q (w 0x6420f85d70bd6 0x9c4e8898b0c22 0x241451a890f1792 0x242c47a89031496) (w 0xd400287410eca 0x4402380510f12 0x278a00cc0530006 0x11c00c80032086)) (q (w 0x3e8c3b54019806a 0x6600c89ae806b 0x10ac50e83610b55 0x29c06f4047842a) (w 0x124419c8c21098e 0x30ec4188311251a 0x3dfc04d800d1fc6 0x8ac8418c6902ea))) (q (q (w 0x2c01380050092 0xc00c81470ec2 0xc00c8147008e 0x14013803d0016) (w 0xaf4478400b8022 0x44001815d0e82 0x40408385668033 0x240c3a09133159a)) (q (w 0xd3c0088d470fde 0x9e4878bc9000a 0xf6008800b1435 0x33ca023c00b13c1) (w 0xbbc1e680470262 0xc4f683690822 0x143a08765121e 0x4401e8601135e))))))) (q (q (q (q (q (q (w 0x131c18c8a8e8093 0x4b2c9618e190bae 0x440018cf300a3 0x1444e840538fa2) (w 0x2792028c7d10006 0x27a44818a4b00a6 0x243c5e48c1f1316 0xc58287410eca)) (q (w 0x26bc023810f1382 0x4401e86010092 0x150470c886880a7 0x446798055a596) (w 0x274202ec7d10006 0x1563e8800300aa 0x14c1eb805d12e5 0x27a44c58b051382))) (q (q (w 0x1240238c1f021e 0x2f24001803d0c02 0x143a08765121e 0x25ca024c011135e) (w 0xbbc25283cd01ca 0x3bcc20889d1023a 0x143a083690b06 0x307c4c582170c02)) (q (w 0x14e00180111792 0x4a42a88fe110c9 0x1d0411d8f6d00bb 0x20fc1a78011000a) (w 0x2d347498cc480cb 0x20e4001800f215e 0x307c024898b0dbe 0x1d944878bc9008e)))) (q (q (q (w 0x444d780050e82 0x174084400f81fa 0x5740328ab7001e 0x200c3ba89050006) (w 0x14c57a8019107e 0xf434f80470fde 0x1d944878bc9135e 0x17600880050e82)) (q (w 0x98c874800f0ff1 0x20fc43d805d047a 0x241451a88c90032 0x1fbc57a8bc90d3e) (w 0x26bc02480530eea 0x143a08765121e 0x446798583007a 0x12a4013400f808e))) (q (q (w 0x12401e804700a6 0x1d043b2890f135e 0x3e0078011000a 0x42c8bf8ad513cd) (w 0x4764048816f0bae 0x662e580030442 0x1a4c2898f2f212d 0x292c3628c5d1df6)) (q (w 0x1d9448588f51206 0x1418f80110e82 0x9e2e580030442 0x2b545568e1f098d) (w 0xc1108ee9027e 0xb6435440498b96 0x3bec1de851f019e 0x1b1462e802720ae))))) (q (q (q (q (w 0x3c02489e7015e 0x2c74487883910ea 0x242c47a89031496 0x180400887410eca) (w 0x1d3c3158005063e 0x4400588dd0196 0x4400588dc804f 0x17c426484c68093)) (q (w 0xc24e91d906ce 0x1d043b2890b11ea 0x14e49d86010022 0x11a02ec2ab008d) (w 0x360a032c0110afe 0x1840d1925b1b16 0xeb45f082c70b7a 0x240c525890f10ea))) (q (q (w 0x4400287410eca 0x102c2d1406187b6 0xeb45f082c71be6 0x40041ed89031496) (w 0x1d043b2890f10ea 0x1be002831f0022 0x24ec858809100ad 0x4d42a0803f0086)) (q (w 0x1f14300800313a2 0x11c4f6858313d2 0x262a02bc03d0022 0x27b43a080271e22) (w 0x1402b831f0022 0x3c140644027807a 0x644f3814316a2 0x150c04881d72362)))) (q (q (q (w 0x884013893b0142 0x240c525800f12e6 0x274402b87410eca 0xf4008804713da) (w 0x225c02940198006 0x3f48b190b51086 0x102c09f8e932422 0xcc82f898b080e)) (q (w 0xfc1e680431276 0x3c00189d10032 0x1d9448787ef10ea 0xc7c00889ed0e82) (w 0x18ac01e800500ae 0x6600880470b06 0x3f41c987110fe9 0x4fc1b2816f04f2))) (q (q (w 0x1fbc00783870006 0x1d944818a4b121e 0x180436f80050e82 0xa22013c01113ca) (w 0x292c48288c90bd2 0x15c3a087651206 0x11c00c89e5047a 0x9a019c0050022)) (q (w 0xc244e88d6b0796 0x2414464890b11ea 0x3fc401c805f0f9a 0x27945eb831f047a) (w 0x1d9448788390032 0x85c00280570e82 0xf400880331316 0x11c3b1838f0006)))))) (q (q (q (q (q (w 0x16c452040198022 0x27442a08ee9258a 0x1e442d78e130d26 0x241451a83cf0eea) (w 0x6466d898b042e 0x1d043b289031496 0x25cc0018047000a 0x1842c1803d0022)) (q (w 0x11c4f480190c56 0x160c23340278022 0x6a4421801b10fa 0x8f412288c30876) (w 0x21d416388c90fde 0x13544818a4b121e 0x1dd470983cf0f22 0x11c3b28905146a))) (q (q (w 0x6400880050e82 0xe8c0318f0e8037 0x23ec2a8834d0fc6 0x1d7c41f854f10ca) (w 0x101c20580410412 0x37cc576882113ce 0x3fc05690011a46 0x9c18f806f221e)) (q (w 0xf4300801b13ca 0x336c163898b027e 0x57400c8775079e 0x20e443a800f0006) (w 0x241451a890f0fde 0x1d043b289031496 0x660088047000a 0x64005818b1435)))) (q (q (q (w 0xb5c50d401b8022 0x2c00c89c100ba 0x2a3a013c00f0022 0x292c2f48d4b03e2) (w 0x16d41d680271206 0x28d43ba83db0f22 0x1d040238765120a 0x3ea013c01b0022)) (q (w 0x262c09f8ee921ae 0xf6c3c885af004e 0x274478d814f12e6 0x1d043b28905146a) (w 0x6c3ba800f1382 0xc0328b0513c6 0x11c2c180110032 0xb24851400f8022))) (q (q (w 0x278c4f48ee51126 0xc4f689e700ca 0x4400786750d0e 0x14e42d84019800a) (w 0x28d430a401b8d5a 0x2ad449289730b5e 0x1f444c5805100aa 0x27a44e08ae30456)) (q (w 0x26bc3ba834713c2 0xc00c806513c6 0x1a1c345800b0e82 0x44002800f0cea) (w 0x14007868113ca 0x1ea2005c0490022 0xb441b087810ab6 0x11b412e8d8d098e))))) (q (q (q (w 0x296c49088931cf2 0x1d3c340868713d2 0x4a943af89ed155a 0x279c024800b0c4e) (w 0x3c00880050cea 0x3cdc00d84c68033 0x1d7c73c8b8522aa 0x27a4772800d16a2)) (q (w 0x2c31392a50d0e 0x1944f189e70092 0x1400886750006 0xb4c979401b801e) (w 0x456c51a825d0f22 0x131c43686ad08d2 0x1d0449d8e1f20ea 0x1d7c73c85410eea))) (q (q (w 0x27a4772800d16a2 0x279c0248627254a 0x20b44c582170cea 0x27041e7801b12e6) (w 0x1a2c343800b05ae 0x11c00c8005001e 0xc03289e30022 0x25cc416898b21ae)) (q (w 0x27a47728b510036 0xb5c4e083cf008e 0xc00c806513c6 0x1400786870d16) (w 0x279400580490022 0x44002800f0d02 0x7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(4,12953264180),(10,36574286156379930770087941),(18,2040039),(20,11806780998367790768169),(21,69823731192474288126107783),(22,4612194981816908308559),(24,1441231049958170655),(26,69823768085965187411288196),(29,8892402623948336406568),(34,13208337187768711176199),(37,104465886683271),(39,1040449725315408025),(44,9445872508951536042148),(45,8486398590298805567528),(51,402911603879095863382613444073036984762372),(52,344406634034352428675581653027189691695239),(53,1157562009605824537),(57,563016478237319193),(58,91270472073256),(60,100609676443681),(62,84121834545192),(64,110510717607976),(65,16644751385),(66,933444572833193273475675643969),(68,84121834528808),(70,110510113595432),(71,1085457680418611240),(73,110510650499112),(74,110511187370024),(75,139103321989175),(79,68177841807424),(81,9076766470348660269209),(89,13577312605488242204717),(90,8855477612803689996489),(92,370272078236985594391291418254612587675654),(95,66497856775239681491230772),(97,77380144826435018595885209),(98,15033376793),(104,4612181450124687802416),(105,9335137992516717240473),(108,9335137999664482885833),(112,1139543211977056444),(115,8302003219252859297951),(123,127008962437172),(124,116010960257179),(129,1040455223410761887),(130,68009456595949507293216822),(134,84122639949876),(137,14362935393),(138,84122639835188),(143,7708197100479039342841568797958221),(145,8486322025807276703784),(146,9335079445721493610551),(155,5903647235698736742416),(158,14362288201),(168,8191322743262508384308),(171,933473892936733721878029738015),(173,16643792983),(175,8376934782860665148532636728672279),(177,108505150886873399094878217),(178,1013394038529761332),(180,15369691256),(181,279805884676485110276748025887),(188,990912328974688415),(192,13208377720165559361615),(196,66499000599473590805667987),(197,15100510272),(198,20771641863224013919619664273029185565),(199,59485184133954048623229250940814327848),(200,1153060607929049303),(208,309519165702383328294594666525),(211,135800693096500),(213,8523409190180961329192),(214,1031430429486719028),(219,14020088513049668362285),(220,9002812832824961802301),(229,16711606296),(230,16711606396),(231,4612077867333123833887),(232,77380550627781392637436057),(234,76472860116368593610072221),(236,16710631448),(238,42041399413999077003695193706546102324),(239,14094325904834191605825),(242,72846304040971588737376296),(248,4612194986215491715130),(251,16711950460),(262,8377167535839255460094429711097919),(264,4564039850500814930626944503611417),(268,113945095885355379990126633),(279,8892344071655151632414),(280,1040449723704688772),(283,297134626821326288816120889368),(287,1040432129505288244),(288,72846082571904626924437529),(289,136349643374689),(292,95118829191208),(295,90718635196456),(296,125905154768936),(298,1098981673440272436),(299,125905692565556),(301,125905155432500),(303,1026915284114505769),(308,8301579830301693575222),(314,8892371093252916764838),(317,100617059360808),(318,96218475716648),(319,127005338427432),(320,100616522227752),(321,127005875298344),(322,127004801294376),(325,4464607518425933602857),(326,819750800901324841),(328,8523409190180960780318),(329,1013429776416293060),(331,34155954888307702126534694),(333,8523413693779380682884),(339,792724804889280552),(340,96768164659240),(343,96768030212136),(344,8855477600157494141094),(345,96723400707162850021875767),(346,96722957913236486402613303),(353,107598678058756988312461357),(357,12819341489),(363,8301904128510815764552),(365,10201538657),(370,33854018585804027250221100),(373,933444572685569779638280314902),(374,11806425149669824995345),(376,8377167537955761254773703444332647),(377,8523364150336397279385),(379,824256050333138984),(385,15237519568823499866150),(386,9076766458802043297844),(392,968380035039068307),(395,12952993904),(400,33854018585813373099032620),(404,106114751782952),(405,132503030849576),(406,9445746395516645925017),(407,63473111530030778348448003184524640300),(413,1842040971433844782),(415,905329638980591656),(416,132504104607784),(417,132503030603816),(418,16710549528),(420,136349643186200),(428,12282388532),(429,74357940935341591244529716),(430,8301940144115842875444),(433,8523364136589279526952),(436,8322285632),(442,1040455223410761864),(443,36876406948852789460729918),(444,626468994951359375908891959348),(445,103365100077108),(446,1098981675118133300),(447,1098981675118002228),(448,5192923329040936266926642786893864),(449,9002857882567748780084),(452,8412683682041486696580),(458,57733181580107307199561768),(459,7221164290312465483973489165377604),(460,104465886920854),(466,136352864862328),(467,1396149423549374486),(474,105563586273341),(475,12281905176),(480,1819489987679600669),(492,8523409190180961263656),(494,1085494519158989007),(496,37478951172067865758367772),(497,37480722248666069948809260),(499,9445746393866438967453),(500,8892362054164602585128),(501,139100906020916),(504,106115556941876),(505,1116976276981866520),(510,1139511322648936488),(511,139100905775156),(512,277332120254983152427275223071),(513,9076870067984168173734),(514,15033098265),(526,8523395679382683246727),(528,2535600817008984066435828962476063),(536,7932924208294994952351),(542,500937686014194698329746387982416809009185),(546,8412616101108034379800),(554,905320293266038824),(555,905314795573682216),(562,3969690554303389798429058855267370635759140910),(567,4612194981816908103740),(568,9076811512392852299977),(569,13423386765),(573,1031427681042202664),(577,446504633550722663928413208842008329781254),(578,8892299031260832145448),(585,1013394038865403944),(591,1135044011402985664),(594,905311496703254663),(597,596759038729724023150615117876),(600,132503634845736),(605,37178527705277053681459238),(606,16175079544),(609,4058752127206559244326),(620,37783396443433098956496925),(621,1153045214564819104),(624,1026942225035632838),(626,4464607518975018131481),(628,905311496300437556),(631,16711950400),(633,13577312602189103489072),(639,1035942826683719814),(643,9076883578784056729640),(648,72846562295392469364818062),(652,2515298598248603967193475201966124),(656,66498484090637877402304657),(662,7748152836864412503717249489895463),(665,936859236700463144),(678,1153045206041075745),(690,13134644792563942072388),(693,9076811512392449597590),(696,138548934877277),(697,122060220711062),(701,36876296250373396387782697),(709,72846082571934868997980200),(714,1022632168259496368033604354070),(717,123710024106014),(720,8892362091551488745512),(722,74357203016031898994720918),(724,8191322730618124664967),(726,1013396238089912372),(731,9335137992516717584560),(732,76472970819354333479043273),(735,689131016531509288),(743,123160135065756),(744,138553499295900),(765,1040455223410761861),(775,4361089480952886546018234444152864),(776,1720513608335736926),(786,33854018585804027250196524),(793,107598714970261185723138084),(795,2398324455052759318560),(800,129757741613220),(816,14020088513051010891868),(827,532374971318814406173913153682),(839,122060220588179),(840,9445746393866841956512),(855,8449478081103512387636),(857,14362091545),(861,34155954726160521744400392),(862,8227810873355314585631),(872,309521583959927514208957612092),(875,8486502191232848289833),(876,1071983718397173800),(884,10201538647),(887,1121499673254854708),(891,636374933560044045776299556904),(894,210013230948383),(911,124807187431476),(934,16712114228),(937,16443547700),(939,4612194981816908365884),(947,1121530463808921815),(949,1040453574142926980),(951,2097401),(959,75566940623003356736667826),(971,124829523650764230888316990),(975,8855477612803018793113),(978,1013428127551529143),(981,16712122420),(982,13909408048058460839965),(990,57127685373382296546582590),(996,8523364146484884848772),(1004,1098968479300739124),(1005,216055242866692),(1011,74357940782199408342237236),(1012,86321663098932),(1014,7932816108158431928453),(1021,3318031),(1022,97019248719316160239206408),(1023,3547409),(1026,212942311368808125136680042500),(1027,933471773848556985929699876905),(1029,3350807),(1031,13422764057),(1032,37783101291024319842082841),(1035,13423018105),(1037,1396198901975277618),(1038,74770079350823),(1042,846760851511083048),(1046,4612077867333123825693),(1052,3547433),(1053,1878034033922203674),(1056,216060075294796),(1057,222105241501740),(1059,911220587149068666456068571181),(1064,743181909715222674),(1065,1108007568553533587),(1069,3137847),(1071,8486322019207656554536),(1072,1720437186371264559),(1082,3547457),(1083,13909394532861196697679),(1088,9076622334266440745000),(1092,3514697),(1093,224307217989731),(1097,1139543212379906212),(1101,3318105),(1102,1153060604707446836),(1105,1031424930250530868),(1111,8892371100951109099721),(1117,1031424929914322984),(1120,1098981675117879348),(1122,36574286156377731746758687),(1124,3416421),(1130,3449191),(1134,14362935417),(1135,8892371098750474723463),(1140,138003139313814),(1142,4612231017761222754364),(1146,3481969),(1149,15237560107816880586802),(1150,20771134706411903997629874393642631184),(1151,8892362091551219843205),(1152,77380587570808036982833302),(1155,15301845109),(1156,66497856775238581174181940),(1160,11437373174605322534943),(1161,1107989974219931700),(1173,1071983719807115465),(1183,6862981519123384008744),(1191,48362825751357528080531601),(1227,76473450493252543580921908),(1229,1062975419294580776),(1231,77380144799409572540940448),(1232,8744797147811005726921),(1233,9445872508950931685428),(1235,689131016531525672),(1275,136354475982934),(1291,13422764129),(1292,57730672521139116545900576),(1293,15034138745),(1296,74357940782199408543555636),(1297,968374534258720808),(1298,210015110283326),(1303,59546533312454463620956212),(1304,3383607),(1306,3416445),(1310,1697917537020731414),(1311,14094708639879320035350),(1312,1013432525530955935),(1317,3383679),(1320,87421443301508),(1322,68010194902618253036880031),(1325,130300450308196),(1335,9445818456959444811977),(1336,4501428928088258117663),(1337,1085463728470687784),(1338,8301940143016330559528),(1339,111225640025578959729721392),(1340,5866753748655930482821),(1342,8523427204579470811176),(1348,76171182113334440017428520),(1355,210015110414398),(1357,1720442134173589559),(1358,1720443783441031223),(1359,1098981675722113076),(1362,4501500985682430394400),(1365,1085494515534463016),(1366,1139537714687353033),(1367,609133602644441525298010407044),(1369,1139531116677685405),(1372,206723487834216),(1373,73752924506101429205901364),(1374,1040453574143369366),(1376,16980549684),(1378,3320765255823988736044),(1379,62870525936592130573213838),(1388,37782437136186119910039598),(1391,983142),(1395,86321931657268),(1396,84122639171612),(1397,1720437186975481918),(1399,112713432350856),(1400,9076766462650870865972),(1403,9445872508949925167261),(1407,8892371093252916584593),(1412,1098981675453677620),(1413,76473782561664169179316385),(1416,3449209),(1417,299616552193046382318341840913),(1418,299616552193046385068060434461),(1419,299616552525263421529548652561),(1420,8449622213886123122823),(1421,1013428126947205273),(1422,3383655),(1424,63477857623784878031817731975785250847),(1427,210013029646387),(1428,14362288153),(1434,1121499673590530100),(1437,77380587633869974691758132),(1439,968374535332282392),(1440,14362542201),(1444,1720513060794449982),(1445,118207768879236),(1446,84122774044702),(1447,968374536339898420),(1448,100615582834820),(1459,8523364151435908800644),(1465,103915527053364),(1469,6004197426639407695084078913364006),(1471,1396151622304153638),(1472,1441205211434975263),(1473,4464580491880165728294),(1477,139100905914420),(1485,103363288014900),(1487,9076622338665963839638),(1491,140754200477925),(1493,1107986125392363572),(1496,309521886338974364513270726688),(1499,7748821399743472791143216371433527),(1507,1031422181135917108),(1508,3547447),(1510,122060220711091),(1511,1031430430359216180),(1514,124807187562548),(1516,124805576818740),(1517,28412155107919584207036438),(1518,8117414155484079988869),(1520,563016480854868028),(1521,37783211921949165862912029),(1524,968361341596360756),(1525,11437373174605322436639),(1528,309516143055693821953406476320),(1534,16442687540),(1540,563016481257619518),(1542,19647332212727234408218646),(1545,8302025743298712887456),(1547,11806479192864883712025),(1548,1720442133703827487),(1549,752189108969947268),(1550,1139516820879081524),(1559,105565935476894),(1560,1121520016703365172),(1563,1040455223679312073),(1564,1108003719121903763),(1565,118210789040275),(1566,118209782145156),(1573,36574286156377732686512160),(1574,76473007717344430653481012),(1575,91819959591047),(1577,968380035038961716),(1582,13577312604388663361577),(1588,87971199107205),(1589,16712122597),(1590,968358592548855860),(1591,16712081633),(1592,1139500876215558196),(1593,11843354688055209811990),(1594,84122639843380),(1600,16912425077),(1602,16108011631),(1604,2535603292889062655211326757535792),(1606,9335137994716411568180),(1608,1153060607929049247),(1610,77378373619193386508279909),(1616,968361891083739188),(1618,1153045214563803169),(1620,135802303840308),(1621,9335183005420361007156),(1622,13208364209916567396390),(1624,1139511321576022068),(1625,7896093772740442660997),(1628,37782400143611083771740192),(1632,13208332683068834390054),(1637,8523251546598998745140),(1638,9076897063189559279668),(1645,1720443782971269151),(1646,9298194926832661831741),(1647,1950094376000806937),(1650,8302034745000006516893),(1653,5608481308422950846488),(1656,36574286156377732552065055),(1658,15301812341),(1660,1026930674324349033),(1661,8412616117600708796470),(1662,125357748330601),(1663,131956697145449),(1664,1080990369707925609),(1665,138553766912117),(1668,76470498649366287536783390),(1679,1026931229247840392),(1680,14094708639879320035353),(1681,11806425149670160670752),(1682,16643792921),(1685,1396163717401862163),(1687,1112515015465009204),(1689,1117018059497611305),(1693,4169428084750654242847),(1696,1612350795918647366),(1698,4169428083101386858537),(1700,5111771407403391015996397480026276),(1702,7932996253789706584092),(1704,1139536614974136372),(1707,139098758209588),(1709,1711436585461653596),(1711,1040453574142976132),(1712,210014908588079),(1714,1040453574143393993),(1719,113945095885355380191453225),(1722,9445872508950931791924),(1724,16711868468),(1727,76472859846120726573711412),(1728,107598678058756989990314020),(1731,210013029670971),(1733,1441220604597854240),(1736,9076694401206528942132),(1737,7932955736241568268447),(1739,118203875909655),(1742,968384431541919796),(1744,968389382095954055),(1746,4501428928088392564768),(1750,37783433336941040001228877),(1754,122060219670551),(1756,9445872508951535780027),(1757,4612231017761222754396),(1764,1085494519158644788),(1769,936861435924906117),(1773,1040445876621942919),(1776,1026931229247733892),(1779,1085478024403624071),(1785,13909408043659810168880),(1788,999917328266616967),(1789,1040453574142902404),(1795,886461786031288140784654999584),(1806,549707643026093256057979797638),(1807,68010157747890537482051728),(1810,1396146124410314777),(1812,3568425521622208092015495920009815091633791005),(1813,9076811512392851906713),(1819,1139547611433148645),(1822,4612231016112089563240),(1827,14093821435703349223455),(1832,1099008066954502308),(1835,4612231016112089530469),(1839,9445818463006959935664),(1845,1396151622304153622),(1848,596756318240729450374000459909),(1854,563016481458937918),(1865,7416307274094698725521),(1870,11806208975237504278545),(1880,1139543212245663908),(1881,9445746397715937599641),(1884,14093875475599671697463),(1893,115466288269738199998799927),(1896,1013428127148531847),(1901,1441187618913247257),(1905,1013428127551135879),(1906,8892362091551219982469),(1908,8302025738900263403679),(1909,1441187618913443888),(1915,111225344864159680946511889),(1917,111225344864159681416273961),(1925,9076879075184429613254),(1928,36574286156377731746750481),(1929,1108007568822427798),(1935,9335137994716412084412),(1939,1720443784716410942),(1944,16711983287),(1950,1067478469972664518),(1952,136904567349431),(1955,1040435979809603750),(1962,1396180210076278806),(1966,123709689569481),(1967,1080990367828877417),(1972,999917328065290393),(1979,36574286156377732552056861),(1984,115758484614792717451845673),(1990,1130538761300140182),(1996,8302003219252859297924),(1997,1693422187489140777),(2000,76473782561670216627486877),(2004,1040449724912705683),(2007,1139543211977056432),(2008,9445818456959444263057),(2014,1441187618040913952),(2018,1080989268317249641),(2023,122060220457095),(2024,122060220211335),(2026,1040455223410417811),(2028,1396163716931960863),(2033,123709689569425),(2036,1108005919286091926),(2037,4612194981816908103728),(2038,141303955292272),(2042,16711983319),(2050,36574286156377731746750493),(2051,563016480854884414),(2054,36574286156377731746750489),(2057,1441187618107940889),(2062,113945095885364726040289321),(2063,107598678058756990325727277),(2068,206716307046501),(2078,13208377720165559361609),(2079,13245325257006199382081),(2080,34156176249234388490338350),(2091,210014103412795),(2092,8302034753246343700625),(2095,11806425149670295044137),(2101,11806479219254303899693),(2102,30829748429675369062522886),(2105,15237519568823499931710),(2110,13208422760010325221414),(2112,1031448572971753524),(2113,1108009218089869462),(2115,11806353092076256960529),(2117,299616552525263421529548595217),(2124,1720442135247331383),(2128,11806208975237504294929),(2129,9335137994716411928752),(2142,9335079443514820132892),(2143,9335047906772287815708),(2144,8302030215556687446044),(2145,725163654659670032),(2149,108202919607636518030991401),(2153,111225344855152482161532969),(2161,113945723119710775861354537),(2164,107599010140684363212816420),(2173,1013398437112283152),(2176,8855446084306689687696),(2177,107603142445550652047007842),(2180,1720442135448633391),(2185,115465993126336620609208367),(2191,8301958181607116439685),(2199,9445818456959310045329),(2210,1026934527983943812),(2212,77682819061745439835922596),(2221,1085493418036633764),(2225,139103322218702),(2226,135805055565988),(2229,107600485893726007131431013),(2230,9076694401208206639236),(2233,309520072249196622269337010231),(2237,11806425167262682431505),(2241,37783101282031965806452767),(2246,4612194981816908169281),(2248,1085494517682479270),(2251,4058675545121031979039),(2259,1026931225086951495),(2264,14093821435702678134815),(2278,111234310031324049505558573),(2282,139104932864215),(2286,13577348635934797389872),(2288,9445746389468392448153),(2291,299612925378716573780503093289),(2303,8486529178192438960152),(2305,1035953272043544681),(2307,9003096602489420095689),(2314,64987548150027427373047942),(2316,1441255788969713689),(2319,139103322218524),(2323,16643711001),(2329,1139540463600836772),(2346,69823399088010775026008198),(2347,14093861959301754970135),(2351,1720437186975457367),(2352,8855473066865884733464),(2355,8855337961076086874140),(2357,299616552193217536697978773545),(2358,1860034479222349855),(2370,9076766462650871070879),(2374,118209782268051),(2375,4612231011163213062175),(2376,123710025162956),(2383,10134659209),(2385,1459208065542299657),(2390,10201538633),(2410,968358042658816132),(2414,1035937873578999833),(2415,8302025743298712567953),(2421,37782510923156366763040785),(2423,8302003219252859297939),(2433,1121528813736173783),(2439,8302003220901925413017),(2444,933473892936810283072366239785),(2445,299616552525263421529078882321),(2447,106115557081140),(2449,16711688304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695720 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a002c5d72631 0x4743cb400b8006 0x1b142088903147a 0x3d546da8650801f) (w 0x24b44938bc911aa 0x163c4d640118e12 0x9443e280588033 0xfac6dc401b8006)) (q (w 0x8045f840278006 0x1b142bd403387aa 0xc00483f28073 0x362c1978a9c807b) (w 0xca01fc7751f7a 0xb2c02540338b76 0x10614082a900ea 0x4da021c5e114e1))) (q (q (w 0x28c42ca4047a186 0x3408683488093 0xfac017832b127e 0x266c5ea8bd91716) (w 0xc12886ab1d62 0x313c0bc8232805f 0x217c2638de70962 0x456c02d82af00ea)) (q (w 0x9442428a7d012a 0x27aa025c00307d2 0x18040258051942e 0x34044885e8097) (w 0xfa42e8804a80a7 0xd240018601086e 0x4402017c9e1005e 0x2a7c15d404b81ae)))) (q (q (q (w 0x1d444e827d1716 0x156001807d055e 0x209403a827f1715 0x15400680530112) (w 0x12a02ac0030fb2 0x16c7e784b715de 0x367402982af00ea 0x1d4c3ec8a7d012a)) (q (w 0x1804028800304a2 0xbe1a489e1005e 0x19d43b28005200d 0xac00640058822) (w 0x481c7d490810146 0xc3a986270eba 0x15cc0a0898a8097 0x11dc5c185d70bc2))) (q (q (w 0x104433a826d23ce 0x1044403405193ce 0x1804025805080af 0x34245f486768097) (w 0x166001814115ce 0x221a025c04b135d 0x11424081331016 0xe44366864d06ae)) (q (w 0xa2c2c48d6f16fe 0x2c744878bc904da 0x285a022c9030822 0x27dc01789eb0096) (w 0x142025c3490c02 0x12c01782db0f3e 0x26bc50b86011436 0xe63388038805f))))) (q (q (q (q (w 0xe413686710975 0x28443cf8a0d0d8a 0xbe01789ea8097 0xe2a02ec0091381) (w 0x186388907d0f5e 0xb6c001802f00b9 0x258c00489cc80bb 0xbe001802f00ba)) (q (w 0x2f5403e8a731715 0x1f644498eb100a6 0x17600182510ea6 0x34944f5857f005d) (w 0x18e7f6876e805f 0x25437b4065805e 0x1be001875304a2 0xcc7ec8ae9008d))) (q (q (w 0x2f24037826d25d6 0x27843938eb9125a 0x27a43b78d7918d6 0x2b7c0ec834512ae) (w 0xbc001849d0ec6 0x35e4089403380ca 0xce01780330006 0x1aca023cabb06f5)) (q (w 0xcc032c02f1fea 0x9448a48ca88067 0x278439385db1a8a 0x1d4c3b78d790f56) (w 0x27b43b18adf0006 0x180424f406f83b2 0x1e240ec84370dbe 0xbe017803300de)))) (q (q (q (w 0xce0018753008d 0x11e208826d0605 0xc6388ae710a1 0xbe01789ae80df) (w 0xc7c01c87110c6d 0x21c006407784da 0x194017407b80f6 0x407400289e0805f)) (q (w 0x27b464086750eca 0x244e08c8d07d2 0x164a032c00312ae 0x369445286730ac2) (w 0x7f44208c4b181a 0x24ec36685b50b7a 0xd0c13280d117c6 0xed415780750616))) (q (q (w 0x27b4640807d0eea 0x94402e87d900a6 0x270420886490ea6 0x1944b989570012) (w 0x1fe001802f13c6 0x1cf426c926b0319 0x4282044c6750822 0x262c08e893b18e6)) (q (w 0x278458d85731f62 0x1f1406c89d10b06 0x175c23b808913da 0xa2c5c191e70d86) (w 0x25cc03f826d0cea 0xbc4f1841100ca 0xc4ab80091382 0x7f4047893a80cb)))))) (q (q (q (q (q (w 0xed434987751762 0x18fc4f68c8112e6 0x1d4c128805d07d2 0x27ac4ab80091382) (w 0xc01789e318de 0x265c06c88dc80bb 0x1f1401382bb0daa 0x1fe0018dc913da)) (q (w 0x3bac26383bd0311 0x88413282992322 0x262c7748a408113 0x21d45e4808917d6) (w 0x175c3dc9007125a 0x481c4f08617001a 0x22bc772854111be 0x2704208875313a2))) (q (q (w 0x278c11087750012 0x11cc5bd40898006 0x18940e0883904ce 0xf0c1e9890f05ca) (w 0x401c3b284fb077a 0x12743458c090da2 0x270420887530112 0x27a44f386270012)) (q (w 0xbc4f182210e7a 0x1c0a044c00315ce 0xbfc17a85110c1a 0x237c2439191051a) (w 0xf7446e86d30a62 0x2242e485c3098e 0x27a44f3802f13c6 0x131c2e98ee88113)))) (q (q (q (w 0x2d3410b8e931c3e 0x31d4006882d1316 0x3b9446f920713c2 0x1b4434589d1115e) (w 0x1e240448973076a 0x279c313805d00fe 0x31bc4f580650822 0x27a44f180091382)) (q (w 0xc017875312ae 0x196001837c80bb 0xe0a03fc00306fd 0xc1bd40898006) (w 0x23e001810c8117 0x1d3204dc0030229 0xc56040a18006 0x29e0018752814b))) (q (q (w 0xfaa054c00306b1 0xc12b40ab8006 0x2be001825a815b 0x2ba2058c00307fd) (w 0xc58440b78006 0x3060018b34817b 0x4c7a063c00316e5 0xc5cd40c98006)) (q (w 0x33e001889c819b 0x2eaa068c0031715 0xc5e340d58006 0x36e0018bd481af) (w 0x2ff206ec00317d1 0xc48940df8006 0x3960018c1c81c7 0xf82074c0031675))))) (q (q (q (q (w 0xc27440ed8006 0x3c600188c081df 0x31b2079c0030ddd 0xc1bc40f58006) (w 0x3f60018ca081f7 0x228a07fc0031951 0xc65541018006 0x4260018cb0820f)) (q (w 0x33aa085c0031999 0xc697410d8006 0x4460018d50821f 0x4202089c0031aad) (w 0xc0ee41158006 0x4660018d74822f 0x332a08dc0031345 0xc6bc41278006))) (q (q (w 0x4b60018c308253 0x1f9a098c003179d 0xc62641338006 0x3de00180f6826b) (w 0x35fa09bc0030955 0xc5a741398006 0x5260018d908287 0x28ba0a7c0031b39)) (q (w 0xc6e441598006 0x59e0018c7482c3 0x314a0b6c0030359 0xc573416f8006) (w 0x5e600183f082ef 0x24220bec0030fd1 0xc0b2417f8006 0x60e00186ae82cb)))) (q (q (q (w 0x69a0a8c00302a1 0xc12841858006 0x260018008830f 0x1c7a0c4c00304a9) (w 0xc11f418d8006 0x656001824e8327 0x1e205fc003017d 0xc12440798006)) (q (w 0x67600183048333 0x11ea0cfc0030fb1 0xc45d41a38006 0x6a60018824834f) (w 0x16b20d6c00314e9 0xc51041af8006 0x6ce00183fc8363 0xe020dac00306b9))) (q (q (w 0xc51141bb8006 0x6fe0018a88837b 0x2bc20e2c00306c5 0x2c6402940038006) (w 0x14e0c380a7033e 0x253a0e4c02f13c5 0x1af40ab41d382ee 0x23c0b841578cea)) (q (w 0x12940778a51001a 0x4dc36a82ba81df 0xf4c190413782c2 0x1b448038c090786) (w 0x1543cc803282e3 0xce05381872466 0x5dc5ee85210069 0x14c40dd4035a5be))))))) (q (q (q (q (q (q (w 0x27b43e2801b22c6 0x1cc4f5401b8392 0x6c0e4930300ba 0x1ab400584c68037) (w 0x1d742838e510576 0x2834313816107ba 0x27b2005c187014e 0x1b0c02ac81701b2)) (q (w 0xaea0b0c15d0516 0x36485180cf05f6 0x27aa067c7c5004e 0x279a06cd30302c2) (w 0x3640ae8817115e 0x1f14013813682c3 0x5845068a130d56 0x6c039930301b2))) (q (q (w 0x4c0c4f5805d0392 0x2ca402e401b8392 0x6e0e484bd0036 0xec09183010551) (w 0x15044e080d98682 0x57440b8187115e 0x48e02e81c90036 0x2645e6802101ad)) (q (w 0x1342a0854709fe 0xaa4157929101b2 0x2c1a085a10c92 0x5740c38123139a) (w 0x724981801b00ba 0xe446cb82188017 0x9b40308a4b0f72 0x240c58e890f1792)))) (q (q (q (w 0x13601783688043 0x19d43b281570481 0x13445789e70e7a 0x174005801b0392) (w 0x27ac02e815d102e 0xc5a005c1c92606 0x6c00589c11652 0x172c0ea400b80ba)) (q (w 0x5f439b841c8037 0x27a2026c08b00ca 0x1462005c9af0016 0x1b9c3bd884709e6) (w 0xe443588ef1df6 0x104402386c51a8a 0xe9a023c689063e 0x24ea02ecd87038e))) (q (q (w 0x3d5477b811d0926 0x24b44948bc911ea 0x274400787651d96 0x279c0298f5f190a) (w 0x104400581c90dbe 0xca030cff513d6 0x255c0c58061016a 0x27b40e4800b0dbe)) (q (w 0x5945a584928067 0x104473e4099928e 0x11b44298aae81af 0x19042fa87270e66) (w 0x107c349894d0c7e 0x2c0538c091c7a 0x36c31f40d98392 0x19843c88693077a))))) (q (q (q (q (w 0x498406c40db814e 0x1b1401981870dbe 0x2c0e4805312be 0x3647fa896281b3) (w 0x2702029c1c900a6 0x14c40b800900c2 0x2d40df405382d2 0x1b7c019878900a6)) (q (w 0x42019c1c90016 0x13943b28ecb0b36 0x1574362866d001e 0xda4008c9e70822) (w 0xcc017800b0392 0x2040a58e1e80a7 0x3b4410d885f14aa 0xcfc06d85af1316))) (q (q (w 0x1d944828a351382 0x2c362866d09ca 0x1cc39e87750392 0x279c019818700a6) (w 0x28c440d879680a7 0x14c4f540618822 0x203c01940539fea 0x3fd402983a500a6)) (q (w 0xe92029c03302ba 0x57402980b5101e 0x2c36f8ff50066 0x321414540338392) (w 0x270436f805393ce 0x27b404b80330016 0x12c4b140d98392 0x4754506404ba3aa)))) (q (q (q (w 0x11c02589d081b7 0x72400586df0c56 0x2732025c9ed0066 0x25c06d804b23aa) (w 0x12e06c81c913da 0xe435d816320f9 0x9b4362867100ee 0xcc00589e70822)) (q (w 0x12e01783690096 0x13c6af8fe90269 0x1d7431381410bea 0x25e05a89d080ef) (w 0x36600586df0392 0x149485081f50ff9 0x24ea038c31f00e2 0x70404e8071006a))) (q (q (w 0x25cc90f82210162 0x4d206dd2ad016e 0x420c2eb876b157a 0x31cc525811d1536) (w 0x4014223870710d6 0x189c95680db03da 0x1a1c18f84110eba 0x364019800b0392)) (q (w 0x262a06cc04b13da 0x205c0e4804b00ee 0x72402580b501b2 0x1de4f6800b0dbe) (w 0x2740388035128d 0x5dc2e580b10272 0x20ea038c0250442 0x1c445bf409d82f6)))))) (q (q (q (q (q (w 0x28c420882672212 0x1dc4f540d99496 0xbc1b4804b004a 0x1a4467284c6805f) (w 0x1f4c04b89d919ba 0x175c00586df086e 0x1b400a84828097 0xd5c02580670002)) (q (w 0x7c42cc859d11f6 0x3294443888b21a6 0x111c1e1833b03d2 0x222447a905f20d6) (w 0x1b2c2eb88751072 0x240c486890b1be6 0x30243e99007121e 0x1d8c3438f9b0e7a))) (q (q (w 0x7242ae86df0c56 0xc7c20884370f12 0xbc3ba80330072 0x16bc64440158016) (w 0x187430c81f10a26 0x2a5c54e85d70bca 0x2b7a025c4110eea 0x1dd40198039002a)) (q (w 0x279a00ac00b005e 0xbc005841f1cfa 0x1b600489c080cf 0x36d4024407792ae) (w 0x32142cd826d2196 0x1b7c58e855d13ce 0xbc7cd890300ce 0x2c0e480330d0e)))) (q (q (q (w 0x27040048816805f 0x72401780b5002a 0x27aa017c00b0dbe 0xbc019c9c1025a) (w 0x303200ac1c9002a 0xc2c132812f03da 0x6d415780751316 0x6b404a841112e6)) (q (w 0x27840c3895700ee 0x540e48b2913a2 0x3fc3e08d48805f 0x31ac3b7872722ca) (w 0x61c05389d113d6 0x72400586df005e 0x306442d8910805f 0x59a024c7070e16))) (q (q (w 0x19e2a18e931bb6 0x45c4b98e9d1276 0x1d94024898b169a 0x255c208886b1206) (w 0x495a024c9e10b0e 0x3a7458b8c730e0e 0x25cc033893b03fa 0x49b44c58b4d022e)) (q (w 0x44408a80491496 0x14c4ab8627155a 0x27b40c585870822 0x2c34381c90dbe) (w 0x274400a89e1005e 0x132475984c68093 0x2b641da85d703a2 0x104482f8a9d0fa6))))) (q (q (q (q (w 0x21d452580d9086e 0x243c481807712ae 0x1243c48f9b1652 0x2c36f89e113a2) (w 0x1d8c01780150392 0x14e261818a8093 0x14c3ba803909dd 0x2b7c13686c50ce2)) (q (w 0x2c017804913d6 0x5409e802f8392 0x43c635404993d6 0xbc24e81870092) (w 0x62c02389e680a7 0x14c02480250c56 0x11e00581c9005e 0x1d8c56f803903b1))) (q (q (w 0x11c3ba80530092 0x544f085850016 0xef458a400b805e 0x103c0f68446802b) (w 0xd61148034805f 0x1b14839852d0605 0xc7c80940399496 0x2e00589ae808f)) (q (w 0x61c4ab804102cd 0x10600581a70346 0x29c080819f0019 0x23fa024c00b030e) (w 0x205c8ad8f99011a 0x57406281870016 0x19e79889ea80a7 0x19a029c00b00a6)))) (q (q (q (w 0x2c4f480531652 0x4a7c1ca40418082 0x2a413d80d50736 0x2c0d381a3030e) (w 0x101c942898a80a7 0x3444f68e7d1022 0x279c4ab89eb00a6 0x68c1de80f70152)) (q (w 0x6f402487610082 0xa9a033cff50016 0x1245a8807d05ee 0x2c13d81870202) (w 0x14c3ad89eb1682 0x19c00581a301a2 0x320404287648093 0x19c4f089eb0cda))) (q (q (w 0x27b400580f713ce 0x2c79880410092 0xa9c94f81828083 0x2704064832904f6) (w 0x2c0d381a3030e 0x173c2d240418082 0x2f40568b9f00d2 0x674006916d01a2)) (q (w 0x4040848b510362 0x1d8421b80a9014e 0x278c16d80498016 0x45b447480e880a7) (w 0x4045a881b1033a 0x2c3b080a9014e 0x205a013c7c5004e 0x1e8c8b1872f08e2)))))))) (q (q (q (q (q (q (q (w 0x2c3b080a71e3e 0x10dc02980270f8a 0x205c17d90a280cf 0x9c03380d100aa) (w 0x18ac52d843700a6 0x27aa013c9ed13d2 0x1d844f480271c6e 0x122013c9ed0016)) (q (w 0xb6c50b80a30d6e 0x1d844f18d3b1316 0x279c013831f13da 0x1044f5800b01ee) (w 0xc203860e8093 0x1d8403c810116a2 0x104338831f0016 0x23e466f898a80a7))) (q (q (w 0x1a4c35b91dd01ce 0x14c4ab831f13da 0x9c4f580410092 0x15600580f713ce) (w 0x5f47d0872f1b41 0x2a92033c00b014e 0x1a620b90050e0e 0x15d42e3846901f5)) (q (w 0x262c2cd815301ce 0x1e4033897300d2 0xc7c4f687610aba 0x205c02a86c50ce2) (w 0x9c020804900a6 0x27ac00580f713ce 0x166c7c687a880cf 0x183c2b584170b8e)))) (q (q (q (w 0x19c04480af187a 0x2a4053881700aa 0x27b43b0855d00f2 0x1240298671063e) (w 0x279c01389eb0082 0xf8a024c00b01ee 0x415c53b8c5d0166 0x292c47a8d231f7a)) (q (w 0x243c481890b10ea 0x19c418f80790c56 0x14e36280410016 0x11244c582f110d5) (w 0x2a941de8407082e 0x14c3b287070092 0xc7c03c89eb0d8a 0x3dc4f380270ce2))) (q (q (w 0x9e7fa80410016 0x29c00181b91431 0x32043b080790152 0x10433a80270f12) (w 0x12600580f713ce 0x54c04380311315 0x1a3c0068e7111fe 0x21d440b87a51bf2)) (q (w 0x3140ef89e9121e 0x240c525804912ae 0x19d43c48c810eca 0x2c07b804113ce) (w 0xc62ae802713d6 0x11c73e820d1315 0x21d402489570062 0x1dd43b2890f1206))))) (q (q (q (q (w 0x1044f58c810cea 0x1e2400580f713ce 0x9e0058f41004e 0x9c0058a1b076d) (w 0x27a406788dc8063 0xc401389ed13d6 0x255c0dc81ce8063 0x278403c80a9014e)) (q (w 0xc6018800b004e 0xc601881cb0015 0x1e407b8c85232d 0x1b7c005802713c2) (w 0xc60208031063e 0x12601880270105 0x27844f4806b174d 0x1243ad8031004e))) (q (q (w 0x46c44f040498016 0x9c00580f713ce 0xc7c809886b1496 0xc602080310092) (w 0x2372024c0271435 0x255c029c21701de 0x27ac4c580491652 0x2c7988031004e)) (q (w 0xc60048956804f 0x1082024c02700ed 0x163c06282d70b1a 0x2bc07289ed1902) (w 0x1d840718155001a 0x19d4098816d0622 0x27044f089eb1316 0x2c07b80a913ce)))) (q (q (q (w 0x489c02480270082 0x5bc4f040418092 0x104013800b1382 0x9c2c38048804f) (w 0x2e0058f3113d6 0x279c0d4802b0f91 0x10c3408667077a 0x7e44f28775200e)) (q (w 0x2c4f1898b0bc2 0x14457f893a804f 0x279439f86811626 0x20745c140418016) (w 0x22a021c411118a 0x2aac0b3925501a2 0x10c33389e70056 0x9c4f68041012a))) (q (q (w 0x10440fc85e1142e 0x26bc4c589570e7e 0x27844f589e313d2 0x349400589e51382) (w 0x244577402b93c6 0x285c3ae80a30916 0x11443a89e70052 0x70c3409029121e)) (q (w 0x2c4d7895713ca 0x347c24681668053 0x106005809502e6 0x5040148043942e) (w 0x27044f089eb12ae 0x11631986388053 0x278c0158d250051 0x2f4078825e8053)))))) (q (q (q (q (q (w 0x285c013804101be 0x51c4c584170152 0xc0ce82bb0756 0xc617800b0ec2) (w 0x285a013c2db0ec2 0x421c49d821301de 0x1a04814890f10ea 0x1d8400184070086)) (q (w 0xb6c00589e502a6 0x278401489eb004e 0x41b2013c9c113c6 0x2e0c430831b0256) (w 0x2e0451f86fd1c8e 0x21d420885e102d6 0x240c525890f1792 0x84c0a74029a052))) (q (q (w 0x243c43a917b1276 0x262c8148a170822 0x26bc36f8cff0052 0x27ac16d800b13ca) (w 0x27044f189e1004e 0x279c18f81c48053 0x240c43a8303088e 0x33fc4f29029121e)) (q (w 0xc20380790dbe 0x2a40a3839f04ca 0xb6c015c00b0ec2 0x9c4e089eb13c6) (w 0x5ca013c9e10052 0x6f40a3809502ce 0xecc0cc82ba8053 0x3404780f50116)))) (q (q (q (w 0x5242b940438352 0x12605287610266 0x5f400681950115 0x1560ca800c80a3) (w 0x19e01380c50061 0x90a034c27f04e9 0x19c4ff80270012 0x2792013c9e10252)) (q (w 0x4a44f040678016 0x674068804280d7 0x42a021c1bd0006 0x9b42614083828e) (w 0x21e0ad8026810b 0x9a046c19516a1 0x18c043408f880a 0x451413e849a812f))) (q (q (w 0x31c0ca84551bc2 0x32e407981850616 0x16ec2b88609016e 0x10440dc809522e6) (w 0x27044ab89d10e56 0x176c2ae857d0eda 0x241c3c480a1004a 0x21c04780270016)) (q (w 0x10141a24097812e 0x21c04b80270147 0x158c7c08b26812f 0x9b4208839116fe) (w 0x188c3358a9d10b6 0x176c4f28adf068a 0x18c047800b0ec6 0x27040438097004e))))) (q (q (q (q (w 0x9c202803c80c7 0xf6031932300c6 0x23540ca91a71a81 0x254132892700ea) (w 0x23c4ab829715d6 0x27944e085db0822 0x1d8c56f857d13a2 0x2c013803d010e)) (q (w 0x18e01380870146 0x2b7c0318d450145 0xf401385db1382 0xc201ec0870ec6) (w 0x278c013803d080a 0x15042dc8a6e804f 0x46201ec00b0f8a 0xf425885f322c6))) (q (q (w 0x4c3c8b140638b6e 0x674041811b0292 0x1d8401387c5014a 0x138461e890080eb) (w 0x150424585fb1e7a 0x152043c00b0f8a 0x104246805b0276 0x1062a08533012a)) (q (w 0x156333873f023d 0x44c02dc22100dd 0x131c771800c80df 0x23e07081a90312) (w 0x1f1458a8191077a 0x1bc05289e912e6 0x644052808e812f 0xcb44c5408f8f8a)))) (q (q (q (w 0x28e01387c50322 0x3f40ba8c690b7d 0x25a053c2170282 0x25e01380670e7e) (w 0x2652056c2b3098d 0x9c05380970146 0x1f140c8899e812f 0x2be01e88168147)) (q (w 0x25e4f6809712ad 0x3ebc90180c3098d 0x644068832b0b6e 0x2ce00587c5011e) (w 0x2cc50581ab1f89 0x138408d40b58016 0x1a62a0848b00d2 0x258422291ff0f8a))) (q (q (w 0x9c04b8667016a 0x25e00589ed00ce 0x2c41108af70145 0x5449840b58f8a) (w 0x458c263912f01c2 0x64485089e70186 0x264a00ac0b50f8a 0x1ef430f40c5865a)) (q (w 0x458c263853d01c2 0x64400a80c50186 0x1d9448788750f8a 0x1044013805713d2) (w 0x19c39f86810eca 0x27844f6809712ae 0x26141de8f76802b 0x1d404780b312da))))))) (q (q (q (q (q (q (w 0x23e01380a700de 0x23c4dc87610085 0x205a021c0670e7e 0x384078800d25de) (w 0x352047c0a9014a 0xef40688cf1167e 0x1e439f8027011e 0x21c8ff408f8ec2)) (q (w 0x25440de808f088a 0x19c013804312c2 0x38405140438016 0x312c49b83bd0452) (w 0x21d420b90a103da 0x1d44b68765121e 0x2612043c027016a 0x9c03a808701a6))) (q (q (w 0x26c5858c1a80eb 0x1240a188e901a2 0x67404181b10292 0x1d44dc8761028e) (w 0x29439f8437004e 0x1c12024c0670d02 0x255a03ac0270f8a 0x278400a80430092)) (q (w 0x3f44d3401593da 0x5dc11081af0b52 0x1060f280408087 0x175c02184d912e5) (w 0x262c0138411200e 0x10467e8027014e 0x1260058027070e 0x1d847b4814902a1)))) (q (q (q (w 0x401c2eb804312da 0x262c013841709b2 0x33ea041c027014e 0x480a020c00b0082) (w 0x2c0208029038a 0x5401380490106 0x5c402a8ac48053 0x401c6b084fb0bca)) (q (w 0x232420b88c51812 0x21d46c589031496 0x241451a81b7121e 0x19c3ba873f0eca) (w 0x115c04688808083 0x12604a875f0506 0xa64f4802913c1 0x2dfc00980371009))) (q (q (w 0x99c0e382a3053e 0x5c401f82eb061a 0x21d42088005153a 0x6dc48788391792) (w 0x543ba8905146a 0x1a043b289031496 0x1b5a002c0670e7e 0x401c0b885d70c92)) (q (w 0xc0ce839f080e 0x1e43b081471f7a 0x1d9448788750152 0x26bc033873f0d02) (w 0x27840148015000a 0x1d9c4f4400392ae 0x278401389eb0142 0xea001c06d0006))))) (q (q (q (q (w 0xc4ab40058a82 0x175c05789ec8007 0x243c5e4815d1a42 0x4e01389031496) (w 0x562cd803d13d9 0x205c0018013004e 0x205a009c00302ba 0x27b44f387c500d2)) (q (w 0x9c00990290cce 0x2c001815d00ce 0xc541d384008027 0x139476d8d211f7a) (w 0x21d40f98121201a 0x240c525890f1792 0x19c39f86810eca 0xa414889e68053))) (q (q (w 0x1a043b2800300ae 0x9c033873f0026 0x4e001815d102e 0x4e00980730005) (w 0x542db830b2019 0x5639f802713da 0x4a3408382830efd 0x3c40068559029a)) (q (w 0x2a43b081bd0366 0x342014c00b014a 0x262c014843104f6 0x203a01bc0a90366) (w 0x560338003002a 0x27b440b87c500c5 0x19c01380150d02 0x10200ac00302ba)))) (q (q (q (w 0xc2c2c5403b83e6 0x8440de868f182e 0x203c01389af03be 0x240c525890f10ea) (w 0xec033873f0eca 0xf60018013002a 0x8444c583d51c51 0x1ccc14d403f804e)) (q (w 0x17ec2458b671876 0x243c43a803e8083 0xa02ac73f0eca 0xec01e8055101e) (w 0x5600a80670006 0x9c4d7804113cd 0x4c03380150cce 0x4e005801519fa))) (q (q (w 0x279a00ac0270316 0x175c002892b0042 0x107c272928f0d86 0x1d94013822f1382) (w 0x4c00180150e7e 0x16001880f00ce 0x150472f89a113cd 0x2c0138cfd0016)) (q (w 0x9c4e087d10682 0x19c00286670d02 0x127413440058026 0x542c78104802b) (w 0x140098003004e 0x145948002800b 0x3f4490a400393d2 0x27aa002cd651bf6)))))) (q (q (q (q (q (w 0x27a40138c6f0006 0x240c936898a8007 0xc033873f0eca 0x1e8c88180bc8027) (w 0x1dcc38683bd0f8a 0x306467889ed01be 0x26bc03c898b19b6 0x241446480270026)) (q (w 0x1cfc3b289031496 0x2742009c00300ce 0x14c009401581de 0x255c00180270aba) (w 0x6b467e402180ee 0xf5415a403b8016 0x2f6c4358cb308ea 0x17a4936812f0972))) (q (q (w 0x262c2a0809503da 0x15741c38cfd12e6 0xee00580270076 0x33f44f38049135d) (w 0x33f201dc00b0076 0x9c01d821701de 0x255c00489c10016 0xc03380210cce)) (q (w 0x161c001402193d6 0x2b2010c9eb0042 0x27444c591e11922 0x255c2ae812524da) (w 0x2c01389ed0f8a 0x97c16a80748077 0x24ec07880650a8e 0x111c74e83bd0616)))) (q (q (q (w 0x243c43a80271896 0x279a01ec00b0eca 0x99400a81271982 0x4fc01e84070732) (w 0x4240098973042e 0xec4d780a900f2 0x243c43a895713da 0x1a043b28903163a)) (q (w 0x9c06f80670e7e 0x4e00185870006 0x15744ab80531315 0x4c66d8015804e) (w 0x1a043b289031496 0xc033873f0042 0x161c03b80030b0e 0x9c63789eb0006))) (q (q (w 0x2c09289ae8007 0xe00189e88027 0x2044ac80070711 0x2c401381ad00a2) (w 0x1e00589ed0226 0x8600186c50109 0xee089805b004d 0x12cc54d8463072d)) (q (w 0x292c01ec07b0bae 0x24bc0f486171192 0x23147ae89051206 0x30dc39f87651e22) (w 0x25644ae89630916 0x26bc01089e70076 0x44c0038d33063e 0xc01380b10b96))))) (q (q (q (q (w 0x1e00589ed014a 0x2314161805d01d9 0xc7c06c905f08c6 0x2442a181ab0966) (w 0x232452589e71a9a 0x3c49888751792 0x4c6c48789051206 0x25b433c873f0eca)) (q (w 0x25e44ba894b12fe 0x105c0018027000e 0x2ae2003c00b093a 0x1a64022403b8016) (w 0x226c2cb40418472 0x27411b40458782 0x1062318041008a 0x281c336800f0075))) (q (q (w 0x116005800313e2 0x24f44ac811d0925 0x40a458b800f147a 0x199436280270e7e) (w 0x1c4403040498006 0xc8c0178aa510d6 0x258c0a78229128e 0x105c013804913c2)) (q (w 0xc33286c503da 0x6ac5014045808a 0x14e00589f112ba 0x28344a1873f162d) (w 0x9c0a781ab0452 0x14c20b89e10006 0x6ac5064055804e 0xc02a867913c2)))) (q (q (q (w 0x12da02ac02700a6 0x30dc4978f5d0126 0x19e439f8b170916 0x1544ac896312be) (w 0x9c20b800300a6 0x14c02289ae80a7 0x104179404583da 0x258c5068c371eba)) (q (w 0x2c4401d8a0713c2 0x21b443780d91192 0x26bc017802110d6 0x1c0228d33063e) (w 0xc0138601093a 0xd44a040078016 0x25e467a8b130162 0x18044f88a07217a))) (q (q (w 0x2c0018d33004e 0x1c540e38e6a806b 0x3b411c901f1642 0x292c06c905f00ba) (w 0x240c43a8bc91192 0x40a4462890f120a 0xc18f84170e7e 0x274403889e08083)) (q (w 0x279c01a804112fe 0x105c4f680270042 0x26bc00580031a66 0x25e201ac957000e) (w 0x274a020c00b00de 0x4b5424940138026 0x43ec49880fd02ca 0x25fc933873f2636))))))))) (q (q (q (q (q (q (q (w 0xc36f801300de 0x25b2009c0270082 0x255c01a801300de 0x4e00389ed004e) (w 0xd6005812513a5 0x594249818925a9 0x2c5c6788941077a 0xc5038cf519f2)) (q (w 0x1060058027082e 0xc8c47c8875005d 0x1244e880991dee 0x7b420b80030d8a) (w 0x2c2c3b5402f804e 0x124c5a481751286 0x6a4006814500fa 0x240c1de8a4b0312))) (q (q (w 0x1cfc8148b1719e2 0x9c20b80a50006 0x1040178adf008b 0x2940f68027006a) (w 0xbc33d89d0805f 0x7b405280030082 0xbe4ab8027006a 0x240c1e883130071)) (q (w 0x40a46788045200a 0x26ec67d89510e7e 0xc01789b51362 0xbe00581ed082e) (w 0x21bc588803b15bd 0xc7c2238d330042 0x2c0f68003082e 0x26d481489ba8073)))) (q (q (q (w 0x111c4378b110072 0x7b40178d33063e 0xc20b80070026 0x262c003c00b13da) (w 0xbe10b80ee8027 0x6c4a54039804e 0x27b4013803912b2 0x22405580f88037)) (q (w 0x1cdc00f80230272 0x26c3f681751c3a 0x1d746af84951c56 0x34cc01089e7009e) (w 0x85c05381411636 0x9c2fa80a50006 0x6c01a89570016 0x6e00989ed004e))) (q (q (w 0x304c09c84df0a91 0x5dc06e861703a6 0x85c0a08b1b0b96 0x25444b685f500b2) (w 0x1b7c013801b1362 0x4c00389ed0006 0x9c0178012800f 0x3c081895e8037)) (q (w 0x25744b186792052 0xc013801b12b2 0x10f2007c00b0026 0x13c8b186170a26) (w 0x417c2238b4913ce 0x242c43a8a4b11ea 0x29401d890f1206 0x50410b85f50822))))) (q (q (q (q (w 0x29c0108003063e 0x65a00dc027006a 0x1cdc70e80890156 0x38ac7898a790046) (w 0x3f5424a809b02ea 0x28343b5804f0eba 0x2c6c69980210036 0xc10b80a70282)) (q (w 0xd42fa819b014a 0x3c4ab800b004e 0x26bc003801313da 0x6b40d5897a800f) (w 0x3d742cc85ec801f 0x111c0f4861d0096 0xcec45b800f063e 0x28d45258bb70786))) (q (q (w 0x241448185d710ea 0x401c36586c9121e 0x180406b8c090076 0x9c48384110006) (w 0x8841f340138016 0x1a1c007401b92fe 0x9c00d80d70026 0xc36f87890fa6)) (q (w 0x1534625400f886e 0x4e013900717c2 0x4c34381ab1a01 0x9c48380030dbe) (w 0x3c1ea89eb0016 0xc36f87890fa6 0x1c4f08411086e 0x3372007c9af12ae)))) (q (q (q (w 0x9c02181a90ed6 0x13c2a4401b877a 0x1a5406589911406 0x136c02590d311fa) (w 0x111c0f48ca50c3a 0x292c47a801b063e 0xf0c1e985d710ea 0x1b2c48789031216)) (q (w 0x30243b28013200e 0x180406b8d0319f2 0x10443c480030dbe 0x1f4c4f5800b004e) (w 0x10dc00186df0f12 0x255c007800713c2 0xac4f54007935e 0x1c4f089570006))) (q (q (w 0xf64008400780d6 0xbb449d8003004e 0x203c003400f8006 0x40a44878875001e) (w 0xc00380670cf2 0x44c01e400f935e 0x43044b3893320b2 0x3c2008c027014a)) (q (w 0x442fa8d5f179a 0x9c2458c371eba 0x2ec5634011814a 0x1340068fe304be) (w 0x17d405f817f1566 0x262449c90bf12e2 0x2c05280270c02 0x7ec4f380110b1e)))))) (q (q (q (q (q (w 0x417c22383bd03d2 0x240c43a88c91496 0x4034845890f120a 0x27b4033873f2052) (w 0xc7c69984110042 0x2c003800f0006 0x1a007c9eb135e 0x27ac4d7800f00e6)) (q (w 0xa490c8036801f 0x473482b818e8023 0x232436286231c0e 0x240c5258b1d120a) (w 0xc814890b11ea 0x1c00889ec8027 0x14dc6e9800c8023 0x1d840738ed110a6))) (q (q (w 0x17c40b80270bea 0x99448788390546 0x262c2038d930076 0x34cc18f8047088e) (w 0x1c0ae80030022 0x2c00780790152 0x2c67f803a8023 0x1b7c008886f1622)) (q (w 0x25ca008c9eb0006 0x175c1de868f00a2 0x1e48038cf109b2 0x6e20b81bd0e7a) (w 0xa0c24582b11e8d 0x1b7c0138d010f4a 0x7e00580a90006 0x6c03387ad0421)))) (q (q (q (w 0xc013801f0076 0x205c0078011000e 0xfa007c00702ba 0x1cf418f8007201a) (w 0x447cd890f10ea 0x2c001800f1a66 0x4a44f58007101e 0x9c0c5800793c2)) (q (w 0x460c58026801f 0x1c8488f8471098d 0x30ec11880f1019a 0x2a40138c370916) (w 0x395c033401b8ec2 0x3c00186c50cda 0x8600389c0803f 0x8e0bc80dd00a1))) (q (q (w 0xa4c36c810d02b1 0x205c4a58c370916 0x1eb4361894b044a 0x24013895f1c7a) (w 0x1d9434a88ed077a 0xa6001873d0cf2 0x30e42f9818d1e15 0xdd42fd8081000a)) (q (w 0x1b7c3ae81030916 0x244f380270006 0xe9c38a8464800b 0x18440908e250bca) (w 0x125420140099316 0x17d4011841d050a 0x25cc3ae80270012 0x38f43d686c313a2))))) (q (q (q (q (w 0x243c5e488770f12 0x23d488989051192 0x240c52587751216 0x23b41de800525ba) (w 0x19e43b280290d2a 0x8403380030e7a 0x1400c800f003e 0x19e447683bd0052)) (q (w 0x7c01080670d2a 0x16007873d0006 0x1842004c00700ed 0x3d7452a86170bae) (w 0x279c4b98c37044a 0x292c3c4880f004e 0x16bc34a90e31206 0x844828a351ab6))) (q (q (w 0x3e6c03387ad0012 0x16001800f000a 0x260038033004d 0x6c4f34005800a) (w 0x1b144e08031101e 0x1a5447683bd1c7a 0x1cf400180670cf2 0x240038005001e)) (q (w 0x57c481400593c2 0x143b28a3d0822 0xc36286790e7e 0x19c013860106d2) (w 0x415c82090e2800f 0x381c009818124be 0x240c43a8b1d1496 0x1cfc03c8765121e)))) (q (q (q (w 0xc36280670cf2 0x62c0028007135e 0x540024007804e 0x1d94481926d0b0e) (w 0x19c39f80030cf2 0x18041b48009800a 0x64c374400f804e 0x1fc07880eb001a)) (q (w 0x1e42038c4b077a 0xa0c0c58f47073e 0x19e439f802701be 0x1d7c054800300ce) (w 0x1c4f3800f135e 0x49c4c5400d800a 0x2314203858712ae 0x279c03c831f088e))) (q (q (w 0x21d400789af000e 0xc33c8765121e 0x3400280670e7e 0x1c04f8004800f) (w 0x2600489ae800f 0x3604580b712ad 0x4a8c00080170171 0x1bb42c1852908ce)) (q (w 0x22643fd8a250872 0xcec4218ad910fe 0x9c30090e91b02 0x336c1e983c30e7a) (w 0x1c34a87752226 0x60018679000a 0x411a85870019 0x1ffc4648a4b11ea))))))) (q (q (q (q (w 0x242c43b83bd07aa 0x23b448789051206 0x1a5433c8dbb0eca 0x1dd4002800300ce) (w 0x2403c80070e7a 0x1dc2c380048003 0x6948c140018002 0x1e00280030342)) (q (w 0x18c444a801d0fb5 0x23242948d2b0aca 0x24941918dad1792 0x42647f58377125a) (w 0x1dd401386010822 0x1b1401686950e86 0x11fc81f903d0c46 0x19940028003231a))) (q (q (w 0x600089ea8013 0x264f380090005 0x19a006c1f7004d 0x344d780250012) (w 0x1c3ab40098002 0x262c00280030bd2 0x3254112821b12e6 0x279c001802700ce)) (q (w 0x4401389c10f9e 0x2400089af004a 0x140e68000800b 0x23248b580c0800f) (w 0x3c9c2378925077a 0x32b4132839b080e 0x2a43628665207e 0x1a5400280010eb6)))) (w 0x19c4f380070006 0x1c0008025120e 0x13bc01340038016 0x30002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h59 h63 h64 h92 h106 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2695720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z793,Z4139,Z793,Z793⟩,Z1546,Z2435⟩,⟨⟨Z177,Z3644,Z177,Z177⟩,Z970,(R Z1787 u33 33),Z2662⟩,⟨⟨Z465,Z3854,Z465,Z465⟩,(R u85 Z1168 85),(R u101 Z1986 101),Z2909⟩,⟨⟨Z645,Z3959,Z645,Z645⟩,(R Z1338 u92 92),(R u44 Z2230 44),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3473,(R u65 Z63 65),(R u65 Z63 65)⟩,Z816,(R u63 Z1573 63),Z2488⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,(R Z1013 u28 28),Z1822,Z2770⟩,⟨⟨Z518,Z3880,Z518,Z518⟩,Z1201,Z2028,(R u121 Z2933 121)⟩,⟨⟨Z681,Z4026,Z681,Z681⟩,(R Z1392 u92 92),(R u101 Z2310 101),Z3205⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3522,(R u1 Z101 1),(R u1 Z101 1)⟩,Z901,(R (R Z1628 u28 28) u64 64),(R Z2590 u116 116)⟩,⟨⟨Z335,Z3769,Z335,Z335⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R Z2804 u117 117)⟩,⟨⟨Z545,Z3910,Z545,Z545⟩,Z1226,Z2054,(R u57 Z2950 57)⟩,⟨⟨Z723,(R (R Z4068 u42 42) u106 106),Z723,Z723⟩,Z1503,Z2358,Z3302⟩⟩,⟨⟨⟨Z146,Z3579,Z146,Z146⟩,(R Z933 u81 81),(R Z1658 u92 92),(R Z2645 u116 116)⟩,⟨⟨Z404,Z3816,Z404,Z404⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2863⟩,⟨⟨(R u44 Z569 44),Z3936,(R u44 Z569 44),(R u44 Z569 44)⟩,(R u121 Z1277 121),(R u44 Z2177 44),(R u121 Z3041 121)⟩,⟨⟨Z771,(R (R Z4114 u42 42) u106 106),Z771,Z771⟩,Z1525,(R u63 Z2392 63),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,Z4146,Z799,Z799⟩,Z1554,(R u44 Z2448 44)⟩,⟨⟨Z181,Z3658,Z181,Z181⟩,Z980,Z1798,Z2666⟩,⟨⟨(R Z481 u42 42),Z3861,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1180,(R u101 Z1996 101),(R u57 Z2916 57)⟩,⟨⟨Z651,Z3969,Z651,Z651⟩,Z1358,(R u44 Z2240 44),Z3158⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,Z1584,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z291,Z3729,Z291,Z291⟩,(R (R Z1037 u92 92) u116 116),Z1841,(R Z2778 u53 53)⟩,⟨⟨Z528,Z3884,Z528,Z528⟩,Z1213,Z2033,(R u121 Z2937 121)⟩,⟨⟨Z700,Z4048,Z700,Z700⟩,Z1470,(R u101 Z2320 101),Z3209⟩⟩,⟨⟨⟨Z113,Z3545,Z113,Z113⟩,Z920,(R (R Z1632 u28 28) u64 64),Z2594⟩,⟨⟨(R Z352 u69 69),Z3776,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1103 85),Z1905,(R u63 Z2814 63)⟩,⟨⟨Z550,Z3916,Z550,Z550⟩,Z1231,Z2060,(R u121 Z2973 121)⟩,⟨⟨Z733,Z4072,Z733,Z733⟩,Z1510,Z2370,Z3306⟩⟩,⟨⟨⟨Z152,Z3608,Z152,Z152⟩,Z943,Z1750,Z2650⟩,⟨⟨(R u1 Z411 1),Z3821,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R Z2883 u64 64)⟩,⟨⟨Z592,Z3943,Z592,Z592⟩,Z1294,Z2188,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z777,(R (R Z4120 u42 42) u106 106),Z777,Z777⟩,Z1532,(R u63 Z2401 63),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,Z4162,Z807,Z807⟩,(R u63 Z1560 63),Z2469⟩,⟨⟨Z185,Z3668,Z185,Z185⟩,(R Z988 u81 81),Z1808,Z2673⟩,⟨⟨Z496,Z3866,Z496,Z496⟩,Z1190,Z2009,(R u57 Z2925 57)⟩,⟨⟨(R Z665 u69 69),Z3973,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1366 u28 28) u59 59),(R u44 (R Z2244 u42 42) 44),(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,(R u65 Z71 65),(R u65 Z71 65)⟩,Z825,Z1596,Z2563⟩,⟨⟨(R Z298 u69 69),Z3752,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1044 21),(R (R Z1865 u108 108) u116 116),Z2793⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,Z1218,Z2045,(R u121 Z2941 121)⟩,⟨⟨Z708,Z4055,Z708,Z708⟩,(R u85 Z1482 85),Z2332,(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,Z1642,(R Z2615 u59 59)⟩,⟨⟨Z372,Z3784,Z372,Z372⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R Z2829 u53 53)⟩,⟨⟨Z556,Z3924,Z556,Z556⟩,(R u57 Z1242 57),(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨⟨Z751,(R (R Z4103 u42 42) u106 106),Z751,Z751⟩,Z1514,(R Z2378 u106 106),Z3310⟩⟩,⟨⟨⟨Z160,Z3617,Z160,Z160⟩,Z954,(R (R Z1759 u97 97) u106 106),Z2654⟩,⟨⟨(R u65 Z441 65),Z3827,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1145 21),(R u37 Z1959 37),Z2889⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3949,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1311 u28 28),(R Z2217 u108 108),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨Z782,Z4125,Z782,Z782⟩,Z1538,Z2412,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,Z812,(R u63 Z1566 63),(R Z2484 u108 108)⟩,⟨⟨Z189,Z3696,Z189,Z189⟩,Z996,(R Z1814 u97 97),Z2766⟩,⟨⟨(R Z507 u106 106),Z3875,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1195,Z2023,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z670 u69 69),Z3979,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1388 u92 92),Z2276,Z3199⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3515,(R u1 Z91 1),(R u1 Z91 1)⟩,Z896,Z1608,Z2567⟩,⟨⟨(R Z326 u5 5),Z3758,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1066 85),(R (R Z1870 u108 108) u116 116),Z2797⟩,⟨⟨Z541,Z3906,Z541,Z541⟩,Z1222,Z2049,(R u121 Z2945 121)⟩,⟨⟨Z719,Z4061,Z719,Z719⟩,(R u85 Z1493 85),Z2344,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,Z928,(R Z1653 u92 92),(R Z2641 u116 116)⟩,⟨⟨Z400,Z3791,Z400,Z400⟩,(R u85 Z1112 85),(R u101 Z1932 101),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨Z560,Z3930,Z560,Z560⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R u121 Z3028 121)⟩,⟨⟨Z760,Z4107,Z760,Z760⟩,Z1518,(R u63 Z2385 63),Z3318⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,(R Z962 u17 17),Z1771,Z2658⟩,⟨⟨(R u65 Z450 65),Z3832,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1158 85),(R u37 Z1970 37),Z2901⟩,⟨⟨Z618,Z3953,Z618,Z618⟩,Z1331,(R Z2221 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z787,Z4133,Z787,Z787⟩,Z1542,Z2421,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z4141,Z794,Z794⟩,Z1547,(R u44 Z2436 44)⟩,⟨⟨Z178,Z3645,Z178,Z178⟩,Z971,(R Z1791 u33 33),Z2663⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R Z2910 u116 116)⟩,⟨⟨Z647,Z3963,Z647,Z647⟩,Z1339,(R u44 Z2231 44),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,Z818,Z1574,(R u57 Z2490 57)⟩,⟨⟨Z287,Z3725,Z287,Z287⟩,(R Z1014 u28 28),(R u44 Z1823 44),Z2771⟩,⟨⟨Z520,Z3881,Z520,Z520⟩,Z1202,Z2029,(R u121 Z2934 121)⟩,⟨⟨Z684,Z4027,Z684,Z684⟩,Z1393,(R u101 Z2311 101),Z3206⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R u1 Z102 1),(R u1 Z102 1)⟩,Z903,(R (R Z1629 u28 28) u64 64),(R Z2591 u116 116)⟩,⟨⟨(R Z347 u69 69),Z3773,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1081 21),(R u101 Z1891 101),Z2806⟩,⟨⟨Z546,Z3911,Z546,Z546⟩,Z1227,Z2055,(R u57 Z2951 57)⟩,⟨⟨Z724,Z4069,Z724,Z724⟩,Z1504,Z2359,Z3303⟩⟩,⟨⟨⟨Z147,Z3591,Z147,Z147⟩,(R Z934 u81 81),Z1712,Z2646⟩,⟨⟨Z405,Z3817,Z405,Z405⟩,(R u21 Z1132 21),(R u101 Z1937 101),Z2866⟩,⟨⟨Z570,Z3937,Z570,Z570⟩,(R u121 Z1280 121),(R u44 Z2179 44),Z3052⟩,⟨⟨Z772,(R (R Z4115 u42 42) u106 106),Z772,Z772⟩,Z1527,(R u63 Z2394 63),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,Z4150,Z804,Z804⟩,(R u63 Z1557 63),(R Z2459 u64 64)⟩,⟨⟨Z182,Z3661,Z182,Z182⟩,Z982,Z1799,Z2667⟩,⟨⟨Z486,Z3862,Z486,Z486⟩,Z1182,(R u101 Z1997 101),(R u57 Z2918 57)⟩,⟨⟨Z654,(R (R Z3970 u42 42) u106 106),Z654,Z654⟩,(R (R Z1363 u28 28) u59 59),(R u44 Z2241 44),Z3178⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,Z822,Z1585,Z2541⟩,⟨⟨Z293,Z3730,Z293,Z293⟩,(R (R Z1039 u92 92) u116 116),Z1845,Z2790⟩,⟨⟨Z529,Z3885,Z529,Z529⟩,Z1215,Z2042,(R u121 Z2938 121)⟩,⟨⟨Z701,Z4050,Z701,Z701⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3210⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1634,Z2601⟩,⟨⟨Z353,Z3778,Z353,Z353⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u63 Z2815 63)⟩,⟨⟨Z551,Z3918,Z551,Z551⟩,Z1232,Z2061,(R u121 Z2974 121)⟩,⟨⟨Z747,Z4075,Z747,Z747⟩,Z1511,Z2371,Z3307⟩⟩,⟨⟨⟨Z155,Z3614,Z155,Z155⟩,Z944,Z1751,Z2651⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨Z593,Z3944,Z593,Z593⟩,Z1305,(R Z2196 u59 59),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z779,(R (R Z4121 u42 42) u106 106),Z779,Z779⟩,Z1533,(R u63 Z2402 63),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z4165,Z808,Z808⟩,Z1561,Z2471⟩,⟨⟨Z186,Z3670,Z186,Z186⟩,Z989,Z1809,Z2753⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,Z1191,Z2011,(R u57 Z2926 57)⟩,⟨⟨(R Z666 u69 69),Z3974,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1367 u59 59),(R u44 (R Z2245 u42 42) 44),(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z87,Z3509,Z87,Z87⟩,Z827,(R Z1603 u127 127),Z2564⟩,⟨⟨Z308,Z3753,Z308,Z308⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1866 u108 108),Z2794⟩,⟨⟨Z534,Z3897,Z534,Z534⟩,Z1219,Z2046,(R u121 Z2942 121)⟩,⟨⟨Z712,Z4056,Z712,Z712⟩,(R u85 Z1487 85),Z2333,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,Z925,Z1646,(R Z2616 u59 59)⟩,⟨⟨Z374,Z3786,Z374,Z374⟩,(R u85 Z1108 85),(R u37 Z1911 37),Z2838⟩,⟨⟨Z557,Z3925,Z557,Z557⟩,(R u57 Z1245 57),(R u57 Z2083 57),(R u121 Z2981 121)⟩,⟨⟨Z753,Z4104,Z753,Z753⟩,Z1515,(R Z2380 u106 106),(R Z3312 u127 127)⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,Z956,(R (R Z1760 u97 97) u106 106),Z2655⟩,⟨⟨(R u65 Z443 65),Z3828,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1154,(R u37 Z1960 37),Z2893⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z3950 u42 42) u106 106),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1312 u28 28),(R Z2218 u108 108),Z3105⟩,⟨⟨Z783,Z4126,Z783,Z783⟩,Z1539,Z2413,Z3349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3463,(R u1 Z44 1),(R u1 Z44 1)⟩,Z813,(R u63 Z1569 63),Z2485⟩,⟨⟨Z190,Z3701,Z190,Z190⟩,Z1001,(R Z1817 u97 97),Z2767⟩,⟨⟨(R Z510 u106 106),Z3876,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1197,Z2025,(R u121 Z2930 121)⟩,⟨⟨Z671,Z4022,Z671,Z671⟩,(R Z1389 u92 92),(R u37 Z2278 37),Z3200⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,(R u1 Z92 1),(R u1 Z92 1)⟩,Z897,Z1614,Z2586⟩,⟨⟨Z331,Z3759,Z331,Z331⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),Z2799⟩,⟨⟨Z542,(R (R Z3907 u42 42) u106 106),Z542,Z542⟩,Z1223,Z2050,Z2946⟩,⟨⟨Z720,Z4062,Z720,Z720⟩,Z1496,Z2345,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,Z929,(R Z1654 u92 92),(R Z2642 u116 116)⟩,⟨⟨Z401,Z3792,Z401,Z401⟩,Z1128,(R u101 Z1933 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z564,Z3931,Z564,Z564⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u121 Z3029 121)⟩,⟨⟨Z761,Z4110,Z761,Z761⟩,Z1519,(R u63 Z2388 63),Z3319⟩⟩,⟨⟨⟨Z174,Z3635,Z174,Z174⟩,Z967,Z1773,Z2659⟩,⟨⟨Z455,Z3833,Z455,Z455⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R Z2906 u116 116)⟩,⟨⟨Z621,Z3954,Z621,Z621⟩,(R Z1335 u92 92),Z2222,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z789,Z4134,Z789,Z789⟩,Z1543,Z2426,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3424,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z796,Z4144,Z796,Z796⟩,Z1551,Z2437⟩,⟨⟨Z179,Z3649,Z179,Z179⟩,Z972,Z1796,Z2664⟩,⟨⟨Z473,Z3859,Z473,Z473⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R Z2911 u116 116)⟩,⟨⟨Z648,Z3965,Z648,Z648⟩,(R Z1340 u92 92),(R u44 Z2232 44),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,Z819,Z1580,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z288,Z3726,Z288,Z288⟩,(R Z1015 u28 28),(R u44 Z1833 44),(R Z2776 u53 53)⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,Z1205,Z2030,(R u121 Z2935 121)⟩,⟨⟨Z687,Z4030,Z687,Z687⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3207⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z904 u17 17),(R Z1630 u64 64),Z2592⟩,⟨⟨(R Z348 u69 69),Z3774,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R u63 Z2811 63)⟩,⟨⟨Z547,Z3914,Z547,Z547⟩,Z1228,Z2056,(R u57 Z2953 57)⟩,⟨⟨Z728,Z4070,Z728,Z728⟩,Z1506,Z2365,Z3304⟩⟩,⟨⟨⟨Z149,Z3596,Z149,Z149⟩,Z936,Z1724,Z2648⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R Z2880 u64 64)⟩,⟨⟨(R u44 Z574 44),Z3938,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1288,Z2181,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z773,(R (R Z4116 u42 42) u106 106),Z773,Z773⟩,Z1529,(R u63 Z2398 63),Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3432,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z805,Z4151,Z805,Z805⟩,Z1558,Z2464⟩,⟨⟨Z183,Z3663,Z183,Z183⟩,(R Z983 u81 81),Z1800,Z2668⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,Z1187,(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z657,Z3971,Z657,Z657⟩,(R (R Z1364 u28 28) u59 59),(R u44 Z2242 44),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R u65 Z69 65),(R u65 Z69 65)⟩,Z823,Z1587,Z2554⟩,⟨⟨(R Z296 u69 69),Z3732,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1040 u92 92) u116 116),Z1848,Z2791⟩,⟨⟨Z530,Z3886,Z530,Z530⟩,Z1216,Z2043,(R u121 Z2939 121)⟩,⟨⟨Z702,Z4053,Z702,Z702⟩,(R u85 Z1478 85),Z2325,(R u63 Z3225 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,Z922,Z1635,Z2606⟩,⟨⟨Z370,Z3780,Z370,Z370⟩,(R u85 Z1105 85),(R u37 Z1907 37),(R u63 Z2823 63)⟩,⟨⟨Z554,Z3919,Z554,Z554⟩,Z1235,Z2064,(R u121 Z2976 121)⟩,⟨⟨Z748,Z4076,Z748,Z748⟩,Z1512,Z2375,Z3308⟩⟩,⟨⟨⟨Z157,Z3615,Z157,Z157⟩,Z945,Z1754,Z2652⟩,⟨⟨(R u65 Z437 65),Z3825,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1143 21),Z1957,(R Z2885 u64 64)⟩,⟨⟨(R Z612 u92 92),Z3945,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1309 u28 28),Z2207,(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨Z780,(R (R Z4122 u42 42) u106 106),Z780,Z780⟩,Z1536,Z2404,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3441,(R u1 Z39 1),(R u1 Z39 1)⟩,Z809,(R u63 Z1562 63),(R Z2482 u108 108)⟩,⟨⟨Z187,Z3690,Z187,Z187⟩,Z990,Z1811,Z2764⟩,⟨⟨Z499,Z3873,Z499,Z499⟩,Z1193,Z2019,(R u57 Z2927 57)⟩,⟨⟨(R Z668 u69 69),Z3977,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1384,(R u44 (R Z2247 u42 42) 44),Z3193⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,Z883,(R Z1605 u127 127),Z2565⟩,⟨⟨Z309,Z3756,Z309,Z309⟩,(R u85 Z1060 85),(R (R Z1868 u108 108) u116 116),Z2795⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,Z1220,Z2047,(R u121 Z2943 121)⟩,⟨⟨Z715,Z4057,Z715,Z715⟩,(R u85 Z1488 85),Z2339,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,Z1648,(R Z2618 u59 59)⟩,⟨⟨Z379,Z3787,Z379,Z379⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2839⟩,⟨⟨Z558,Z3928,Z558,Z558⟩,(R u57 Z1248 57),(R (R Z2086 u33 33) u42 42),(R Z2998 u106 106)⟩,⟨⟨Z755,Z4105,Z755,Z755⟩,Z1516,(R Z2381 u106 106),(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z163,Z3619,Z163,Z163⟩,(R Z957 u17 17),(R (R Z1763 u97 97) u106 106),Z2656⟩,⟨⟨(R u65 Z446 65),Z3829,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1156 85),(R u37 Z1961 37),Z2894⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3951,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1313,(R Z2219 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z785,Z4129,Z785,Z785⟩,Z1540,Z2415,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,Z814,(R u63 Z1571 63),(R Z2486 u108 108)⟩,⟨⟨Z247,Z3703,Z247,Z247⟩,Z1002,Z1818,Z2768⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,Z1199,Z2026,(R u121 Z2931 121)⟩,⟨⟨Z677,(R (R Z4023 u42 42) u106 106),Z677,Z677⟩,(R Z1390 u92 92),(R u37 Z2287 37),Z3202⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3519,(R u1 Z99 1),(R u1 Z99 1)⟩,Z898,Z1620,(R Z2588 u116 116)⟩,⟨⟨Z333,Z3762,Z333,Z333⟩,(R u21 Z1077 21),(R u37 Z1875 37),(R Z2802 u117 117)⟩,⟨⟨Z543,Z3908,Z543,Z543⟩,Z1224,Z2051,(R u57 Z2947 57)⟩,⟨⟨Z721,Z4063,Z721,Z721⟩,Z1500,Z2349,(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨Z139,Z3577,Z139,Z139⟩,(R Z930 u81 81),(R Z1655 u92 92),(R Z2643 u116 116)⟩,⟨⟨Z402,Z3793,Z402,Z402⟩,Z1129,(R u101 Z1934 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z565,Z3932,Z565,Z565⟩,(R u121 Z1271 121),Z2170,(R u121 Z3039 121)⟩,⟨⟨Z763,Z4111,Z763,Z763⟩,Z1520,Z2389,Z3321⟩⟩,⟨⟨⟨Z175,Z3639,Z175,Z175⟩,Z968,Z1782,Z2660⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R Z2907 u116 116)⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,(R Z1336 u92 92),(R u44 Z2228 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,Z1544,(R Z2432 u127 127),Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z797,Z4145,Z797,Z797⟩,Z1553,(R u44 Z2446 44)⟩,⟨⟨Z180,Z3651,Z180,Z180⟩,Z979,Z1797,Z2665⟩,⟨⟨Z476,Z3860,Z476,Z476⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u57 Z2915 57)⟩,⟨⟨Z650,Z3966,Z650,Z650⟩,Z1341,(R u44 Z2233 44),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R u65 Z66 65),(R u65 Z66 65)⟩,Z820,Z1582,(R u121 Z2516 121)⟩,⟨⟨Z289,Z3727,Z289,Z289⟩,(R Z1036 u92 92),(R u44 Z1835 44),(R Z2777 u53 53)⟩,⟨⟨Z524,Z3883,Z524,Z524⟩,Z1206,Z2031,(R u121 Z2936 121)⟩,⟨⟨Z698,(R (R Z4039 u42 42) u106 106),Z698,Z698⟩,(R u21 Z1452 21),(R u101 Z2317 101),Z3208⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z906 u17 17),(R (R Z1631 u28 28) u64 64),(R Z2593 u116 116)⟩,⟨⟨(R Z349 u69 69),Z3775,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2812⟩,⟨⟨Z548,Z3915,Z548,Z548⟩,Z1230,Z2057,(R u57 Z2955 57)⟩,⟨⟨Z731,Z4071,Z731,Z731⟩,Z1507,Z2369,Z3305⟩⟩,⟨⟨⟨Z151,Z3602,Z151,Z151⟩,Z941,(R (R Z1734 u33 33) u42 42),Z2649⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R Z2881 u64 64)⟩,⟨⟨(R Z586 u28 28),Z3940,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1293,Z2183,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z775,(R (R Z4117 u42 42) u106 106),Z775,Z775⟩,Z1530,(R u63 Z2399 63),Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z806,Z4152,Z806,Z806⟩,Z1559,Z2465⟩,⟨⟨Z184,Z3665,Z184,Z184⟩,(R Z985 u81 81),Z1801,Z2672⟩,⟨⟨Z491,Z3864,Z491,Z491⟩,Z1189,(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨Z660,Z3972,Z660,Z660⟩,(R (R Z1365 u28 28) u59 59),(R u44 Z2243 44),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,Z824,Z1591,Z2562⟩,⟨⟨(R Z297 u69 69),Z3742,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1041 u92 92) u116 116),Z1851,Z2792⟩,⟨⟨Z531,Z3895,Z531,Z531⟩,Z1217,Z2044,(R u121 Z2940 121)⟩,⟨⟨Z703,(R (R Z4054 u42 42) u106 106),Z703,Z703⟩,(R u85 Z1481 85),Z2329,(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,Z1640,Z2613⟩,⟨⟨Z371,Z3783,Z371,Z371⟩,(R u85 Z1106 85),(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨Z555,Z3922,Z555,Z555⟩,(R u57 Z1239 57),(R u57 Z2076 57),(R u121 Z2977 121)⟩,⟨⟨Z749,Z4077,Z749,Z749⟩,Z1513,(R Z2377 u106 106),Z3309⟩⟩,⟨⟨⟨Z158,Z3616,Z158,Z158⟩,Z946,Z1757,Z2653⟩,⟨⟨(R u65 Z440 65),Z3826,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1144 21),Z1958,Z2887⟩,⟨⟨(R Z613 u108 108),Z3946,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1310 u28 28),Z2214,(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨Z781,Z4124,Z781,Z781⟩,Z1537,Z2409,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3445,(R u1 Z42 1),(R u1 Z42 1)⟩,Z810,(R u63 Z1563 63),(R Z2483 u108 108)⟩,⟨⟨Z188,Z3694,Z188,Z188⟩,Z993,(R Z1813 u97 97),Z2765⟩,⟨⟨Z502,Z3874,Z502,Z502⟩,Z1194,Z2022,(R u57 Z2928 57)⟩,⟨⟨(R Z669 u69 69),Z3978,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1385,(R u44 Z2248 44),Z3194⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,(R u1 Z90 1),(R u1 Z90 1)⟩,Z894,Z1606,Z2566⟩,⟨⟨(R Z323 u5 5),Z3757,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1062 85),(R (R Z1869 u108 108) u116 116),Z2796⟩,⟨⟨Z539,Z3902,Z539,Z539⟩,Z1221,Z2048,(R u121 Z2944 121)⟩,⟨⟨Z718,Z4058,Z718,Z718⟩,(R u85 Z1490 85),Z2343,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,Z927,Z1652,(R Z2619 u59 59)⟩,⟨⟨Z399,Z3789,Z399,Z399⟩,(R u85 Z1111 85),(R u37 Z1914 37),Z2842⟩,⟨⟨Z559,(R (R Z3929 u42 42) u106 106),Z559,Z559⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨⟨Z757,Z4106,Z757,Z757⟩,Z1517,Z2382,Z3317⟩⟩,⟨⟨⟨Z172,Z3620,Z172,Z172⟩,(R Z959 u17 17),Z1765,Z2657⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2900⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3952,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R Z1314 u28 28),(R Z2220 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z786,Z4130,Z786,Z786⟩,Z1541,Z2417,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,Z815,(R u63 Z1572 63),(R Z2487 u108 108)⟩,⟨⟨(R Z272 u5 5),Z3716,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1011 u28 28),Z1819,Z2769⟩,⟨⟨Z515,Z3879,Z515,Z515⟩,Z1200,Z2027,(R u121 Z2932 121)⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,(R Z1391 u92 92),(R u101 Z2304 101),Z3204⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R u1 Z100 1),(R u1 Z100 1)⟩,Z899,(R Z1627 u28 28),(R Z2589 u116 116)⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2803 u117 117)⟩,⟨⟨Z544,Z3909,Z544,Z544⟩,Z1225,Z2052,(R u57 Z2948 57)⟩,⟨⟨Z722,Z4067,Z722,Z722⟩,Z1501,(R Z2351 u42 42),Z3301⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,(R Z932 u81 81),(R Z1657 u92 92),(R Z2644 u116 116)⟩,⟨⟨Z403,Z3797,Z403,Z403⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2859⟩,⟨⟨Z566,Z3933,Z566,Z566⟩,(R u121 Z1274 121),(R u44 Z2175 44),(R u121 Z3040 121)⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,Z1524,(R u63 Z2390 63),Z3322⟩⟩,⟨⟨⟨Z176,Z3641,Z176,Z176⟩,Z969,Z1785,Z2661⟩,⟨⟨Z462,Z3841,Z462,Z462⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R Z2908 u116 116)⟩,⟨⟨(R Z643 u5 5),Z3958,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1337 u92 92),(R u44 Z2229 44),(R u57 Z3124 57)⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,Z1545,(R Z2434 u127 127),Z3399⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
